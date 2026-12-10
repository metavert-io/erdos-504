"""Solver-free exhaustive search for TB-realisability (claim (B), second method).

The order is built bottom-up one member at a time (all N! orders, sharing prefixes).  When member
number k (0-based position) is placed, its labels l(i,k) to the members already placed are chosen for
i = k-1, k-2, ..., 0 from all integers v in [0, 4M) with v mod L in S_{top} cap (S_{lower} + M), and
every condition of the spec that involves only labels already chosen is checked at once:
  TB  for (i, j, k), i<j<k:  l(i,k) between l(i,j) and l(j,k)        (l(j,k) chosen before l(i,k))
  NZ  for (a, i, k), a<i<k:  |l(a,i) - l(i,k)| >= 2
  CL  at k:  pairs {j,k}, {i,k} both of type F at k            -> <= M-2
  CL  at i:  pair {i,k} (type T at i) vs {x,i}, x<i (type F)   -> <= M
                                   vs {i,x}, i<x<k (type T)    -> <= M-2
Every triple / pair-of-pairs condition is checked exactly when its last label is chosen, so a full
assignment that survives satisfies the whole spec; any solution is re-verified with lib.verify_tb.
Labels in [0, 4M) are enough: by CL any two labels differ by <= 2M, and the conditions are invariant
under adding a multiple of L to all labels (spec, last line of the definition).
"""
import sys
import time

import lib


def search(fam, m, node_limit=None, fixed_order=None):
    """Returns (status, witness, nodes): status 'REALISABLE' / 'NOT_REALISABLE' / 'LIMIT'.
    witness = (order, labels) with labels keyed by frozenset of member indices.
    fixed_order: optional list (bottom first); then only that order is searched (labels still exhaustive)."""
    M, L = lib.params(m)
    N = len(fam)
    D = 4 * M
    allowed = {}
    for p in range(N):
        for q in range(N):
            if p != q:
                A = set(fam[q]) & lib.shift(fam[p], M, L)
                allowed[(p, q)] = [v for v in range(D) if v % L in A]
    order = []
    used = [False] * N
    lab = {}
    nodes = [0]

    class Limit(Exception):
        pass

    def place(k):
        if k == N:
            return True
        for p in (range(N) if fixed_order is None else [fixed_order[k]]):
            if used[p]:
                continue
            used[p] = True
            order.append(p)
            if k == 0:
                ok = place(1)
            else:
                ok = assign(k, k - 1)
            if ok:
                return True
            order.pop()
            used[p] = False
        return False

    def assign(k, i):
        if i < 0:
            return place(k + 1)
        nodes[0] += 1
        if node_limit is not None and nodes[0] > node_limit:
            raise Limit()
        for v in allowed[(order[i], order[k])]:
            ok = True
            for j in range(i + 1, k):  # TB (i,j,k) and CL at k (both type F at k)
                a = lab[(i, j)]
                b = lab[(j, k)]
                if v < min(a, b) or v > max(a, b) or abs(v - b) > M - 2:
                    ok = False
                    break
            if not ok:
                continue
            for x in range(i):  # NZ (x,i,k) middle i, and CL at i vs {x,i} (type F at i)
                w = lab[(x, i)]
                if abs(w - v) < 2 or abs(v - w) > M:
                    ok = False
                    break
            if not ok:
                continue
            for x in range(i + 1, k):  # CL at i vs {i,x}, i<x<k (type T at i, same as {i,k})
                if abs(v - lab[(i, x)]) > M - 2:
                    ok = False
                    break
            if not ok:
                continue
            lab[(i, k)] = v
            if assign(k, i - 1):
                return True
            del lab[(i, k)]
        return False

    try:
        found = place(0)
    except Limit:
        return 'LIMIT', None, nodes[0]
    if not found:
        return 'NOT_REALISABLE', None, nodes[0]
    labels = {}
    for (i, k), v in lab.items():
        labels[frozenset((order[i], order[k]))] = v
    ok, errs = lib.verify_tb(fam, list(order), labels, m)
    if not ok:
        raise AssertionError('search produced a witness that fails verification: %s' % errs[:5])
    return 'REALISABLE', (list(order), labels), nodes[0]


def main():
    cores = lib.read_cores(sys.argv[1])
    for idx, (m, fam, strs) in enumerate(cores, 1):
        t0 = time.time()
        st, wit, nodes = search(fam, m)
        dt = time.time() - t0
        print('core %d: m=%d N=%d  %s  (search nodes %d, %.2fs)' % (idx, m, len(fam), st, nodes, dt))
        if wit:
            order, labels = wit
            print('   WITNESS order', order)
            print('   labels', {tuple(sorted(k)): v for k, v in labels.items()})


if __name__ == '__main__':
    main()

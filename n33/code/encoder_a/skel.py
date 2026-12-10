"""Skeleton reduction for the first band (Puckett 1-D model).

n = 2m+1.  A skeleton is a sequence a_k (k in Z), a_{k+c} = a_k + n, a_{k+1}-a_k >= 2,
modulo even reindexing.  We store it as the tuple (a_0..a_{c-1}) with a_0 = smallest
up-jump (even index) in [0, 2n).
Member = skeleton + phi in R^c (indices mod c), with phi_{k+1} > phi_k when gap = 2.
Compatibility (exact in the limit t -> m+1/2^-): for every even shift 2r some k has
|a_k - b_{k+2r}| >= 3, or diff = +2 with phi^a_k > phi^b_{k+2r}, or diff = -2 with <.
"""
from itertools import combinations


def ext(a, j, n):
    c = len(a)
    q, r = divmod(j, c)
    return a[r] + n * q


def skeletons(m, c):
    n = 2 * m + 1
    out = []
    for S in combinations(range(n), c):
        # cyclic gaps >= 2
        ok = all(S[i + 1] - S[i] >= 2 for i in range(c - 1)) and (S[0] + n - S[-1] >= 2)
        if not ok:
            continue
        lift = list(S) + [s + n for s in S]  # sorted, 2c elements in [0,2n)
        for p in (0, 1):
            a = tuple(lift[p:p + c])
            out.append(a)
    return out


def internal(a, n):
    """list of (k, k+1 mod c) with gap 2 => phi[(k+1)%c] > phi[k]"""
    c = len(a)
    res = []
    for k in range(c):
        if ext(a, k + 1, n) - ext(a, k, n) == 2:
            res.append(((k + 1) % c, k))  # (greater, smaller)
    return res


def compare(a, b, n):
    """return (d, lits) with d = min over even shifts of max |a_k - b_{k+2r}|;
    lits only when d == 2: list of (side_greater, idx_greater, side_smaller, idx_smaller)
    where side 0 = a, 1 = b."""
    c = len(a)
    best = None
    bestr = None
    for r in range(-2 * c, 2 * c + 1):
        mx = max(abs(a[k] - ext(b, k + 2 * r, n)) for k in range(c))
        if best is None or mx < best:
            best, bestr = mx, r
    d = best
    lits = None
    if d == 2:
        # uniqueness check
        cnt = sum(1 for r in range(-2 * c, 2 * c + 1)
                  if max(abs(a[k] - ext(b, k + 2 * r, n)) for k in range(c)) <= 2)
        assert cnt == 1, (a, b)
        r = bestr
        lits = []
        for k in range(c):
            j = k + 2 * r
            diff = a[k] - ext(b, j, n)
            if diff == 2:
                lits.append((0, k, 1, j % c))
            elif diff == -2:
                lits.append((1, j % c, 0, k))
    return d, lits


def build(m, c):
    n = 2 * m + 1
    V = skeletons(m, c)
    N = len(V)
    edge = {}
    for i in range(N):
        for j in range(i + 1, N):
            d, lits = compare(V[i], V[j], n)
            if d >= 2:
                edge[(i, j)] = lits  # None means free edge (d>=3)
    return V, edge


def rot(a, s, n):
    """rotate skeleton by s (y -> y+s), return canonical tuple"""
    c = len(a)
    # sequence b_k = a_k + s; canonical: smallest even-index element in [0,2n)
    # even-index elements: a_{2j} + s for j in Z
    cands = []
    for j in range(-2 * c, 2 * c + 1):
        v = ext(a, 2 * j, n) + s
        if 0 <= v < 2 * n:
            cands.append((v, 2 * j))
    v, j0 = min(cands)
    return tuple(ext(a, j0 + k, n) + s for k in range(c))


def orbits(V, n):
    idx = {a: i for i, a in enumerate(V)}
    seen = set()
    orbs = []
    for i, a in enumerate(V):
        if i in seen:
            continue
        o = set()
        for s in range(2 * n):
            o.add(idx[rot(a, s, n)])
        seen |= o
        orbs.append(sorted(o))
    return orbs

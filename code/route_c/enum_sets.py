"""Claim (A): enumerate maximal valid sets two independent ways and compute their classes.

Method 1: numpy, all 2^L subsets as bitmasks; valid iff S & (S+d) = 0 for d in {M-1, M, M+1};
          maximal iff every z not in S has z in S+D or S-D (D = {M-1, M, M+1}).
Method 2: backtracking over positions 0..L-1 (independent sets of the conflict relation),
          then the literal lib.is_maximal on every valid set found.
Both lists must agree; the final list is re-checked with lib.is_valid / lib.is_maximal.
Writes sets_m<m>.json.
Usage: python3 enum_sets.py 2 3 4 5
"""
import json
import sys
import time
from collections import Counter

import numpy as np

import lib


def method1(m):
    M, L = lib.params(m)
    full = (1 << L) - 1
    a = np.arange(1, 1 << L, dtype=np.int64)

    def rot(x, d):  # set shifted by +d: bit x -> bit (x+d) mod L
        d %= L
        if d == 0:
            return x
        return ((x << d) | (x >> (L - d))) & full

    valid = np.ones(a.shape, dtype=bool)
    for d in (M - 1, M, M + 1):
        valid &= (a & rot(a, d)) == 0
    v = a[valid]
    blocked = v.copy()
    for d in (M - 1, M, M + 1):
        blocked |= rot(v, d) | rot(v, -d)
    maxi = v[blocked == full]
    out = set()
    for mask in maxi.tolist():
        out.add(frozenset(x for x in range(L) if (mask >> x) & 1))
    return out, int(valid.sum())


def method2(m):
    M, L = lib.params(m)
    bad = {(M - 1) % L, M % L, (M + 1) % L}
    valids = []

    def rec(x, cur):
        if x == L:
            if cur:
                valids.append(frozenset(cur))
            return
        rec(x + 1, cur)  # x not in S
        if all(((x - y) % L) not in bad and ((y - x) % L) not in bad for y in cur):
            cur.append(x)
            rec(x + 1, cur)
            cur.pop()

    rec(0, [])
    out = set(S for S in valids if lib.is_maximal(S, m))
    return out, len(valids)


def main():
    for m in [int(a) for a in sys.argv[1:]]:
        M, L = lib.params(m)
        t0 = time.time()
        s1, nv1 = method1(m)
        t1 = time.time()
        s2, nv2 = method2(m)
        t2 = time.time()
        assert nv1 == nv2, (nv1, nv2)
        assert s1 == s2, 'methods disagree'
        for S in s1:
            assert lib.is_valid(S, m) and lib.is_maximal(S, m)
        sets = sorted(s1, key=lambda S: lib.to_string(S, m))
        classes = [lib.set_class(S, m) for S in sets]
        for c, ch in classes:
            assert ch == 2 * c and c % 2 == 1, ('class not odd', c, ch)
        dist = Counter(c for c, _ in classes)
        sizes = Counter(len(S) for S in sets)
        print('m=%d M=%d L=%d: valid sets %d, maximal valid sets %d (method1 %.1fs, method2 %.1fs)'
              % (m, M, L, nv1, len(sets), t1 - t0, t2 - t1))
        print('   classes:', dict(sorted(dist.items())), ' sizes |S|:', dict(sorted(sizes.items())))
        with open('sets_m%d.json' % m, 'w') as fh:
            json.dump({'m': m, 'M': M, 'L': L,
                       'sets': [sorted(S) for S in sets],
                       'strings': [lib.to_string(S, m) for S in sets],
                       'classes': [c for c, _ in classes]}, fh, indent=0)


if __name__ == '__main__':
    main()

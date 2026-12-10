"""D(6) part (A): maximal valid sets for m = 6 (M = 13, L = 26), classes, and the mapping of the given
vertex list onto my sets by string.

Method 1: numpy over all 2^26 subsets as bitmasks, in chunks of 2^22 (memory), valid iff S & (S+d) = 0
          for d in {M-1, M, M+1}; maximal iff every z not in S lies in S+d or S-d for such d.
Method 2: backtracking over positions (parent folder's enum_sets.method2), then the literal
          lib.is_maximal on every valid set.  The two lists must agree; every set is re-checked literally.
Then: read VERTICES (one F/T/. string per line, index = line number from 0), parse each string with the
literal lib.parse_string (T positions must be S + M), and map it onto my list; report every mismatch.
Writes sets_m6.json (my list, sorted by string) and vertex_map.json (their index -> my index).
Usage: python3 enum_m6.py VERTICES_FILE
"""
import json
import os
import sys
import time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
import numpy as np  # noqa: E402

import lib  # noqa: E402
import enum_sets  # noqa: E402  (parent folder: method2)


def method1_chunked(m, chunk_bits=22):
    M, L = lib.params(m)
    full = (1 << L) - 1

    def rot(x, d):
        d %= L
        if d == 0:
            return x
        return ((x << d) | (x >> (L - d))) & full

    out = set()
    nvalid = 0
    step = 1 << chunk_bits
    for lo in range(0, 1 << L, step):
        a = np.arange(max(lo, 1), lo + step, dtype=np.int64)
        valid = np.ones(a.shape, dtype=bool)
        for d in (M - 1, M, M + 1):
            valid &= (a & rot(a, d)) == 0
        v = a[valid]
        nvalid += int(valid.sum())
        blocked = v.copy()
        for d in (M - 1, M, M + 1):
            blocked |= rot(v, d) | rot(v, -d)
        for mask in v[blocked == full].tolist():
            out.add(frozenset(x for x in range(L) if (mask >> x) & 1))
    return out, nvalid


def main():
    m = 6
    M, L = lib.params(m)
    t0 = time.time()
    s1, nv1 = method1_chunked(m)
    t1 = time.time()
    s2, nv2 = enum_sets.method2(m)
    t2 = time.time()
    assert nv1 == nv2, (nv1, nv2)
    assert s1 == s2, 'methods disagree'
    for S in s1:
        assert lib.is_valid(S, m) and lib.is_maximal(S, m)
    sets = sorted(s1, key=lambda S: lib.to_string(S, m))
    classes = []
    for S in sets:
        c, ch = lib.set_class(S, m)
        assert ch == 2 * c and c % 2 == 1
        classes.append(c)
    print('m=6 M=13 L=26: valid sets %d, maximal valid sets %d (method1 %.1fs, method2 %.1fs, agree)'
          % (nv1, len(sets), t1 - t0, t2 - t1))
    print('   classes:', dict(sorted(Counter(classes).items())),
          ' (class, |S|):', dict(sorted(Counter((c, len(S)) for c, S in zip(classes, sets)).items())))
    # map the given vertex list
    index = {S: i for i, S in enumerate(sets)}
    lines = open(sys.argv[1]).read().split('\n')
    if lines and lines[-1] == '':
        lines = lines[:-1]
    vmap = []
    problems = []
    for i, s in enumerate(lines):
        try:
            S = lib.parse_string(s.strip(), m)
        except ValueError as e:
            problems.append('line %d: does not parse: %s' % (i, e))
            vmap.append(None)
            continue
        if S not in index:
            problems.append('line %d: %s is not one of my maximal valid sets' % (i, s))
            vmap.append(None)
            continue
        if lib.to_string(S, m) != s.strip():
            problems.append('line %d: string not canonical' % i)
        vmap.append(index[S])
    mapped = [v for v in vmap if v is not None]
    dup = [v for v, n in Counter(mapped).items() if n > 1]
    missing = sorted(set(range(len(sets))) - set(mapped))
    for v in dup:
        problems.append('my set %d (%s) appears more than once' % (v, lib.to_string(sets[v], m)))
    for v in missing:
        problems.append('my set %d (%s) is missing from the given list' % (v, lib.to_string(sets[v], m)))
    print('given vertex list: %d lines; mapped %d; duplicates %d; missing %d; problems %d'
          % (len(lines), len(mapped), len(dup), len(missing), len(problems)))
    for p in problems[:50]:
        print('   MISMATCH', p)
    their_classes = Counter(classes[v] for v in mapped)
    print('   classes of the given list (by my computation):', dict(sorted(their_classes.items())))
    with open('sets_m6.json', 'w') as fh:
        json.dump({'m': m, 'M': M, 'L': L, 'sets': [sorted(S) for S in sets],
                   'strings': [lib.to_string(S, m) for S in sets], 'classes': classes}, fh, indent=0)
    with open('vertex_map.json', 'w') as fh:
        json.dump({'their_index_to_mine': vmap, 'problems': problems}, fh)
    if problems:
        sys.exit(1)


if __name__ == '__main__':
    main()

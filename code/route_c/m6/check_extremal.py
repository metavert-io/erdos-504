"""D(6) part (D), second half: verify the given 80-member family is a TB-realisable label family.

Reads the JSON (members as strings, order bottom to top as indices into its own member list, labels keyed
"p,q").  Checks with my own definitions only (lib.py): every string parses with T = S + M, every member
is a maximal valid set and they are distinct, pairwise compatible (so a label family), the stated classes
equal my classes, the order is a permutation, every unordered pair has exactly one integer label, and
conditions 1-3 of SPEC.md hold (lib.verify_tb, literal).  Also: the family's class parts contain none of
the forbidden sets (they must not, since every forbidden set is non-realisable).
Usage: python3 check_extremal.py EXTREMAL_JSON
"""
import itertools
import json
import os
import sys
import time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
import lib  # noqa: E402

M6 = 6


def main():
    d = json.load(open(sys.argv[1]))
    errs = []
    M, L = lib.params(M6)
    if d.get('m') != M6 or d.get('M') != M:
        errs.append('m/M fields %r %r' % (d.get('m'), d.get('M')))
    strs = d['family']
    fam = [lib.parse_string(s, M6) for s in strs]
    N = len(fam)
    for i, S in enumerate(fam):
        if not lib.is_maximal(S, M6):
            errs.append('member %d not a maximal valid set' % i)
    if len(set(fam)) != N:
        errs.append('members not distinct')
    my = json.load(open(os.path.join(HERE, 'sets_m6.json')))
    index = {frozenset(S): i for i, S in enumerate(my['sets'])}
    mine = [index.get(S) for S in fam]
    if None in mine:
        errs.append('member not in my list')
    cls = [lib.set_class(S, M6)[0] for S in fam]
    if 'classes' in d and list(d['classes']) != cls:
        errs.append('stated classes differ from mine')
    noncomp = [(i, j) for i, j in itertools.combinations(range(N), 2) if not lib.compatible(fam[i], fam[j], M6)]
    if noncomp:
        errs.append('%d non-compatible pairs, e.g. %s' % (len(noncomp), noncomp[:5]))
    order = list(d['order_bottom_to_top'])
    if sorted(order) != list(range(N)):
        errs.append('order is not a permutation')
    labels = {}
    for key, v in d['labels'].items():
        p, q = (int(t) for t in key.split(','))
        if p == q or not (0 <= p < N and 0 <= q < N):
            errs.append('bad label key %r' % key)
            continue
        fk = frozenset((p, q))
        if fk in labels:
            errs.append('pair %r labelled twice' % key)
        if not isinstance(v, int) or isinstance(v, bool):
            errs.append('label %r not an integer' % key)
        labels[fk] = v
    if len(labels) != N * (N - 1) // 2:
        errs.append('%d labelled pairs, expected %d' % (len(labels), N * (N - 1) // 2))
    t0 = time.time()
    ok, verrs = lib.verify_tb(fam, order, labels, M6)
    dt = time.time() - t0
    prof = dict(sorted(Counter(cls).items()))
    vals = list(labels.values())
    print('extremal family: N=%d, class profile %s, labels in [%d, %d]' % (N, prof, min(vals), max(vals)))
    print('   members maximal valid, distinct, in my list: %s; pairwise compatible: %s; stated classes match: %s'
          % (not any('maximal' in e or 'distinct' in e or 'my list' in e for e in errs), not noncomp,
             not any('classes' in e for e in errs)))
    print('   SPEC.md conditions 1-3 (lib.verify_tb, literal): %s  (%.1fs)'
          % ('ALL HOLD' if ok else '%d violations, e.g. %s' % (len(verrs), verrs[:5]), dt))
    # consistency with (B): no forbidden set inside
    ms = set(mine)
    for name in ('c3_ge51', 'c5_ge18'):
        fs = json.load(open(os.path.join(HERE, 'forb_%s.json' % name)))['sets_my_indices']
        hits = [s for s in fs if set(s) <= ms]
        print('   forbidden sets %s contained in the family: %d' % (name, len(hits)))
        if hits:
            errs.append('contains forbidden sets from %s' % name)
    for c in (1, 3, 5):
        part = [mine[i] for i in range(N) if cls[i] == c]
        print('   class-%d part: %d members' % (c, len(part)))
    if errs or not ok:
        print('PROBLEMS:', errs[:10])
        sys.exit(1)


if __name__ == '__main__':
    main()

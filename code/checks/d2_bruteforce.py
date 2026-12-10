#!/usr/bin/env python3
"""D(2) by brute force, from route C's literal definitions (route_c/lib.py) and its list sets_m2.json.

At m = 2 (M = 5, L = 10) there are 10 maximal valid sets, all of class 1. A TB-realisable family is pairwise
compatible (condition 1 of SPEC.md needs S_q cap (S_p + M) to be nonempty), so D(2), "no TB-realisable family of
2^2 + 2^0 + 1 = 6 maximal valid sets", follows if no 6 of the 10 sets are pairwise compatible. This script checks
all 2^10 subsets and prints the largest pairwise compatible size (5 expected), with one example of that size.

Usage (from route_c/, after enum_sets.py has written sets_m2.json): python3 ../checks/d2_bruteforce.py
"""
import json
import os
import sys
from itertools import combinations

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'route_c'))
import lib  # noqa: E402

m = 2
sets = [frozenset(S) for S in json.load(open('sets_m2.json'))['sets']]
assert len(sets) == 10 and all(lib.is_maximal(S, m) for S in sets)
assert all(lib.set_class(S, m)[0] == 1 for S in sets)
comp = {(i, j): lib.compatible(sets[i], sets[j], m) for i, j in combinations(range(10), 2)}
best = []
for mask in range(1 << 10):
    fam = [i for i in range(10) if mask >> i & 1]
    if len(fam) > len(best) and all(comp[p] for p in combinations(fam, 2)):
        best = fam
print('m = 2: %d maximal valid sets, all of class 1; largest pairwise compatible family: %d sets, e.g. %s'
      % (len(sets), len(best), ' '.join(lib.to_string(sets[i], m) for i in best)))
print('D(2) BRUTE FORCE OK' if len(best) == 5 else 'D(2) BRUTE FORCE FAILED')
sys.exit(0 if len(best) == 5 else 1)

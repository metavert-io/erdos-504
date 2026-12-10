#!/usr/bin/env python3
"""neartest.py - per-pair soundness of encoder B on NEAR pairs (g = f with each jump moved by < 1.6 and
possibly sign-flipped), where the |D| = 2 forced inequalities decide compatibility."""
import random, sys, os
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from soundtest import M, H, C, Member, compatible, random_member, skeleton_of

def near(f, rng):
    t = f.t; den = 10**6
    half = [y for y in f.y if y < t]
    for _ in range(200):
        new = [(h + Fr(rng.randrange(-1600000, 1600000), den)) % t for h in half]
        new.sort()
        gaps = [(new[(i+1) % 3] - new[i]) % t for i in range(3)]
        if min(gaps) >= 1 and len(set(new)) == 3:
            ys = sorted(new + [x + t for x in new])
            return Member(t, ys, rng.choice((1, -1)))
    return None

rng = random.Random(int(sys.argv[2])); n = int(sys.argv[1])
tested = compat = bad = forced = 0
for _ in range(n):
    t = Fr(5) + Fr(rng.randrange(0, 500000), 10**6)
    f = random_member(t, rng); g = near(f, rng)
    if g is None: continue
    sf, pf = skeleton_of(f); sg, pg = skeleton_of(g)
    tested += 1
    if sf == sg:
        if compatible(f, g): bad += 1   # same skeleton must be incompatible
        continue
    if not compatible(f, g): continue
    compat += 1
    phi = {(sf, x): v for x, v in pf.items()}; phi.update({(sg, x): v for x, v in pg.items()})
    edge, disj = M.pair(min(sf, sg), max(sf, sg))
    forced += len(disj)
    if not edge or any(not any(phi[e[0]] < phi[e[1]] for e in d) for d in disj): bad += 1
print("NEAR tested=%d compatible=%d forced-disjunctions=%d failures=%d" % (tested, compat, forced, bad))
sys.exit(1 if bad or tested == 0 or forced == 0 else 0)

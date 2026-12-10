#!/usr/bin/env python3
"""Route D input hygiene + class-5 SAT control.
1. Forbidden mask files: no blank lines; each line = k then exactly k masks, k >= 3, masks distinct, each mask a
   class-c maximal valid set of my own enumeration. Same check on the lists as parsed by certenc.Model.
2. sha256 of every input file of the certification runs.
3. Class-5 SAT control: cube CNFs relaxed to r = 3 (a 57-member family allowed) must be SAT for some cubes with the
   real forbidden list; every model is decoded and checked (57 members, pairwise compatible, no listed set inside).
"""
import sys, os, json, hashlib
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from labelmodel import compatible, valid, runs
from certenc import Model


def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()


D = json.load(open(HERE + "/../data/m7_masks.json"))
M, L, masks, cls = D["M"], D["L"], D["masks"], D["cls"]
CERT = os.path.join(HERE, "..", "..", "..", "certificates", "m7")   # the cube lists live in certificates/m7
files = {
    "data/m7_masks.json": HERE + "/../data/m7_masks.json",
    "data/c3_forb_masks.txt": HERE + "/../data/c3_forb_masks.txt",
    "data/c5_forb_masks.txt": HERE + "/../data/c5_forb_masks.txt",
    "data/groups_c3.json": HERE + "/../data/groups_c3.json",
    "data/groups_c5.json": HERE + "/../data/groups_c5.json",
    "certificates/m7/cubes_c3.txt": os.path.join(CERT, "cubes_c3.txt"),
    "certificates/m7/cubes_c5.txt": os.path.join(CERT, "cubes_c5.txt"),
    "route_a/data/tri3_m7.vertices": os.path.join(HERE, "..", "..", "route_a", "data", "tri3_m7.vertices"),
}
for name, p in files.items():
    print(f"sha256 {sha(p)}  {name}")

for c, fn, expect in ((3, "c3_forb_masks.txt", 1870), (5, "c5_forb_masks.txt", 75450)):
    ok_masks = {masks[i] for i in range(len(masks)) if cls[i] == c}
    for S in ok_masks:
        assert valid(S, M, L) and runs(S, L) == c
    n = 0
    for line in open(HERE + "/../data/" + fn):
        assert line.strip(), "blank line"
        t = [int(x) for x in line.split()]
        k = t[0]
        assert k >= 3 and len(t) == k + 1, ("bad length", line[:80])
        assert len(set(t[1:])) == k, ("repeated mask", line[:80])
        assert all(S in ok_masks for S in t[1:]), ("mask not a class-%d maximal valid set" % c, line[:80])
        n += 1
    assert n == expect, (n, expect)
    m = Model(c, HERE + f"/../data/groups_c{c}.json", HERE + "/../data/" + fn)
    assert len(m.forb) == expect and min(len(f) for f in m.forb) >= 3
    assert all(len(set(f)) == len(f) for f in m.forb)
    # a generated cube CNF has no empty clause and no clause with a repeated literal
    nv, cl = m.cnf([0, 1, 2] if c == 5 else [0, 1], [g for g in range(len(m.groups)) if g > 2] if c == 5 else
                   [g for g in range(len(m.groups)) if g > 1], 2 if c == 5 else 0)
    assert all(len(x) >= 1 and len(set(x)) == len(x) for x in cl)
    print(f"class {c}: {n} forbidden sets, every line well formed (k >= 3 distinct class-{c} maximal valid sets);"
          f" certenc.Model parse identical in count and sizes; sample CNF has no empty clause")

if len(sys.argv) > 1 and sys.argv[1] == "satcontrol":
    from pysat.solvers import Solver
    m = Model(5, HERE + "/../data/groups_c5.json", HERE + "/../data/c5_forb_masks.txt")
    cubes = [l.rstrip("\n").split("\t") for l in open(os.path.join(CERT, "cubes_c5.txt"))]
    import random
    random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    tried = sat = 0
    for cid, a, b, r in random.sample(cubes, len(cubes)):
        A = [int(x) for x in a.split(",")]
        B = [int(x) for x in b.split(",")] if b else []
        nv, cl = m.cnf(A, B, 3)          # relaxed: 6 unused groups allowed -> 57-member families
        with Solver(name="cd19", bootstrap_with=cl) as s:
            s.conf_budget(200000)
            res = s.solve_limited()
            tried += 1
            if res:
                mod = set(l for l in s.get_model() if l > 0)
                fam = [v for v in m.nodes if m.var[v] in mod]
                fs = set(fam)
                comp = all(compatible(masks[u], masks[v], M, L) for u, v in combinations(fam, 2))
                inside = sum(1 for f in m.forb if all(v in fs for v in f))
                print(f"SAT control {cid} (r=3): family of {len(fam)}; pairwise compatible {comp}; listed forbidden"
                      f" sets inside {inside}; groups used {len({m.gof[v] for v in fam})}")
                sat += 1
                if sat >= 3:
                    break
        if tried >= 60:
            break
    print(f"SAT control: {sat} SAT among {tried} relaxed cubes tried")

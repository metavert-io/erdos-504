#!/usr/bin/env python3
"""Route D: partition class-c masks into pairwise-INCOMPATIBLE groups (untrusted search; the result is verified here and
again by certenc.py). Step 1: a large pairwise-compatible clique Q (SAT with a cardinality constraint). Step 2: a
colouring with K colours where Q[i] gets colour i, so every other mask may only take colours i with Q[i]
incompatible with it, or one of the K - |Q| spare colours.

Usage: colour.py CLASS QSIZE K OUT.json [clique_seconds]
"""
import sys, json, time
from itertools import combinations
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

HERE = __file__.rsplit("/", 1)[0]
sys.path.insert(0, HERE)
from labelmodel import compatible

D = json.load(open(HERE + "/../data/m7_masks.json"))
M, L, masks, cls = D["M"], D["L"], D["masks"], D["cls"]
c, qsize, K, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
nodes = [i for i in range(len(masks)) if cls[i] == c]
n = len(nodes)
comp = [[False] * n for _ in range(n)]
for a in range(n):
    for b in range(a + 1, n):
        comp[a][b] = comp[b][a] = compatible(masks[nodes[a]], masks[nodes[b]], M, L)

t0 = time.time()
pool = IDPool()
z = [pool.id(("z", a)) for a in range(n)]
cl = [[-z[a], -z[b]] for a in range(n) for b in range(a + 1, n) if not comp[a][b]]
card = CardEnc.atleast(lits=z, bound=qsize, vpool=pool, encoding=EncType.seqcounter)
with Solver(name="cd19", bootstrap_with=cl + card.clauses) as s:
    assert s.solve(), "no clique of that size"
    model = set(l for l in s.get_model() if l > 0)
Q = [a for a in range(n) if z[a] in model][:qsize]
assert len(Q) == qsize and all(comp[a][b] for a, b in combinations(Q, 2))
print(f"class {c}: compatible clique of size {qsize} found ({time.time() - t0:.1f} s)")

t0 = time.time()
pool = IDPool()
cand = []
for a in range(n):
    if a in Q:
        cand.append([Q.index(a)])
    else:
        cand.append([i for i in range(qsize) if not comp[a][Q[i]]] + list(range(qsize, K)))
x = {(a, j): pool.id(("x", a, j)) for a in range(n) for j in cand[a]}
cl = [[x[(a, j)] for j in cand[a]] for a in range(n)]
for a in range(n):
    for b in range(a + 1, n):
        if comp[a][b]:
            for j in set(cand[a]) & set(cand[b]):
                cl.append([-x[(a, j)], -x[(b, j)]])
print(f"colouring CNF: {len(x)} vars, {len(cl)} clauses")
with Solver(name="cd19", bootstrap_with=cl) as s:
    ok = s.solve()
    print(f"K = {K}: {'SAT' if ok else 'UNSAT'} ({time.time() - t0:.1f} s)")
    if not ok:
        sys.exit(1)
    model = set(l for l in s.get_model() if l > 0)
col = {}
for a in range(n):
    col[a] = min(j for j in cand[a] if x[(a, j)] in model)
groups = [[nodes[a] for a in range(n) if col[a] == j] for j in range(K)]
groups = [g for g in groups if g]
# verification: partition of the class, every group pairwise incompatible
flat = sorted(v for g in groups for v in g)
assert flat == sorted(nodes)
for g in groups:
    for u, v in combinations(g, 2):
        assert not compatible(masks[u], masks[v], M, L)
print(f"groups: {len(groups)}; sizes {sorted(len(g) for g in groups)}")
json.dump({"class": c, "groups": groups, "clique": [nodes[a] for a in Q]}, open(out, "w"))
print("wrote", out)

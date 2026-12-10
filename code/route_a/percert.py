"""Per-class certificate CNFs for D(m): the statement
   "there is no set of >= k pairwise compatible maximal valid sets of class c (label model, M = 2m+1)
    containing none of the forbidden sets"
restricted to class-c vertices.  Forbidden sets = non-realisable triples (c/tri3 .forb3) and the 4/5-sets and cores
found by a separate CEGAR search that is not part of this package (forbidden/*.forb, dihedral images included), each kept only if all its members
have class c.  Cardinality: own Sinz sequential counter (at most n-k of the negated selectors).
Writes <out>.cnf, <out>.vars (variable i -> global vertex index and set string), <out>.forb (forbidden sets used).
usage: percert.py m c k data_prefix(tri3) classcap_forb out_prefix"""
import sys
sys.path.insert(0, '.')
from discmodel import klass
m, c, k = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); pre = sys.argv[4]; ccf = sys.argv[5]; out = sys.argv[6]
M = 2*m+1; L = 2*M
VS = [l.strip() for l in open(pre + '.vertices')]
V = [frozenset(x for x, ch in enumerate(s) if ch == 'F') for s in VS]
cls = [g for g in range(len(V)) if klass(V[g], M) == c]
loc = {g: i + 1 for i, g in enumerate(cls)}
n = len(cls)
Mset = {g: frozenset((t + M) % L for t in V[g]) for g in cls}
clauses = []
for a in range(n):
    for b in range(a + 1, n):
        ga, gb = cls[a], cls[b]
        if not (V[ga] & Mset[gb]): clauses.append([-(a+1), -(b+1)])
forb = []
for l in open(pre + '.forb3'):
    t = tuple(map(int, l.split()))
    if all(g in loc for g in t): forb.append(t)
nf3 = len(forb)
try:
    for l in open(ccf):
        if l.startswith('#') or not l.strip(): continue
        t = tuple(map(int, l.split()))
        if all(g in loc for g in t): forb.append(t)
except FileNotFoundError:
    pass
forb = sorted(set(forb))
for t in forb: clauses.append([-loc[g] for g in t])
# at least k of x_1..x_n  <=>  at most K = n - k of y_i = -x_i (Sinz sequential counter)
K = n - k
top = n
def s(i, j):  # register s_{i,j}, 1 <= i <= n-1, 1 <= j <= K
    return n + (i - 1) * K + j
if k > n:
    clauses.append([])          # trivially UNSAT (empty clause) — cannot pick k from fewer than k
elif K == 0:
    for i in range(1, n + 1): clauses.append([i])
else:
    y = lambda i: -i
    top = n + (n - 1) * K
    clauses.append([-y(1), s(1, 1)])
    for j in range(2, K + 1): clauses.append([-s(1, j)])
    for i in range(2, n):
        clauses.append([-y(i), s(i, 1)])
        clauses.append([-s(i - 1, 1), s(i, 1)])
        for j in range(2, K + 1):
            clauses.append([-y(i), -s(i - 1, j - 1), s(i, j)])
            clauses.append([-s(i - 1, j), s(i, j)])
        clauses.append([-y(i), -s(i - 1, K)])
    clauses.append([-y(n), -s(n - 1, K)])
with open(out + '.cnf', 'w') as f:
    f.write(f'c D({m}) per-class certificate: no >= {k} pairwise compatible class-{c} maximal valid sets avoiding forbidden sets\n')
    f.write(f'c M={M}; vertices = class-{c} maximal valid sets (see .vars); {nf3} forbidden triples, {len(forb)-nf3} larger forbidden sets\n')
    f.write(f'p cnf {top} {len(clauses)}\n')
    for cl in clauses: f.write(' '.join(map(str, cl)) + ' 0\n')
with open(out + '.vars', 'w') as f:
    for i, g in enumerate(cls): f.write(f'{i+1} {g} {VS[g]}\n')
with open(out + '.forb', 'w') as f:
    for t in forb: f.write(' '.join(map(str, t)) + '\n')
print(f'm={m} c={c} k={k}: {n} class-{c} vertices, {len(forb)} forbidden sets ({nf3} triples), {top} vars, {len(clauses)} clauses -> {out}.cnf')

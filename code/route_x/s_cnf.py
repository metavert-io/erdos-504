"""DIMACS dump of the all-class master (statement X, S or D) with every rotation and reflection image of the given
families forbidden. The encoding is the one used by the all-class search that found the families (that search is not
part of this package). STMT S is the statement certified here (see REPRODUCE.md, route X).
usage: s_cnf.py m STMT families.json out.cnf [--off K]     (STMT in X, S, D; --off K moves the bound by K, for controls)
The order of the forbidden-image clauses follows Python set iteration, so it can differ between runs; the clause
multiset does not (compare with checks/cnf_same.py)."""
import sys, os, json, time, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
from collections import Counter
from math import comb
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from c3lib import all_patterns, compatible, dots, rot, refl, cls

m = int(sys.argv[1]); STMT = sys.argv[2]; POOL = sys.argv[3]; OUT = sys.argv[4]
OFF = int(sys.argv[sys.argv.index('--off') + 1]) if '--off' in sys.argv else 0   # control: weaken by one unit
M = 2 * m + 1; L = 2 * M; t0 = time.time()
pats = all_patterns(M); pos = {P: i for i, P in enumerate(pats)}
pool = IDPool(); x = [pool.id(('x', i)) for i in range(len(pats))]
class _Acc:
    def __init__(self): self.cl = []
    def add_clause(self, c): self.cl.append(list(c))
s = _Acc()
for i in range(len(pats)):
    for j in range(i + 1, len(pats)):
        if not compatible(pats[i], pats[j]):
            s.add_clause([-x[i], -x[j]])


def cut_lits(t):
    cells = {}; Hp = {}; Hm = {}
    for i, P in enumerate(pats):
        if P[t] == '.':
            h = tuple(sorted(((d - t) % M) // 2 for d in dots(P) if d != t))
            (Hp if P[(t - 1) % L] == 'F' else Hm).setdefault(h, []).append(i)
        else:
            cells.setdefault((tuple(sorted(((d - t) % M - 1) // 2 for d in dots(P))), P[t]), []).append(i)
    lits = []
    for cc, mem in cells.items():
        e = pool.id(('e', t, cc)); s.add_clause([e] + [x[i] for i in mem]); lits.append(-e)
    for h in set(Hp) | set(Hm):
        b = pool.id(('b', t, h))
        s.add_clause([-b] + [x[i] for i in Hp.get(h, [])]); s.add_clause([-b] + [x[i] for i in Hm.get(h, [])])
        lits.append(b)
    return lits


if STMT == 'X':
    for t in range(M):
        for c in CardEnc.atleast(lits=cut_lits(t), bound=2 ** m + 1 + OFF, vpool=pool, encoding=EncType.totalizer).clauses:
            s.add_clause(c)
elif STMT == 'S':
    classes = list(range(1, m + 1, 2))
    hi = {c: comb(m - 1, c - 1) for c in classes}
    lo = {c: 1 + OFF - sum(hi[d] for d in classes if d != c) for c in classes}
    ncells = {c: 2 * comb(m, c) for c in classes}
    Y = {}
    for c in classes:
        for k in range(lo[c] + 1, hi[c] + 1):
            Y[(c, k)] = pool.id(('Y', c, k))
            if k > lo[c] + 1:
                s.add_clause([-Y[(c, k)], Y[(c, k - 1)]])
    for t in range(M):
        per = {c: [] for c in classes}
        for l in cut_lits(t):
            key = pool.obj(abs(l))
            per[len(key[2][0]) if key[0] == 'e' else len(key[2]) + 1].append(l)
        for c in classes:
            lits_c = per[c]; n = len(lits_c)
            tot = ITotalizer(lits=[-l for l in lits_c], ubound=n, top_id=pool.top)
            pool.occupy(pool.top + 1, tot.top_id); pool.top = tot.top_id
            for cl in tot.cnf.clauses:
                s.add_clause(cl)
            for k in [lo[c]] + list(range(lo[c] + 1, hi[c] + 1)):
                j = n - (ncells[c] + k)
                g = None if k == lo[c] else Y[(c, k)]
                if j >= n:
                    continue
                if j < 0:
                    s.add_clause([-g] if g else []); continue
                s.add_clause(([-g] if g else []) + [-tot.rhs[j]])
    for c in CardEnc.atleast(lits=[Y[k] for k in Y], bound=1 + OFF - sum(lo.values()), vpool=pool,
                             encoding=EncType.totalizer).clauses:
        s.add_clause(c)
elif STMT == 'D':
    for c in CardEnc.atleast(lits=x, bound=5 * 2 ** (m - 2) + 1 + OFF, vpool=pool, encoding=EncType.totalizer).clauses:
        s.add_clause(c)
else:
    raise SystemExit('STMT must be X, S or D')

fams = json.load(open(POOL)); nimg = 0
for F in fams:
    imgs = set()
    for f in (0, 1):
        G = [refl(P) for P in F] if f else list(F)
        for r in range(L):
            imgs.add(tuple(sorted(rot(P, r) for P in G)))
    for im in imgs:
        s.add_clause([-x[pos[P]] for P in im]); nimg += 1
nv = max(max(abs(l) for l in c) for c in s.cl if c)
with open(OUT, 'w') as f:
    f.write(f'p cnf {nv} {len(s.cl)}\n')
    for c in s.cl:
        f.write(' '.join(map(str, c)) + ' 0\n')
print(f's_cnf m={m} {STMT}: {len(fams)} families ({nimg} images), {nv} vars, {len(s.cl)} clauses -> {OUT}')

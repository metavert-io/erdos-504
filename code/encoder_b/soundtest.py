#!/usr/bin/env python3
"""soundtest.py - tests encoder B (enc2.py) against the 1-D model's exact definition.

 random  : random genuine compatible families (exact test: opposite on an open arc of length 1) at random
           t in [5, 5.5); each family's values of sel/act/reach are fixed as unit clauses on encoder B's
           CNF (N = family size, window 12, no Lemma A, no case units); CaDiCaL must answer SAT.
           This is the soundness direction the proof uses: a genuine family satisfies the CNF.
 converse: encoder B's CNF for N = 20 (window 12) is solved; the model is decoded into real jump
           positions (topological order of the active inequalities, t just below 11/2) and every pair is
           checked with the exact definition; then the same family is fed back through 'random's check.
Usage: soundtest.py random <trials> <seed> | converse | pairs <n> <seed>
"""
import os
import random
import subprocess
import sys
import tempfile
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import enc2  # noqa: E402

CAD = os.environ.get("CADICAL", "cadical")
M = enc2.Model(5, 3)
H, C = M.H, M.c


# ---------------------------------------------------------------- exact 1-D model (rationals)

class Member:
    """jumps: sorted list of 2C rationals in [0, 2t); s0: sign on [y_0, y_1)"""

    def __init__(self, t, jumps, s0):
        self.t, self.y, self.s0 = t, sorted(jumps), s0
        n = len(self.y)
        assert n == 2 * C
        for k in range(n):
            assert (self.y[(k + C) % n] - self.y[k]) % (2 * t) == t
            assert (self.y[(k + 1) % n] - self.y[k]) % (2 * t) >= 1  # runs >= 1

    def sign(self, x):
        n = len(self.y)
        k = max((i for i in range(n) if self.y[i] <= x), default=n - 1)  # last jump at or before x (cyclic)
        return self.s0 * (-1) ** k


def compatible(f, g):
    """exact: is there an open arc of length 1 on which sign_f = -sign_g?"""
    t = f.t
    pts = sorted(set(f.y + g.y))
    n = len(pts)
    seg = []  # (length, disagree?) for the open segments between consecutive breakpoints
    for i in range(n):
        a, b = pts[i], pts[(i + 1) % n]
        L = (b - a) % (2 * t)
        mid = (a + L / 2) % (2 * t)
        seg.append((L, f.sign(mid) != g.sign(mid)))
    if all(d for _, d in seg):
        return True
    # rotate so that seg[0] agrees, then sum maximal disagreeing runs
    i0 = next(i for i in range(n) if not seg[i][1])
    seg = seg[i0:] + seg[:i0]
    run = Fr(0)
    for L, d in seg + [(0, False)]:
        if d:
            run += L
        else:
            if run >= 1:
                return True
            run = Fr(0)
    return False


def random_member(t, rng):
    # three gaps >= 1 summing to t (half-turn), random rotation, random sign
    w = [rng.random() for _ in range(3)]
    sw = sum(w)
    slack = t - 3
    den = 10 ** 6
    g = [Fr(1) + Fr(int(slack * w[i] / sw * den), den) for i in range(2)]
    g.append(t - g[0] - g[1])
    assert g[2] >= 1
    x0 = Fr(rng.randrange(0, int(t * den)), den)
    half = [x0, x0 + g[0], x0 + g[0] + g[1]]
    ys = sorted({(h % t) for h in half} | {(h % t) + t for h in half})
    return Member(t, ys, rng.choice((1, -1)))


# ---------------------------------------------------------------- member -> skeleton, phi

def skeleton_of(f):
    a = Fr(H) / f.t
    sc = [a * y for y in f.y]  # in [0, 2H)
    cells = [int(v) for v in sc]
    phis = [v - int(v) for v in sc]
    d = [f.s0 * (-1) ** k for k in range(2 * C)]
    s = M.canon(list(zip(cells, d)))
    phi = {}
    for k in range(2 * C):
        x = cells[k] % H
        if x in phi:
            assert phi[x] == phis[k]
        phi[x] = phis[k]
    return s, phi


def assignment(fam):
    sel, phi = {}, {}
    for f in fam:
        s, ph = skeleton_of(f)
        assert s not in sel, "two members with one skeleton"
        sel[s] = True
        for x, v in ph.items():
            phi[(s, x)] = v
    return sel, phi


def check_family(fam, tag=""):
    """encode with N = len(fam); fix sel/act/reach to the family's values; CaDiCaL must say SAT"""
    sel, phi = assignment(fam)
    cnf, act, _ = enc2.build(M, len(fam), window=12, lemmaA=False, units=[], reach=True)
    units = []
    for s in range(M.S):
        units.append((s + 1) if s in sel else -(s + 1))
    active = set()
    for e, v in act.items():
        (s1, _), (s2, _) = e
        on = s1 in sel and s2 in sel and phi[e[0]] < phi[e[1]]
        units.append(v if on else -v)
        if on:
            active.add(e)
    # reach: rebuild the variable numbering exactly as enc2.build does (it is created right after act)
    inc = sorted({(s, x) for s in range(M.S) for x in M.cells(s)})
    src = [u for u in inc if u[1] == 0]
    base = M.S + len(act)
    nxt = base
    adj = {}
    for (w, v) in active:
        adj.setdefault(w, []).append(v)
    for u in src:
        seen, stack = set(), list(adj.get(u, []))
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            stack += adj.get(v, [])
        for v in inc:
            nxt += 1
            units.append(nxt if v in seen else -nxt)
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as fh:
        fh.write("p cnf %d %d\n" % (cnf.nv, len(cnf.cl) + len(units)))
        for c in cnf.cl:
            fh.write(" ".join(map(str, c)) + " 0\n")
        for u in units:
            fh.write("%d 0\n" % u)
        path = fh.name
    out = subprocess.run(["nice", "-n", "10", CAD, "-q", path], capture_output=True, text=True).stdout
    os.unlink(path)
    ok = "s SATISFIABLE" in out
    print("%s family %d members, %d active arcs: %s" % (tag, len(fam), len(active), "SAT ok" if ok else "FAIL"))
    return ok


def run_random(trials, seed):
    rng = random.Random(seed)
    bad = 0
    sizes = []
    for tr in range(trials):
        t = Fr(5) + Fr(rng.randrange(0, 500000), 10 ** 6)  # [5, 5.5)
        fam = []
        for _ in range(4000):
            f = random_member(t, rng)
            if all(compatible(f, g) for g in fam):
                fam.append(f)
        sizes.append(len(fam))
        if not check_family(fam, "trial %d t=%.4f" % (tr, float(t))):
            bad += 1
    print("RANDOM trials=%d failures=%d sizes=%s" % (trials, bad, sizes))
    return bad == 0


def run_converse():
    cnf, act, _ = enc2.build(M, 20, window=12, lemmaA=False, units=[], reach=True)
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as fh:
        path = fh.name
    enc2.write_dimacs(cnf, path)
    out = subprocess.run(["nice", "-n", "10", CAD, "-q", path], capture_output=True, text=True).stdout
    os.unlink(path)
    assert "s SATISFIABLE" in out
    val = set()
    for line in out.splitlines():
        if line.startswith("v "):
            val.update(int(x) for x in line.split()[1:] if int(x) > 0)
    chosen = [s for s in range(M.S) if (s + 1) in val]
    assert len(chosen) >= 20, "fewer than 20 skeletons selected"
    arcs = [e for e, v in act.items() if v in val and e[0][0] in chosen and e[1][0] in chosen]
    # topological order of the incidences of chosen skeletons
    inc = [(s, x) for s in chosen for x in M.cells(s)]
    indeg = {u: 0 for u in inc}
    adj = {u: [] for u in inc}
    for w, v in arcs:
        adj[w].append(v)
        indeg[v] += 1
    order, stack = [], [u for u in inc if indeg[u] == 0]
    while stack:
        u = stack.pop()
        order.append(u)
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                stack.append(v)
    assert len(order) == len(inc), "active inequalities have a cycle"
    n = len(order)
    phi = {u: Fr(1, 4) + Fr(i, 2 * n) for i, u in enumerate(order)}  # in [1/4, 3/4)
    a = 2 + Fr(1, 4 * n)  # just above 2: t = 11/a just below 11/2
    t = Fr(H) / a
    fam = []
    for s in chosen:
        J = M.jumps[s]
        ys = [Fr(x) + phi[(s, x % H)] for x, _ in J]  # scaled positions in [0, 2H)
        f = Member(t, [y / a for y in ys], J[0][1])
        fam.append(f)
    bad = sum(1 for i in range(len(fam)) for j in range(i) if not compatible(fam[i], fam[j]))
    print("CONVERSE: N=20 model, %d skeletons, %d active arcs, t=%.6f: %d incompatible pairs (exact test)"
          % (len(chosen), len(arcs), float(t), bad))
    ok = bad == 0 and check_family(fam, "converse round trip")
    return ok


def _main():
    if sys.argv[1] == "pairs":
        sys.exit(0 if run_pairs(int(sys.argv[2]), int(sys.argv[3])) else 1)
    elif sys.argv[1] == "random":
        sys.exit(0 if run_random(int(sys.argv[2]), int(sys.argv[3])) else 1)
    else:
        sys.exit(0 if run_converse() else 1)


def run_pairs(n, seed):
    """per-pair soundness: for random genuine members f, g at random t in [5, 5.5) that are compatible by the
    exact definition, encoder B must have an edge between their skeletons and every forced disjunction must
    contain an inequality that holds for their true fractional parts; internal inequalities must hold too."""
    rng = random.Random(seed)
    tested = compat = bad = 0
    for _ in range(n):
        t = Fr(5) + Fr(rng.randrange(0, 500000), 10 ** 6)
        f, g = random_member(t, rng), random_member(t, rng)
        sf, pf = skeleton_of(f)
        sg, pg = skeleton_of(g)
        phi = {(sf, x): v for x, v in pf.items()}
        for e in M.internal_arcs(sf):
            if not phi[e[0]] < phi[e[1]]:
                bad += 1
        tested += 1
        if sf == sg:
            if compatible(f, g):
                bad += 1  # equal skeletons must never be compatible
            continue
        if not compatible(f, g):
            continue
        compat += 1
        phi.update({(sg, x): v for x, v in pg.items()})
        edge, disj = M.pair(min(sf, sg), max(sf, sg))
        if not edge or any(not any(phi[e[0]] < phi[e[1]] for e in d) for d in disj):
            bad += 1
    print("PAIRS tested=%d compatible=%d failures=%d" % (tested, compat, bad))
    return bad == 0


if __name__ == "__main__":
    _main()

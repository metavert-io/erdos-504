#!/usr/bin/env python3
"""enc2.py - encoder B for the class-c bound in the 1-D model (Erdos #504, Sendov's minimax angle).

Written from the mathematical specification only; it shares no code with encoder A (code/encoder_a/).
No third-party packages: plain Python 3, DIMACS output.

THE 1-D MODEL (after the reduction from the plane).  Fix t = pi/lambda in [m, m + 1/2).  A member is a
function sigma: R/2tZ -> {+1,-1} with sigma(x + t) = -sigma(x), whose runs (maximal constant arcs) have
length >= 1.  Its class c (odd) is the number of jumps per half-turn.  Two members are compatible if
there is an open arc of length 1 on which they are opposite.  Claim (R_c) at m: a compatible family of
class-c members has at most 2*C(m, c) members.  For (m, c) = (5, 3): at most 20.

SCALED CELLS.  Put H = 2m + 1 and a = H / t, so 2 < a <= H/m.  Scale the circle by a: it becomes
R/2HZ, a half-turn is H, a run has length >= a > 2, and the 2c jumps y_0 < ... < y_{2c-1} of a member
in [0, 2H) satisfy y_{k+c} = y_k + H.  The skeleton of a member is its list of jump cells floor(y_k)
together with the jump directions; the fractional parts phi_k = y_k - floor(y_k) (equal for k and k+c)
are attached to the incidences (member, cell mod H).

WHAT A COMPATIBLE FAMILY FORCES (the only direction used: family => CNF satisfiable).
 (1) Consecutive jump cells differ by >= 2 (mod 2H); if by exactly 2, the later phi is larger.
 (2) For two compatible members f, g and every cyclic bijection k -> k + r of their jumps that matches
     jump directions, some k has circular distance |y_k - z_{k+r}| >= a > 2.  (If all matched pairs
     were closer than a, then f and g would agree outside the short arcs between matched jumps, each
     shorter than a, so they would not be opposite on any arc of length a, i.e. 1 before scaling.)  In cells: the signed cell
     difference D_k (taken in (-H, H]) has |D_k| >= 3, or |D_k| = 2 and the phi of the jump that lies
     2 cells later is larger.  If every |D_k| <= 1 for some r, f and g are not compatible (no edge).
 (3) Distinct members have distinct skeletons (same skeleton: r = 0 gives all D_k = 0).
 (4) Every forced inequality has the form phi(cell x) < phi(cell x + 2) (mod H), so every directed
     cycle of forced inequalities winds around Z_H and passes through cell 0.
 (5) Window (m = 5, c = 3 only): at most 12 members have a jump in cells {j, j+1} (mod H), for every
     j.  This is the slice bound |B(theta)| <= 12 at theta = j/a (cells j, j+1 lie in [j, j + a)).
 (6) Lemma A: if N > 2*C(m, c), every cell of Z_H carries a jump of some member.

CNF.  Variables: sel[s] (s = skeleton index, var s+1); act[e] for each potential strict inequality
e = (u -> v) between incidences; reach[u][v] for u an incidence in cell 0 ("v is reachable from u along
active inequalities").  Clauses: non-edges; pair clauses (2); internal clauses (1); reach propagation
and not reach[u][u] (4); totalizer "at least N selected"; totalizer windows (5); Lemma A (6); case units.

SKELETON NUMBERING.  Skeleton 2*L + p: L = lexicographic rank of the sorted cell set {a_0 < ... <
a_{c-1}} in [0, H) (cyclic gaps >= 2 in Z_H); p = 0 if the jump in cell a_0 is an up-jump (-1 -> +1),
p = 1 if it is a down-jump.  The tuple form used in the case names is the list of cells of c
consecutive jumps starting at the first up-jump in [0, H) (cells >= H are antipodal copies).
"""
import argparse
import itertools
import sys
from math import comb


# ----------------------------------------------------------------------------- skeletons

def cell_sets(m, c):
    H = 2 * m + 1
    out = []
    for A in itertools.combinations(range(H), c):  # lexicographic order
        if all(A[i + 1] - A[i] >= 2 for i in range(c - 1)) and A[0] + H - A[-1] >= 2:
            out.append(A)
    return out


class Model:
    def __init__(self, m, c):
        assert c % 2 == 1 and 1 <= c <= m
        self.m, self.c, self.H = m, c, 2 * m + 1
        H = self.H
        self.sk = []        # index -> (A, p)
        self.jumps = []     # index -> list of (cell in Z_2H, direction +1/-1), sorted by cell
        for A in cell_sets(m, c):
            for p in (0, 1):
                q = list(A) + [a + H for a in A]
                d = [(1 if (k + p) % 2 == 0 else -1) for k in range(2 * c)]
                self.sk.append((A, p))
                self.jumps.append(list(zip(q, d)))
        self.S = len(self.sk)
        self.key = {frozenset(J): i for i, J in enumerate(self.jumps)}
        assert len(self.key) == self.S
        for J in self.jumps:  # validity: alternation, antipodal symmetry, gaps >= 2
            for k in range(2 * c):
                (x0, d0), (x1, d1) = J[k], J[(k + 1) % (2 * c)]
                assert d1 == -d0 and (x1 - x0) % (2 * H) >= 2
                assert J[(k + c) % (2 * c)] == ((x0 + H) % (2 * H), -d0)

    def canon(self, pairs):
        """skeleton index of a set of (cell mod 2H, direction) pairs"""
        return self.key[frozenset(((x % (2 * self.H)), d) for x, d in pairs)]

    def rotate(self, s, k=1):
        return self.canon([(x + k, d) for x, d in self.jumps[s]])

    def tuple_form(self, s):
        J = self.jumps[s]
        H, c = self.H, self.c
        for k in range(2 * c):
            if J[k][1] == 1 and J[k][0] < H:
                return tuple(J[k + i][0] if k + i < 2 * c else J[k + i - 2 * c][0] + 2 * H for i in range(c))
        raise AssertionError

    def cells(self, s):
        return sorted({x % self.H for x, _ in self.jumps[s]})

    def orbits(self):
        seen, orbs = set(), []
        for s in range(self.S):
            if s in seen:
                continue
            o, x = [], s
            while x not in o:
                o.append(x)
                x = self.rotate(x)
            seen.update(o)
            orbs.append(sorted(o))
        return orbs  # orbit i: representative = its smallest index; ordered by representative

    def signed(self, x):
        H2 = 2 * self.H
        x %= H2
        return x - H2 if x > self.H else x  # in (-H, H]

    def internal_arcs(self, s):
        J, H, c = self.jumps[s], self.H, self.c
        arcs = set()
        for k in range(2 * c):
            (x0, _), (x1, _) = J[k], J[(k + 1) % (2 * c)]
            if (x1 - x0) % (2 * H) == 2:
                arcs.add(((s, x0 % H), (s, x1 % H)))
        return arcs

    def pair(self, f, g):
        """(edge?, list of disjunctions); each disjunction = frozenset of arcs (u -> v)"""
        Jf, Jg, H, c = self.jumps[f], self.jumps[g], self.H, self.c
        n = 2 * c
        disj = []
        for r in range(n):
            if any(Jf[k][1] != Jg[(k + r) % n][1] for k in range(n)):
                continue  # direction mismatch
            D = [self.signed(Jf[k][0] - Jg[(k + r) % n][0]) for k in range(n)]
            mx = max(abs(x) for x in D)
            if mx >= 3:
                continue
            if mx <= 1:
                return False, []
            arcs = set()
            for k in range(n):
                if D[k] == 2:     # f's jump is 2 cells after g's: phi_g < phi_f
                    arcs.add(((g, Jg[(k + r) % n][0] % H), (f, Jf[k][0] % H)))
                elif D[k] == -2:  # g's jump is 2 cells after f's: phi_f < phi_g
                    arcs.add(((f, Jf[k][0] % H), (g, Jg[(k + r) % n][0] % H)))
            disj.append(frozenset(arcs))
        return True, disj


# ----------------------------------------------------------------------------- CNF

class CNF:
    def __init__(self):
        self.nv = 0
        self.cl = []

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, c):
        self.cl.append(list(c))


def tot_tree(cnf, lits, cap, up, down):
    """totalizer over lits; returns outputs r[1..min(len, cap)] (list index j-1 <-> 'at least j').
    up:   a_i & b_j -> r_{i+j}            (needed for at-most)
    down: ~a_{i+1} & ~b_{j+1} -> ~r_{i+j+1} (needed for at-least)"""
    if len(lits) == 1:
        return [lits[0]]
    h = len(lits) // 2
    A = tot_tree(cnf, lits[:h], cap, up, down)
    B = tot_tree(cnf, lits[h:], cap, up, down)
    p, q = len(A), len(B)
    n = min(p + q, cap)
    R = [cnf.new() for _ in range(n)]
    for i in range(p + 1):
        for j in range(q + 1):
            if up and i + j >= 1:
                k = min(i + j, n)
                cl = [R[k - 1]]
                if i:
                    cl.append(-A[i - 1])
                if j:
                    cl.append(-B[j - 1])
                cnf.add(cl)
            if down and i + j + 1 <= n:
                cl = [-R[i + j]]
                if i + 1 <= p:
                    cl.append(A[i])
                if j + 1 <= q:
                    cl.append(B[j])
                cnf.add(cl)
    return R


def at_least(cnf, lits, N):
    if N <= 0:
        return
    if N > len(lits):
        cnf.add([])
        return
    R = tot_tree(cnf, lits, N, up=False, down=True)
    cnf.add([R[N - 1]])


def at_most(cnf, lits, K):
    if K >= len(lits):
        return
    R = tot_tree(cnf, lits, K + 1, up=True, down=False)
    cnf.add([-R[K]])


def build(M, N, window=None, lemmaA=False, units=(), reach=True):
    """units: list of signed skeleton literals (+s+1 / -(s+1))"""
    cnf = CNF()
    S, H = M.S, M.H
    sel = [cnf.new() for _ in range(S)]
    assert sel == list(range(1, S + 1))
    act = {}

    def A(e):
        if e not in act:
            act[e] = cnf.new()
        return act[e]

    for s in range(S):
        for e in sorted(M.internal_arcs(s)):
            cnf.add([-sel[s], A(e)])
    nonedges = 0
    for f in range(S):
        for g in range(f + 1, S):
            edge, disj = M.pair(f, g)
            if not edge:
                cnf.add([-sel[f], -sel[g]])
                nonedges += 1
                continue
            for d in sorted({tuple(sorted(x)) for x in disj}):
                cnf.add([-sel[f], -sel[g]] + [A(e) for e in d])
    for e in act:
        assert e[1][1] == (e[0][1] + 2) % H, e
    if reach:
        inc = sorted({(s, x) for s in range(S) for x in M.cells(s)})
        src = [u for u in inc if u[1] == 0]
        R = {(u, v): cnf.new() for u in src for v in inc}
        arcs = sorted(act)
        for u in src:
            for e in arcs:
                w, v = e
                if w == u:
                    cnf.add([-act[e], R[(u, v)]])
                else:
                    cnf.add([-R[(u, w)], -act[e], R[(u, v)]])
            cnf.add([-R[(u, u)]])
    at_least(cnf, sel, N)
    if window is not None:
        for j in range(H):
            lits = [sel[s] for s in range(S) if set(M.cells(s)) & {j, (j + 1) % H}]
            at_most(cnf, lits, window)
    if lemmaA:
        for x in range(H):
            cnf.add([sel[s] for s in range(S) if x in M.cells(s)])
    for u in units:
        cnf.add([u])
    return cnf, act, nonedges


def write_dimacs(cnf, path, comments=()):
    with open(path, "w") as fh:
        for cm in comments:
            fh.write("c " + cm + "\n")
        fh.write("p cnf %d %d\n" % (cnf.nv, len(cnf.cl)))
        for c in cnf.cl:
            fh.write(" ".join(map(str, c)) + " 0\n")


# ----------------------------------------------------------------------------- cases (m = 5, c = 3, N = 21)

SPLIT_TUPLES = {69: (5, 9, 12), 99: (5, 9, 13), 105: (6, 9, 13), 107: (6, 10, 13), 127: (6, 10, 14),
                14: (0, 3, 6), 61: (4, 9, 12), 75: (6, 9, 12), 125: (6, 9, 14), 4: (0, 2, 6),
                22: (0, 4, 6), 29: (4, 9, 11), 35: (5, 9, 11)}


def case_units(M, orbit, cube):
    """orbit i: contains the representative of orbit i, nothing from orbits 0..i-1; cube: [(s, +-1)]"""
    orbs = M.orbits()
    units = [orbs[orbit][0] + 1]
    for o in orbs[:orbit]:
        units += [-(s + 1) for s in o]
    for s, sign in cube:
        units.append(sign * (s + 1))
    return units


def parse_cube(text):
    out = []
    if text:
        for part in text.split(","):
            s, sg = part.split(":")
            out.append((int(s), 1 if sg == "+" else -1))
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("m", type=int)
    ap.add_argument("c", type=int)
    ap.add_argument("N", type=int)
    ap.add_argument("out")
    ap.add_argument("--window", type=int, default=None)
    ap.add_argument("--lemmaA", action="store_true")
    ap.add_argument("--orbit", type=int, default=None)
    ap.add_argument("--cube", default="")
    ap.add_argument("--noreach", action="store_true")
    a = ap.parse_args()
    M = Model(a.m, a.c)
    units = []
    if a.orbit is not None:
        units = case_units(M, a.orbit, parse_cube(a.cube))
    elif a.cube:
        units = [sg * (s + 1) for s, sg in parse_cube(a.cube)]
    if a.lemmaA:
        assert a.N > 2 * comb(a.m, a.c), "Lemma A needs N > 2C(m,c)"
    cnf, act, nonedges = build(M, a.N, a.window, a.lemmaA, units, reach=not a.noreach)
    com = ["enc2 (encoder B) m=%d c=%d N=%d window=%s lemmaA=%s orbit=%s cube=%s reach=%s"
           % (a.m, a.c, a.N, a.window, a.lemmaA, a.orbit, a.cube or "-", not a.noreach),
           "skeletons=%d nonedges=%d act=%d" % (M.S, nonedges, len(act))]
    write_dimacs(cnf, a.out, com)
    print("\n".join(com), "vars=%d clauses=%d" % (cnf.nv, len(cnf.cl)), file=sys.stderr)


if __name__ == "__main__":
    main()

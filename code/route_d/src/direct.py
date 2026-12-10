#!/usr/bin/env python3
"""Route D: TB-realisability straight from the definition (SPEC.md conditions 1-3; no residue criterion, no solver).

A family S_0..S_{k-1} is TB-realisable iff there are a total order and integers l{p,q} with
l{p,q} mod L in S_q & (S_p + M) when p is below q, such that for every triple i < j < k (in the order)
  TB: min(l_ij, l_jk) <= l_ik <= max(l_ij, l_jk);  NZ: |l_ij - l_jk| >= 2;
and at every point, CL: two labels of the same type differ by <= M - 2, of different types by <= M
(type F at p for a pair whose other point is below p, T otherwise).

Search: every order (all k!), labels assigned pair by pair; the first label is normalised into [0, L) (all
constraints are invariant under adding one multiple of L to every label); every later pair shares a point with an
earlier pair, so by CL its label is within M of that pair's label: finitely many lifts, none missed.

Usage as a module: realisable(fam, M) -> witness or None.
"""
from itertools import permutations


def residues(S, L):
    return [x for x in range(L) if (S >> x) & 1]


def rot(S, r, L):
    r %= L
    return ((S << r) | (S >> (L - r))) & ((1 << L) - 1) if r else S


def realisable(fam, M):
    L = 2 * M
    k = len(fam)
    R = {}
    for p in range(k):
        for q in range(k):
            if p != q:
                R[(p, q)] = residues(fam[q] & rot(fam[p], M, L), L)   # allowed residues when p is below q
    for order in permutations(range(k)):
        pairs = [(order[a], order[b]) for b in range(1, k) for a in range(b)]   # (lower, upper)
        pos = {v: i for i, v in enumerate(order)}
        lab = {}

        def label(x, y):  # x, y any order; returns label of the unordered pair if assigned
            return lab.get((x, y)) if (x, y) in lab else lab.get((y, x))

        def ok_new(x, y, l):
            # CL at x (this label is a T-label of x) and at y (F-label of y)
            for (a, b), lv in lab.items():
                for pt, typ_new in ((x, "T"), (y, "F")):
                    if pt == a or pt == b:
                        other_typ = "T" if pt == a else "F"   # pair (a, b): a below b, so T at a, F at b
                        lim = M - 2 if other_typ == typ_new else M
                        if abs(lv - l) > lim:
                            return False
            # TB and NZ for every triple containing {x, y} whose three labels are now known
            lab[(x, y)] = l
            try:
                for z in range(k):
                    if z == x or z == y:
                        continue
                    t = sorted((x, y, z), key=lambda v: pos[v])
                    i, j, kk = t
                    a, b, c = label(i, j), label(j, kk), label(i, kk)
                    if a is None or b is None or c is None:
                        continue
                    if not (min(a, b) <= c <= max(a, b)):
                        return False
                    if abs(a - b) < 2:
                        return False
                return True
            finally:
                del lab[(x, y)]

        def bt(n):
            if n == len(pairs):
                return True
            x, y = pairs[n]
            if n == 0:
                cands = list(R[(x, y)])
            else:
                # an earlier pair sharing a point: (order[0], y) if x != order[0], else (order[0], order[1])-chain
                ref = None
                for (a, b), lv in lab.items():
                    if a in (x, y) or b in (x, y):
                        ref = lv
                        break
                assert ref is not None
                cands = [l for l in range(ref - M, ref + M + 1) if (l % L) in R[(x, y)]]
            for l in cands:
                if ok_new(x, y, l):
                    lab[(x, y)] = l
                    if bt(n + 1):
                        return True
                    del lab[(x, y)]
            return False

        if bt(0):
            return order, dict(lab)
    return None

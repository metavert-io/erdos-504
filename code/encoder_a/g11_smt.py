#!/usr/bin/env python3
"""Finite reduction of (R_3) at m = 5 to the graph G_11 (idea from gemini/gemini-q2.md, Section 3.3),
checked with z3.  Covers every t in [5, 5.5) at once.

For a compatible 3-change family at half-turn t in [5, 11/2), put alpha = 11/t > 2, y_k = alpha x_k,
a_k = floor(y_k), phi_k = frac(y_k).  Necessary conditions (a relaxation; UNSAT stays valid):
  * a_{k+3} = a_k + 11, a_{k+1} - a_k >= 2, and a_{k+1} - a_k = 2  =>  phi_{k+1} > phi_k;
  * canonical rep: 0 <= a_0 < 11, a_1 < 11 (from 0 <= x_0 < t, x_1 < t);
  * compatible f, g  =>  for every even shift 2r there is k with |y_k(f) - y_{k+2r}(g)| >= alpha > 2, which
    implies: some k has |a_k - a'_{k+2r}| >= 3, or |a_k - a'_{k+2r}| = 2 with phi_k > phi'_{k+2r} (if +2)
    resp. phi_k < phi'_{k+2r} (if -2).   [compatible => d_inf(x) >= 1: easy direction, verified]
Query: are there N vertices (integer skeletons) with phi's satisfying all of this?

usage: g11_smt.py N [timeout_s]
"""
import itertools
import sys
import time
import z3

P = 11


def vertices():
    out = []
    for a0 in range(P):
        for a1 in range(a0 + 2, P):
            for a2 in range(a1 + 2, a0 + P - 1):
                out.append((a0, a1, a2))
    return out


def A(v, k):
    q, r = divmod(k, 3)
    return v[r] + q * P


def shift_info(v, w):
    """for each relevant even shift r: list of (k, diff) with |diff| = 2 if max |diff| == 2;
    returns None if some shift has max |diff| <= 1 (not an edge)."""
    req = []
    for r in range(-3, 4):
        diffs = [A(v, k) - A(w, k + 2 * r) for k in range(3)]
        mx = max(abs(d) for d in diffs)
        if mx <= 1:
            return None
        if mx == 2:
            req.append((r, [(k, d) for k, d in enumerate(diffs) if abs(d) == 2]))
    return req


def main():
    N = int(sys.argv[1])
    to = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    V = vertices()
    n = len(V)
    print('vertices:', n)
    s = z3.Solver()
    if to:
        s.set('timeout', to * 1000)
    b = [z3.Bool('b%d' % i) for i in range(n)]
    ph = [[z3.Real('p%d_%d' % (i, k)) for k in range(3)] for i in range(n)]
    for i, v in enumerate(V):
        for k in range(3):
            s.add(ph[i][k] >= 0, ph[i][k] < 1)
        for k in range(3):
            if A(v, k + 1) - A(v, k) == 2:
                s.add(ph[i][(k + 1) % 3] > ph[i][k])
    s.add(z3.PbGe([(bi, 1) for bi in b], N))
    if len(sys.argv) > 3 and not sys.argv[3].startswith('--'):  # orbit split: force a representative vertex, e.g. 0,2,4
        fv = tuple(int(u) for u in sys.argv[3].split(','))
        s.add(b[V.index(fv)])
        print('forced vertex', fv)
    if '--win' in sys.argv:
        # proved slice bound |B(theta)| <= 12 at theta = j/alpha: skeletons with a jump in {j, j+1} (mod 11)
        for jw in range(P):
            hit = [i for i, v in enumerate(V) if any(((v[k] - jw) % P) in (0, 1) for k in range(3))]
            s.add(z3.PbLe([(b[i], 1) for i in hit], 12))
        print('added 11 window constraints')
    nedges = 0
    nreq = 0
    for i in range(n):
        for j in range(i + 1, n):
            info = shift_info(V[i], V[j])
            if info is None:
                s.add(z3.Or(z3.Not(b[i]), z3.Not(b[j])))
                continue
            nedges += 1
            for r, lst in info:
                alts = []
                for k, d in lst:
                    kk = (k + 2 * r) % 3
                    if d == 2:
                        alts.append(ph[i][k] > ph[j][kk])
                    else:
                        alts.append(ph[i][k] < ph[j][kk])
                s.add(z3.Implies(z3.And(b[i], b[j]), z3.Or(alts)))
                nreq += 1
    print('edges: %d, conditional order constraints: %d' % (nedges, nreq), flush=True)
    t0 = time.time()
    r = s.check()
    print('N=%d: %s (%.1fs)' % (N, r, time.time() - t0), flush=True)
    if r == z3.sat:
        m = s.model()
        chosen = [V[i] for i in range(n) if z3.is_true(m[b[i]])]
        print('chosen:', chosen)


if __name__ == '__main__':
    main()

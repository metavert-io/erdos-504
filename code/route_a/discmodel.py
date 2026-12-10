"""Discrete direction-set model obtained from the PR #159027 potential (dynamicwebpaige's argument).
Circle Z/(2M). Each point p -> set O(p) of 'out' positions; in-positions are O(p)+M.
 (i)  no a,b in O(p) with a-b in {M-1, M, M+1} (mod 2M)   [out and in positions at distance >= 2]
 (ii) p != q: O(p) & (O(q)+M) nonempty                      [the ray (p,q): e in O(p), e+M in O(q)]
First band: M = 2m (PR proves max = 2^m).  Second band: M = 2m+1 (uncrossing with base 2n-1).
Computes the maximum number of points (max clique over maximal valid sets) and the class profile."""
import sys, itertools

def valid_sets(M):
    N2 = 2 * M
    bad = {(M - 1) % N2, M % N2, (M + 1) % N2}
    out = []
    # enumerate subsets by backtracking over positions 0..N2-1
    def rec(i, cur):
        if i == N2:
            out.append(frozenset(cur)); return
        # skip
        rec(i + 1, cur)
        ok = all(((i - a) % N2) not in bad for a in cur)
        if ok:
            cur.append(i); rec(i + 1, cur); cur.pop()
    rec(0, [])
    return out

def maximal(sets, M):
    N2 = 2 * M
    bad = {(M - 1) % N2, M % N2, (M + 1) % N2}
    res = []
    for S in sets:
        if not S: continue
        ext = any(all(((x - a) % N2) not in bad for a in S) for x in range(N2) if x not in S)
        if not ext:
            res.append(S)
    return res

def klass(S, M):
    N2 = 2 * M
    lab = {}
    for a in S: lab[a] = 1
    for a in S: lab[(a + M) % N2] = -1
    seq = [lab[x] for x in sorted(lab)]
    ch = sum(1 for i in range(len(seq)) if seq[i] != seq[i - 1])
    return ch // 2

def compat(S, T, M):
    N2 = 2 * M
    Tm = {(b + M) % N2 for b in T}
    return bool(S & Tm)

def maxclique(V, M, target=None, cls=None, verbose=True):
    """Maximum clique by repeated SAT with a genuine lower-bound encoding (CardEnc.atleast).
    (An earlier version asserted ITotalizer.rhs[k-1] as a lower bound, which is invalid: totalizer outputs only
    support upper bounds. That version produced no results.)"""
    from pysat.solvers import Cadical153   # python-sat is needed only here; percert.py uses klass() alone
    from pysat.card import CardEnc, EncType
    n = len(V)
    base = []
    for i in range(n):
        for j in range(i + 1, n):
            if not compat(V[i], V[j], M):
                base.append([-(i + 1), -(j + 1)])
    sol = []; k = 1
    while k <= n:
        s = Cadical153(bootstrap_with=base)
        for c in CardEnc.atleast(lits=list(range(1, n + 1)), bound=k, top_id=n, encoding=EncType.seqcounter).clauses:
            s.add_clause(c)
        if not s.solve():
            break
        mdl = s.get_model(); sol = [i for i in range(n) if mdl[i] > 0]
        if verbose: print('  found', len(sol), flush=True)
        k = len(sol) + 1
    return sol

if __name__ == '__main__':
    m = int(sys.argv[1]); band = sys.argv[2]
    M = 2 * m if band == '1' else 2 * m + 1
    V = maximal(valid_sets(M), M)
    print(f'm={m} band={band} M={M}: {len(V)} maximal valid sets')
    from collections import Counter
    print(' classes of sets:', dict(Counter(klass(S, M) for S in V)))
    sol = maxclique(V, M)
    print(f' MAX = {len(sol)}; class profile', dict(sorted(Counter(klass(V[i], M) for i in sol).items())))
    for c in sorted(set(klass(S, M) for S in V)):
        Vc = [S for S in V if klass(S, M) == c]
        solc = maxclique(Vc, M, verbose=False)
        print(f'  class {c}: {len(Vc)} sets, max family {len(solc)}')

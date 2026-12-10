"""Route E: the finite model, written from the note's definitions (note section 3.2; SPEC.md states the same model).

Maximal valid sets of Z/L as words over F, T and '.', compatibility, the class, and a backtracking search for cyclic
realisations with its own literal checker. Written by the referee who wrote route E (see REPRODUCE.md, route E).
Standard library only.
"""
import itertools
from math import comb

def params(m):
    M = 2*m+1; return M, 2*M

def is_valid_mask(S, m):
    M, L = params(m)
    els = [x for x in range(L) if S >> x & 1]
    if not els: return False
    bad = {(M-1) % L, M % L, (M+1) % L}
    for x in els:
        for y in els:
            if (x - y) % L in bad: return False
    return True

def maximal_valid_sets(m):
    """Literal: enumerate valid sets by DFS over the residues of Z/L, keep maximal ones."""
    M, L = params(m)
    bad = {(M-1) % L, M % L, (M+1) % L}
    conflict = [0]*L
    for x in range(L):
        for y in range(L):
            if (x-y) % L in bad: conflict[x] |= 1 << y
    out = []
    # depth-first search over the residues 0..L-1, each in or out, keeping the set valid
    def dfs(i, S, forb):
        if i == L:
            if S == 0: return
            # maximal: every element not in S conflicts with S
            for y in range(L):
                if not (S >> y & 1) and not (conflict[y] & S): return
            out.append(S); return
        # option exclude i
        dfs(i+1, S, forb)
        if not (forb >> i & 1) and not (conflict[i] >> i & 1):
            dfs(i+1, S | 1 << i, forb | conflict[i])
    dfs(0, 0, 0)
    return out

def word(S, m):
    M, L = params(m)
    w = []
    for x in range(L):
        if S >> x & 1: w.append('F')
        elif S >> ((x - M) % L) & 1: w.append('T')
        else: w.append('.')
    return ''.join(w)

def mask_of_word(w):
    return sum(1 << x for x, ch in enumerate(w) if ch == 'F')

def klass(w):
    M = len(w)//2
    return sum(1 for x in range(M) if w[x] == '.')

def changes(w):
    letters = [ch for ch in w if ch != '.']
    return sum(1 for i in range(len(letters)) if letters[i] != letters[i-1])

def Dset(p, q):
    return [x for x in range(len(p)) if p[x] == 'F' and q[x] == 'T']

def compatible(p, q):
    return any(p[x] == 'F' and q[x] == 'T' for x in range(len(p)))

def balanced(a, b, c, L):
    M = L//2
    s = sorted([a % L, b % L, c % L])
    arcs = [s[1]-s[0], s[2]-s[1], s[0]+L-s[2]]
    return max(arcs) <= M

def rot(w, r):
    L = len(w); return ''.join(w[(x - r) % L] for x in range(L))
def refl(w):
    L = len(w); return ''.join(w[(-x) % L] for x in range(L))

def cyclic_realisation(fam):
    """Backtracking with forward checking over pairs i<j: choose x_ij = s[i][j] in D(F_i,F_j);
    triple i<j<k needs balanced(s[i][j], s[j][k], s[k][i] = s[i][k]+M). Returns a realisation dict or None."""
    k = len(fam)
    if k <= 1: return {}
    L = len(fam[0]); M = L//2
    pairs = [(i, j) for i in range(k) for j in range(i+1, k)]
    dom = {pq: Dset(fam[pq[0]], fam[pq[1]]) for pq in pairs}
    if any(not v for v in dom.values()): return None
    assign = {}
    def ok_triple(i, j, l):
        a = assign.get((i, j)); b = assign.get((j, l)); c = assign.get((i, l))
        if a is None or b is None or c is None: return True
        return balanced(a, b, (c + M) % L, L)
    order = pairs  # lexicographic
    def rec(idx, doms):
        if idx == len(order): return dict(assign)
        # choose next unassigned pair with smallest domain (MRV)
        best = None
        for pq in order:
            if pq in assign: continue
            if best is None or len(doms[pq]) < len(doms[best]): best = pq
        i, j = best
        for v in doms[best]:
            assign[best] = v
            # forward check: for every other pair sharing a vertex completing a triangle with best & an assigned pair
            newdoms = dict(doms); fail = False
            for l in range(k):
                if l in (i, j): continue
                tri = tuple(sorted((i, j, l)))
                a_, b_, c_ = tri
                pab, pbc, pac = (a_, b_), (b_, c_), (a_, c_)
                others = [p for p in (pab, pbc, pac) if p != best]
                p1, p2 = others
                if p1 in assign and p2 in assign:
                    if not ok_triple(a_, b_, c_): fail = True; break
                elif p1 in assign or p2 in assign:
                    free = p2 if p1 in assign else p1
                    keep = []
                    for w in newdoms[free]:
                        assign[free] = w
                        if ok_triple(a_, b_, c_): keep.append(w)
                        del assign[free]
                    if not keep: fail = True; break
                    newdoms[free] = keep
            if not fail:
                r = rec(idx+1, newdoms)
                if r is not None: return r
            del assign[best]
        return None
    return rec(0, dom)

def check_realisation(fam, s):
    k = len(fam); L = len(fam[0]); M = L//2
    for i in range(k):
        for j in range(i+1, k):
            x = s[(i, j)]
            if not (fam[i][x] == 'F' and fam[j][x] == 'T'): return False
    for i, j, l in itertools.combinations(range(k), 3):
        if not balanced(s[(i, j)], s[(j, l)], (s[(i, l)] + M) % L, L): return False
    return True

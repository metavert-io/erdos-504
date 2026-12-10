"""Library: class-c maximal valid sets ("patterns") as strings over Z/L (L = 2M, M = 2m+1).

Conventions (the model of SPEC.md, as strings):
  P[x] in {'F','T','.'}; antiperiodic: P[x+M] = swap(P[x]) ('.' stays '.').
  Valid + maximal: F and T at cyclic distance >= 2, dots isolated, every dot separates runs of opposite types.
  Crossing s(P,Q) = x with P[x] = 'F', Q[x] = 'T'  (s(Q,P) = s(P,Q) + M).
  TB: for every directed triangle P->Q->R->P the times s(P,Q), s(Q,R), s(R,P) are NOT contained in
      M consecutive residues (all cyclic gaps <= M).
  class = number of dots in a half-period.
"""
import itertools
from functools import lru_cache

SW = {'F': 'T', 'T': 'F', '.': '.'}


def all_patterns(M, c=None):
    """all maximal valid patterns of length L = 2M (optionally of class c)."""
    L = 2 * M
    out = []
    # choose dot set D in Z/M: non-adjacent cyclically, odd size; type at position 0 region
    for k in range(1, M // 2 + 1, 2):
        if c is not None and k != c:
            continue
        for D in itertools.combinations(range(M), k):
            ok = all((D[(i + 1) % k] - D[i]) % M >= 2 for i in range(k)) if k > 1 else True
            if not ok:
                continue
            Dfull = set(D) | set(d + M for d in D)
            for first in 'FT':
                # kappa(x): start at x = 0 with value `first` unless 0 follows a dot... build by walking
                # kappa(x+1) != kappa(x) iff x is a dot
                kap = [None] * L
                kap[0] = first
                for x in range(L - 1):
                    kap[x + 1] = SW[kap[x]] if x in Dfull else kap[x]
                # consistency: kappa(0) vs kappa(L-1)
                if (SW[kap[L - 1]] if (L - 1) in Dfull else kap[L - 1]) != kap[0]:
                    continue
                if any(kap[(x + M) % L] != SW[kap[x]] for x in range(L)):
                    continue
                P = ''.join('.' if x in Dfull else kap[x] for x in range(L))
                out.append(P)
    return sorted(set(out))


def cls(P):
    return P.count('.') // 2


def dots(P):
    M = len(P) // 2
    return tuple(x for x in range(M) if P[x] == '.')


def valid(P):
    L = len(P); M = L // 2
    for x in range(L):
        if P[(x + M) % L] != SW[P[x]]:
            return False
        if P[x] == '.':
            if P[(x - 1) % L] == '.' or P[(x + 1) % L] == '.':
                return False
            if P[(x - 1) % L] == P[(x + 1) % L]:
                return False
        else:
            if P[(x + 1) % L] == SW[P[x]]:
                return False
    return True


@lru_cache(maxsize=None)
def ctimes(P, Q):
    """times x in Z/L with P[x]='F', Q[x]='T' (P moves down past Q at x)."""
    return tuple(x for x in range(len(P)) if P[x] == 'F' and Q[x] == 'T')


def compatible(P, Q):
    return len(ctimes(P, Q)) > 0


def in_half(vals, L, M):
    """True iff the residues lie in M consecutive residues: TB violation."""
    s = sorted(set(v % L for v in vals))
    if len(s) == 1:
        return True
    gaps = [(s[(i + 1) % len(s)] - s[i]) % L for i in range(len(s))]
    return max(gaps) > M


def tb_ok3(a, b, c, L, M):
    """a = s(P,Q), b = s(Q,R), c = s(R,P)."""
    return not in_half((a, b, c), L, M)


# ---------------------------------------------------------------- dihedral group on strings
def rot(P, r):
    L = len(P)
    return ''.join(P[(x - r) % L] for x in range(L))


def refl(P):
    L = len(P)
    return ''.join(P[(-x) % L] for x in range(L))


def images(P):
    L = len(P)
    out = []
    for f in (0, 1):
        Q = refl(P) if f else P
        for r in range(L):
            out.append(rot(Q, r))
    return out


def canon_family(F):
    L = len(F[0]); best = None
    for f in (0, 1):
        for r in range(L):
            t = tuple(sorted(rot(refl(P) if f else P, r) for P in F))
            if best is None or t < best:
                best = t
    return best


# ---------------------------------------------------------------- realisability (SAT)
def realisable(F, model=False):
    from pysat.solvers import Cadical153
    k = len(F)
    if k <= 1:
        return True if not model else {}
    L = len(F[0]); M = L // 2
    var = {}; top = 0; W = {}
    s = Cadical153()
    for i in range(k):
        for j in range(i + 1, k):
            xs = ctimes(F[i], F[j])
            W[(i, j)] = xs
            if not xs:
                s.delete(); return False
            vs = []
            for x in xs:
                top += 1; var[(i, j, x)] = top; vs.append(top)
            s.add_clause(vs)
            for a, b in itertools.combinations(vs, 2):
                s.add_clause([-a, -b])
    for i, j, l in itertools.combinations(range(k), 3):
        for a in W[(i, j)]:
            for b in W[(j, l)]:
                for c in W[(i, l)]:
                    if in_half((a, b, (c + M) % L), L, M):
                        s.add_clause([-var[(i, j, a)], -var[(j, l, b)], -var[(i, l, c)]])
    r = s.solve()
    if model and r:
        mod = set(x for x in s.get_model() if x > 0)
        sig = {(i, j): x for (i, j, x), v in var.items() if v in mod}
        s.delete(); return sig
    s.delete()
    return r


def check_sigma(F, sig):
    """verify an assignment sig[(i,j)] = s(F_i, F_j) for i<j: domains + TB on all triangles."""
    if len(F) <= 1:
        return True
    k = len(F); L = len(F[0]); M = L // 2
    for (i, j), x in sig.items():
        if not (F[i][x] == 'F' and F[j][x] == 'T'):
            return False
    for i, j, l in itertools.combinations(range(k), 3):
        if in_half((sig[(i, j)], sig[(j, l)], (sig[(i, l)] + M) % L), L, M):
            return False
    return True


# ---------------------------------------------------------------- GAC (triangle propagation)
def domains(F):
    k = len(F)
    return {(i, j): set(ctimes(F[i], F[j])) for i in range(k) for j in range(i + 1, k)}


def supported(D, L, M, i, j, x, l):
    a, b, c = sorted((i, j, l))
    for xab in (D[(a, b)] if (a, b) != (i, j) else [x]):
        for xbc in (D[(b, c)] if (b, c) != (i, j) else [x]):
            for xac in (D[(a, c)] if (a, c) != (i, j) else [x]):
                if not in_half((xab, xbc, (xac + M) % L), L, M):
                    return True
    return False


def gac_depth(F, maxrounds=None):
    """parallel-round GAC: number of rounds until a domain empties (None if a nonempty fixpoint)."""
    k = len(F); L = len(F[0]); M = L // 2
    D = domains(F)
    if any(len(v) == 0 for v in D.values()):
        return 0
    rounds = 0
    while True:
        rounds += 1
        if maxrounds is not None and rounds > maxrounds:
            return None
        kills = []
        for (i, j), dom in D.items():
            for x in list(dom):
                for l in range(k):
                    if l in (i, j):
                        continue
                    if not supported(D, L, M, i, j, x, l):
                        kills.append((i, j, x)); break
        if not kills:
            return None
        for (i, j, x) in kills:
            D[(i, j)].discard(x)
        if any(len(v) == 0 for v in D.values()):
            return rounds


# ---------------------------------------------------------------- dot statistics
def dot_profile(F, M):
    """for each half-time t in Z/M: (#dot with F->T at t, #dot with T->F at t)."""
    L = 2 * M
    out = []
    for t in range(M):
        plus = minus = 0
        for P in F:
            if P[t] == '.':
                if P[(t - 1) % L] == 'F':
                    plus += 1
                else:
                    minus += 1
        out.append((plus, minus))
    return out


def v2s(V):
    """V-pattern (binary string of length M) -> L-string."""
    M = len(V); L = 2 * M
    kap = [int(V[x % M]) ^ (x & 1) for x in range(L)]
    return ''.join(('F' if kap[x] else 'T') if kap[(x + 1) % L] == kap[x] else '.' for x in range(L))


def to_str(P):
    return v2s(P) if set(P) <= set('01') else P

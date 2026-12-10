"""Independent implementation of the definitions in SPEC.md (top folder of this repository).

Written from the specification only (no code or data of the other routes).
Everything here is a literal transcription of the definitions; the faster routines in other
files are always cross-checked against these.

m >= 2, M = 2m+1, L = 2M, work in Z/L.
"""
import itertools


def params(m):
    M = 2 * m + 1
    L = 2 * M
    return M, L


def shift(S, d, L):
    return frozenset((x + d) % L for x in S)


# ---------------------------------------------------------------- valid / maximal (literal)
def is_valid(S, m):
    """S nonempty, no x, y in S (x = y allowed) with x - y = M-1, M or M+1 (mod L)."""
    M, L = params(m)
    if len(S) == 0:
        return False
    bad = {(M - 1) % L, M % L, (M + 1) % L}
    for x in S:
        for y in S:
            if (x - y) % L in bad:
                return False
    return True


def is_maximal(S, m):
    """Valid, and no element of Z/L \\ S can be added keeping validity."""
    M, L = params(m)
    if not is_valid(S, m):
        return False
    for z in range(L):
        if z in S:
            continue
        if is_valid(set(S) | {z}, m):
            return False
    return True


def compatible(S, T, m):
    """S, T valid with S cap (T + M) nonempty."""
    M, L = params(m)
    return is_valid(S, m) and is_valid(T, m) and len(set(S) & shift(T, M, L)) > 0


# ---------------------------------------------------------------- strings and class
def to_string(S, m):
    M, L = params(m)
    SM = shift(S, M, L)
    return ''.join('F' if x in S else ('T' if x in SM else '.') for x in range(L))


def parse_string(s, m):
    """Position x is F if x in S, T if x in S + M, '.' otherwise.  Checks consistency."""
    M, L = params(m)
    if len(s) != L:
        raise ValueError('string length %d != L = %d' % (len(s), L))
    if any(c not in 'FT.' for c in s):
        raise ValueError('bad character in %r' % s)
    S = frozenset(x for x in range(L) if s[x] == 'F')
    T = frozenset(x for x in range(L) if s[x] == 'T')
    if T != shift(S, M, L):
        raise ValueError('T positions of %r are not S + M' % s)
    return S


def set_class(S, m):
    """Label residues of S 'F' and of S+M 'T', in cyclic order; #label changes = 2c, c is the class.
    Returns (c, number_of_changes)."""
    M, L = params(m)
    SM = shift(S, M, L)
    if S & SM:
        raise ValueError('S and S+M not disjoint')
    labs = []
    for x in range(L):
        if x in S:
            labs.append('F')
        elif x in SM:
            labs.append('T')
    k = len(labs)
    changes = sum(1 for i in range(k) if labs[i] != labs[(i + 1) % k])
    return changes // 2, changes


# ---------------------------------------------------------------- dihedral group
def dihedral_maps(L):
    """All 2L maps x -> x + r and x -> -x + r of Z/L, with a name."""
    out = []
    for r in range(L):
        out.append((('rot', r), (lambda x, r=r: (x + r) % L)))
        out.append((('ref', r), (lambda x, r=r: (-x + r) % L)))
    return out


def image_family(fam, f):
    return frozenset(frozenset(f(x) for x in S) for S in fam)


# ---------------------------------------------------------------- TB-realisability verifier (literal)
def verify_tb(fam, order, labels, m):
    """fam: list of member sets.  order: list of member indices, bottom (lowest) first.
    labels: dict frozenset({p, q}) -> int, for every unordered pair.
    Checks conditions 1-3 of the spec literally.  Returns (ok, list_of_violations)."""
    M, L = params(m)
    N = len(fam)
    errs = []
    if sorted(order) != list(range(N)):
        return False, ['order is not a permutation of the members']
    pos = {p: i for i, p in enumerate(order)}

    def below(p, q):  # p precedes q
        return pos[p] < pos[q]

    for p, q in itertools.combinations(range(N), 2):
        key = frozenset((p, q))
        if key not in labels or not isinstance(labels[key], int):
            return False, ['missing/non-integer label for pair %s' % ((p, q),)]

    def lab(p, q):
        return labels[frozenset((p, q))]

    # 1. residue: p below q  =>  l{p,q} mod L in S_q cap (S_p + M)
    for p in range(N):
        for q in range(N):
            if p != q and below(p, q):
                allowed = set(fam[q]) & shift(fam[p], M, L)
                if lab(p, q) % L not in allowed:
                    errs.append('residue fails for %d < %d: label %d' % (p, q, lab(p, q)))
    # 2. every three members p < q < r (q middle): TB and NZ
    for p, q, r in itertools.permutations(range(N), 3):
        if below(p, q) and below(q, r):
            a, b, c = lab(p, q), lab(q, r), lab(p, r)
            if not (min(a, b) <= c <= max(a, b)):
                errs.append('TB fails for %d<%d<%d: %d %d %d' % (p, q, r, a, b, c))
            if not (abs(a - b) >= 2):
                errs.append('NZ fails for %d<%d<%d: %d %d' % (p, q, r, a, b))
    # 3. CL: at every member p, two other members q, r
    for p in range(N):
        others = [x for x in range(N) if x != p]
        for q, r in itertools.combinations(others, 2):
            tq = 'F' if below(q, p) else 'T'
            tr = 'F' if below(r, p) else 'T'
            bound = M - 2 if tq == tr else M
            if abs(lab(p, q) - lab(p, r)) > bound:
                errs.append('CL fails at %d with %d,%d: %d %d bound %d'
                            % (p, q, r, lab(p, q), lab(p, r), bound))
    return len(errs) == 0, errs


# ---------------------------------------------------------------- reading cores.txt
def read_cores(path):
    """Each line: m, then member strings.  Returns list of (m, [frozenset...], [strings])."""
    out = []
    with open(path) as fh:
        for line in fh:
            parts = line.split()
            if not parts:
                continue
            m = int(parts[0])
            strs = parts[1:]
            fam = [parse_string(s, m) for s in strs]
            out.append((m, fam, strs))
    return out

#!/usr/bin/env python3
"""Route E: checks of route D's m = 7 inputs, with route E's own code (reproduce.sh runs them in quick, and so in full,
before route E encodes any cube; not in cubes mode); and the caps of classes 1 and 7.

1. The list of maximal valid sets (route D's m7_masks.json) equals route E's own enumeration (model.py), every bit
   mask lies in [0, 2^L), and its class field agrees with route E's class.
2. Classes 1 and 7: the largest pairwise compatible families have 15 and 3 members (exhaustive clique search); each
   class-1 set is incompatible exactly with its rotations by +1 and -1.
3. The groups: each file partitions its class into pairwise incompatible groups (88 groups for class 3, 63 for
   class 5); the rotation x -> x + 2 permutes the class-5 groups.
4. The forbidden families: every line is k >= 3 distinct maximal valid sets of its class (as bit masks in [0, 2^L)),
   pairwise compatible, and route E's own search (model.cyclic_realisation) finds no cyclic realisation. Control: for
   every family of size k >= 4, each of its k one-member deletions has a cyclic realisation, found by the same search
   and accepted by the literal checker (model.check_realisation); so the search does find realisations where they
   exist.
5. The cube lists: class 3 is every pair {a, b} of the 88 groups once, with B = every other group and r = 0. In
   class 5 every cube has |A| = 3, r = 2 and A, B disjoint, and every orbit of the 5-sets of the 63 groups under the
   rotation by 2 has a member U that satisfies some cube (A inside U, B outside U, at most r groups of U free).

Usage: check7.py DATA_DIR CUBES_C3.txt CUBES_C5.txt     (DATA_DIR: code/route_d/data)
Prints one line per check and ends with "ROUTE E CHECKS OK"; exits 1 if any check fails.
"""
import sys, os, json, time, itertools
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import params, maximal_valid_sets, word, klass, compatible, cyclic_realisation, check_realisation, rot, refl

FAILED = []
def check(ok, msg):
    print(('  ok    ' if ok else '  FAIL  ') + msg, flush=True)
    if not ok: FAILED.append(msg)


def maxclique(ws):
    n = len(ws); adj = [[compatible(ws[i], ws[j]) for j in range(n)] for i in range(n)]
    best = [0]
    def rec(cand, size):
        if size + len(cand) <= best[0]: return
        if not cand: best[0] = max(best[0], size); return
        v = cand[0]
        rec([u for u in cand[1:] if adj[v][u]], size + 1)
        rec(cand[1:], size)
    rec(list(range(n)), 0); return best[0]


def read_cubes(path, NG):
    out = []
    for line in open(path):
        cid, a, b, r = line.rstrip('\n').split('\t')
        A = [int(x) for x in a.split(',') if x]
        B = sorted(set(range(NG)) - set(A)) if b == '*rest*' else [int(x) for x in b.split(',') if x]
        out.append((cid, A, B, int(r), b == '*rest*'))
    return out


def main(datadir, cubes3, cubes5):
    m = 7; M, L = params(m)
    t0 = time.time()
    # 1. the maximal valid sets
    D = json.load(open(os.path.join(datadir, 'm7_masks.json')))
    W = [word(S, m) for S in D['masks']]
    mine = sorted(word(S, m) for S in maximal_valid_sets(m))
    check(D['M'] == M and D['L'] == L, f'm7_masks.json: M = {D["M"]}, L = {D["L"]}')
    check(sorted(W) == mine and len(set(W)) == len(W) and all(0 <= S < 1 << L for S in D['masks']),
          f'm7_masks.json: {len(W)} sets, equal as a set to route E\'s own enumeration ({len(mine)} maximal valid sets);'
          f' every bit mask below 2^{L}')
    bycls = Counter(klass(w) for w in W)
    check(len(D['cls']) == len(W) and all(klass(w) == c for w, c in zip(W, D['cls'])),
          f'm7_masks.json: its class field agrees with route E\'s class; sets by class {dict(sorted(bycls.items()))}')
    # 2. classes 1 and 7
    for c, cap in ((1, 15), (7, 3)):
        ws = [w for w in W if klass(w) == c]
        q = maxclique(ws)
        check(q == cap, f'class {c}: {len(ws)} sets; largest pairwise compatible family {q} (cap {cap})')
    c1 = [w for w in W if klass(w) == 1]
    inc = [sorted(j for j in range(len(c1)) if j != i and not compatible(c1[i], c1[j])) for i in range(len(c1))]
    rots = [sorted(set(c1.index(rot(c1[i], r)) for r in (1, -1))) for i in range(len(c1))]
    check(inc == rots, 'class 1: each set is incompatible exactly with its rotations by +1 and -1')
    # 3. the groups
    idx = {w: i for i, w in enumerate(W)}
    groups = {}
    for c, ng in ((3, 88), (5, 63)):
        Gf = json.load(open(os.path.join(datadir, f'groups_c{c}.json')))
        G = Gf['groups']; groups[c] = G
        flat = sorted(v for g in G for v in g)
        part = flat == sorted(i for i, w in enumerate(W) if klass(w) == c)
        inc_ok = all(not compatible(W[u], W[v]) for g in G for u, v in itertools.combinations(g, 2))
        check(Gf.get('class') == c and len(G) == ng and part and inc_ok,
              f'class {c}: {len(G)} groups, a partition of the class into pairwise incompatible groups'
              f' (sizes {dict(sorted(Counter(map(len, G)).items()))})')
    G5 = groups[5]; gof = {v: gi for gi, g in enumerate(G5) for v in g}
    perms = []
    for k in range(15):                                   # the rotations by 0, 2, 4, ..., 28
        p = [{gof[idx[rot(W[v], 2*k)]] for v in g} for g in G5]
        perms.append([s.pop() if len(s) == 1 else None for s in p])
    inv = all(None not in p and sorted(p) == list(range(len(G5))) for p in perms)
    check(inv, 'class 5: the rotation x -> x + 2 maps every group onto a group (a permutation of the 63 groups)')
    inv1 = all(len({gof[idx[rot(W[v], 1)]] for v in g}) == 1 for g in G5)
    inv_r = all(len({gof[idx[refl(W[v])]] for v in g}) == 1 for g in G5)
    print(f'        (for information: invariant under the rotation by 1: {inv1}; under reflection: {inv_r})', flush=True)
    # 4. the forbidden families
    mine_set = set(mine)
    for c in (3, 5):
        t1 = time.time(); n = 0; bad = 0; sizes = Counter(); dels = 0; dels_ok = 0
        for line in open(os.path.join(datadir, f'c{c}_forb_masks.txt')):
            t = [int(x) for x in line.split()]
            k, F = t[0], [word(S, m) for S in t[1:]]
            n += 1; sizes[k] += 1
            ok = k == len(F) and k >= 3 and len(set(F)) == k and all(w in mine_set and klass(w) == c for w in F) \
                and all(0 <= S < 1 << L for S in t[1:]) and all(compatible(p, q) for p, q in itertools.combinations(F, 2))
            if not ok or cyclic_realisation(F) is not None: bad += 1
            if k >= 4:
                for i in range(len(F)):
                    G = F[:i] + F[i+1:]
                    s = cyclic_realisation(G); dels += 1
                    if s is not None and check_realisation(G, s): dels_ok += 1
        check(bad == 0, f'class {c}: {n} forbidden families (sizes {dict(sorted(sizes.items()))}): every one is k distinct'
              f' pairwise compatible class-{c} sets with no cyclic realisation; failing: {bad}')
        check(dels_ok == dels, f'class {c}: control: {dels_ok} of the {dels} one-member deletions of the families of size'
              f' >= 4 have a cyclic realisation, found by the search and accepted by the literal checker'
              f' [{time.time() - t1:.0f} s]')
    # 5. the cube lists
    C3 = read_cubes(cubes3, 88)
    ok3 = len({cid for cid, *_ in C3}) == len(C3) \
        and all(len(A) == 2 and len(set(A)) == 2 and set(A) <= set(range(88)) and rest and r == 0 for cid, A, B, r, rest in C3) \
        and sorted(tuple(sorted(A)) for cid, A, *_ in C3) == list(itertools.combinations(range(88), 2))
    check(ok3, f'class 3: {len(C3)} cubes, each pair of the 88 groups exactly once, with B = every other group and r = 0')
    t1 = time.time()
    NG = 63
    C5 = read_cubes(cubes5, NG)
    shape = len({cid for cid, *_ in C5}) == len(C5) \
        and all(len(A) == 3 and len(set(A)) == 3 and r == 2 and not set(A) & set(B) and set(A) | set(B) <= set(range(NG))
                for cid, A, B, r, rest in C5)
    check(shape, f'class 5: {len(C5)} cubes, ids distinct, every cube with |A| = 3, r = 2 and A, B disjoint')
    if shape and inv:
        def canon(U):
            return min(tuple(sorted(p[g] for g in U)) for p in perms)
        covered = set()
        for cid, A, B, r, rest in C5:
            free = sorted(set(range(NG)) - set(A) - set(B))
            for extra in itertools.combinations(free, 2):  # |U| = 5, A inside U, B outside U: the other 2 are free
                covered.add(canon(A + list(extra)))
        allorb = set(canon(U) for U in itertools.combinations(range(NG), 5))
        check(allorb <= covered, f'class 5: all {len(allorb)} orbits of 5-sets of the 63 groups under the rotation by 2'
              f' are covered by the cubes [{time.time() - t1:.0f} s]')
    else:
        check(False, 'class 5: cover not checked (the cube shapes or the rotation check failed)')
    print(f'ROUTE E CHECKS {"OK" if not FAILED else "FAILED"} [{time.time() - t0:.0f} s]', flush=True)
    return 0 if not FAILED else 1


if __name__ == '__main__':
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    sys.exit(main(*sys.argv[1:]))

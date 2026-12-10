#!/usr/bin/env python3
"""Route D, class 5: symmetry-reduced cube cover (own design).

H = <rotation by 2> (order 15) maps the class-5 partition (data/groups_c5.json) onto itself (checked here).
Orbits of H on the 63 groups: O_1..O_t (ordered by group size, then smallest group index); rho_i = a fixed member.
Every 5-set U of groups has an image h(U) (h in H) with rho_i in h(U) and h(U) disjoint from O_1..O_{i-1}, where
i = the first orbit U meets. Cube (i, a, b), a before b in the order of G_i' = (O_i u ... u O_t) - {rho_i},
sorted by group size DESCENDING, then group index (big groups first: ~4.7x cheaper cubes in a timing test):
  A = {rho_i, a, b};  B = O_1 u ... u O_{i-1} u {g in G_i' : g before b, g != a};  free = {g in G_i' after b};  r = 2.
(a, b) = the two first groups of h(U) - {rho_i}. Cubes with |free| < 2 are omitted (no 5-set lands there).

Usage: c5cubes.py OUT_CUBES.txt [check]     (check = exhaustive coverage check over all C(63,5) 5-sets)
"""
import sys, os, json
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from labelmodel import rot

D = json.load(open(os.path.join(HERE, "..", "data", "m7_masks.json")))
L, masks = D["L"], D["masks"]
idx = {mk: i for i, mk in enumerate(masks)}
G = json.load(open(os.path.join(HERE, "..", "data", "groups_c5.json")))["groups"]
NG = len(G)
gof = {v: gi for gi, g in enumerate(G) for v in g}


def act(r, gi):
    """image of group gi under rotation by r (must be a whole group)"""
    imgs = {gof[idx[rot(masks[v], r, L)]] for v in G[gi]}
    assert len(imgs) == 1, ("partition not invariant", r, gi)
    return imgs.pop()


H = [2 * k for k in range(15)]
perm = {r: [act(r, gi) for gi in range(NG)] for r in H}
for r in H:
    assert sorted(perm[r]) == list(range(NG))
# orbits
seen = set()
orbits = []
for gi in sorted(range(NG), key=lambda g: (len(G[g]), g)):
    if gi in seen:
        continue
    orb = sorted({perm[r][gi] for r in H})
    seen |= set(orb)
    orbits.append(orb)
orbits.sort(key=lambda o: (len(G[o[0]]), o[0]))
rho = [o[0] for o in orbits]


def cubes():
    out = []
    for i, O in enumerate(orbits):
        before = [g for j in range(i) for g in orbits[j]]
        rest = [g for j in range(i, len(orbits)) for g in orbits[j] if g != rho[i]]
        rest.sort(key=lambda g: (-len(G[g]), g))   # big groups first: ~4.7x cheaper cubes in a timing test
        for ia in range(len(rest)):
            for ib in range(ia + 1, len(rest)):
                free = rest[ib + 1:]
                if len(free) < 2:
                    continue
                a, b = rest[ia], rest[ib]
                A = [rho[i], a, b]
                B = before + [g for g in rest[:ib] if g != a]
                out.append((f"c5_o{i}_{a}_{b}", A, B, free, 2))
    return out


def coverage_check(cl):
    """for every 5-set U of groups: some h in H and some cube with A <= h(U), B disjoint from h(U),
    |free & h(U)| <= r, and A, B, free a partition of all groups"""
    full = (1 << NG) - 1
    cb = []
    for cid, A, B, free, r in cl:
        a = sum(1 << g for g in A)
        b = sum(1 << g for g in B)
        f = sum(1 << g for g in free)
        assert a & b == 0 and a & f == 0 and b & f == 0 and (a | b | f) == full, cid
        cb.append((a, b, r))
    # index cubes by A (a set of 3 groups); several cubes may share an A
    byA = {}
    for a, b, r in cb:
        byA.setdefault(a, []).append((b, r))
    orbit_of = {g: i for i, O in enumerate(orbits) for g in O}
    # for each orbit i and each u in O_i: a rotation h in H with h(u) = rho_i
    to_rep = {}
    for i, O in enumerate(orbits):
        for u in O:
            to_rep[u] = next(r for r in H if perm[r][u] == rho[i])
    n = 0
    for U in combinations(range(NG), 5):
        n += 1
        i = min(orbit_of[g] for g in U)
        u = next(g for g in U if orbit_of[g] == i)
        h = to_rep[u]
        hU = [perm[h][g] for g in U]
        m = sum(1 << g for g in hU)
        ok = False
        # any listed cube whose A lies inside h(U), whose B misses h(U) and whose free part holds <= r of h(U)
        for t in combinations(hU, 3):
            a = (1 << t[0]) | (1 << t[1]) | (1 << t[2])
            for b, rr in byA.get(a, ()):
                if b & m == 0 and bin(m & ~a & ~b).count("1") <= rr:
                    ok = True
                    break
            if ok:
                break
        if not ok:
            print("NOT COVERED:", U)
            return False
    print(f"coverage check: all {n} 5-sets of the {NG} groups covered (up to H)")
    return True


if __name__ == "__main__":
    print("H-orbits on groups (size of group x number of groups):",
          [(len(G[o[0]]), len(o)) for o in orbits], "representatives", rho)
    cl = cubes()
    print("cubes:", len(cl), " per orbit:", [sum(1 for c in cl if c[0].startswith(f"c5_o{i}_")) for i in
                                             range(len(orbits))])
    with open(sys.argv[1], "w") as f:
        for cid, A, B, free, r in cl:
            f.write(f"{cid}\t{','.join(map(str, A))}\t{','.join(map(str, B))}\t{r}\n")
    print("wrote", sys.argv[1])
    if len(sys.argv) > 2 and sys.argv[2] == "check":
        coverage_check(cl)

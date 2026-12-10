"""Claim (C): CNF for "G has a clique of size >= k containing no member of F as a subset".

G: vertices = maximal valid sets (sets_m<m>.json from enum_sets.py, re-checked here with the literal
   lib.is_maximal), edges = compatible pairs (literal lib.compatible).
F: all images of the cores of this m under x -> x + r and x -> -x + r (r in Z/L), keeping images whose
   members are all maximal valid sets; deduplicated.
Variables x_v (v = 1..n): v is in the clique.
  non-edge:  -x_u | -x_v                 for every non-adjacent pair u < v
  family:    OR_{v in Phi} -x_v          for every Phi in F   (unless --no-families)
  at least k (my own sequential counter, one direction suffices for equisatisfiability):
     s[i][j] (1 <= j <= min(i,k)) means "at least j of x_1..x_i are true" (only => is enforced):
       s[i][j] -> s[i-1][j] | x_i               (s[i-1][j] = FALSE when j > i-1)
       s[i][j] -> s[i-1][j] | s[i-1][j-1]        (s[i-1][0] = TRUE, so omitted when j = 1)
     unit s[n][k].
   Soundness: by induction s[i][j] => count(x_1..x_i) >= j, because the two clauses give
   s[i][j] => s[i-1][j] | (x_i & s[i-1][j-1]).  Completeness: s[i][j] := [count(x_1..x_i) >= j].
Usage: python3 enc_clique.py M_SMALL K CORES_FILE OUT.cnf [--no-families]
"""
import itertools
import json
import sys

import lib
from cnf import CNF, TRUE, FALSE


def load_graph(m):
    sets = [frozenset(S) for S in json.load(open('sets_m%d.json' % m))['sets']]
    for S in sets:
        assert lib.is_maximal(S, m)
    n = len(sets)
    adj = [[i != j and lib.compatible(sets[i], sets[j], m) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            assert adj[i][j] == adj[j][i]
    return sets, adj


def build_F(m, cores_path, sets):
    M, L = lib.params(m)
    index = {S: i for i, S in enumerate(sets)}
    cores = [fam for (mm, fam, strs) in lib.read_cores(cores_path) if mm == m]
    F = set()
    kept = dropped = 0
    for fam in cores:
        for name, f in lib.dihedral_maps(L):
            img = lib.image_family(fam, f)
            if all(S in index for S in img) and all(lib.is_maximal(S, m) for S in img):
                F.add(frozenset(index[S] for S in img))
                kept += 1
            else:
                dropped += 1
    return sorted(sorted(Phi) for Phi in F), kept, dropped, len(cores)


def encode(n, adj, F, k):
    f = CNF()
    x = [f.new_var() for _ in range(n)]  # x[v] = v + 1
    for u, v in itertools.combinations(range(n), 2):
        if not adj[u][v]:
            f.add([-x[u], -x[v]], 'nonedge')
    for Phi in F:
        f.add([-x[v] for v in Phi], 'family')
    # sequential counter, at least k of x[0..n-1]
    s = {}
    for i in range(1, n + 1):
        for j in range(1, min(i, k) + 1):
            s[(i, j)] = f.new_var()

    def S(i, j):
        if j <= 0:
            return TRUE
        if j > i or j > k:
            return FALSE
        return s[(i, j)]
    for i in range(1, n + 1):
        for j in range(1, min(i, k) + 1):
            f.add([-s[(i, j)], S(i - 1, j), x[i - 1]], 'cnt')
            f.add([-s[(i, j)], S(i - 1, j), S(i - 1, j - 1)], 'cnt')
    if k > n:
        f.add([], 'k>n')
    else:
        f.add([s[(n, k)]], 'cnt-goal')
    return f, x


def main():
    m = int(sys.argv[1])
    k = int(sys.argv[2])
    cores_path = sys.argv[3]
    out = sys.argv[4]
    use_F = '--no-families' not in sys.argv
    sets, adj = load_graph(m)
    n = len(sets)
    F, kept, dropped, ncores = build_F(m, cores_path, sets) if use_F else ([], 0, 0, 0)
    f, x = encode(n, adj, F if use_F else [], k)
    nedges = sum(adj[i][j] for i, j in itertools.combinations(range(n), 2))
    M, L = lib.params(m)
    f.write_dimacs(out, comments=[
        'independent encoder enc_clique.py: clique of size >= %d in G(m=%d), avoiding F' % (k, m),
        'm=%d M=%d L=%d vertices=%d edges=%d cores=%d images_kept=%d images_dropped=%d |F|=%d use_F=%s'
        % (m, M, L, n, nedges, ncores, kept, dropped, len(F), use_F),
        'variables 1..%d are the vertices in the order of sets_m%d.json' % (n, m)])
    print('%s: n=%d edges=%d |F|=%d (images kept %d, dropped %d) vars %d clauses %d'
          % (out, n, nedges, len(F), kept, dropped, f.nv, len(f.clauses)))
    with open(out.replace('.cnf', '.F.json'), 'w') as fh:
        json.dump({'m': m, 'k': k, 'F': F}, fh)


if __name__ == '__main__':
    main()

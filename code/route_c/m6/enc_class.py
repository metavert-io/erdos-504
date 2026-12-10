"""D(6) part (C): CNF for "some set of >= k pairwise compatible maximal valid sets of class c contains
none of the forbidden sets".

Vertices: exactly the maximal valid sets of class c (sets_m6.json from enum_m6.py, re-checked with the
literal lib.is_maximal / lib.set_class); edges: compatible pairs (literal lib.compatible).
Clauses (parent folder's enc_clique.encode, my own sequential counter, no library encoders):
  -x_u | -x_v for every non-compatible pair; OR_{v in Phi} -x_v for every forbidden set Phi;
  sum x >= k.  A forbidden set with a member outside class c could never be contained in such a set, so
  it would be dropped (none are: check_forb.py found every member of every set in the file's class).
Usage: python3 enc_class.py CLASS K FORB_NAME|none OUT.cnf
"""
import itertools
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
import lib  # noqa: E402
import enc_clique  # noqa: E402

M6 = 6


def build(cls, forb_name):
    d = json.load(open(os.path.join(HERE, 'sets_m6.json')))
    sets = [frozenset(S) for S in d['sets']]
    V = [v for v in range(len(sets)) if d['classes'][v] == cls]
    for v in V:
        assert lib.is_maximal(sets[v], M6) and lib.set_class(sets[v], M6)[0] == cls
    loc = {v: i for i, v in enumerate(V)}
    n = len(V)
    adj = [[i != j and lib.compatible(sets[V[i]], sets[V[j]], M6) for j in range(n)] for i in range(n)]
    F = []
    dropped = 0
    if forb_name != 'none':
        fd = json.load(open(os.path.join(HERE, 'forb_%s.json' % forb_name)))
        for s in fd['sets_my_indices']:
            if all(v in loc for v in s):
                F.append(sorted(loc[v] for v in s))
            else:
                dropped += 1
    return sets, V, adj, F, dropped


def main():
    cls, k, forb_name, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
    sets, V, adj, F, dropped = build(cls, forb_name)
    n = len(V)
    f, x = enc_clique.encode(n, adj, F, k)
    nedges = sum(adj[i][j] for i, j in itertools.combinations(range(n), 2))
    f.write_dimacs(out, comments=[
        'independent encoder m6/enc_class.py: >= %d pairwise compatible maximal valid sets of class %d, m=6,'
        ' containing no forbidden set' % (k, cls),
        'class-%d vertices=%d edges=%d forbidden=%s kept=%d dropped=%d' % (cls, n, nedges, forb_name, len(F), dropped),
        'variable i (1..%d) = my vertex %s' % (n, ' '.join(str(v) for v in V))])
    print('%s: class %d n=%d edges=%d non-edges=%d forbidden kept %d dropped %d; vars %d clauses %d'
          % (out, cls, n, nedges, n * (n - 1) // 2 - nedges, len(F), dropped, f.nv, len(f.clauses)))


if __name__ == '__main__':
    main()

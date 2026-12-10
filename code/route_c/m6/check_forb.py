"""D(6) part (B): check the forbidden sets.

Each line of a .forb file: indices into the given vertex list (tri3_m6.vertices).  Indices are mapped to
sets through the strings (vertex_map.json from enum_m6.py, which checked the strings literally).
For every forbidden set: indices in range and distinct, size, classes of its members (all must be the
file's class for it to matter in (C)), pairwise compatible (lib.compatible, literal), and NOT
TB-realisable by the solver-free exhaustive search (parent folder's exhaustive.search, which re-verifies
any witness with lib.verify_tb).  Runs the searches in parallel.
Writes forb_<name>.json: the forbidden sets as indices into MY vertex list (sets_m6.json), for the CNFs.
Usage: python3 check_forb.py CLASS FORB_FILE NAME [PROCS]
"""
import json
import os
import sys
import time
from collections import Counter
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
import lib  # noqa: E402
import exhaustive  # noqa: E402

M6 = 6
SETS = [frozenset(S) for S in json.load(open(os.path.join(HERE, 'sets_m6.json')))['sets']]


def work(mine):
    fam = [SETS[v] for v in mine]
    t0 = time.time()
    st, wit, nodes = exhaustive.search(fam, M6)
    return st, nodes, time.time() - t0, (None if wit is None else
                                         (wit[0], {tuple(sorted(k)): v for k, v in wit[1].items()}))


def main():
    cls = int(sys.argv[1])
    path = sys.argv[2]
    name = sys.argv[3]
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    vmap = json.load(open(os.path.join(HERE, 'vertex_map.json')))['their_index_to_mine']
    classes = json.load(open(os.path.join(HERE, 'sets_m6.json')))['classes']
    fams = []
    problems = []
    for ln, line in enumerate(open(path)):
        parts = line.split()
        if not parts:
            continue
        idx = [int(x) for x in parts]
        if any(i < 0 or i >= len(vmap) or vmap[i] is None for i in idx):
            problems.append('line %d: index out of range' % ln)
            continue
        if len(set(idx)) != len(idx):
            problems.append('line %d: repeated index' % ln)
        fams.append((ln, idx, [vmap[i] for i in idx]))
    sizes = Counter(len(f[1]) for f in fams)
    member_classes = Counter(tuple(sorted(classes[v] for v in mine)) for _, _, mine in fams)
    not_all_c = [ln for ln, _, mine in fams if any(classes[v] != cls for v in mine)]
    dup_sets = len(fams) - len(set(frozenset(mine) for _, _, mine in fams))
    noncompat = []
    for ln, idx, mine in fams:
        for a in range(len(mine)):
            for b in range(a + 1, len(mine)):
                if not lib.compatible(SETS[mine[a]], SETS[mine[b]], M6):
                    noncompat.append(ln)
                    break
            else:
                continue
            break
    print('%s: %d sets; sizes %s; duplicate sets %d; problems %d' % (name, len(fams), dict(sorted(sizes.items())),
                                                                     dup_sets, len(problems)))
    print('   member classes: %s; sets with a member not of class %d: %d' % (
        dict(member_classes), cls, len(not_all_c)))
    print('   pairwise compatible: %d of %d (not: %s)' % (len(fams) - len(noncompat), len(fams), noncompat[:20]))
    t0 = time.time()
    with Pool(procs) as pool:
        res = pool.map(work, [mine for _, _, mine in fams], chunksize=8)
    st = Counter(r[0] for r in res)
    nodes = [r[1] for r in res]
    tmax = max(r[2] for r in res)
    print('   solver-free search: %s  (total nodes %d, max nodes %d, slowest %.2fs, wall %.1fs on %d procs)'
          % (dict(st), sum(nodes), max(nodes), tmax, time.time() - t0, procs))
    for (ln, idx, mine), r in zip(fams, res):
        if r[0] != 'NOT_REALISABLE':
            print('   !! line %d (%s) is %s; witness %s' % (ln, idx, r[0], r[3]))
    for p in problems[:20]:
        print('   PROBLEM', p)
    with open('forb_%s.json' % name, 'w') as fh:
        json.dump({'class': cls, 'source': os.path.basename(path),
                   'sets_my_indices': [sorted(mine) for _, _, mine in fams]}, fh)


if __name__ == '__main__':
    main()

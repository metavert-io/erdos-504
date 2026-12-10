"""Parse cores.txt; check every member is valid / maximal, pairwise compatibility, classes."""
import itertools, json, sys
import lib
cores = lib.read_cores(sys.argv[1])
for idx, (m, fam, strs) in enumerate(cores, 1):
    M, L = lib.params(m)
    allsets = set(frozenset(S) for S in json.load(open('sets_m%d.json' % m))['sets'])
    val = [lib.is_valid(S, m) for S in fam]
    mx = [lib.is_maximal(S, m) for S in fam]
    inlist = [S in allsets for S in fam]
    comp = all(lib.compatible(fam[i], fam[j], m) for i, j in itertools.combinations(range(len(fam)), 2))
    distinct = len(set(fam)) == len(fam)
    cls = [lib.set_class(S, m)[0] for S in fam]
    rt = all(lib.to_string(S, m) == s for S, s in zip(fam, strs))
    inter = [[len(set(fam[q]) & lib.shift(fam[p], M, L)) if p != q else 0 for q in range(len(fam))] for p in range(len(fam))]
    print('core %d m=%d N=%d valid=%s maximal=%s in_list=%s distinct=%s pairwise_compatible=%s classes=%s roundtrip=%s'
          % (idx, m, len(fam), all(val), all(mx), all(inlist), distinct, comp, cls, rt))
    print('   |S_q cap (S_p+M)| matrix (row p, col q):', inter)

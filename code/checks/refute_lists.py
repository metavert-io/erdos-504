#!/usr/bin/env python3
"""Run two independently written solver-free refuters on lists of forbidden families (m <= 6 here; see REPRODUCE.md).

  (1) route C's exhaustive search (route_c/exhaustive.py): every order of the members and every label in [0, 4M),
      checked directly against conditions 1-3 of SPEC.md, so NOT_REALISABLE means "no linear realisation"; any
      witness it finds is re-verified by route_c/lib.verify_tb;
  (2) route D's residue search (route_d/src/resrefute.c, compiled by reproduce.sh): an exhaustive search for a cyclic
      realisation (REPRODUCE.md, "Forbidden families"). REFUTED means "no cyclic realisation", and so, by Lemma 4 of
      the note, no linear realisation either.

Each family is first checked to consist of distinct, maximal valid, pairwise compatible sets (route C's literal
definitions). Both programs must refute every family. With --controls, every family of size >= 4 also has each
one-member deletion run through both programs: (1) must find at least one of them realisable (with a verified
witness), so it does not refute everything, and no deletion may be refuted by (2) while (1) realises it (that would
contradict Lemma 4 of the note). The counts of all verdict pairs are printed. With --expect-minimal as well, (1) must
find EVERY such deletion realisable, so every family is minimal (a family of 3 is minimal anyway, since two
compatible sets always have a realisation).

Input, one of:
  --vertices FILE --forb FILE [--forb FILE ...]   one family per line as 0-based indices into the vertex file
                                                  (F/T/. strings, one per line); lines starting with '#' are ignored
  --cores FILE                                    cores.txt format: m, then the member strings
  --families FILE                                 JSON list of families, each a list of F/T/. strings
  --index-json SETS.json F.json                   route C's lists: SETS.json from enum_sets.py, F.json from
                                                  enc_clique.py (the forbidden families its CNF uses, as indices)
Other options: --images (also every image of every family under x -> x + r and x -> -x + r, duplicates removed),
--resrefute PATH (required), --procs N (default 1), --label NAME, --controls, --expect-minimal (needs --controls).
Exit status 0 only if every check passed. Standard library only.
"""
import json
import os
import subprocess
import sys
import time
from collections import Counter
from itertools import combinations
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'route_c'))
import lib  # noqa: E402
import exhaustive  # noqa: E402


def mask(S):
    return sum(1 << x for x in S)


def run_exhaustive(job):
    fam, m = job
    st, wit, nodes = exhaustive.search(fam, m)
    return st, nodes


def run_resrefute(binary, items):
    """items: list of (m, family); one resrefute call per m; verdicts in the order of items"""
    out = [None] * len(items)
    for m in sorted({m for m, f in items}):
        idx = [i for i, (mm, f) in enumerate(items) if mm == m]
        M, L = lib.params(m)
        inp = ''.join(' '.join([str(len(items[i][1]))] + [str(mask(S)) for S in items[i][1]]) + '\n' for i in idx)
        p = subprocess.run([binary, str(M)], input=inp, capture_output=True, text=True)
        if p.returncode != 0:
            raise SystemExit('resrefute failed: %s' % p.stderr.strip())
        v = [line.split('\t')[2] for line in p.stdout.strip().split('\n') if line]
        if len(v) != len(idx):
            raise SystemExit('resrefute returned %d verdicts for %d families' % (len(v), len(idx)))
        for i, x in zip(idx, v):
            out[i] = x
    return out


def load(args):
    """returns a list of (m, family), each family a list of frozensets"""
    fams = []
    if '--cores' in args:
        for m, fam, strs in lib.read_cores(args[args.index('--cores') + 1]):
            fams.append((m, list(fam)))
    elif '--index-json' in args:
        i = args.index('--index-json')
        d = json.load(open(args[i + 1]))
        sets = [frozenset(S) for S in d['sets']]
        fj = json.load(open(args[i + 2]))
        for Phi in fj['F']:
            fams.append((d['m'], [sets[v] for v in Phi]))
    elif '--families' in args:
        for strs in json.load(open(args[args.index('--families') + 1])):
            M = len(strs[0]) // 2
            m = (M - 1) // 2
            fams.append((m, [lib.parse_string(s, m) for s in strs]))
    else:
        vs = [l.strip() for l in open(args[args.index('--vertices') + 1]) if l.strip()]
        m = (len(vs[0]) // 2 - 1) // 2
        V = [lib.parse_string(s, m) for s in vs]
        for i, a in enumerate(args):
            if a == '--forb':
                for line in open(args[i + 1]):
                    if line.startswith('#') or not line.strip():
                        continue
                    fams.append((m, [V[int(t)] for t in line.split()]))
    if '--images' in args:
        seen = set()
        out = []
        for m, fam in fams:
            M, L = lib.params(m)
            for name, f in lib.dihedral_maps(L):
                img = lib.image_family(fam, f)
                if (m, img) not in seen:
                    seen.add((m, img))
                    out.append((m, sorted(img, key=lambda S: lib.to_string(S, m))))
        fams = out
    return fams


def main():
    args = sys.argv[1:]
    if '--resrefute' not in args:
        sys.exit(__doc__)
    binary = args[args.index('--resrefute') + 1]
    procs = int(args[args.index('--procs') + 1]) if '--procs' in args else 1
    label = args[args.index('--label') + 1] if '--label' in args else 'list'
    controls = '--controls' in args
    expect_min = '--expect-minimal' in args
    if expect_min and not controls:
        sys.exit('--expect-minimal needs --controls')
    items = load(args)
    t0 = time.time()
    ok = True
    # well-formedness, with the literal definitions of route C
    bad = 0
    for m, f in items:
        if len(set(f)) != len(f) or not all(lib.is_maximal(S, m) for S in f) or \
                not all(lib.compatible(a, b, m) for a, b in combinations(f, 2)):
            bad += 1
    fams = [f for m, f in items]
    sizes = dict(sorted(Counter(len(f) for f in fams).items()))
    print('%s: m = %s, %d families, sizes %s; distinct, maximal valid and pairwise compatible: %d of %d'
          % (label, ', '.join(str(x) for x in sorted({m for m, f in items})), len(fams), sizes, len(fams) - bad, len(fams)))
    ok &= bad == 0
    with Pool(procs) as pool:
        ex = pool.map(run_exhaustive, [(f, m) for m, f in items], chunksize=16)
    rr = run_resrefute(binary, items)
    n_ex = sum(1 for st, _ in ex if st == 'NOT_REALISABLE')
    n_rr = sum(1 for v in rr if v == 'REFUTED')
    print('%s: (1) exhaustive search NOT_REALISABLE: %d of %d (%d search nodes); (2) residue refuter REFUTED: %d of %d'
          % (label, n_ex, len(fams), sum(n for _, n in ex), n_rr, len(fams)))
    ok &= n_ex == len(fams) and n_rr == len(fams)
    if controls:
        subs = [(m, f[:i] + f[i + 1:]) for m, f in items if len(f) >= 4 for i in range(len(f))]
        if subs:
            with Pool(procs) as pool:
                ex2 = pool.map(run_exhaustive, [(f, m) for m, f in subs], chunksize=16)
            rr2 = run_resrefute(binary, subs)
            pairs = Counter((a[0], b) for a, b in zip(ex2, rr2))
            contra = pairs.get(('REALISABLE', 'REFUTED'), 0)
            real = sum(v for (a, b), v in pairs.items() if a == 'REALISABLE')
            print('%s: controls: %d one-member deletions of the %d families of size >= 4; verdict pairs (exhaustive, residue): %s'
                  % (label, len(subs), sum(1 for f in fams if len(f) >= 4), dict(sorted(pairs.items()))))
            print('%s: controls: realisable deletions found: %d; refuted by (2) but realised by (1): %d'
                  % (label, real, contra))
            ok &= contra == 0 and real > 0
            if expect_min:
                print('%s: controls: minimal: every one-member deletion has a linear realisation: %s (%d of %d)'
                      % (label, real == len(subs), real, len(subs)))
                ok &= real == len(subs)
        else:
            print('%s: controls: no family of size >= 4 in this list' % label)
    print('%s: %s (%.1f s)' % (label, 'REFUTATIONS OK' if ok else 'REFUTATIONS FAILED', time.time() - t0))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()

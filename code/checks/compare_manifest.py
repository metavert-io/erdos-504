#!/usr/bin/env python3
"""Compare a run manifest (MANIFEST.jsonl, written by route D's route_d/src/certenc.py or route_d/src/forbcert.py, or
by route E's route_e/cubes7.py) with the expected table in certificates/m7/ (standard library only).

Every row of the manifest must:
  - name a key (cube id, or line number of a forbidden set) that the expected table lists;
  - have the expected CNF SHA-256, so the CNF that was solved is the one recorded;
  - have solver verdict UNSAT and cake_lpr verdict VERIFIED (all three scripts write VERIFIED only when cake_lpr
    printed the line "s VERIFIED UNSAT").
With --complete, every key of the expected table must also occur exactly once in the manifest(s).
Several manifests may be given (for example one per shard); they are read as one.
For cube manifests the number of trimmed proofs byte-identical to the recorded ones is printed for information only:
a solver need not find the same proof.

Usage: compare_manifest.py EXPECTED.tsv MANIFEST.jsonl [MANIFEST.jsonl ...] [--complete] [--label NAME]
"""
import json
import sys
from collections import Counter


def main():
    args = sys.argv[1:]
    complete = '--complete' in args
    label = 'manifest'
    if '--label' in args:
        i = args.index('--label')
        label = args[i + 1]
        del args[i:i + 2]
    args = [a for a in args if a != '--complete']
    if len(args) < 2:
        sys.exit(__doc__)
    exp_path, mans = args[0], args[1:]
    exp = {}
    proof = {}
    keyname = None
    with open(exp_path) as fh:
        for line in fh:
            if line.startswith('#'):
                continue
            t = line.rstrip('\n').split('\t')
            if keyname is None:
                keyname = t[0]
                hdr = t
                continue
            exp[t[0]] = t[1]
            if 'trimmed_lrat_sha256' in hdr:
                proof[t[0]] = t[hdr.index('trimmed_lrat_sha256')]
    field = 'id' if keyname == 'id' else 'line'
    rows = []
    for p in mans:
        with open(p) as fh:
            rows += [json.loads(l) for l in fh if l.strip()]
    cnt = Counter(str(r[field]) for r in rows)
    unknown = [k for k in cnt if k not in exp]
    dups = [k for k, n in cnt.items() if n > 1]
    hash_bad = [str(r[field]) for r in rows if str(r[field]) in exp and r['cnf_sha256'] != exp[str(r[field])]]
    verdict_bad = [str(r[field]) for r in rows if not (r.get('solver') == 'UNSAT' and r.get('cake') == 'VERIFIED')]
    missing = [k for k in exp if cnt[k] == 0] if complete else []
    same_proof = sum(1 for r in rows if proof and r.get('proof_sha256') == proof.get(str(r[field])))
    ok = not (unknown or dups or hash_bad or verdict_bad or missing)
    print('%s: %d rows, %d distinct of %d expected; CNF SHA-256 as expected: %d; UNSAT and cake_lpr VERIFIED: %d;'
          ' unknown %d, duplicated %d, missing %s'
          % (label, len(rows), len(cnt), len(exp), len(rows) - len(hash_bad) - sum(1 for r in rows if str(r[field]) not in exp),
             len(rows) - len(verdict_bad), len(unknown), len(dups), len(missing) if complete else 'not checked'))
    if proof:
        print('%s: trimmed proofs byte-identical to the recorded ones: %d of %d (information only)'
              % (label, same_proof, len(rows)))
    for name, lst in (('unknown', unknown), ('duplicated', dups), ('CNF hash differs', hash_bad),
                      ('not UNSAT+VERIFIED', verdict_bad), ('missing', missing)):
        if lst:
            print('%s: %s: %s' % (label, name, ' '.join(sorted(lst)[:20])))
    print('%s: %s' % (label, 'MANIFEST OK' if ok else 'MANIFEST FAILED'))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()

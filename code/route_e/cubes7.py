#!/usr/bin/env python3
"""Route E: a second encoder for route D's m = 7 cubes of classes 3 and 5, and its runner (CaDiCaL --lrat ->
lrat-trim -> cake_lpr).

Written by a referee of this release after route D existed, from the note's definitions, with its own model
(model.py: words, compatibility, the class) and its own DIMACS writer and totalizer (cnf.py). It reads route D's list
of maximal valid sets, group partitions, forbidden families and cube lists as input data; check7.py checks them.

Cube (A, B, r) of class c, where the class-c maximal valid sets are partitioned into pairwise incompatible groups:
is there a pairwise compatible family of class-c sets, containing none of the forbidden families, with no member in
the groups of A, a member in every group of B, and at most r unused groups among the other ("free") groups?
Variables 1..n are x_v = [v is in the family], for the class-c sets in index order. Clauses:
  not x_u or not x_v                 for every incompatible pair u, v of class-c sets
  not x_v1 or ... or not x_vk        for every forbidden family
  not x_v                            for every v in a group of A
  OR_{v in g} x_v                    for every group g of B
  y_g <-> OR_{v in g} x_v            for every free group g (only if r < number of free groups),
  a totalizer over the y_g (both directions), and the unit clause "at least (number of free groups - r) y_g".
Every cube's CNF must be unsatisfiable. CaDiCaL writes an LRAT proof, lrat-trim trims it and cake_lpr checks it; a
cube counts as VERIFIED only if cake_lpr printed exactly the line "s VERIFIED UNSAT" (it exits 0 when it rejects).

Usage: cubes7.py run CLASS MASKS.json GROUPS.json FORBMASKS.txt CUBES.txt OUTDIR WORKERS
  CUBES.txt lines: id <tab> A (comma list) <tab> B (comma list, or '*rest*' = every group not in A) <tab> r.
  Writes OUTDIR/MANIFEST.jsonl, one JSON row per cube with the fields of route D's manifests (cube id, CNF SHA-256,
  solver and cake_lpr verdicts, proof size and SHA-256, times), so that code/checks/compare_manifest.py reads both.
  Exit status 0 only if every cube run is UNSAT and VERIFIED. The CNFs and proofs are deleted after checking.
  Tools: CADICAL, LRAT_TRIM, CAKE_LPR (on PATH, or paths in these environment variables).
"""
import sys, os, json, itertools, subprocess, time, hashlib, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import params, word, klass, compatible
from cnf import CNF, totalizer

CADICAL = os.environ.get('CADICAL', 'cadical')
LRAT_TRIM = os.environ.get('LRAT_TRIM', 'lrat-trim')
CAKE_LPR = os.environ.get('CAKE_LPR', 'cake_lpr')
m = 7; M, L = params(m)


class Inputs:
    """Route D's data for class c, read as input: the maximal valid sets, the groups and the forbidden families."""
    def __init__(self, c, masks_file, groups_file, forb_file):
        D = json.load(open(masks_file))
        Wall = [word(S, m) for S in D['masks']]
        G = json.load(open(groups_file))['groups']
        mem = sorted(v for g in G for v in g)
        # the groups must partition the class-c sets into pairwise incompatible groups (check7.py checks this too)
        assert mem == [v for v in range(len(Wall)) if klass(Wall[v]) == c], 'the groups do not partition the class'
        assert all(not compatible(Wall[u], Wall[v]) for g in G for u, v in itertools.combinations(g, 2)), \
            'a group is not pairwise incompatible'
        bymask = {D['masks'][v]: v for v in mem}
        forb = []
        for l in open(forb_file):
            t = l.split()
            assert int(t[0]) == len(t) - 1, 'malformed line in the forbidden list'
            forb.append([bymask[int(x)] for x in t[1:]])       # KeyError: a member that is not a class-c set
        self.G, self.NG, self.mem = G, len(G), mem
        self.var = {v: i+1 for i, v in enumerate(mem)}
        self.forb = forb
        self.incompat = [(u, v) for u, v in itertools.combinations(mem, 2) if not compatible(Wall[u], Wall[v])]

    def cubes(self, cubes_file):
        out = []
        for l in open(cubes_file):
            cid, a, b, r = l.rstrip('\n').split('\t')
            A = [int(x) for x in a.split(',') if x]
            B = sorted(set(range(self.NG)) - set(A)) if b == '*rest*' else [int(x) for x in b.split(',') if x]
            out.append((cid, A, B, int(r)))
        return out

    def encode(self, A, B, r):
        """The CNF of cube (A, B, r)."""
        G, var = self.G, self.var
        assert not set(A) & set(B) and set(A) | set(B) <= set(range(self.NG)) and r >= 0, 'malformed cube'
        free = sorted(set(range(self.NG)) - set(A) - set(B))
        cnf = CNF(); cnf.nv = len(self.mem)
        for u, v in self.incompat: cnf.add([-var[u], -var[v]])
        for F in self.forb: cnf.add([-var[v] for v in F])
        for g in A:
            for v in G[g]: cnf.add([-var[v]])
        for g in B: cnf.add([var[v] for v in G[g]])
        if free and r < len(free):
            used = []
            for g in free:
                y = cnf.new(); used.append(y)
                cnf.add([-y] + [var[v] for v in G[g]])
                for v in G[g]: cnf.add([y, -var[v]])
            o = totalizer(cnf, used); cnf.add([o[len(free) - r]])     # at least |free| - r free groups used
        return cnf


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for blk in iter(lambda: f.read(1 << 20), b''): h.update(blk)
    return h.hexdigest()


def has_line(text, line):
    return any(x.strip() == line for x in text.splitlines())


_IN = None; _OUT = None
def _init(c, masks_file, groups_file, forb_file, outdir):
    global _IN, _OUT
    _IN = Inputs(c, masks_file, groups_file, forb_file); _OUT = outdir


def one(cube):
    cid, A, B, r = cube
    cnf = _IN.encode(A, B, r)
    b = os.path.join(_OUT, cid); cnf.write(b + '.cnf')
    row = {'id': cid, 'A': sorted(A), 'nB': len(B), 'r': r, 'vars': cnf.nv, 'clauses': len(cnf.cl),
           'cnf_sha256': sha256(b + '.cnf')}
    t0 = time.time()
    p = subprocess.run(['nice', '-n', '15', CADICAL, '-q', '--lrat', b + '.cnf', b + '.lrat'], capture_output=True, text=True)
    t1 = time.time()
    st = 'UNSAT' if has_line(p.stdout, 's UNSATISFIABLE') else ('SAT' if has_line(p.stdout, 's SATISFIABLE') else 'ERR')
    row.update(solver=st, solve_s=round(t1 - t0, 2))
    if st == 'UNSAT':
        subprocess.run(['nice', '-n', '15', LRAT_TRIM, '-q', b + '.cnf', b + '.lrat', b + '.trim.lrat'], capture_output=True)
        os.remove(b + '.lrat')
        t2 = time.time()
        have = os.path.exists(b + '.trim.lrat')
        verdict = 'REJECTED'
        if have:
            for heap in (8000, 16000, 32000):                # a larger heap only if cake_lpr ran out of it
                q = subprocess.run(['nice', '-n', '15', CAKE_LPR, f'--CML_HEAP_SIZE={heap}', '--CML_STACK_SIZE=2000',
                                    b + '.cnf', b + '.trim.lrat'], capture_output=True, text=True)
                if 'heap space exhausted' not in q.stdout + q.stderr: break
            if has_line(q.stdout, 's VERIFIED UNSAT'): verdict = 'VERIFIED'
        t3 = time.time()
        row.update(trim_s=round(t2 - t1, 2), proof_bytes=os.path.getsize(b + '.trim.lrat') if have else 0,
                   proof_sha256=sha256(b + '.trim.lrat') if have else '', cake_s=round(t3 - t2, 2), cake=verdict)
        if have: os.remove(b + '.trim.lrat')
    else:
        if os.path.exists(b + '.lrat'): os.remove(b + '.lrat')
        row.update(cake='NA')
    os.remove(b + '.cnf')
    return row


def run(c, masks_file, groups_file, forb_file, cubes_file, outdir, workers):
    from multiprocessing import Pool
    cubes = Inputs(c, masks_file, groups_file, forb_file).cubes(cubes_file)
    os.makedirs(outdir, exist_ok=True)
    man = os.path.join(outdir, 'MANIFEST.jsonl')
    done = set()
    if os.path.exists(man):
        done = {r['id'] for r in map(json.loads, filter(str.strip, open(man))) if r.get('cake') == 'VERIFIED'}
    todo = [cb for cb in cubes if cb[0] not in done]
    random.Random(504).shuffle(todo)
    print(f'route E, class {c}: {len(cubes)} cubes, {len(done)} verified before, {len(todo)} to run, {workers} workers',
          flush=True)
    bad = 0
    with Pool(workers, initializer=_init, initargs=(c, masks_file, groups_file, forb_file, outdir)) as pool, \
            open(man, 'a') as f:
        for row in pool.imap_unordered(one, todo, chunksize=1):
            f.write(json.dumps(row) + '\n'); f.flush()
            if not (row['solver'] == 'UNSAT' and row.get('cake') == 'VERIFIED'):
                bad += 1; print('NOT VERIFIED:', json.dumps(row), flush=True)
    print(f'route E, class {c}: {len(todo) - bad} of {len(todo)} cubes UNSAT and cake_lpr VERIFIED', flush=True)
    return 0 if bad == 0 else 1


if __name__ == '__main__':
    a = sys.argv[1:]
    if len(a) == 8 and a[0] == 'run':
        sys.exit(run(int(a[1]), a[2], a[3], a[4], a[5], a[6], int(a[7])))
    sys.exit(__doc__)

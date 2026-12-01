# Independent checks of the case split: (a) the 17 orbit-0 cubes partition {0,1}^13;
# (b) skeleton count, rotation orbits (sizes, representatives) recomputed from scratch and
#     compared with enc2's numbering; (c) the case units enc2 emits for each job.
import itertools, sys, re
import os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'encoder_b'))
JOBS = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', 'pieces.txt')
lines = [l.split() for l in open(JOBS) if l.strip()]
cubes, orbit_jobs = [], []
for parts in lines:
    tag = parts[0]; args = parts[1:]
    o = int(args[args.index('--orbit') + 1])
    cube = {}
    if '--cube' in args:
        for p in args[args.index('--cube') + 1].split(','):
            s, sg = p.split(':'); cube[int(s)] = (sg == '+')
    if o == 0: cubes.append(cube)
    else:
        assert not cube; orbit_jobs.append(o)
print('jobs', len(lines), 'orbit-0 cubes', len(cubes), 'other orbits', sorted(orbit_jobs))
assert len(lines) == 23 and len(cubes) == 17 and sorted(orbit_jobs) == [1, 2, 3, 4, 5, 6], 'the case list must have orbits 1-6 and 17 orbit-0 cubes'
V = sorted(set().union(*[c.keys() for c in cubes]))
print('cube vars', len(V), V)
cover = [0] * (1 << len(V))
for bits in range(1 << len(V)):
    asg = {v: bool((bits >> i) & 1) for i, v in enumerate(V)}
    cover[bits] = sum(all(asg[v] == b for v, b in c.items()) for c in cubes)
print('min cover', min(cover), 'max cover', max(cover), '-> partition' if min(cover) == max(cover) == 1 else '-> NOT a partition')
assert min(cover) == max(cover) == 1, 'cubes do not partition'
# (b) independent skeleton enumeration: 6 cells in Z22, antipodal, cyclic gaps >= 2, alternating dirs
sk = set()
for A in itertools.combinations(range(11), 3):
    cells = sorted(list(A) + [x + 11 for x in A])
    if all((cells[(i + 1) % 6] - cells[i]) % 22 >= 2 for i in range(6)):
        for p in (1, -1):
            sk.add(frozenset((cells[i], p * (-1) ** i) for i in range(6)))
print('independent skeleton count', len(sk))
rot = lambda s, k: frozenset(((x + k) % 22, d) for x, d in s)
orbs = []
seen = set()
for s in sk:
    if s in seen: continue
    o = {rot(s, k) for k in range(22)}
    seen |= o; orbs.append(o)
print('orbits', len(orbs), 'sizes', sorted(len(o) for o in orbs))
import enc2
M = enc2.Model(5, 3)
assert {frozenset(J) for J in M.jumps} == sk, 'enc2 skeleton set differs'
idx = {frozenset(J): i for i, J in enumerate(M.jumps)}
eorbs = M.orbits()
mine = sorted(sorted(idx[s] for s in o) for o in orbs)
print('enc2 orbits match independent orbits:', mine == sorted(eorbs), '; reps', [o[0] for o in eorbs])
assert mine == sorted(eorbs) and len(sk) == 154 and sorted(len(o) for o in orbs) == [22] * 7
# all cube vars and their orbit; rep of orbit 0 must not be a cube var
print('orbit-0 rep', eorbs[0][0], 'in cube vars?', eorbs[0][0] in V)
assert eorbs[0][0] == 0 and 0 not in V
for o in range(1, 7):
    u = enc2.case_units(M, o, [])
    assert u[0] == eorbs[o][0] + 1 and sorted(-x - 1 for x in u[1:]) == sorted(s for oo in eorbs[:o] for s in oo)
print('case units for orbits 1..6 = rep_i positive + all of orbits <i negative: OK')
def cnf_name(tag, enc):
    """file name of a piece in encoder A's or B's naming (B_o0_69m.99p -> A_o0_69_m.99_p)"""
    if enc == 'B':
        return tag + '.cnf'
    body = tag[2:]
    if body.startswith('o0_'):
        body = 'o0_' + '.'.join(t[:-1] + '_' + t[-1] for t in body[3:].split('.'))
    return 'A_' + body + '.cnf'


ENC = sys.argv[3] if len(sys.argv) > 3 else 'B'
if len(sys.argv) > 2:
    # (d) the unit clauses on skeleton variables (1..154) in each CNF are exactly the case of its job:
    #     orbit i: + representative of orbit i (independent orbits, smallest index), - every skeleton of earlier
    #     orbits; orbit 0: + representative 0, and the cube literals.
    indep = sorted(sorted(idx[s] for s in o) for o in orbs)
    for parts in lines:
        tag = parts[0]; args = parts[1:]
        o = int(args[args.index('--orbit') + 1])
        want = {indep[o][0] + 1} | {-(x + 1) for oo in indep[:o] for x in oo}
        if '--cube' in args:
            for q in args[args.index('--cube') + 1].split(','):
                v, sg = q.split(':'); want.add((int(v) + 1) * (1 if sg == '+' else -1))
        got = set()
        for l in open(os.path.join(sys.argv[2], cnf_name(tag, ENC))):
            if l[0] in 'cp':
                continue
            t = l.split()
            if len(t) == 2 and abs(int(t[0])) <= 154:
                got.add(int(t[0]))
        assert got == want, 'unit clauses of %s differ from its case' % tag
    print('unit clauses of all %d CNFs = their cases: OK (encoder %s)' % (len(lines), ENC))
print('CASES OK')

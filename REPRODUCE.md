# Reproducing the computer-assisted part

The code in this repository re-checks the finite statements **D(2), …, D(7)** of the note (§3.5): for m = 2, …, 7,
no family of 10a + 1 = 2^m + 2^(m−2) + 1 distinct maximal valid sets has a cyclic realisation. Through the written
reduction in the note, which runs one way only, they give Sendov's lower bound on the second band of
n = m + 1 = 3, …, 8, that is for N = 6–8, 11–16, 21–32, 41–64, 81–128 and 161–256 points.

The rest of "Sendov's formula for 5 ≤ N ≤ 256" is not checked by this code:
- the geometric step from a planar point set to a labelling, and the first band of every n: Lean proofs by
  `dynamicwebpaige`, merged in open-math-agents
  ([#174901](https://github.com/lefttosolve2/open-math-agents/pull/174901),
  [#174897](https://github.com/lefttosolve2/open-math-agents/pull/174897));
- the upper bounds (from the constructions of Szekeres and Sendov): Lean by `graydeveloper01`, merged in
  open-math-agents ([#4746](https://github.com/lefttosolve2/open-math-agents/pull/4746));
- the written steps of the note (§3), among them the bridge from a labelling to a family of maximal valid sets with
  a linear realisation (Lemma 3, the projection lemma) and the passage from a linear to a cyclic realisation
  (Lemma 4).

This code says nothing about the second band of any n ≥ 9 (N = 321–512, 641–1,024, …). Our route to it needs D(m)
for m ≥ 8, which is open.

## Quick start

```
python3 -m pip install numpy python-sat==1.9.dev25     # python-sat is optional; this is the version tested
CADICAL=/path/to/cadical LRAT_TRIM=/path/to/lrat-trim CAKE_LPR=/path/to/cake_lpr PY=python3 ./reproduce.sh quick
# full: also every m = 7 cube, several more CPU-hours (see below)
CADICAL=/path/to/cadical LRAT_TRIM=/path/to/lrat-trim CAKE_LPR=/path/to/cake_lpr PY=python3 ./reproduce.sh full
```

`reproduce.sh` copies `code/` and `certificates/m7/` into a new work folder (the second argument, or a new temporary
folder), compiles two small C programs there, and runs everything from that copy. It prints one line per check and
ends with `REPRODUCTION OK`. A check that fails prints `FAIL: …` with the log to look at, and the script exits 1.

**Requirements.** Python ≥ 3.10 with numpy (`PY`); a C compiler (`CC`, default `cc`);
[CaDiCaL](https://github.com/arminbiere/cadical) 3.1.0 (commit e4d9bd9);
[lrat-trim](https://github.com/arminbiere/lrat-trim) 0.2.1-rc3 (commit 4231949);
[cake_lpr](https://github.com/tanyongkiam/cake_lpr) (commit 033aad5); `xz` and `tar`. Optionally
[python-sat](https://pypi.org/project/python-sat/) (`PYSAT_PY`, default `PY`), to regenerate route X's CNFs; without
it they are checked as shipped, so route X's encoder is not rerun, and the script says so in its last line. `JOBS` sets
the number of parallel processes (default 2). The largest `cake_lpr` check in `quick` needs about 12 GB of memory; the
script starts `cake_lpr` with a 16 GB heap and retries with 32 and 48 GB if the heap runs out (route E's runner: 8 GB,
then 16 and 32 GB). Tested on macOS 27 (Apple silicon) with Python 3.12.16, numpy 2.5.5 and python-sat 1.9.dev25. With
another python-sat version (a plain `pip install python-sat` gave 1.9.dev26 on 2026-12-08), route X's regenerated CNFs
may number their auxiliary variables differently; the script then says so, also in its last line (see the notes).

**cake_lpr's verdict.** `cake_lpr` exits 0 even when it rejects a proof, so every check accepts only the exact output
line `s VERIFIED UNSAT`. The scripts of routes D and E record `VERIFIED` only when that line appears.

## Two kinds of realisation

The definitions are those of the note (§3.2); [`SPEC.md`](SPEC.md) states the same model for implementers.
- A **linear realisation** of a family of maximal valid sets is a total order of its members with integer labels
  satisfying the residue condition, TB, NZ and CL. This is what `SPEC.md` calls *TB-realisable*.
- A **cyclic realisation** is a choice of residues s[p][q] ∈ S_p ∩ (S_q + M), with s[q][p] = s[p][q] + M, such that
  every triple is balanced: s[p][q], s[q][r] and s[r][p] cut the circle ℤ/L into three arcs of length at most M.

D(m) is about cyclic realisations. By the note's Lemma 4 every linear realisation yields a cyclic one, so D(m) also
rules out linear realisations, which is all that the geometric result needs. Both kinds pass to subfamilies, and a
family with either kind is pairwise compatible, because the residue sets must be non-empty.

## What is checked, case by case

| m | n | second band of n | 10a | how D(m) is checked here |
|---|---|---|---|---|
| 2 | 3 | 6–8 | 5 | brute force over all 2^10 subsets: no 6 of the 10 maximal valid sets are pairwise compatible (`code/checks/d2_bruteforce.py`) |
| 3 | 4 | 11–16 | 10 | route C: no 11 pairwise compatible maximal valid sets at all; route A: per-class caps 7 + 3 |
| 4 | 5 | 21–32 | 20 | route C: no 21 pairwise compatible sets avoid every image of 2 small forbidden families; route A: caps 9 + 11 |
| 5 | 6 | 41–64 | 40 | route C: the same with 3 families; route A: caps 11 + 26 + 3 |
| 6 | 7 | 81–128 | 80 | **route X** (leads): every pairwise compatible family with ≥ 81 members contains an image of one of 8 explicit forbidden families; second, the per-class caps 13 + 50 + 17 by routes C and A |
| 7 | 8 | 161–256 | 160 | route D: per-class caps 15 + 85 + 57 + 3, classes 3 and 5 by 3,828 and 3,300 cubes; route E: the same cubes with a second encoder, and the caps of classes 1 and 7 by its own search; route A: the caps of classes 1 and 7; route B (recorded, not re-run): classes 3 and 5 by its own cubes |

Each certified statement is about pairwise compatible families that contain no **forbidden family**. It gives D(m)
because:
1. a family with a cyclic realisation is pairwise compatible, and its subfamilies have cyclic realisations (written,
   and immediate from the definitions);
2. no forbidden family has a cyclic realisation, nor a linear one: the code checks every forbidden family with
   programs that use no SAT solver (see "Forbidden families" below);
3. the lists of maximal valid sets are complete: each list is produced by at least two programs (three for m = 3–7);
   the code checks every program's output against its recorded SHA-256 or its expected counts and classes, for every
   m ≤ 7, and compares the lists themselves at m = 6 (routes A and C) and m = 7 (routes A, D and E).

The per-class routes also use the note's assembly (Lemma 7): the classes partition the maximal valid sets, so a
realisable family with more than Σ_c K_c members has a class part with more than K_c members, and that part is
realisable by fact 1. Route X does not use it.

## The routes

The routes were written at different times by different agents. Routes C and D were written from the definitions
alone: they read some data files of the other routes as claims to check, but none of their code. Route E was written
last, from the definitions too, but by a referee of this release who had read the other routes' code.

- **Route A** (`code/route_a/`): the original per-class encoder `percert.py`. For m and class c it encodes "some ≥ k
  pairwise compatible class-c maximal valid sets contain none of the forbidden families", with its own sequential
  counter. `c/tri3.c` lists the maximal valid sets by testing every subset of ℤ/L as a bit mask, and lists every
  compatible triple with no linear realisation, by brute force over the three-point realisations. The larger
  forbidden families in `forbidden/` were found by a counterexample-guided search that is not part of this package;
  each is checked here independently. 12 CNFs: m = 3, …, 6 for every class, and m = 7 for classes 1 and 7.
- **Route B** (recorded evidence only): an earlier cube-and-conquer certification of the m = 7 caps of classes 3
  and 5. Its encoder is not part of this package, so it cannot be re-run from here.
  [`certificates/m7/route-b-class3.tsv`](certificates/m7/route-b-class3.tsv) (3,828 cubes) and
  [`route-b-class5.tsv`](certificates/m7/route-b-class5.tsv) (24,213 leaf cubes) give each cube's id, its CNF hash
  as recorded (for class 3 the record kept only the first 16 hex digits) and its verdict, `s VERIFIED UNSAT` on
  every row. Each CNF was 8 MB (class 3) or 1.8 MB (class 5); in all they came to 74 GB.
- **Route C** (`code/route_c/`): an independent re-implementation written from [`SPEC.md`](SPEC.md) alone, with its
  own literal definitions (`lib.py`), its own DIMACS writer and its own cardinality encoding. For m = 3, 4, 5 it
  encodes the whole family at once (`enc_clique.py`), excluding every rotation and reflection image of the families
  in `cores.txt`; for m = 6 it encodes each class (`m6/enc_class.py`) with route A's forbidden lists for m = 6,
  which it reads as claims and checks itself. `exhaustive.py` decides whether a family has a linear realisation, by
  a search over every order and every label in [0, 4M); `enc_real.py` gives the same decision as a CNF. Its
  satisfiable controls (`m6/controls_m6.py`: k = 13, 50, 17 at m = 6) are decoded and checked against the
  definitions.
- **Route D** (`code/route_d/`): an independent re-check of m = 7, written from the definitions alone. `labelmodel.py`
  enumerates the maximal valid sets by a pruned search; `prep.py caps17` finds the largest pairwise compatible
  families of classes 1 and 7 (15 and 3) by exhaustive clique search, with no solver. Classes 3 and 5 are split
  into cubes by `certenc.py` (see "The m = 7 covers"). `resrefute.c` decides whether a family has a cyclic
  realisation; `direct.py` decides whether it has a linear one, from the definition; `forbcert.py` writes "this
  family has a cyclic realisation" as a CNF for each forbidden family of size ≥ 4, so that `cake_lpr` also certifies
  those refutations.
- **Route E** (`code/route_e/`): a second encoder for the m = 7 cubes of classes 3 and 5. It was written after route D,
  in the first round of review before release, by a fresh Claude session acting as referee, which had read this
  package, route D's code included. It has its own model of the definitions (`model.py`: maximal valid sets as words,
  compatibility, the class, and a backtracking search for cyclic realisations), its own DIMACS writer and totalizer
  (`cnf.py`) and its own cube encoding (`cubes7.py`): where route D drops the clauses implied by a cube's unit clauses,
  route E keeps them, and it bounds the unused free groups with a totalizer that counts the used ones, where route D
  uses a sequential counter over the unused ones.
  It reads route D's list of maximal valid sets, group partitions, forbidden families and cube lists, and checks them
  with its own code (`check7.py`, which `quick`, and so also `full`, runs before route E encodes any cube; `cubes`
  mode does not run it): its own enumeration gives the same 1,366 sets with the same classes; each group
  file partitions its class into pairwise incompatible groups, and the rotation by 2 permutes the class-5 groups; the
  class-3 list is every pair of groups once, and each orbit of five-sets of class-5 groups under the rotation has a
  member that satisfies a cube; its search finds no cyclic realisation of any of the 77,320 forbidden families, and
  finds one, accepted by its literal checker, for each of the 98,360 one-member deletions of those with 4 or more
  members; its clique search gives the caps 15 and 3 of classes 1 and 7. `selftest.py` checks its totalizer by brute
  force and its search against a brute force on 4,500 random compatible families. In the review it re-certified all
  7,128 cubes (our records; the logs of that run are not included). The code here is that code, with its file paths
  turned into arguments, its checks and tests gathered into `check7.py` and `selftest.py`, a manifest for the runs,
  and a few checks added or tightened: assertions on the inputs; a membership test that always passed in the original
  (every member of a forbidden family must be one of route E's own maximal valid sets); the check that every bit mask
  lies below 2^L; the check that the class-3 list is every pair of groups; and the one-member deletions. It writes the
  same CNF files byte for byte (checked, in our records, for all 7,128 cubes).
- **Route X** (`code/route_x/`): the all-class route for m = 6. `s_cnf.py` encodes "some pairwise compatible family
  of maximal valid sets at m = 6 that contains no image of the eight families in `eight_families_m6.json` violates
  the inequality (S)" (defined below). The CNF is unsatisfiable. A written lemma, which uses compatibility only,
  shows that every pairwise compatible family satisfying (S) has at most 80 members. So every pairwise compatible
  family with at least 81 members contains an image of one of the eight families; since none of the eight, and none
  of their 312 images, has a cyclic realisation, D(6) follows without any per-class step.

### Route X's inequality (S)

Fix m, M = 2m + 1, L = 2M, and a pairwise compatible family of maximal valid sets, written as strings over F, T and
`.` as in `SPEC.md`. For a cut t ∈ ℤ/M:
- a member P with P[t] ≠ `.` has the *code* (the set of slots i ∈ {0, …, m−1} such that P has a dot in
  {t+2i+1, t+2i+2} (mod M), together with the letter P[t]); members of class c have 2·C(m, c) possible codes;
- a member P with P[t] = `.` has the *half-code* (the set of j ∈ {1, …, m−1} such that P has a dot in {t+2j, t+2j+1}
  (mod M)) and an orientation (`+` if P[t−1] = F, `−` otherwise); members of class c have C(m−1, c−1) possible
  half-codes.

For class c, let δ_c(t) be the number of class-c codes no member uses, both_c(t) the number of class-c half-codes used
with both orientations, and h_c(t) the number of class-c half-codes used at all. (S) says
Σ_c max_t (δ_c(t) − both_c(t)) ≥ 0, the sum over the odd classes c ≤ m.

The written lemma: in a pairwise compatible family, two members with no dot at t never share a code, and two members
with a dot at t never share both half-code and orientation. Counting class c at any cut then gives
n_c = 2·C(m, c) − δ_c(t) + h_c(t) + both_c(t). Choosing for each class the cut that maximises δ_c − both_c and
summing, (S) gives N ≤ 2^m + Σ_c max_t h_c(t) ≤ 2^m + Σ_c C(m−1, c−1) = 2^m + 2^(m−2). The note gives the proof
(Appendix A).

## Forbidden families: two refuters

Every forbidden family behind a certified CNF is checked here to consist of distinct, maximal valid, pairwise
compatible sets, and is shown to have no cyclic and no linear realisation by programs that use no SAT solver.

**The two searches.** `route_d/src/resrefute.c` searches exhaustively for residues x_uv ∈ S_v ∩ (S_u + M), one for each
index pair u < v, such that for every index triple u < v < w the residues x_uv, x_vw and x_uw + M cut the circle into
arcs of length at most M. Setting s[v][u] = x_uv and s[u][v] = x_uv + M, these are exactly the cyclic realisations:
the cycle w → v → u → w has the residues x_vw, x_uv and x_uw + M. So `REFUTED` means "no cyclic realisation", and by
the note's Lemma 4 also "no linear realisation". `route_c/exhaustive.py` searches every order and every label in
[0, 4M) directly against the conditions of a linear realisation, and re-checks any realisation it finds with its
literal checker. The two programs were written separately.

- **m ≤ 6** (`code/checks/refute_lists.py`): both programs on every list: route A's per-class lists (24, 220, 806
  and 4,680 families), route C's families (the 5 of `cores.txt` and the 54 and 132 images its CNFs exclude), and
  route X's 8 families with all 312 of their images. Controls: for each family of size ≥ 4, every one-member
  deletion is run through both programs; the exhaustive search finds such deletions realisable, with a witness its
  literal checker accepts, and none of them is refuted by `resrefute.c` while the exhaustive search realises it. For
  route C's cores and route X's families, which the note calls minimal, every one-member deletion must be realisable
  (`--expect-minimal`); a family of three is minimal anyway, since two compatible sets always have a realisation.
- **m = 7** (route D): `resrefute.c` finds no cyclic realisation for any of the 1,870 class-3 and 75,450 class-5
  forbidden families. In the original run, `direct.py` found no linear realisation for any family of size 3, 4 or 5,
  which is 69,100 of the 77,320. `quick` and `full` rerun 69,000 of them (every triple, and the class-5 families of
  sizes 4 and 5); the 100 class-3 families of size 5 were checked in the original run, and `quick` certifies them
  with `cake_lpr` among the 400 below. For the 16,930 families of size
  ≥ 4, `forbcert.py` writes "has a cyclic realisation" as a CNF (at least one residue for each pair; one clause for
  each unbalanced choice on a triple) and `cake_lpr` certifies it unsatisfiable: `quick` runs the 400 of class 3,
  `full` also the 16,530 of class 5. Controls: every one-member deletion of a family of size ≥ 4 has a cyclic
  realisation found by `resrefute.c` (98,360 cases); on 600 random compatible families, no family refuted by
  `resrefute.c` has a linear realisation. Route E's separately written search (`route_e/model.py`) also finds no
  cyclic realisation of any of the 77,320, and finds one, accepted by its literal checker, for each of the 98,360
  one-member deletions (`route_e/check7.py`).

## The m = 7 covers (routes D and E)

Route D partitions the class-3 and class-5 maximal valid sets into groups of pairwise incompatible sets
(`code/route_d/data/groups_c3.json`: 88 groups; `groups_c5.json`: 63 groups). The partitions were found by a SAT
search (`colour.py`), which is not trusted: the encoder re-checks that each is a partition into pairwise incompatible
groups. A pairwise compatible family has at most one member in each group. Route E encodes the same cubes, and checks
the partitions, the class-3 list and the class-5 cover again with its own code (its own canonical form for the
468,593 orbits of five-sets of groups under the rotation).
- **Class 3, cap 85.** One cube for each pair {a, b} of groups (`certificates/m7/cubes_c3.txt`, all C(88, 2) = 3,828
  pairs): no member in groups a and b, a member in each of the other 86 groups, no incompatible pair, no forbidden
  family. A realisable class-3 family with 86 or more members uses at least 86 groups. Pad its unused groups to a
  pair {a, b} and drop its members there; what is left is realisable, so it contains no forbidden family, and it
  satisfies cube {a, b}. All 3,828 cubes are unsatisfiable.
- **Class 5, cap 57.** The 63 groups are mapped onto each other by the rotation x ↦ x + 2 (order 15; checked).
  `c5cubes.py` lists 3,300 cubes that cover every set of 5 unused groups up to this rotation (`cubes_c5.txt`); the
  cover is also checked mechanically over all 7,028,847 five-sets of groups. A rotated realisable family is
  realisable, so the forbidden clauses still apply to it. All 3,300 cubes are unsatisfiable.

The covers are written arguments; see the trust base.

## What `quick` and `full` run

`quick` (measured on 2026-12-09: 874 seconds with `JOBS=1` on one core of an Apple-silicon Mac; about 12 GB of
memory at its peak):
1. the maximal valid sets for m = 2, …, 7, by two programs for each m (three for m = 3–6; route E's list for m = 7
   in step 6), each checked against `certificates/SHA256SUMS-inputs.txt` or its expected counts and classes, and
   compared with each other at m = 6 and 7; route A's forbidden triples; D(2) by brute force;
2. every CNF for m ≤ 6 regenerated by routes A, C and X and compared with
   `certificates/m3-m6/SHA256-route-*.txt` and with the shipped CNFs; route X's CNFs are compared as clause
   multisets (see the notes);
3. every forbidden family behind those CNFs checked by both searches, with the controls above; route C's
   satisfiable controls; the 80-member family at m = 6 (class profile 13 / 50 / 17) with a linear realisation, every
   condition checked literally; route X's two satisfiable controls (no forbidden families; and the bound moved by
   one), models checked clause by clause;
4. 26 CNFs solved by CaDiCaL with an LRAT proof, trimmed by lrat-trim and checked by `cake_lpr`: route A 12, route C
   13, route X 1;
5. m = 7, route D: classes 1 and 7; the inputs of route D; the searches and controls above; both cube lists
   regenerated and the class-5 cover checked; the 400 class-3 forbidden-set certificates; a sample of 40 class-3
   cubes and 10 class-5 cubes, each CNF compared with the SHA-256 in `certificates/m7/expected-cubes-c*.tsv`, then
   solved, trimmed and checked;
6. m = 7, route E: its self-tests; its checks of route D's inputs, with the control above; the same 40 + 10 cubes
   encoded by route E, each CNF compared with the SHA-256 in `certificates/m7/expected-route-e-cubes-c*.tsv`, then
   solved, trimmed and checked.

`full` runs `quick`, then every m = 7 cube (3,828 + 3,300) with each of routes D and E, and route D's 16,530 class-5
forbidden-set certificates, then an audit: every cube of each route and every forbidden family of size ≥ 4 exactly
once, each CNF with its expected SHA-256, each `s VERIFIED UNSAT`. Route D's original run took 1,238 seconds for
class 3, 29,482 for class 5 and 2,445 for the class-5 forbidden sets, summed over the runs (about 9 hours). A rerun
on 2026-12-08, in four shards on one Apple-silicon Mac, took about 5.8 core-hours in all, `quick` included, and ended
`FULL AUDIT OK`. Route E's full run (2026-12-08 and 2026-12-09, two shards on the same Mac, `M7_ROUTES=E`) spent
189 seconds on solving, trimming and checking for class 3 and 10,930 for class 5, summed over the cubes; its two
shards took about 3.2 core-hours in all (2.8 CPU-hours) and ended `FULL AUDIT OK`. `M7_ROUTES=D` or `M7_ROUTES=E`
restricts the m = 7 runs of `full`, `cubes` and `audit` to one route; `quick` always runs both. To split the runs
over machines or processes, run `SHARD=i/k ./reproduce.sh cubes WORKDIR_i` for i = 1, …, k (when route D is among
`M7_ROUTES`, shard 1 also runs its 400 class-3 forbidden-set certificates, which the audit counts; any one shard may
be run as `full` instead, to include all of `quick`), then `./reproduce.sh audit WORKDIR_1 … WORKDIR_k`, with the same
`M7_ROUTES` throughout. In these three modes the work folders' full paths (for a relative path, the current folder's
path too) must not contain spaces or the characters `*`, `?` and `[`; the script refuses them before doing any work.

## Trust base

**Machine-checked.** For each CNF named here, `cake_lpr`, a proof checker verified in the CakeML/HOL4 project, printed
`s VERIFIED UNSAT` on an LRAT proof of that exact CNF, identified by its SHA-256.

**Trusted, and how each is cross-checked.**
- *The CNF encoders.* They are unverified Python, written by AI agents. For 3 ≤ m ≤ 6 each statement is encoded by at
  least two independently written encoders, all included: m = 3, 4, 5 by routes A and C (different statement forms);
  m = 6 by routes X, C and A. At m = 7, classes 3 and 5 are encoded by routes D and E, both included, on route D's
  case split and forbidden lists (route E checks them with its own code; it was written after route D, by an author
  who had read it, so the two are separately written but not blind to each other); route B's verdicts are recorded
  evidence, its encoder is not here. Classes 1 and 7 are encoded by route A, with exhaustive clique searches by
  routes D and E as further checks. Route X's encoder builds part of its CNF with python-sat's
  `ITotalizer` and `CardEnc.atleast` (totalizer encoding), so those two library encoders, in the tested version
  1.9.dev25, are part of its trusted base. The satisfiable controls show the encodings are not vacuous.
- *The lists of maximal valid sets and their classes.* Each list is produced by at least two programs (three for
  m = 3–7); the script checks their counts and classes for every m ≤ 7 and compares the lists themselves at m = 6
  and 7.
- *The forbidden families.* Solver-free searches: for m ≤ 6, both searches on every family; for m = 7, route D's
  cyclic search and route E's separately written cyclic search on every family, so that every family has two
  refutations of cyclic realisations, plus route D's linear search on every triple and on the class-5 families of
  sizes 4 and 5. In addition, for m = 7, `cake_lpr` certificates (from a SAT solver) on every family of size ≥ 4.
- *D(2).* The note's short argument (§4.3); `code/checks/d2_bruteforce.py` also checks, over all 2^10 subsets of the
  10 maximal valid sets at m = 2, that no 6 are pairwise compatible.
- *The written steps.* The facts about subfamilies and compatibility, Lemma 4 (linear to cyclic), the assembly
  (Lemma 7), the two m = 7 covers (the class-5 one also checked mechanically, by routes D and E separately), and
  route X's lemma. None has been checked by a human; all were checked only by AI referees. The assembly, the covers
  and the passage from the caps to D(7) were accepted by fresh referees from two model families other than the one
  that wrote them (OpenAI Codex and Google Gemini), after presentation fixes, and the arguments of routes B and D
  (route E uses route D's covers) were also checked by fresh Claude referees. Route X's counting identity and
  its consequence were accepted by fresh Codex and Gemini referees; a Codex referee checked the two injectivity facts
  it uses, all 33,745 clauses of route X's CNF, and the eight families with its own code. The assembly at m = 6 is
  the m = 7 argument without the cubes, but at m = 6, before the review of this release, it was checked only by Claude
  referees, which is why route X leads for m = 6. AI refereeing is a check, not a guarantee.
- *The scripts that run the checks and compare their results*: `reproduce.sh`, `code/checks/compare_manifest.py`,
  `cnf_same.py`, `refute_lists.py` and `code/route_d/src/audit.py`. They are unverified glue and decide whether
  `REPRODUCTION OK` is printed; they are short, so read them.

**Not trusted.** CaDiCaL, lrat-trim, python-sat apart from the two encoders above, the searches that found the
forbidden families, the group colourings and the cube generators. Their outputs are re-checked: proofs by `cake_lpr`,
families by the refuters, partitions by both m = 7 encoders, covers by the arguments above and two separately written
class-5 coverage checks.

## What ships and what is regenerated

| item | size | here |
|---|---|---|
| CNFs for m ≤ 6 (routes A, C, X), and route A's two m = 7 caps (classes 1 and 7) | 0.7 MB as xz | `certificates/m3-m6/cnf-route-*.tar.xz`, with SHA-256 lists |
| LRAT proofs for m ≤ 6 | up to 233 MB each after trimming | regenerated by `quick` and deleted after checking (`KEEP_PROOFS=1` keeps them) |
| m = 7 cube CNFs of route D | about 70 KB (class 3) to 1 MB (class 5) each | regenerated one at a time; expected SHA-256 in `certificates/m7/expected-cubes-c*.tsv` |
| m = 7 LRAT proofs of route D | 405.6 MB (class 3) and 49.1 GB (class 5) in all | regenerated by `full` and deleted after checking |
| m = 7 cube CNFs of route E | about 105 KB (class 3) to 1.8 MB (class 5) each | regenerated one at a time; expected SHA-256 in `certificates/m7/expected-route-e-cubes-c*.tsv` |
| m = 7 LRAT proofs of route E | 423.6 MB (class 3) and 44.7 GB (class 5) in all | regenerated by `full` and deleted after checking |
| route B | 74 GB of CNFs, 496 GB of proofs | not shipped; the derived tables only |

A solver need not find the same proof twice. What is checked is that `cake_lpr` accepts a proof for each CNF with
the expected hash. With the pinned versions CaDiCaL is deterministic, so the m = 7 proofs usually come out
byte-identical to the recorded ones, and the script reports how many did, for information only.

## Notes
- **Route X's clause order.** `s_cnf.py` emits the forbidden-image clauses in Python set order, which changes from
  run to run. The certified CNF is shipped as it was certified (SHA-256 in `SHA256-route-x.txt`), and the regenerated
  CNFs are compared with it as clause multisets (`code/checks/cnf_same.py`). Route X's encoder uses python-sat's
  totalizer; a python-sat version other than the one tested may number its auxiliary variables differently, and then
  the script prints a note instead of a match, and says so again in its last line. The certified CNF is then still the
  shipped one, with its listed SHA-256, but that run does not show that the encoder writes it.
- **Python.** The scripts import their neighbours, so they are run from their own folders in the work copy, not
  with `-I`. Route A needs no python-sat: its `discmodel.py` imports it only inside the exploratory clique search,
  which `reproduce.sh` does not run.
- **Shipped inputs.** `code/route_a/data/` holds route A's vertex lists and forbidden triples (regenerated by
  `quick` and compared), `code/route_c/m6/inputs/` route A's lists for m = 6 and the 80-member family, which route C
  reads as claims, and `code/route_d/data/` route D's inputs: its list of maximal valid sets as bit masks, the group
  partitions and the forbidden families as bit masks. Route E reads the same files and route D's cube lists in
  `certificates/m7/`, and checks them itself (`route_e/check7.py`).
- **Not run by `reproduce.sh`.** `route_d/src/colour.py` (it found the group partitions; its output is re-checked)
  and `route_d/src/hygiene.py satcontrol`. They use an in-process SAT solver and are not needed for any certificate.

## Layout

| path | contents |
|---|---|
| `SPEC.md` | the specification of the finite model that route C was written from |
| `reproduce.sh` | the reproduction script |
| `code/route_a/` | route A: `c/tri3.c`, `percert.py`, `discmodel.py`; `data/` vertex lists and triples; `forbidden/` the larger forbidden families |
| `code/route_c/` | route C: definitions, enumeration, exhaustive search, encoders, `cores.txt`; `m6/` for m = 6 |
| `code/route_d/` | route D: `src/` the programs; `data/` its inputs |
| `code/route_e/` | route E: `model.py`, `cnf.py`, the cube encoder and runner `cubes7.py`, the input checks `check7.py`, `selftest.py` |
| `code/route_x/` | route X: `s_cnf.py`, its library `c3lib.py`, the eight families |
| `code/checks/` | written for this package: the two-refuter driver, the manifest and CNF comparisons, D(2) |
| `certificates/SHA256SUMS-inputs.txt` | SHA-256 of every input and of every intermediate file `quick` regenerates |
| `certificates/m3-m6/` | the CNFs for m ≤ 6, and route A's two m = 7 caps, as xz tarballs; their SHA-256 lists; the results as recorded |
| `certificates/m7/` | the cube lists; expected CNF hashes and recorded results of route D's cubes and forbidden-set certificates, and of route E's cubes; route B's derived tables |

## How this code was made

The code was written by AI agents (Claude Code) in a pipeline directed by Jon Radoff. Routes C and D were each
written by an agent that saw the definitions and, as claims to check, some of the other routes' data files, but none
of their code. Route E was written by a fresh Claude session while it refereed this release: from the definitions,
after reading the package, the other routes' code included, and taking route D's data files as input to check. The
files were copied into this repository with local paths and internal names removed; their behaviour is unchanged
(`quick` regenerates every recorded CNF and list byte for byte, or, for route X, clause for clause; route E's changes
are listed under "The routes", and route A's `discmodel.py` now imports python-sat only where it uses it). No human
has reviewed the code.

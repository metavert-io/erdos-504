# Datasets

Five sets of finite objects from this work: the largest labellings we know for m = 4, 5, 6, a "zoo" of
counterexamples to candidate statements, a large test set of valid labellings (the "gauntlet"), four families at
m = 10 that refute a candidate statement, and families that break proposed per-pair local rules. They are
offered as test data: anyone working on D(m) for m ≥ 8 (which would settle what is still open in Erdős Problem #504:
Sendov's lower bound on part of the second band of every n ≥ 9, starting at N = 321) can run a candidate statement
against them before trying to prove it.

Everything is plain JSON and TSV. [`check_data.py`](check_data.py) re-checks, with the Python standard library only,
the properties that each section below says it re-checks; the others rest on checks recorded when the data were made,
and each section says which those are:

```
python3 -I data/check_data.py            # every set; about 15 seconds with Python 3.15, longer with older versions
python3 -I data/check_data.py --quick    # skips the per-triple checks of the 4,738 gauntlet labellings
```

It ends with `DATA OK`, or exits with status 1 after listing what failed. [`SHA256SUMS`](SHA256SUMS) lists the SHA-256 of
every file in this folder.

**What these data are, and are not.** They are labellings and families in the combinatorial model below, found by
computer search and checked by computer. A labelling need not come from any actual set of points in the plane. The
data prove nothing about D(m) for m ≥ 8: a counterexample here kills a candidate statement, and a labelling here
shows that a configuration of the model exists, nothing more.

## The model, in brief

The note gives the full definitions and the proofs; this is what is needed to read the files.

Fix m ≥ 2 and put M = 2m + 1 and L = 2M.

**Labellings.** N points 0, 1, …, N − 1 (bottom to top) and an integer label a(i, j) for each pair i < j. The label
a(i, j) is an *F-label* of the upper point j and a *T-label* of the lower point i. For all i < j < k:
- (TB) min(a(i, j), a(j, k)) ≤ a(i, k) ≤ max(a(i, j), a(j, k));
- (NZ) |a(i, j) − a(j, k)| ≥ 2;
- (CL) two labels of one point of the same type differ by at most M − 2, and of different types by at most M.

This is the *local-window* form. In the *global-window* form every label lies in [0, M − 1], TB and NZ hold, and (WA)
no point has two labels of the same type equal to 0 and M − 1. A global-window labelling satisfies CL; conversely,
a normalisation lemma in our records (stated in the note, §3.1, but not proved there) puts every local-window
labelling in global-window form by re-ordering the points along a cut and reducing the labels. The labelling model
with conditions TB, NZ and WA is due to `dynamicwebpaige` (see the note's credits; their
first-band proof is [open-math-agents pull request #159027](https://github.com/lefttosolve2/open-math-agents/pull/159027)).

**Patterns.** A pattern is a word P of length L over the letters `F`, `T` and `.`, read cyclically on Z/L, with
P[x + M] = swap(P[x]) (swap exchanges F and T and fixes `.`). It is *valid* if no two of its F-positions differ by
M − 1, M or M + 1 (mod L), and *maximal* if no further position can be made an F. In a maximal pattern every `.`
sits between two letters of opposite types. The *class* of a pattern is half the number of letter changes around the
circle (dots ignored); it is odd. Two patterns P, Q are *compatible* if P[x] = F and Q[x] = T for some x. The set of
F-positions of a pattern is what the note calls a valid set S ⊂ Z/L (its T-positions are S + M). This is
Noah Puckett's one-dimensional model ([`NoahPuckett-IO/blumenthal-angles`](https://github.com/NoahPuckett-IO/blumenthal-angles)) on the grid (2m + 1, 2).

**From labellings to patterns.** Give point p the F-positions a(i, p) mod L for i < p and a(p, k) + M mod L for
k > p. This set is valid; extending each point's set to a maximal pattern gives N distinct, pairwise compatible
maximal patterns, and the labelling with its order of the points is a *linear realisation* of that family (the
note's projection lemma, Lemma 3).

**Cyclic realisations.** A *cyclic realisation* of a family picks, for each ordered pair of members P, Q, a residue
s(P, Q) with P[s] = F and Q[s] = T and s(Q, P) = s(P, Q) + M, such that for any three members the residues
s(P, Q), s(Q, R), s(R, P) cut the circle Z/L into three arcs, each of length at most M. Every linear realisation
yields a cyclic one (the note's Lemma 4), so a family with no cyclic realisation has no linear realisation either.
[`STOPS.md`](../STOPS.md) calls patterns *words* and a family with a cyclic realisation *TB-cyc*. Pairwise
compatibility alone is not enough: the m = 10 families below are compatible and have no realisation.

**D(m)**, as the note states it: no family of 5·2^(m−2) + 1 distinct maximal valid sets (patterns) has a cyclic
realisation. Then no labelling has more than 2^m + 2^(m−2) = 5·2^(m−2) points; a planar set of N points in which
every angle is less than (1 − 1/(m+1))π gives a labelling on N points, so D(m) implies that every 5·2^(m−2) + 1
points in the plane span an angle of at least (1 − 1/(m+1))π. The reduction runs one way only: proving D(m) for
every m ≥ 8 would settle the rest of Problem #504, and no converse is proved.

**Events and half-times** (used by the zoo's statistics). In global-window form, the pair i < j with label v gives
the upper point j an F-event at time v and a T-event at v + M, and the lower point i a T-event at v and an F-event at
v + M (times in Z/L). A point's events, written as a word over F, T and `.`, are the word form of its projected valid
set (not necessarily maximal); its class is the class of that word. Half-times are t ∈ Z/M. For a time t:
- S_t^+ is the set of points with an F-event at t − 1 and a T-event at t + 1, S_t^− those with a T-event at t − 1 and an
  F-event at t + 1, and Tight(t) = S_t^+ ∪ S_t^−. Half-time t is *one-sided* if S_t^+ or S_t^− is empty;
- e_t is the number of pairs whose label is ≡ t (mod M), and busy_t the number of points with an event at t;
- κ_p(x) is the type of p's last event at or before time x. The cube word of p at t is (κ_p(t+1), κ_p(t+3), …,
  κ_p(t+2m−1)) and its outer word is (κ_p(t+4), κ_p(t+6), …, κ_p(t+2m−2)). H_t is the set of cube words used by no
  point outside Tight(t); A_t^± is the set of outer words of S_t^±; C_t = A_t^+ ∩ A_t^−; U_t is the set of outer
  words used by neither. The counting identity N − 5·2^(m−2) = |C_t| − |U_t| − |H_t| holds at every t
  (check_data.py checks it on every zoo file).

## 1. Extremal labellings, m = 4, 5, 6 (`extremal/`)

**What.** For each m = 4, 5, 6, a family of 5·2^(m−2) maximal patterns (20, 40 and 80) together with a labelling
that realises it (a linear realisation). So the bound of D(m) is attained for these m. The class profiles are (class: count)
1: 9, 3: 11 for m = 4; 1: 11, 3: 26, 5: 3 for m = 5; and 1: 13, 3: 50, 5: 17 for m = 6. In each, the number of
class-c members is 2·C(m, c) + C(m − 1, c − 1); the note discusses these per-class counts and their history.

**Format.** One JSON object per file:
- `m`, `M`;
- `family`: the N patterns, indexed by point id;
- `classes`: the class of each pattern; `profile`: the count of each class;
- `order_bottom_to_top`: the point ids from bottom to top;
- `labels`: `"p,q"` → integer label of the pair of point ids p and q. The labels are in local-window form
  (unreduced integers; CL holds). If p is below q in the order, the label is a(position of p, position of q);
- `verify_failures`: the list of failed checks when the file was made (empty).

**How it was made.** By computer search: a SAT solver proposed pairwise compatible families of maximal patterns of
size 5·2^(m−2), avoiding small sub-families already known to have no realisation, until a second SAT encoding of TB,
NZ and CL found a labelling realising one of them.

**What check_data.py re-checks.** The family (valid, maximal, distinct and pairwise compatible patterns), the classes
and the profile, and the labelling (TB, NZ and CL, and that every label lies in the projected patterns).

**Load.**

```python
import json
d = json.load(open("data/extremal/extremal_m6_80.json"))
M, L = d["M"], 2 * d["M"]
order = d["order_bottom_to_top"]
pos = {p: i for i, p in enumerate(order)}
a = {}                                         # a[(i, j)], i < j, positions counted from the bottom
for key, v in d["labels"].items():
    p, q = map(int, key.split(","))
    a[tuple(sorted((pos[p], pos[q])))] = v
fam = [d["family"][p] for p in order]          # the pattern of the point at each position
# each label is an F-position of the upper point and a T-position of the lower one
assert all(fam[j][v % L] == "F" and fam[i][v % L] == "T" for (i, j), v in a.items())
```

**Files.**

| file | bytes | SHA-256 |
|---|---|---|
| `extremal/extremal_m4_20.json` | 3,510 | `4dbbe84fdae3aa4782c8e92a54f4b8bd90cb9f231b8d50a2d0f5b467bff1e7b1` |
| `extremal/extremal_m5_40.json` | 13,032 | `bc33218cf6e702aab21fba8108d42cb025c9a8995e144261ca110284ccc5942d` |
| `extremal/extremal_m6_80.json` | 50,213 | `2e9ddf7b49360a7fb3b68ff92d1fffd9b12f0fbb68d23f47af1825fdef345761` |

## 2. Counterexample zoo (`zoo/`)

**What.** 72 labellings in global-window form. 54 of them are counterexamples to one or more of the ten candidate
statements below, each of which was proposed at some point as a step towards D(m) and is false. The other 18 are
references and controls: the extremal labellings of §1 in this format, extremal-size labellings for m = 7 (N = 160)
and m = 8 (N = 320) made by doubling, nine realisations of maximum families at m = 4, three positive controls (a
statement holds on them while a weaker variant fails), and one counterexample to a halving statement that is not in
the table below (`noflex_M9_N19.json`).

| statement | claim (each is false) | files |
|---|---|---|
| C18 | some half-time is one-sided | 13 |
| H | if N > 2^m, some half-time is one-sided | 4 |
| C21c | some half-time t has, for every odd c, at most C(m − 1, c − 1) points of class c in Tight(t) | 3 |
| C24 | some busiest half-time t (busy_t maximal) has \|Tight(t)\| ≤ 2^(m−2) | 10 |
| MAXCROSS | some half-time t with e_t maximal has \|Tight(t)\| ≤ 2^(m−2) | 11 |
| W5 | some window of 5 consecutive half-times contains no 6 points that pairwise cross inside it (their labels mod M lie in the window) | 9 |
| ZF | some time t ∈ Z/L has no zigzag centre: no point with an F-event at t − 2, a T-event at t and an F-event at t + 2 | 5 |
| MATCH | at every t, C_t has a matching into U_t ∪ H_t, where u ∈ C_t may be matched to v ∈ U_t at Hamming distance 1, or to w ∈ H_t with u_j ∈ {w_(j+1), w_(j+2)} for every j < m − 2 | 6 |
| C5 | for some t, splitting the points by their type on the domino {t, t + 1} gives two parts that can each be re-timed, monotonically and antipodally, to half-period at most M − 2 | 3 |
| RSS | some s ∈ Z/L minimising \|S_s^−\| has a clean end (s − 1, lo) or (s, hi); (t, lo) is clean if no two points of Turn_t cross at half-time t − 2, (t, hi) if none cross at t + 3, where Turn_t is the set of points with a T-event in {t − 1, t} and an F-event in {t + 1, t + 2} | 2 |

File names carry the working label of the statement each file was first found for; `refutes` lists the statements
re-checked on that file (a file may refute others too).

**Format** (`"format": "fz-cfg-1"`). One JSON object per file:
- `M`, `N`, `m`;
- `name`: the file name without `.json`;
- `b`: `"i,j"` → the label a(i, j) ∈ [0, M − 1] for 0 ≤ i < j < N (global-window form);
- `perm`: for each point, its index in the labelling the file was copied from (not needed to use the data);
- `stats`: computed from `b` with the definitions above, for t = 0, …, M − 1: `classes` (class profile), `tight`
  (\|Tight(t)\|), `min_tight`, `splus_sminus` ((\|S_t^+\|, \|S_t^−\|)), `e` (e_t), `busy` (busy_t), `busiest` and
  `max_cross` (the half-times where busy_t, resp. e_t, is largest), `CUH` ((\|C_t\|, \|U_t\|, \|H_t\|));
- `refutes` and `refutation_checks`: the statements found false on this labelling;
- in the five `extremal_*` files, `source_point_ids` and `perm_note`: for m = 4, 5, 6 they link each point to its
  point id in the files of §1 (point k is `source_point_ids[perm[k]]`). These three copies list the points in the
  opposite order, so each label is the §1 label plus M, mod L; check_data.py checks this link.

[`zoo/INDEX.tsv`](zoo/INDEX.tsv) has one row per file: `file`, `M`, `N`, `m`, `classes`, `min_tight`, `refutes`,
`sha256`.

**How it was made.** The configurations were found by SAT searches aimed at one candidate statement each, by random
sampling, by shrinking larger counterexamples point by point, and (for the references) from the extremal labellings
and their doublings. Each was copied into one canonical form (points bottom to top just before time 0, labels in
[0, M − 1]), checked by three separately written checkers of the model, and every statement listed in `refutes` was
evaluated again on the stored copy. check_data.py re-checks the labelling and all the statistics, and re-decides
C18, H, C21c, C24, MAXCROSS, W5 and ZF from the definitions above (55 of the 66 listed refutations). The MATCH, C5 and
RSS refutations rest on the checks made when the zoo was built.

**Load.**

```python
import json
d = json.load(open("data/zoo/C24cex_M9_N13.json"))
M, N = d["M"], d["N"]
a = {tuple(map(int, k.split(","))): v for k, v in d["b"].items()}     # a[(i, j)], i < j, in [0, M-1]
B = 2 ** (d["m"] - 2)
busiest = d["stats"]["busiest"]
print([d["stats"]["tight"][t] for t in busiest], "all >", B)           # so C24 fails here
```

**Size.** 72 JSON files and INDEX.tsv, 973,183 bytes in all. SHA-256 of `zoo/INDEX.tsv` (which lists the SHA-256
of every zoo file): `0db7baa55e02e4c42f615b76e52fc9cb75f4edffa5b7b202c181fd44ebac3764`.

## 3. The gauntlet (`gauntlet.zip`)

**What.** 4,738 distinct labellings in global-window form, each a linear realisation of its projected family:

| m | M | labellings | N from | N to |
|---|---|---|---|---|
| 3 | 7 | 308 | 6 | 10 |
| 4 | 9 | 685 | 7 | 20 |
| 5 | 11 | 195 | 11 | 40 |
| 6 | 13 | 3,490 | 18 | 80 |
| 7 | 15 | 35 | 42 | 160 |
| 8 | 17 | 15 | 26 | 320 |
| 9 | 19 | 10 | 114 | 114 |
| all | | 4,738 | | |

A statement that is true for every labelling must hold on all of them, so they are a quick first test for any
candidate. Every zoo labelling is also in the gauntlet.

**Format.** The zip holds `gauntlet/MANIFEST.tsv` (columns `id`, `M`, `N`, `m`, `sha256` of the file) and
`gauntlet/cfg/<id>.json`, one file per labelling, in the zoo's format with only the keys `format`, `M`, `N`, `m`,
`b` and `perm`. The ids encode M and N (`g01121_M17_N319`); some numbers are unused.

**How it was made.** Collected while testing candidate statements about the general case: random labellings, SAT
searches for labellings that break a candidate statement, lifts and doublings of smaller labellings, and labellings
computed from explicit planar point sets. Each was checked by at least two separately written checkers when it was
added, and check_data.py checks TB, NZ, the range [0, M − 1] and WA on every one.

**Load** (no need to unzip):

```python
import json, zipfile
z = zipfile.ZipFile("data/gauntlet.zip")
rows = [line.split("\t") for line in z.read("gauntlet/MANIFEST.tsv").decode().splitlines()[1:]]
for gid, M, N, m, sha in rows:
    d = json.loads(z.read(f"gauntlet/cfg/{gid}.json"))
    a = {tuple(map(int, k.split(","))): v for k, v in d["b"].items()}
    # ... test a candidate statement on (int(M), int(N), a)
```

**Size.** 17,950,883 bytes zipped (70,239,620 bytes unzipped). SHA-256 of `gauntlet.zip`:
`612b5dd8bc23c804e9ce41ea7fa3dfb0ee89d0055e271a3abc47fd51d14f9ec4`.

## 4. Four A-free families at m = 10 (`m10/`)

**What.** Four pairwise compatible families of 277 maximal class-3 patterns at m = 10 (M = 21, L = 42). They refute a
candidate statement we called TURAN-A(m): *every pairwise compatible family of class-3 patterns that is A-free has at
most cap_3(m) = 2·C(m, 3) + C(m − 1, 2) members*. Here cap_3(10) = 276. They do not contradict the class-3 bound of
the model, because they have no realisation.

*A-free* means that the family contains no image, under rotation and reflection of Z/L, of an iterated inert padding
of any family A_k (k ≥ 4). The family A_k lives at M = 2k + 1 and is given by the sets of dot positions in Z/M of its
members (each pattern written with F at its smallest non-dot position ≥ 0): U = {0, 2, 4}; A_x = {0, 3, x} for
x = 6, 8, …, 2k − 2; B_y = {1, y, 2k − 1} for y = 4, 6, …, 2k − 4; V = {1, 2k − 2, 2k}; D_z = {3, z, 2k − 1} for
z = 5, 7, …, 2k − 3. It has 3k − 7 members and no cyclic realisation. An *inert padding* of a family at a position τ
inserts two equal letters X before position τ and two letters swap(X) before τ + M in every member, where X is the
same letter for all members (the letter at τ − 1, or at τ if τ − 1 is a dot); it moves the family from M to M + 2
and keeps it realisable or not.

**Files and format.**
- `turanA_m10_counterexample_277.json` (the first family) and `afree277_window_p14s.json`, `afree277_window_p32s.json`,
  `afree277_window_p41s.json`: keys `m`, `family` (277 patterns), and `window`, `lb`, `size`, `A_free`, the parameters
  of the SAT search that found them. With `window` = (k_0, k_1) and `lb` = (l_0, l_1), the search asked for
  l_t ≤ δ(t) ≤ k_t at the cuts t = 0, 1, where δ(t) is the number of codes (see §5) taken by no member; `size` and
  `A_free` say that the size constraint (at least cap_3(m) + 1 members) and the A-freeness constraint were on. Up to rotation and reflection there are
  only two families: p14s is a reflection and rotation of the first family, and p41s one of p32s (check_data.py
  finds the maps).
- `check_m10_p50s.json`: an independent check of the first family, by a program written separately from the search
  that found it. `source_sha256` is the SHA-256 of `turanA_m10_counterexample_277.json`. It records the size and
  distinctness (`count`), validity, pairwise compatibility, A-freeness against every padded image of A_4, …, A_10
  (`A_free`), and, under `TB`, a refutation of every cyclic realisation by triangle propagation in 52 steps (`chain`, with
  its convention in `chain_convention`) and a minimal core of 18 members with no realisation (`core`).
- `core_anatomy.json`: six minimal sub-families of the first family with no realisation (14 to 25 members each),
  with the "primitive" form of each after removing common inert paddings (two of them live at m = 9).

**The refutation.** Each step of `chain` takes a triangle of members and shrinks the set of possible residues of one
of its pairs to those that can still complete the triangle (cyclic realisations, as defined above). check_data.py
replays the 52 steps from the patterns and finds the last pair's set empty. So the first family has no cyclic
realisation, hence no linear one, and neither has p14s (rotation and reflection preserve realisability). For p32s
and p41s the data here do not include a refutation.

**How it was made.** A SAT search for pairwise compatible, A-free families of 277 maximal class-3 patterns at m = 10,
with the constraints on empty codes described by `window` and `lb`.

**What check_data.py re-checks, and how sure we are.** check_data.py re-checks the size, distinctness, validity,
maximality, class and pairwise compatibility of all four families, the rotation and reflection maps between them,
and the refutation chain of the first family; for `core_anatomy.json` it checks that each core is a sub-family of the
first family, with the stated size. It does not re-check A-freeness: the search that found the families enforced it,
and a second, separately written program checked it for the first family (`check_m10_p50s.json`); both programs
were written by the same AI model family (Claude). Nor does it re-check that the cores have no realisation or that
they are minimal. The refutation of TURAN-A therefore rests on the checks of one AI model family; it is offered as
test data, not as a refereed result.

**Load.**

```python
import json
fam = json.load(open("data/m10/turanA_m10_counterexample_277.json"))["family"]
M = len(fam[0]) // 2                                   # 21
assert len(fam) == 277
assert all(any(p[x] == "F" and q[x] == "T" for x in range(2 * M)) for p in fam for q in fam if p != q)
```

**Files.**

| file | bytes | SHA-256 |
|---|---|---|
| `m10/afree277_window_p14s.json` | 12,825 | `2bbee9e5f8c9f5c0fe3f997cc9f8fd057749b0df2c553e9c52c56012f41e03ae` |
| `m10/afree277_window_p32s.json` | 12,825 | `d2e62a8d542e39fa494ec4b2a260fe244168ac0320b711e07d1ad072d5463ef1` |
| `m10/afree277_window_p41s.json` | 12,825 | `5efb6b8eb13efdeaf61839fc7d4fc7dfdd1300b00c370044fed6668468804cef` |
| `m10/check_m10_p50s.json` | 15,111 | `9511af8aec688d849318a0dfe7a8b8fe9239aae36dff5d85370b8b9b9451f048` |
| `m10/core_anatomy.json` | 11,326 | `287348f00904dead04e108034a626fa551f1ee75b3d168efd6104afd0237ccc3` |
| `m10/turanA_m10_counterexample_277.json` | 12,825 | `7c6aa517c1eef7c2a01faa8a6302504d8f86500267e21ea4419a9cb9609ba7e6` |

## 5. Local-rule counterexamples (`local_rules/`)

**What.** Families of maximal patterns that break proposed per-pair local rules: rules that would assign to each
"doubled" pair of members an empty code nearby, from which the class caps would follow by counting. Each file shows
one rule failing on a family that has a realisation (or, for `integrality_gap_witness_m5.json`, an obstruction to a
fractional version of such a rule). They are controls for anyone trying a local argument for the per-class caps.

Codes are written as their slots followed by a letter: `024F` is the code with slots {0, 2, 4} and letter F. (At a
cut t the slots are {t + 2i + 1, t + 2i + 2}, i = 0, …, m − 1, read mod M; a member with no dot at t has as its code
the set of slots holding its dots together with its letter at t.)

| file | content |
|---|---|
| `cex_NARROW_m6_realised.json`, `cex_DcL_m6_realised.json`, `cex_Dc_m6_realised.json` | class-3 families at m = 6 that violate the rules NARROW, DcL and Dc: two doubled pairs whose certificates share their only empty code. Keys `family`, `sigma` |
| `shape_DS_m6_{1_3,1_4,1_5,2_4}_TBSAT.json` | class-3 families at m = 6 that violate the straddle rule DS, one per shape; `tag` gives m, the shape, the rule, the two pairs' slot sets κ(p), κ(q), the number of forced codes and the pool size. Keys `family`, `tag`. These were found realisable by a SAT search; no realisation is stored |
| `parhall_witness_m7.json` | three class-3 families at m = 7 in which the parallel pairs cannot be matched injectively into their own rescue sets of codes (`R1`, `R2`, and their common code `meet`). Keys also `family`, `sigma`, `check_sigma`, `combo`, `delta0`, `both0` |
| `exact_local_tb_m6.json` | a class-3 family at m = 6 where the local exact-pair injection fails; `triangle`, `exact_kappas`, `holes` (the empty codes). Keys also `family`, `sigma`, `check_sigma` |
| `integrality_gap_witness_m5.json` | three class-3 families at m = 5, keyed by pairs of empty codes: a fractional packing of robust certificates reaches 3/2, but no single empty code suffices. Keys `family`, `sigma`, `check_sigma`, `empty_codes` |
| `dginfl_counterex_m8c5.json` | a class-5 family at m = 8 in which every code of an inflated local region around the two members `p`, `q` is occupied (`sv`, `A`, `B` describe the region). Keys also `m`, `c`, `family`, `sigma` |

**Format.** `family` is a list of patterns; `sigma` maps `"i,j"` (i < j, indices into `family`) to the residue
s(member i, member j) of a cyclic realisation. check_data.py checks that every pattern is valid and maximal, that
each family is pairwise compatible, and that every stored `sigma` is a cyclic realisation (each residue is F in
member i and T in member j, and every three members pass the three-arc condition). The `TBSAT` files store no
realisation, so for them only validity and compatibility are checked. The rules themselves are not restated here,
and check_data.py does not re-check that the families break them: that rests on the checks made when the files were
found.

**How it was made.** By SAT searches for families with a realisation that violate each proposed rule, run while the
rules were being tested.

**Load.**

```python
import json
d = json.load(open("data/local_rules/cex_NARROW_m6_realised.json"))
fam, sigma = d["family"], {tuple(map(int, k.split(","))): v for k, v in d["sigma"].items()}
L = len(fam[0]); M = L // 2
assert all(fam[i][s % L] == "F" and fam[j][s % L] == "T" for (i, j), s in sigma.items())
```

**Files.**

| file | bytes | SHA-256 |
|---|---|---|
| `local_rules/cex_DcL_m6_realised.json` | 5,012 | `d7a9c5299e67c978e814fd7a100b7b781b8679e1a4e44d303305d57c294d535e` |
| `local_rules/cex_Dc_m6_realised.json` | 11,558 | `0fb8ec5bc1c1137f3238fdb3438ce29425bc57dda055ea9383ba3cf034cc3463` |
| `local_rules/cex_NARROW_m6_realised.json` | 3,357 | `00f87764c2bb3101a4d4fdea17966d9b20bc65e515a224c462cb19bdd829e743` |
| `local_rules/dginfl_counterex_m8c5.json` | 4,968 | `6ec2b017c7411ffb06e55d698b6a06d561d43f2de08d00847df2fbc3ec218050` |
| `local_rules/exact_local_tb_m6.json` | 4,318 | `3f0009bc5a90f96dbde6c96d33feafb0f8321e2fb3c29529253164dbce87ded4` |
| `local_rules/integrality_gap_witness_m5.json` | 9,992 | `75ec0c8a75dcab326ea10dcbbc2bc1d60d609a21449dfaaed731d046529d3d37` |
| `local_rules/parhall_witness_m7.json` | 44,511 | `1daa5d0b71035488b08aaddd55524b14e85b3867d115fb2c088ca9d79f82b34c` |
| `local_rules/shape_DS_m6_1_3_TBSAT.json` | 883 | `9f63037d3611b81409eee0111e26397ec3022f489e1768b722d22c79a2d6a1bc` |
| `local_rules/shape_DS_m6_1_4_TBSAT.json` | 883 | `d29f41774ff7cec187bad0414e4c98866f69154ea20b601c7b5c78e24cec5e54` |
| `local_rules/shape_DS_m6_1_5_TBSAT.json` | 883 | `f8fd7f596a828cf7ee331c981b30f936cd382b094cfcd0166fb9edbfee3d6595` |
| `local_rules/shape_DS_m6_2_4_TBSAT.json` | 883 | `237fe983aa8f46ceecbe912f5a63cba7b3663c2cd2507d415c060d257fd4930c` |

## Changes from our working copies

The files are byte-for-byte our working data except for these removals, made for publication: the fields that
recorded where each configuration came from inside our work (one or two fields per zoo, gauntlet and check file),
the matching columns of the gauntlet manifest (the published manifest lists hashes of the published files instead),
internal prefixes in eleven file names, and one infrastructure word in one zoo file name (now
`C21c_sat_M11_N28.json`, with its `name` field to match). Nothing mathematical was changed: every remaining field is
identical to our working copy.

## Licence

The data and check_data.py are covered by the repository's MIT licence ([`LICENSE`](../LICENSE)). They were generated
and checked by computer, within the AI-agent pipeline described in the main [`README.md`](../README.md).

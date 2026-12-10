# Where the general proof stops

This chapter is for anyone who wants to try the open part of Erdős Problem #504 (Sendov's formula for the minimax
angle). It lists what we tried for the general case, why each attempt fails, and how to check the failures yourself.

**What is open.** The [main note](note/NOTE.md) reduces Sendov's lower bound on the second band of level n = m + 1
to a finite statement D(m) (defined in section 1). We have D(m) for every m ≤ 7, which settles the second bands up to
N = 256. Proving D(m) for every m ≥ 8 would settle the rest of #504. The reduction runs one way only: no converse is
proved, so a failure of D(m) would not by itself disprove the formula. The smallest N not proved, as far as we know,
is 321; D(8) would settle it.

**What is in this chapter.**
- Three barriers (section 3): a result that no floor lemma is easier than D(m) (Barrier A, where its condition holds),
  a result that averaging over cuts cannot force a floor (Barrier B), and an observation (Barrier C).
- Five refuted statements (section 4), each with its smallest known witness as data in [`witnesses/`](witnesses/)
  and a short checker in [`checkers/`](checkers/) that tests the witness against the definitions of section 1.
- The two global approaches we closed (section 5): dual certificates, and an induction on m by doubling.
- What a proof would need (section 6), and what this chapter leaves out (section 7).

**How sure we are.** The work was done by AI models (Anthropic's Claude, OpenAI's Codex, Google's Gemini) under the
direction of Jon Radoff. No human has refereed any of it. Each item carries a grade in plain words; section 2 says
what the grades mean. The checkers are short Python programs written from the definitions in section 1; running them
is the most direct check available to a reader.

---

## 1. The model

These definitions are the finite model behind D(m). The [main note](note/NOTE.md) derives it from the geometry (the
labelling model and the geometric step are due to `dynamicwebpaige`; see
[open-math-agents #174901](https://github.com/lefttosolve2/open-math-agents/pull/174901)). Everything in this chapter
uses only what follows.

**Level.** Fix m ≥ 2 and put M = 2m + 1, L = 2M and a = 2^(m−3). Positions are residues mod L.

**Valid sets and words.** A set S of positions is *valid* if it is nonempty and no two of its positions (equal ones
allowed) differ by M − 1, M or M + 1 (mod L). It is *maximal valid* if no position can be added to it keeping it
valid. We write a maximal valid set as its *word* of length L over {F, T, .}: the letter at x is F if x ∈ S, T if
x + M ∈ S, and a blank '.' otherwise. In a maximal valid word blanks are isolated, an F is never next to a T, and the
letter at x + M is the letter at x with F and T swapped. There are 28, 78, 198, 520 and 1,366 maximal valid words at
m = 3, 4, 5, 6, 7.

**Class.** The *class* of a word is its number of blanks among M consecutive positions; it is odd and at most m.

**Compatibility.** For words p, q let D(p, q) be the set of positions where p reads F and q reads T. The words are
*compatible* if D(p, q) is nonempty. A *family* is a set of distinct, pairwise compatible maximal valid words; N is its
size.

**Realisations (TB-cyc).** Three positions are *balanced* if they cut the circle Z/L into three arcs of length at most M
each (coinciding positions allowed). A *realisation* of a family is a choice of a label s[p][q] ∈ D(p, q) for every
ordered pair of distinct members, with s[q][p] = s[p][q] + M, such that every triple (s[p][q], s[q][r], s[r][p]) is
balanced. A family with a realisation is *TB-cyc*. A family can have many realisations; every subfamily of a TB-cyc
family is TB-cyc.

**D(m).** No TB-cyc family has 10a + 1 members. Equivalently, every TB-cyc family has at most 10a = 2^m + 2^(m−2)
members (20, 40, 80, 160 at m = 4, 5, 6, 7).

**Compatibility alone is not enough.** Without realisations the bound fails: at m = 6 there are compatible families
larger than 10a = 80. Sean Hiseman found a compatible family of 84 words at m = 6, and `Ezio99` showed that 84 is the
largest, with at most 13, 52 and 19 words of classes 1, 3 and 5
([Ezio99/sendov-second-band](https://github.com/Ezio99/sendov-second-band)); our own computations also find compatible
families of more than 80 words at m = 6. Every argument below has to use the realisation, not only compatibility.

**Colours and dominoes.** A *domino* is a pair of adjacent positions {t, t + 1}. The *colour* of a member on the domino
t is its letter at t, or its letter at t + 1 if t is blank. P_F(t) and P_T(t) are the members of colour F and of colour
T at t, and n_F(t) = |P_F(t)|. In a family of exactly 10a members put d(t) = n_F(t) − 5a; by fact (ii) below,
|d(t)| ≤ a. The domino t is *extreme* if |d(t)| = a, and a 10a-family is *non-extreme* if no domino is extreme.

**Cuts.** At a position u, the members split into the two *letter blocks* (those with letter F at u, and those with
letter T at u) and those with a blank at u. By fact (i) below, each letter block has at most 4a members. The number of
*empty letter slots* at u, counted over both blocks together, is H(u) = 8a − (members with letter F at u) − (members
with letter T at u) ≥ 0. A *full cut* is one where both letter blocks have 4a members, that is H(u) = 0 (in a
10a-family it then has exactly 2a blanks). A full cut is *mixed* if its blanks come in both orientations (some read
F . T and some read T . F around u). The *colour code* of a member at u is its sequence of colours on the dominoes
u + 2, u + 4, ..., u + 2m − 2 (a word of length m − 1 over {F, T}). (The note's Appendix A uses "code" and "domino" for
related objects on residues mod M; here dominoes are pairs of positions mod L.)

**Events and floors.** In a realisation s, member p has an *F-event* at each label s[p][q] and a *T-event* at each
s[p][q] + M. A *sharp turner* at the cut u is a member with an F-event and a T-event among u − 1, u, u + 1; b_s(u) is
their number, and by fact (iii) below b_s(u) ≥ N − 8a. In a 10a-family, a cut with b_s(u) = 2a is a *floor*.

**Three facts, with short proofs.** They hold for every family (of any size N, unless stated) and every realisation.
- (i) *Each letter block has at most 4a members.* This is the first injectivity fact of the note's Appendix A, read at
  the cut u (for u ≥ M, at the cut u − M, with F and T swapped): members with a letter at u carry distinct codes, and
  with the letter fixed there are Σ_c C(m, c) = 2^(m−1) = 4a codes.
- (ii) *n_F(t) ≤ 6a and n_T(t) ≤ 6a; so in a 10a-family |d(t)| ≤ a.* P_F(t) consists of the letter block F at t and the
  members reading T . F on t − 1, t, t + 1. These last all have the same orientation, so by the second injectivity fact
  of Appendix A they carry distinct half-codes, of which there are Σ_c C(m − 1, c − 1) = 2^(m−2) = 2a. With (i),
  n_F(t) ≤ 6a; likewise n_T(t) ≤ 6a; and in a 10a-family n_F(t) + n_T(t) = 10a.
- (iii) *b_s(u) ≥ N − 8a.* There is nothing to prove if N ≤ 8a; otherwise N ≥ 2, so every member has events. A
  member that is not a sharp turner at u has no T-event, or no F-event, among u − 1, u, u + 1. In the first case its
  F-events, which lie in its word, form a valid set that stays valid when u is added (the positions that conflict
  with u are u + M − 1, u + M and u + M + 1, and an F-event there would be a T-event at u − 1, u or u + 1); in the
  second case, likewise, u + M can be added. Replace the word of each such member by a maximal valid word containing
  these, so that it has a letter at u, and keep the words of the sharp turners. The labels s still realise the new
  family, since each label still lies in its pair domain and the triangles are unchanged; and its N words are
  distinct, since two equal words would both contain s[p][q] and s[p][q] + M as F-positions. By (i), at most 8a
  members of the new family have a letter at u, so at most 8a members are not sharp turners.

---

## 2. How to read the grades

- **Certified** (always *in our records*): a SAT solver found no solution, and the verified checker `cake_lpr`
  accepted its proof, printing exactly `s VERIFIED UNSAT`. The step from the statement to the CNF formula is our own
  unverified Python; each item says how that step was cross-checked. None of the CNF files, encoders or proofs behind
  the items of this chapter is in this release, so a reader cannot rerun them.
- **Checked by two model families**: one AI model family proposed, proved or constructed the item, and a model of a
  different family checked it (by refereeing, or by machine with separately written code).
- **One model**: our own work, refereed only by the same model family. Barriers and closed approaches of this grade
  say so. In section 4 only R1 and R5 rest on one model family (Claude) alone; both are also certified in our records
  and have a checker here.
- **Checker here**: each item in section 4 also has a checker in this repository, written separately (by Claude) from
  the definitions of section 1. It does not use any solver.

No human has refereed anything in this chapter. Unless an item says otherwise, the proofs and computations behind its
grade are in our records, not in this release. What a reader can check here are the witnesses and checkers of
section 4, the averages of Barrier B, and the short proofs in section 1.

---

## 3. Barriers

### 3.1 Barrier A: under a one-coordinate condition, every floor statement is as strong as the whole problem

This barrier, and the reduction it refers to, are results of our records whose proofs are not in this release. We
state them so that others can see where the difficulty sits; a reader cannot check them here.

**Where it sits.** Our records reduce D(m), for every m ≥ 8, to two inputs about a hypothetical TB-cyc family of
10a + 1 members, each needed only on its 10a-member subfamilies (all of which are non-extreme): if both inputs hold at
level m, then D(m) holds. One input, on the *cap side*, is about inserting blank words at a full cut; it is settled by
machine for every m ≤ 7. The other, on the *turn side*, asks every realisation of such a subfamily for a floor with an
extra locking condition on its blank members (defined in our records; it is not needed below).

**Grade of the reduction.** Checked by two model families: it combines written arguments by Claude and by Gemini, and
every part was accepted by a blind referee from a model family other than its author's (Codex for every part). This
chapter uses the reduction only to explain where the barrier sits.

**The one-coordinate condition.** At every mixed full cut u of every TB-cyc 10a-family, some coordinate of the colour
code is the same for all blank members at u. It is certified in our records for m ≤ 6. At m = 7 our records derive it
from certified cap-side statements, checked by two model families, through one further step checked only by Claude.
It is open for every m ≥ 8, the levels where D(m) is open.

**Statement.** If the one-coordinate condition holds at level m, then no realisation of any non-extreme TB-cyc
10a-family has a full cut or a floor: b_s(u) ≥ 2a + 1 at every cut u (our records prove the same for the two
refinements of b that the turn input uses). Consequently, under that condition, each statement of the form "every
non-extreme TB-cyc 10a-family has a floor in its realisations" (a floor as in section 1, or one with the turn input's
locking condition) is equivalent to "no non-extreme TB-cyc 10a-family exists". Restricted to the 10a-member
subfamilies of a hypothetical (10a + 1)-family, it is equivalent to D(m) itself.

**What it rules out, and what it does not.** It measures logical strength, and it applies only where the
one-coordinate condition holds; since the condition is open for every m ≥ 8, there it constrains only arguments that
also establish the condition. Wherever the condition holds, any proof of the turn input is already a proof of D(m), so
the turn input carries the whole difficulty; no lemma that puts a floor into every non-extreme family can be easier
than D(m). It does not forbid a proof that locates a floor in a hypothetical family and derives a contradiction; at
m = 4 and 5 a counting argument on compatibility does exactly that.

**Grade.** Checked by two model families: proved by Claude and refereed by Claude, then audited blind by Codex and
Gemini, who both accepted the mathematics. Both auditors corrected our first reading, which had said that no
floor-locating lemma could work; the paragraph above is the corrected reading. The proof is not in this release.

### 3.2 Barrier B: averaging over cuts cannot force a floor

**Statement.** Take the standard extremal family at m = 5, 6, 7 or 8 (a TB-cyc family of 10a words) with the realisation
we store for it, and average its cut statistics over all rotations of Z/L. Every rotation-equivariant linear inequality
that holds for all realisations of all TB-cyc 10a-families holds at this average, because each rotation of a realisation
is a realisation. The average also meets the linear hypotheses of the non-extreme setting (d = 0 at every domino, and
H ≥ 1 at every cut: at least one empty letter slot per cut, counted over both letter blocks). But it has no floor and no
full cut at any cut: the average of b − 2a is 12/11 at m = 5 and 192/17 at m = 8, at every cut, although the realisation
itself has full cuts.

**Data and checker.** [`witnesses/averaging-m5-m8.json`](witnesses/averaging-m5-m8.json) holds the four families and
their realisations; `python3 -I checkers/check_averaging.py witnesses/averaging-m5-m8.json` checks that each is a
realisation of a TB-cyc 10a-family and computes the averages exactly.

**What it rules out.** Any proof that adds up, over the M cuts, inequalities valid for all TB-cyc 10a-realisations
(linear or convex combinations, LP duality) cannot force a floor or a full cut. A proof has to locate a cut, which is a
non-linear step.

**What it does not rule out.** Inequalities valid only for non-extreme families, or only for the subfamilies of a
hypothetical (10a + 1)-family; non-convex or indicator bounds; weights that depend on the family.

**Grade.** Proved by Claude; audited blind by Codex and Gemini, both "correct with fixes" (the fixes narrowed its scope
to the form above). The averages were computed by one model; the checker here recomputes them.

### 3.3 Barrier C (an observation): no finite catalogue of local obstructions

**Observation.** For the local statements certified in our records at small m (the one-coordinate condition among them),
the minimal unsatisfiable cores found by the solver grow with m. Counted in configurations (minimal for one deletion
order, not minimum): for one of the cut statements, 1, 11 and 27 to 34 at m = 4, 5, 6; for the one-coordinate condition
itself, 10 at m = 4 and 159 at m = 5. The configurations at each level are nearly all distinct, and the cores of one
level, lifted to the next, never refuted it. The certificates for D(m) grow fast as well: the largest trimmed proof for
m = 6 is 233 MB, while the class-5 proofs for m = 7 add up to 49.1 GB with route D's encoder, 44.7 GB with route
E's and about 495 GB on route B.

**What it suggests.** A proof for all m is unlikely to come from a finite list of forbidden local patterns found at
small m. It needs a structural count or a genuinely global argument.

**Grade.** An observation from our own computations (one model), not a theorem.

---

## 4. Refuted statements, each with a witness and a checker

Items R1 to R3 come from the induction on m by doubling (section 5.2), item R4 from the cap side, and item R5 from an
attempt to double families upward. Run every checker with `checkers/run_all.sh`, or one at a time as shown.

### 4.0 Background for R1 to R3: compressing a colour class

**Tight triangles.** Three members R, X, Y form a *tight triangle at t* (in a realisation s) if X reads T . F on
t − 1, t, t + 1; Y reads F . T on t, t + 1, t + 2; R reads F F F F on t − 1, …, t + 2; and s[R][X] = t − 1,
s[R][Y] = t + 2 and s[X][Y] is t + 2 or t + M − 1. All three have colour F at t. The domino t is *dirty* in s if P_F(t)
contains a tight triangle at t. Since P_T(t) = P_F(t + M), the class P_T(t) is dirty exactly when the domino t + M is.
The domino t is *both-clean* in s if neither t nor t + M is dirty.

**Why it matters.** Deleting the four positions t, t + 1, t + M, t + M + 1 and renumbering the rest maps level m to
level m − 1 (L shrinks by 4). Two lemmas, proved by Claude and checked by machine on many small cases (one model):
- a set of members of colour F at t passes this deletion (for each member, its transported events toward the other
  members of the set still form a valid set one level down) exactly when it contains no tight triangle at t;
- a set that passes becomes, after re-completing each transported word to a maximal valid word one level down, a TB-cyc
  family of the same size at level m − 1, realised by the transported labels.

So if some realisation of a TB-cyc (10a + 1)-family had a both-clean domino, its larger colour class would give a TB-cyc
family of at least 5a + 1 members at level m − 1, which D(m − 1) forbids. A size-free statement of this kind, if true,
would give D(m) for every m by induction from the certified D(7). R1 to R3 show that the size-free forms are false.

### R1. The size-free clean-domino lemma fails at m = 4

**Statement (refuted).** Every TB-cyc family, of any size, has some realisation with a both-clean domino.

**Witness.** [`witnesses/clean-domino-m4.json`](witnesses/clean-domino-m4.json): two families of 9 words at m = 4
(10a = 20). Each is TB-cyc, and in every one of its realisations, for every domino t, at least one of t and t + M is
dirty. Each is minimal: removing any one member leaves a family that has a realisation with a both-clean domino. The
property passes to larger families: a realisation of a larger family restricts to one of the smaller family, and a tight
triangle of the smaller family is one of the larger. So every TB-cyc family that contains one of these two 9-word sets
is also a counterexample.

**Checker.** `python3 -I checkers/check_clean_domino_m4.py witnesses/clean-domino-m4.json` lists every realisation by
exhaustive search (343 for the first family, 51 for the second), checks each one in full, and checks the minimality
control. It takes under a second.

**Grade.** Certified in our records for these two families with two separately written encodings (both by Claude).
With one of the encodings our records also certify the same property for 115 larger families at m = 4 (up to 18 words)
and 67 at m = 5, and for one family of 35 words at m = 5. The checker here is a third, solver-free check of the two
9-word families.

**What survives.** The same statement restricted to families with N ≥ 10a is consistent with all our data: it holds at
m = 3, 4, 5 and on every stored maximum family at m = 6 and 7 (our checks, one model). At the size 10a + 1 that
matters, that form is equivalent to D(m) given D(m − 1) (section 5.2).

### R2. The size-free clean-domino lemma fails at m = 27 (and, by a construction not in this release, for every m ≥ 27)

**Statement (refuted).** As R1, at level m.

**Witness.** [`witnesses/clean-domino-m27.json`](witnesses/clean-domino-m27.json): a family of 3M = 165 words at
m = 27, with one realisation. For each t in [0, M) three members R, X, Y fit a tight triangle at t and their pair
domains are D(R, X) = {t − 1} and D(R, Y) = D(X, Y) = {t + 2}. These labels are therefore the same in every
realisation, so every realisation is dirty at every t in [0, M), and no domino is both-clean in any realisation.

**Checker.** `python3 -I checkers/check_forced_dirty.py witnesses/clean-domino-m27.json` checks the 165 words, the
shipped realisation (735,130 triangles), and the forced tight triangle at each t. About a second.

**Grade.** The construction is Gemini's (a family of 3M words for every m ≥ 30, with a proof, which a Claude verifier
re-derived and found complete; our records). We rebuilt it with separately written code (Claude) and checked every
step by machine at m = 27 to 35 and m = 40; the schedule as written also works at m = 27, 28, 29 and first fails at
m = 26. So the statement is false at m = 4 (R1, witness here), at m = 5 (our records), at m = 27 (witness here) and,
by the construction, for every m ≥ 27; neither the construction's proof nor its generator is in this release, and we
have no witness for 6 ≤ m ≤ 26. The witness here is the smallest one built.

### R3. The size-free half-domino lemma fails at m = 30 (and, by a construction not in this release, for every m ≥ 30)

**Statement (refuted).** Every TB-cyc family has a realisation and a domino t whose larger colour class contains no
tight triangle at t. (This is all the induction needs: only one class has to pass the deletion.)

**Witness.** [`witnesses/half-domino-m30.json`](witnesses/half-domino-m30.json): a family of 6M = 366 words at m = 30,
with one realisation. For every t in Z/L three members force a tight triangle at t, as in R2. So in every realisation
both colour classes of every domino are dirty.

**Checker.** `python3 -I checkers/check_forced_dirty.py witnesses/half-domino-m30.json` checks the 366 words, the
shipped realisation (8,104,460 triangles) and the forced triangle at every t. About ten seconds.

**Grade.** As R2: Gemini's construction, with a proof for every m ≥ 33, which the same Claude verifier re-derived (it
wrote out one choice of labels that the proof leaves implicit; the evident choice works); our machine check at m = 30
to 35 (below m = 33 the construction's own sufficient conditions fail, but every definitional check passes). Only the
m = 30 witness is in this release.

**A third size-free form, not shipped.** A third form keeps the realisation fixed but allows any of the C(M, 2)
monotone maps from level m to level m − 1 and any split: every realised TB-cyc family has some map under which it
splits into two parts that both pass. It also fails, for every m ≥ 122, by a second construction of Gemini's, whose
structure we checked by machine at full size for several m, with an explicit scaled-down version at m = 122. Its
witness has about half a million words, so it is not in this repository and we do not count it among the refuted
statements here.

### R4. The blank-support lemma fails at m = 6

**Where it sits.** The cap side of the reduction is about inserting blank words at a full cut. Put the cut at 0. A
*complete cube at 0* is a family of 2^m words, one for each pair (letter at 0, colour code at 0): every letter F or T
and every colour code in {F, T}^(m − 1) occurs exactly once. A blank word b with a blank at 0 is an *F-blank* if it
reads T . F on −1, 0, 1 and a *T-blank* if it reads F . T. For members p, q of a complete cube and a blank word b, a
label c ∈ D(p, q) is *supported* by b if some a ∈ D(b, p) and d ∈ D(b, q) make (a, c, d + M) balanced: the triangle
(b, p, q) can be balanced with c on the edge pq.

A cap-side statement we wanted says: if an F-blank x and a T-blank z can each be added to the same realised complete
cube, their colour codes share an *equal-valued face*: there are two coordinates and a letter v such that both read v at
both coordinates. (Adding a blank b along s_B means extending s_B to a realisation of the cube together with b.) The
lemma below was proposed as a route to it, through support triangle by triangle.

**Statement (refuted).** Let x be an F-blank and z a T-blank at 0 whose colour codes agree in at most one coordinate.
Then every realisation s_B of every complete cube B at 0 that is compatible with x and z has a pair p, q with s_B[p][q]
not supported by x or not supported by z.

**Witness.** [`witnesses/blank-support-m6.json`](witnesses/blank-support-m6.json): at m = 6, x of colour code FTFTF
and z of colour code TFFFT (they agree only in the third coordinate), a complete cube B of 64 words compatible with
both, and a realisation s_B in which all 2,016 base pairs are supported by x and by z. Our records also show that
neither blank can actually be added along this s_B (the checker does not test this), so the cap-side statement itself
is not threatened.

**Checker.** `python3 -I checkers/check_blank_support_m6.py witnesses/blank-support-m6.json`. Under a second.

**Grade.** Found by our search and confirmed by two separately written programs and a referee's own encoder (all
Claude), then audited blind by Gemini (sound, with fixes). The lemma holds at m = 4 and 5 (certified in our records,
for every relevant pair of colour codes) and fails again at m = 7, there also for pairs whose colour codes agree
nowhere. A repaired form, in which each blank also fixes which base members lie below it at the cut, holds for every
relevant pair at m ≤ 6 (certified in our records).

**Lesson.** Support triangle by triangle is too weak: a proof of the cap-side statement must use that each blank sits
at one position per cut, consistently across all its triangles.

### R5. The doubling lift to the next level fails at m = 4

**Where it sits.** This is the opposite direction to section 4.0: build families one level up. If every TB-cyc family
of more than 10a members at level m could be doubled into one of twice the size at level m + 1, the largest size f(m)
of a TB-cyc family would satisfy: f(m)/2^m never decreases once f(m) > 10a = (5/4)·2^m. One counterexample to D(m)
would then propagate to every higher level, and D(m) for all m would follow from an asymptotic bound
f(m) ≤ (5/4 + o(1))·2^m. Every maximum family on file doubles this way, and the standard extremal family doubles exactly
into the next one (our checks, one model).

**The lift.** Insert a new domino at the gap y, between positions y and y + 1 (and, antipodally, between y + M and
y + M + 1): the map φ_y sends x to x if x ≤ y, to x + 2 if y < x ≤ y + M, and to x + 4 otherwise, so level m + 1 has
L + 4 positions. Split each member p into two points (p, 0) and (p, 1). A *lift at y* is a choice of labels for all
ordered pairs of the 2N points, with s[Q][P] = s[P][Q] + M + 2, such that:
- each twin pair is labelled at one of the new positions y + 1, y + 2, y + M + 3, y + M + 4 (the twins cross inside
  the new domino);
- every other pair (p, i), (q, j) is labelled φ_y(x) for some x ∈ D(p, q), the four twin combinations independently;
- every triple is balanced at level m + 1, and the labels at each point form a valid set at level m + 1.

Completing each point's labels to a maximal valid word then gives a TB-cyc family of 2N words at level m + 1.

**Statement (refuted).** Every TB-cyc family has a lift at some gap.

**Witness.** [`witnesses/lift-m4.json`](witnesses/lift-m4.json): six words at m = 4, the rotations of
`.F.TTTT.F.T.FFFF.T` by 3k positions (k = 0, …, 5). The family is TB-cyc (it has exactly 16 realisations) and has no lift
at any of the 9 gaps, while every 5-member subfamily lifts at every gap. A lift of a family restricts to a lift of each
subfamily, so no TB-cyc family that contains these six words has a lift either.

**Checker.** `python3 -I checkers/check_lift_m4.py witnesses/lift-m4.json` searches every gap exhaustively, and for the
control re-checks each lift it finds for the 5-member subfamilies as a TB-cyc family of 10 words at level 5. About
twenty seconds.

**Grade.** Certified in our records, with two separately written encodings (both by Claude; 18 CNFs); the checker here
is a third, solver-free check.

**What survives.** The witness has fewer than 10a members, so it does not refute the form restricted to families of more
than 10a members. But since the property passes to larger families, that form amounts to "no TB-cyc family of more than
10a members contains a family with no lift": an exclusion statement of the same kind as D(m), not a construction.

---

## 5. Closed global approaches

### 5.1 Dual certificates

**Idea.** Prove D(m) for all m from an LP or SDP relaxation whose dual has a pattern that carries from one level to the
next.

**Why it fails.**
- Relaxations of the whole family are never tight. Schrijver's θ′ bound comes out at 10.318, 21.000, 41.914, 84.404 and
  169.013 for m = 3, …, 7, about 1.05 × 10a, and the gap to 10a doubles with each level. Adding the realisation
  condition triangle by triangle does not move it; a relaxation in the labels is weaker still.
- Per class, one LP at the first level proves the class-3 cap at m = 6 exactly (value 50.75 < 51). But no dual pattern
  carries to the next level without refitting: the duals that prove the caps at m = 4 and 5 prove nothing beyond
  compatibility at m = 6 and 7, and the one pattern that does carry to m = 7 gains one unit where the cap needs
  ⌊(m − 2)/2⌋.

**Grade.** Computed by one model (Claude), not refereed. We list it because it explains why we stopped, not as a
theorem.

### 5.2 Induction on m by doubling

**Idea.** Split a TB-cyc family into two colour classes at a domino, compress both one level down (section 4.0), and use
D(m − 1). The covering idea behind this route came from Qualia, an AI research agent made by Quadrillion Labs; the
version published here was re-derived and checked on our side.

**What holds.** The induction step: if some realisation of a TB-cyc family at level m admits a two-way split whose two
parts both pass one deletion map, then the larger part is a TB-cyc family of at least ⌈N/2⌉ distinct words at level
m − 1. With D(m − 1), a (10a + 1)-family admits no such split. Proved and refereed twice by Claude (one model). The
data are striking: every stored maximum family at m = 4, 5, 6 and 7, in every one of its realisations, splits exactly
into two maximum families one level down (certified in our records, with our own encoding).

**Why it stops.**
- The size-free lemmas that would make the induction cheap are false: R1, R2 and R3.
- The forms that survive use the size. At level m, given D(m − 1), no family of more than 10a members can split, so
  "every (10a + 1)-family has a split" holds exactly when there is no such family: it is equivalent to D(m) itself.
  For the same reason "some maximum family has a split" implies D(m); it is equivalent to D(m) if some 10a-family at
  level m splits (in our records every stored maximum family at m = 4 to 7 does; no checker here tests splitting, and
  nothing here shows it for any m ≥ 8). So neither form reduces the target: the first restates it, and the second is
  at least as strong as D(m), and equivalent to it where some 10a-family splits. Our referees and Gemini agree on
  this conclusion; in the review of this release, Gemini corrected an earlier statement of the two equivalences.
- "Every maximum family splits" is an open classification statement, stronger than D(m).

The halving inequality L(K) ≤ 2L(K − 2) (his "Half Lemma"), which `SeanHiseman` (author of
[erdos504-sendov-substitution](https://github.com/SeanHiseman/erdos504-sendov-substitution)) has posted as open, has the
same shape. In his notation the labelling bound that D(m) implies (the open step of the open-math-agents tree) reads
L(2m + 1) ≤ 10a; D(m), which is about cyclic realisations, may be stronger. Given the level below, where
L(2m − 1) = 5a, his inequality at level m is equivalent to that labelling bound.

---

## 6. What a proof would need

A new global idea that uses what only a hypothetical TB-cyc family of 10a + 1 members has. Our records prove, with
checks by two model families (the proofs are not in this release):
- every 10a-member subfamily is non-extreme;
- in the family itself, n_F(t) and n_T(t) lie in [4a + 2, 6a − 1] at every domino;
- if it has the largest possible size, then in every realisation every member has an event in every three consecutive
  positions.

A proof may also use the cap-side input of the reduction in section 3.1 where it is available (settled by machine
through m = 7; open for m ≥ 8, where it is one of the two inputs).

It has to get past Barrier A (no floor lemma easier than D(m), wherever the one-coordinate condition holds), Barrier B
(averaging over cuts cannot force a floor), the refuted size-free lemmas R1 to R3, R4's lesson that support triangle by
triangle is not enough, and R5: small families already block doubling upward. Barrier C, an observation rather than a
theorem, suggests that it will not come from a finite catalogue of local patterns. Two directions we noted, neither with
evidence that it is easier than D(m): proving that every maximum family splits (by an insertion argument, also suggested
by Qualia), and classifying the extremal families (they look self-similar: every stored maximum family at m = 4 to 7
splits into two maximum families one level down).

The next finite case is D(8): no TB-cyc family of 321 words at m = 8 (10a = 320) would give Sendov's formula for
321 ≤ N ≤ 512. Our records have the class-3 cap at m = 8 and part of the class-5 cap; D(8) is not proved.

---

## 7. What this chapter leaves out

- **Other statements refuted with one model's checks only.** Our records contain many more refuted conjectures whose
  refutation was found and checked only by Claude. Apart from R1 and R5, which are certified in our records and have
  checkers here, they are not listed here, although some of their counterexamples appear in [`data/`](data/) as test
  data.
- **Turn-side statements refuted with solver certificates.** Several "improve by retiming and rerouting one or two
  members" statements were refuted at m = 5 and m = 6 with certified UNSAT proofs. Checking them needs our SAT encodings of
  retiming classes, which are not in this release, so they are not listed here.

---

## 8. Running the checkers

Requirements: Python 3.8 or later, standard library only. From the repository root:

```
sh checkers/run_all.sh
```

runs the self-test and the five checkers (six runs: `check_forced_dirty.py` checks two witnesses) and ends with
`ALL CHECKERS PASSED` (under a minute). Each checker prints one
`PASS` or `FAIL` line per check and exits with status 0 only if every check passed.

| file | what it checks |
|---|---|
| `checkers/model.py` | the definitions of section 1 (about 250 lines; read it to audit the checkers) |
| `checkers/selftest.py` | the validity test against the literal definition on every subset at m = 3; the counts 28, 78, 198 of maximal valid words; negative controls |
| `checkers/check_clean_domino_m4.py` | R1, by exhaustive search over all realisations |
| `checkers/check_forced_dirty.py` | R2 and R3 |
| `checkers/check_blank_support_m6.py` | R4 |
| `checkers/check_lift_m4.py` | R5 |
| `checkers/check_averaging.py` | the numbers of Barrier B |

**Witness format.** Each file in `witnesses/` is JSON. Words are strings of length L over F, T and '.', position 0
first. A realisation is given as `realisation_rows`: row p lists s[p][q] for q = p + 1, …, N − 1 (members numbered
from 0 in the order of the word list); s[q][p] is s[p][q] + M.

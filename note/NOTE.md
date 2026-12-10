# Sendov's minimax-angle formula for 5 ≤ N ≤ 256 (Erdős Problem #504)

**Jon Radoff** (results produced by an AI agent pipeline under his direction; see §11). Version 2.0.1, December 2026.

## Summary

For N ≥ 3, the formal-conjectures project defines the minimax angle α(N) (`Erdos504.minimaxAngle`, file
`FormalConjectures/ErdosProblems/504.lean`) as

> the supremum of all α ∈ [0, π] such that every set of N points of the plane contains three pairwise distinct
> points x, z, y with ∠xzy ≥ α (angle taken at the middle point z).

This is the definition's docstring after its opening words ("The minimax angle α_N:"), with its TeX rendered; every
statement below uses this definition exactly.

Blumenthal asked for α(N). Szekeres (1941) proved α(2^n) ≤ (1 − 1/n)π, together with a lower bound for 2^n + 1
points; Erdős and Szekeres (1960) proved α(2^n) = α(2^n − 1) = (1 − 1/n)π; and Sendov (1995) published a formula for
every N ≥ 5. For n ≥ 3 and 2^(n−1) < N ≤ 2^n it reads

> α(N) = (1 − 2/(2n − 1))π if N ≤ 2^(n−1) + 2^(n−3) (the **first band** of n), and
> α(N) = (1 − 1/n)π if N > 2^(n−1) + 2^(n−3) (the **second band** of n).

Sendov's constructions prove the upper bounds. His lower bounds rest on his Lemma 4.1, whose printed proof covers only
configurations with at most three clusters; others found this gap before us (§10). The lower bound on the first band
has since been proved in Lean for every n by `dynamicwebpaige`. On the second band it is open in general.

**Theorem 1.** For every N with 5 ≤ N ≤ 256, let n be the integer with 2^(n−1) < N ≤ 2^n. Then
α(N) = (1 − 2/(2n − 1))π if N ≤ 2^(n−1) + 2^(n−3), and α(N) = (1 − 1/n)π otherwise.

Here α(N) is `Erdos504.minimaxAngle`, so Theorem 1 is the statement `Erdos504.erdos_504.variants.sendov` of
formal-conjectures for 3 ≤ n ≤ 8. (We state it there; we have not formalised it.)

**Corollary.** With `dynamicwebpaige`'s first-band theorem at n = 9, Sendov's formula holds for every N with
5 ≤ N ≤ 320. The smallest N for which it is not proved, as far as we know (public record of 2026-12-10), is 321.

**Our part.** Theorem 1 combines three things:
1. the lower bound on every first band, by `dynamicwebpaige` (not ours);
2. the upper bounds, from the constructions of Szekeres and Sendov, formalised in Lean by `graydeveloper01` (not ours);
3. the lower bound on the second band for n = 3, …, 8, that is for N = 6–8, 11–16, 21–32, 41–64, 81–128 and 161–256.
   This is our work. It goes through a finite statement D(m), m = n − 1, which we prove for every m ≤ 7.

Only part of item 3 is new to the public; §6 says which.

**Status.** Computer-assisted. The finite cases D(3) to D(7) are proved by SAT certificates checked by `cake_lpr`, a
formally verified checker; D(2) has a short written proof (§4.3). The programs that write the SAT instances are
unverified Python; for every m from 3 to 7 each is cross-checked by a second, separately written program, also
included (for m = 3 to 5 the second checks D(m) as a whole, not each class cap of Theorem 6; at m = 7 the second
encoder, for classes 3 and 5, was written later, by a referee of this release who had read the first; §5). The
written steps were checked by AI referees only. Nothing here has been refereed by a human, and nothing in this
release is formalised in a proof assistant. The reduction of the geometric problem to D(m) works in one direction
only, and D(m) is open for every m ≥ 8 (§8).

## 1. Notation and the bands

Throughout, n ≥ 3 is the index used by formal-conjectures and m = n − 1 ≥ 2. Put

    M = 2m + 1 = 2n − 1,   L = 2M,   a = 2^(m−3),   10a = 2^m + 2^(m−2) = 2^(n−1) + 2^(n−3) = 5·2^(m−2).

(10a is an integer for every m ≥ 2, although a = 1/2 when m = 2.) For each n the range 2^(n−1) < N ≤ 2^n splits into
the first band 2^(n−1) < N ≤ 10a and the second band 10a < N ≤ 2^n:

| n | m | 10a | first band | α(N) there | second band | α(N) there | finite statement |
|---|---|---|---|---|---|---|---|
| 3 | 2 | 5 | 5 | 3π/5 | 6–8 | 2π/3 | D(2) |
| 4 | 3 | 10 | 9–10 | 5π/7 | 11–16 | 3π/4 | D(3) |
| 5 | 4 | 20 | 17–20 | 7π/9 | 21–32 | 4π/5 | D(4) |
| 6 | 5 | 40 | 33–40 | 9π/11 | 41–64 | 5π/6 | D(5) |
| 7 | 6 | 80 | 65–80 | 11π/13 | 81–128 | 6π/7 | D(6) |
| 8 | 7 | 160 | 129–160 | 13π/15 | 161–256 | 7π/8 | D(7) |
| 9 | 8 | 320 | 257–320 | 15π/17 | 321–512 | 8π/9 | D(8), open |

Sendov writes the formula with m in place of n − 1 (Theorem 4.1, p. 42 of the 1995 paper, where m is called n).
Equation (1.1) on p. 27, in the paper's introduction, prints 1/(2m + 1) where Theorem 4.1 has 2/(2m + 1), a misprint
that `superpilot69` documented (§10). The problem page at erdosproblems.com prints the same value; formal-conjectures
flags that as a typo.

## 2. What Theorem 1 rests on

The links below are listed in the order of the proof. "Merged in Lean" means: proved in Lean 4 with Mathlib and merged
into the open-math-agents repository ([lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents))
after that project's automated check reported that the Lean kernel accepted the proof using only the axioms propext,
Classical.choice and Quot.sound. No link has been refereed by a human. Where a link says that AI referees accepted an
argument, they accepted an earlier write-up of it; the text printed here was written for version 2.0.0, and was
reviewed before that release by AI referees (§11); version 2.0.1 does not change the written steps. No referee report
is published, so these statements are our record of the checks, not evidence a reader can verify; the written steps
are given in full in §3 and Appendix A.

- **(a) The definition.** α(N) is formal-conjectures' `Erdos504.minimaxAngle` (the file was last changed on
  2026-10-29). Theorem 1 is the case 3 ≤ n ≤ 8 of its statement `erdos_504.variants.sendov`.
- **(b) The upper bounds.** α(N) ≤ (1 − 1/n)π for N ≤ 2^n (Szekeres's construction of 2^n points, and α is
  nondecreasing in N), and α(N) ≤ (1 − 2/(2n − 1))π for N ≤ 2^(n−1) + 2^(n−3) (a construction from three clusters, as
  in Sendov 1995). Who: Szekeres and Sendov; in Lean, `graydeveloper01`. Status: merged in Lean, for every n, as the
  reduction `Erdos504.erdos_504.variants.sendov.R1`
  ([pull request #4746](https://github.com/lefttosolve2/open-math-agents/pull/4746), merged 2026-11-27), which uses
  its own triangle-of-clusters construction for the second inequality. Not ours.
- **(c) The first band.** More than 2^(n−1) points always span an angle of at least (1 − 2/(2n − 1))π, for every
  n ≥ 3. Who: `dynamicwebpaige`
  ([pull request #159027](https://github.com/lefttosolve2/open-math-agents/pull/159027), merged through
  [#174897](https://github.com/lefttosolve2/open-math-agents/pull/174897) on 2026-12-03). Status: merged in Lean; we
  also ran that project's checker on the same file on 2026-12-01. Not ours.
- **(d) The geometric step** (Lemma 1 in §3). A planar set whose angles are all smaller than (1 − 1/n)π carries a
  labelling of its pairs by 2n − 1 labels that obeys three rules on triples. Who: `dynamicwebpaige`
  ([pull request #171404](https://github.com/lefttosolve2/open-math-agents/pull/171404), merged through
  [#174901](https://github.com/lefttosolve2/open-math-agents/pull/174901) on 2026-12-03). Status: merged in Lean.
  Not ours.
- **(e) From labellings to families of sets** (Lemmas 2–4 in §3). A labelling of N points gives N distinct, pairwise
  compatible maximal valid sets with a linear realisation (the projection lemma, Lemma 3), and every linear realisation
  gives a cyclic one (Lemma 4). Who: this work. Status: written proofs, given in full in §3. Earlier write-ups of
  Lemma 3 and Lemma 4 were each accepted by fresh referees from two AI model families (OpenAI Codex and Google
  Gemini). Lemma 2 is elementary.
- **(f) The direction of the reduction.** (d) and (e) show that D(m) implies the second-band lower bound for
  n = m + 1 (Proposition 5). The implication is one-way: no converse is proved or claimed (§3.5).
- **(g) The finite cases D(2), …, D(7)** (§4). Who: this work. Status: D(2) by a short argument, also checked by
  enumeration; D(3) to D(7) by SAT certificates checked by `cake_lpr`. For m = 3 to 6 the CNF files come from two
  independently written encoders, both included. For m = 7, classes 3 and 5 are certified by two included encoders on
  the same case split: route D, and route E, which a referee of this release wrote later, with its own code but after
  reading route D's (§4). A third, earlier route (route B) certified the same caps; only its per-case verdicts are
  included. Classes 1 and 7 at m = 7 are certified by route A and checked by two exhaustive searches without a solver
  (routes D and E).
- **(h) From the certified instances to D(m)** (§4.2, §4.4, §4.5). Each certificate proves a statement about one class
  of maximal valid sets, or about families that avoid explicit small "forbidden" families; a short written argument
  assembles these statements into D(m). Status: for m = 7, the assembly and the case covers were accepted by fresh Codex
  and Gemini referees. For m = 6 there are two routes. The all-class route's counting identity was accepted by Codex and
  Gemini referees, and its assembly by a fresh Codex referee. The per-class route's assembly (the m = 7 argument without
  the case split) was checked, before the review of this release (§4.4), only by AI referees from the author's own
  model family (Anthropic's Claude). For 3 ≤ m ≤ 5, the second encoder's statement needs no assembly beyond the
  symmetry of the model.
- **(i) The encoders.** The programs that write the CNF files are unverified Python, written by AI agents (Claude).
  For every m from 3 to 6 a second encoder, written independently from a specification only, is included, and every
  instance from both encoders is unsatisfiable. For m = 7 see (g). Route X's encoder (m = 6) also uses two
  cardinality encoders of the PySAT library, which are therefore part of what must be trusted (§4.6).
- **(j) The forbidden families.** Every forbidden family used by a certificate must have no realisation (§4.2). This
  was checked by exhaustive searches without a SAT solver. For m ≤ 6 two separately written programs refute every
  forbidden family, one for cyclic and one for linear realisations (the linear form is all that Theorem 1 needs). At
  m = 7 every forbidden family has two refutations of cyclic realisations, by separately written exhaustive searches:
  route D's and route E's each refute all 77,320. Route D adds two checks by other methods: a search from the
  definition of a linear realisation refutes linear realisations of 69,000 of them (every family of three, and every
  class-5 family of four or five; the original run also covered the 100 class-3 families of five), and `cake_lpr`
  certifies that none of the 16,930 with 4 or more members has a cyclic realisation. Route B's separately written
  refutation code is not included.
- **(k) From the band bounds to α(N)** (§3.6). Monotonicity in N and the definition of the supremum. This bookkeeping
  is in Lean, for every n at once, in the merged reduction of (b), which assumes both lower bounds for every n. For
  3 ≤ n ≤ 8 we apply the same argument one n at a time, in writing (§3.6); it uses nothing beyond (b)–(j).

## 3. From the plane to a finite statement

### 3.1 Labellings

Fix m ≥ 2 and M = 2m + 1. A **labelling** of N points, numbered 0, …, N − 1, gives each pair i < j an integer a(i, j)
such that for all i < j < k:

- (TB) min(a(i, j), a(j, k)) ≤ a(i, k) ≤ max(a(i, j), a(j, k));
- (NZ) |a(i, j) − a(j, k)| ≥ 2;

and, calling a(i, j) (with i < j) an *F-label* of j and a *T-label* of i,

- (CL) two labels of the same point and of the same type differ by at most M − 2, and two labels of the same point of
  different types differ by at most M.

TB ("triangle betweenness") and NZ ("no zigzag") are the rules of `dynamicwebpaige`'s model. There all labels lie in
{0, …, M − 1}, and CL is replaced by a wrap-around rule:

- (WA) no point has two labels of the same type equal to 0 and M − 1.

**Lemma 1 (geometric step; `dynamicwebpaige`, merged in Lean).** Let n ≥ 3 and M = 2n − 1. If every angle ∠xzy of a
set of N points in the plane (x, z, y pairwise distinct) is smaller than (1 − 1/n)π, then there is a labelling of N
points 0, …, N − 1 by integers in {0, …, M − 1} that satisfies TB, NZ and WA.

This is the hypothesis `H1` of the merged file `reductions/Erdos504.erdos_504.variants.sendov.R1.H1.R1.lean`, proved in
`proofs/Erdos504.erdos_504.variants.sendov.R1.H1.R1.H1.lean`. In words, `H1` says: for every n ≥ 3 and every finite set
S of complex numbers such that ∠xzy < (1 − 1/n)π whenever x, z, y ∈ S are pairwise distinct, there is a function a
from pairs of indices in {0, …, |S| − 1} to {0, …, 2n − 2} such that, for all indices i < j < k, a(i, k) lies between
a(i, j) and a(j, k) (TB) and a(i, j) and a(j, k) differ by at least 2 (NZ); no index j has a(j, k_1) = 0 and
a(j, k_2) = 2n − 2 with k_1, k_2 > j; and none has a(i_1, j) = 0 and a(i_2, j) = 2n − 2 with i_1, i_2 < j (WA, for
the T-labels and the F-labels of j). Values a(i, j) with i ≥ j do not enter, and `H1` does not tie the indices to
the points; Lemma 1 needs neither. A written proof of a variant that outputs a labelling with TB, NZ and CL directly
was also accepted by fresh Codex and Gemini referees. It adapts the method of pull request #159027 (a crossing graph,
an uncrossing argument and an integer potential) to the second band and restricts the potential to "first-half"
crossings. We do not need it here.

**Lemma 2 (windows).** Every labelling in `dynamicwebpaige`'s sense (labels in {0, …, M − 1}, TB, NZ, WA) is a
labelling in the sense above.

*Proof.* Two labels in {0, …, M − 1} differ by at most M − 1 ≤ M, and by exactly M − 1 only if they are 0 and M − 1;
for two labels of the same type at the same point, WA excludes that. So CL holds. ∎

Conversely, a normalisation lemma in our records (found independently by Codex and by Gemini, and checked by a Claude
referee) turns every labelling into one with labels in {0, …, M − 1} satisfying TB, NZ and WA, by re-ordering the
points along a cut and reducing the labels; so the two kinds of labelling allow the same largest N. Its proof is not
in this release, and nothing below uses it: only Lemma 2 is used.

### 3.2 Valid sets and realisations

Work in ℤ/L with L = 2M. A **valid set** is a non-empty S ⊆ ℤ/L that contains no x, y (x = y allowed) with
x − y ≡ M − 1, M or M + 1 (mod L). It is **maximal** if no element can be added to it. Two valid sets S and T are
**compatible** if S ∩ (T + M) ≠ ∅; this is symmetric in S and T.

A maximal valid set S can be written as a word of length L: the letter at x is F if x ∈ S, T if x ∈ S + M, and '.'
otherwise. Its **class** is the number of '.' among any M consecutive positions. It equals M − |S| and is odd.
Validity says that no F lies at distance 0 or 1 from a T, and maximality that every '.' lies at distance 1 from an F
and at distance 1 from a T. So every '.' sits between two letters of opposite type, and going around ℤ/L the letter
changes exactly at the '.'. The class is therefore also half the number of letter changes around ℤ/L, that is, the
number of sign changes in one half-period when F is read as + and T as −. This is the count that `Ezio99` calls the
class and Sean Hiseman the grade, and the class of our note of 2026-12-01.

Let {S_p} be a family of distinct maximal valid sets.
- A **linear realisation** of the family is a total order of its members ("p below q") together with an integer
  ℓ{p, q} for each pair, such that ℓ{p, q} mod L ∈ S_q ∩ (S_p + M) whenever p is below q, and such that the labels
  satisfy TB, NZ and CL with respect to the order (ℓ{p, q} plays the role of a(i, j)).
- A **cyclic realisation** of the family is a choice of residues s[p][q] ∈ ℤ/L for p ≠ q, with
  s[p][q] ∈ S_p ∩ (S_q + M) and s[q][p] = s[p][q] + M, such that every triple is **balanced**: for distinct p, q, r,
  the three residues s[p][q], s[q][r], s[r][p] cut the circle ℤ/L into three arcs, each of length at most M. (Reversing
  the triple adds M to all three residues, so the condition does not depend on the orientation.)

Both kinds of realisation pass to subfamilies, by restriction. A realisable family is pairwise compatible, because the
residue sets above must be non-empty. The rotations x ↦ x + r and the reflection x ↦ −x of ℤ/L map maximal valid sets
to maximal valid sets and realisable families to realisable families.

### 3.3 The projection lemma

**Lemma 3 (projection lemma).** Let a be a labelling of N ≥ 2 points 0, …, N − 1. For each point p put

    O(p) = {a(i, p) mod L : i < p} ∪ {a(p, k) + M mod L : k > p}.

Then:
1. each O(p) is a valid set;
2. for p < q, a(p, q) mod L ∈ O(q) ∩ (O(p) + M);
3. if each O(p) is extended, in any way, to a maximal valid set S_p, then the S_p are N distinct, pairwise compatible
   maximal valid sets, and the labelling, with the order of the points, is a linear realisation of the family {S_p}.

*Proof.* (1) By CL, two labels of p of the same type differ by an integer in [−(M − 2), M − 2], so their residues
differ by an element of {0, …, M − 2} ∪ {M + 2, …, L − 1}. For an F-label f = a(i, p) and a T-label g = a(p, k) of p
(i < p < k), NZ and CL give 2 ≤ |f − g| ≤ M, so f − (g + M) mod L again lies in {0, …, M − 2} ∪ {M + 2, …, L − 1}.
Neither set contains M − 1, M or M + 1, and O(p) is non-empty because N ≥ 2.
(2) a(p, q) is an F-label of q, so a(p, q) mod L ∈ O(q). It is also a T-label of p, so a(p, q) + M mod L ∈ O(p), that
is, a(p, q) mod L ∈ O(p) − M = O(p) + M.
(3) Enlarging the sets keeps (2). This gives compatibility, and the residue condition of a linear realisation; TB, NZ
and CL are the labelling's own rules. If S_p = S_q for some p < q, then a(p, q) mod L would lie in S_q ∩ (S_q + M), so
S_q would contain two residues at difference M, which validity forbids. ∎

### 3.4 From linear to cyclic realisations

**Lemma 4 (linear to cyclic).** Every linear realisation of a family yields a cyclic realisation of the same family.
With the members ordered p_0 below p_1 below … and a(i, j) = ℓ{p_i, p_j} for i < j, put
s[p_j][p_i] = a(i, j) mod L and s[p_i][p_j] = a(i, j) + M mod L.

*Proof.* For i < j, a(i, j) mod L ∈ S_{p_j} ∩ (S_{p_i} + M), hence a(i, j) + M ∈ S_{p_i} ∩ (S_{p_j} + M); and
s[p_j][p_i] = s[p_i][p_j] + M because 2M = L. Take i < j < k and put x = a(i, j), y = a(j, k), z = a(i, k). The cycle
p_i → p_j → p_k → p_i has the residues x + M, y + M and z. By TB, z lies between x and y. By CL at the middle point
p_j, where x is an F-label and y a T-label, |x − y| ≤ M. If x ≤ z ≤ y, the integers z ≤ x + M ≤ y + M ≤ z + L lie in
this order, with gaps M − (z − x), y − x and M − (y − z), each at most M. If y ≤ z ≤ x, the integers
z ≤ y + M ≤ x + M ≤ z + L have gaps M − (z − y), x − y and M − (x − z). Either way the triple is balanced. Only TB and
the different-type half of CL were used. ∎

### 3.5 The finite statement D(m), and the direction of the reduction

**D(m).** No family of 10a + 1 distinct maximal valid sets in ℤ/L (L = 2(2m + 1)) has a cyclic realisation.

By Lemma 4, D(m) implies the same statement for linear realisations; by Lemma 3, that implies that every labelling with
M = 2m + 1 has at most 10a points. By Lemma 2, this last statement implies `dynamicwebpaige`'s discrete bound at
n = m + 1 (with the normalisation lemma of §3.1, which is not proved here, the two are equivalent). For n ≥ 4 that
bound is the hypothesis `H2` of the merged file `…R1.H1.R1.lean`, the open step
`Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2` of the open-math-agents tree; for n = 3 they proved it in the same
file. Sean Hiseman writes the same bound as L(2m + 1) ≤ 5·2^(m−2).

**Proposition 5.** Let m ≥ 2 and n = m + 1. If D(m) holds, then every set of 10a + 1 points in the plane contains three
distinct points x, z, y with ∠xzy ≥ (1 − 1/n)π.

*Proof.* Otherwise Lemma 1 and Lemma 2 give a labelling of 10a + 1 points with M = 2m + 1. Lemma 3 turns it into 10a + 1
distinct maximal valid sets with a linear realisation, and Lemma 4 into a cyclic realisation, which D(m) rules out. ∎

**The reduction is one-way.** Proposition 5 derives the geometric bound from D(m). We have no proof of the converse: it
is not known that the second-band lower bound for n = m + 1 implies D(m). So proving D(m) for every m ≥ 8 would settle
the rest of Erdős Problem #504 (together with (b) and (c) of §2), but D(m) could in principle be harder than what the
problem needs.

### 3.6 From the bounds to α(N)

Let 3 ≤ n ≤ 8 and m = n − 1. By §4, D(m) holds, so by Proposition 5 every set of 10a + 1 points has an angle of at least
(1 − 1/n)π. Any set of more points contains such a set, so for every N > 10a the number (1 − 1/n)π belongs to the set
whose supremum defines α(N), and α(N) ≥ (1 − 1/n)π. Link (b) gives α(N) ≤ (1 − 1/n)π for N ≤ 2^n. On the first band, (c)
and (b) give α(N) = (1 − 2/(2n − 1))π in the same way. This proves Theorem 1; with (b) and (c) at n = 9 it proves the
Corollary.

## 4. The finite cases D(2), …, D(7)

We name the computations by route. REPRODUCE.md lists the code of each route.
- **Route A**: the original per-class encoder (every class for 3 ≤ m ≤ 6; classes 1 and 7 for m = 7).
- **Route B**: the first route for m = 7 (classes 3 and 5). Only its per-case verdict tables are included; its encoder,
  case split and refutation code are not, so it cannot be rerun or inspected from this release.
- **Route C**: an independent re-implementation for m ≤ 6, written from a specification only.
- **Route D**: an independent re-implementation for m = 7, written from the specification only, without reading the
  code of routes A and B (it read route A's list of maximal valid sets and route B's forbidden lists, as data to
  check).
- **Route E**: a second encoder for m = 7 (classes 3 and 5), on route D's case split. A fresh Claude session wrote it
  while refereeing this release, after route D existed: from the definitions, with its own model, clauses and
  cardinality encoding, but after reading route D's code. It takes route D's lists of maximal valid sets, groups,
  forbidden families and cubes as input, and checks them with its own code (§4.5).
- **Route X**: the all-class route for m = 6 (§4.4).

Routes A, D, E and X prove D(m) as stated, for cyclic realisations, and so, by its recorded verdicts, does route B.
Route C excludes linear realisations, which is the form that Theorem 1 uses (§3.5).

### 4.1 The model in numbers, and the class caps

| m | maximal valid sets | by class (1, 3, 5, 7) | caps 2C(m, c) + C(m − 1, c − 1) | sum of the caps = 10a |
|---|---|---|---|---|
| 2 | 10 | 10 | 5 | 5 |
| 3 | 28 | 14, 14 | 7, 3 | 10 |
| 4 | 78 | 18, 60 | 9, 11 | 20 |
| 5 | 198 | 22, 154, 22 | 11, 26, 3 | 40 |
| 6 | 520 | 26, 312, 182 | 13, 50, 17 | 80 |
| 7 | 1,366 | 30, 550, 756, 30 | 15, 85, 57, 3 | 160 |

Each list of maximal valid sets was produced by two different enumeration methods that agree, and re-derived by the
independent routes. The caps always add up to 10a: summed over the odd c ≤ m, 2C(m, c) gives 2^m and C(m − 1, c − 1)
gives 2^(m−2).

**Theorem 6 (class caps).** Let 2 ≤ m ≤ 7 and let c ≤ m be odd. A family of class-c maximal valid sets with a cyclic
realisation has at most 2C(m, c) + C(m − 1, c − 1) members.

Since the class-c members of a realisable family form a realisable family, Theorem 6 gives D(m) for m ≤ 7 by summing
over c. For m = 4, …, 7 the caps are attained: explicit realisable families of size 10a with exactly this class
profile are included, for m = 4, 5 and 6 with linear realisations in [`data/extremal/`](../data/extremal/), and for
m = 7 with a cyclic realisation in [`witnesses/averaging-m5-m8.json`](../witnesses/averaging-m5-m8.json).

Where the numbers come from: at a fixed "cut", the class-c members without a dot at the cut carry distinct "codes"
(there are 2C(m, c) of them), and the members with a dot at the cut carry, within each of two orientations, distinct
"half-codes" (there are C(m − 1, c − 1) of them). So the cap holds at any cut where every half-code used in both
orientations is paid for by an unused code. Appendix A makes this precise. The caps need the triangle condition:
pairwise compatibility alone does not give them. At m = 6, for example, there are pairwise compatible families of 81
maximal valid sets, one of them with 52 members of class 3.

### 4.2 Forbidden families and the assembly

Realisability is not a clause-level condition, so the certificates prove statements about pairwise compatible families
that avoid explicit **forbidden families**: small families of maximal valid sets, each with no cyclic realisation. For
one class c, such a statement reads

> no family of 2C(m, c) + C(m − 1, c − 1) + 1 pairwise compatible class-c maximal valid sets contains none of the
> forbidden families.

**Lemma 7 (assembly).** If every forbidden family has no cyclic realisation, this statement implies Theorem 6 for the
class c. (If they only have no linear realisation, it implies the same bound for families with a linear realisation,
which is enough for Theorem 1.)

*Proof.* A realisable family with more class-c members than the cap has a class-c subfamily of exactly cap + 1 members.
That subfamily is realisable, by restriction. It is pairwise compatible, and it contains no forbidden family, since a
subfamily of a realisable family is realisable and the forbidden families are not. This contradicts the statement. ∎

The forbidden families were found by a core-guided search: solve the statement without them, extract a small
non-realisable subfamily from any solution, forbid it, and repeat. Only their non-realisability matters for the proof
(link (j)).

### 4.3 D(2) to D(5)

- **D(2).** The 10 maximal valid sets at m = 2 are the 10 rotations of the word `FFFF.TTTT.` (all of class 1). Two of
  them are incompatible exactly when one is the other rotated by ±1, so the incompatibility graph is a cycle through
  all 10, and at most 5 of them are pairwise compatible ([`code/checks/d2_bruteforce.py`](../code/checks/d2_bruteforce.py)
  also checks all 2^10 subsets). Pairwise compatibility alone gives D(2).
- **D(3).** Pairwise compatibility alone gives D(3): route C certifies that no 11 of the 28 maximal valid sets at
  m = 3 are pairwise compatible, and route A certifies the class caps 7 and 3 with no forbidden families.
- **D(4) and D(5).** Route A certifies each class cap separately; only the class-3 caps need forbidden families.
  Route C certifies a different statement directly: no family of 21 (m = 4) or 41 (m = 5) pairwise compatible maximal
  valid sets avoids every rotation and reflection image of a few small non-realisable "cores" (two at m = 4, with 5
  and 7 members; three at m = 5, with 3, 6 and 5 members). Route C also certified that each core has no realisation,
  checked this by a search without a SAT solver, and found every core minimal; the reproduction script checks both.

### 4.4 D(6): two routes

**Route X, the all-class route (it needs no per-class assembly).**

**Theorem 8.** Every pairwise compatible family of at least 81 maximal valid sets at m = 6 contains a rotation or
reflection image of one of eight explicit families O_1, …, O_8 (listed in Appendix A). None of the eight has a cyclic
realisation. Hence D(6).

It has three ingredients.
1. A counting identity (Appendix A), valid for every pairwise compatible family, with no realisation assumed. It shows
   that a family with more than 80 members violates a certain inequality (S). The identity and its consequence were
   accepted by fresh Codex and Gemini referees; the two injectivity facts it uses were checked in detail by a Codex
   referee.
2. A certificate. The CNF "a pairwise compatible family that avoids all 312 images of O_1, …, O_8 and violates (S)"
   (7,121 variables, 33,745 clauses) is unsatisfiable: `cake_lpr` accepted the trimmed LRAT proof (73 MB). Two
   controls are satisfiable, with their models checked: the same CNF without the forbidden images, and the CNF whose
   violation of (S) is weakened by one unit. A fresh Codex referee audited all 33,745 clauses of the encoding.
3. The eight families. Each has no cyclic realisation: propagating the triangle condition empties some pair's residue
   set within two rounds. Each is minimal: deleting any member leaves a realisable family. The Codex referee re-checked
   both with its own code, and the reproduction script checks both for all 312 images.

In our records the argument combining the three ingredients was accepted by a fresh Codex referee. Gemini had not
reviewed it before the review of this text, in which Gemini and a fresh Claude referee found no error in either route
to D(6) (§11).

**The per-class route.** Theorem 6 at m = 6, with caps 13, 50 and 17. Class 1 needs no forbidden families. Class 3 uses
806 forbidden families (with 3, 5 or 6 members) and class 5 uses 4,680 (with 3, 4 or 5 members). Two independently
written encoders certify all three caps: route A and route C. Route C re-derived the 520 maximal valid sets, refuted
every forbidden family with its own search (no SAT solver), and wrote its own CNF encoding and its own cardinality
counter. Its controls at 13, 50 and 17 members are satisfiable, and an explicit realisable family of 80 members with
class profile 13, 50, 17 was checked condition by condition. Before the review of this text, the assembly (Lemma 7)
at m = 6 was checked only by Claude referees; it is the m = 7 argument of §4.5 without the case split.


### 4.5 D(7): routes D and E, with route B's records

Theorem 6 at m = 7, with caps 15, 85, 57 and 3 (sum 160).
- **Classes 1 and 7** need only pairwise compatibility. Each class-1 set is incompatible with exactly two others, its
  rotations by ±1, so the 30 class-1 sets carry at most 15 pairwise compatible ones; the 30 class-7 sets carry at most
  3. Both follow from exhaustive searches (routes D and E) and from certificates (route A).
- **Class 3** (550 sets, cap 85, 1,870 forbidden families). Route D partitions the 550 sets into 88 groups of pairwise
  incompatible sets, so a family has at most one member in each group. A family of at least 86 members leaves at most two
  groups unused. Choose two groups a, b containing all of its unused groups and delete its members there; what remains
  is still realisable, so it contains no forbidden family, and it has one member in every group except a and b. So it
  suffices to refute the "cube" {a, b} for each of the C(88, 2) = 3,828 pairs. All 3,828 cube instances are
  unsatisfiable, each accepted by `cake_lpr`.
- **Class 5** (756 sets, cap 57, 75,450 forbidden families). Route D partitions the 756 sets into 63 groups and observes
  that the partition is invariant under the rotation x ↦ x + 2, of order 15. With this symmetry, 3,300 cubes cover every
  way of leaving at most five groups unused; the cover was also checked mechanically against all 7,028,847 sets of five
  groups. All 3,300 instances are unsatisfiable, each accepted by `cake_lpr`.
- **Route E** encodes every cube of both classes again, with its own encoder. Where route D drops the clauses implied
  by a cube's unit clauses, route E keeps them, and it bounds the unused free groups with a totalizer that counts the
  used ones, where route D uses a sequential counter over the unused ones. It checks route D's inputs with its own
  code (`check7.py`, which `quick`, and so also `full`, runs before route E encodes any cube): its own enumeration
  gives the same 1,366 maximal valid sets and classes; each group file partitions its class into pairwise
  incompatible groups, and the rotation by 2 permutes the class-5 groups; the class-3 list is every pair of groups;
  each of the 468,593 orbits of five-sets of class-5 groups under that rotation has a member that satisfies a cube;
  its own search finds no cyclic realisation of any of the 77,320 forbidden families; and its own clique search gives
  15 and 3 for classes 1 and 7. All 3,828 + 3,300 of its instances are unsatisfiable, each accepted by `cake_lpr`.
  Its author wrote it in the first round of review of this release, after reading the package, route D's code
  included. So the two encoders are separately written but not blind to each other, and they share route D's case
  split and forbidden lists.
- **Route B**, written earlier and separately, certified the same caps with its own encoder and case split: for class
  3 a split of the same shape (one cube for each pair of 88 groups; route D found its own partition into groups,
  without reading route B's), and for class 5 a different split, into 24,213 leaf cubes. Every proof was accepted by
  `cake_lpr`. Routes B, D and E use the same forbidden lists, refuted by separately written code. Only route B's per-case
  verdict tables are included (for class 3 with CNF hashes cut to 16 hex digits), so route B cannot be rerun or
  inspected from this release.
- **The forbidden families.** Route D refuted all 77,320 of them by exhaustive search without a SAT solver, on its own
  derivation of the residue condition. It also refuted the 69,100 families with 3 to 5 members directly from the
  definition of a linear realisation (the reproduction script reruns 69,000 of them: every triple, and the class-5
  families with 4 or 5 members), and certified the 16,930 families with 4 or more members with `cake_lpr`.
- **Review.** The per-class decomposition, the covers and the passage from the caps to D(7) were accepted by fresh
  Codex and Gemini referees, after presentation fixes. The arguments of routes B and D were also checked by fresh
  Claude referees (route E uses route D's covers); the one gap they found (the larger class-5 forbidden families had
  no recorded independent refutation) is closed by route D's refutations above.

For route D, solving, trimming and checking took 1,238 s for class 3 and 29,482 s for class 5, summed over the cubes.
The trimmed LRAT proofs (405.6 MB and 49.1 GB) were deleted after checking; every CNF regenerates deterministically, and
the manifests keep the SHA-256 of every CNF and proof. We reran all of route D's m = 7 certificates on 2026-12-08 with
`reproduce.sh full`: every CNF had its recorded SHA-256, `cake_lpr` accepted a proof of each, and every trimmed proof
came out byte-identical to the recorded one.

In our records (the logs of that run are not in this release), route E was first run during the review, by its
author, with the file paths written into the code: all 7,128 cubes were unsatisfiable and `cake_lpr` accepted every
proof. The code shipped here is that code with the paths turned into arguments and a few checks added (REPRODUCE.md
lists the changes); it writes the same CNF files byte for byte (checked, in our records, for all 7,128 cubes). We ran
it in full on 2026-12-08 and 2026-12-09 with `reproduce.sh`: solving, trimming and checking took 189 s for class 3
and 10,930 s for class 5, summed over the cubes; `cake_lpr` accepted every proof, and, in our records, every trimmed
proof had the same size as in the review's run. The trimmed proofs (423.6 MB and 44.7 GB) were deleted after
checking; the SHA-256 of every CNF and proof is in `certificates/m7/expected-route-e-cubes-c*.tsv`.

### 4.6 Tools, and how to rerun

CaDiCaL 3.1.0 (commit e4d9bd9) writes the LRAT proofs; lrat-trim 0.2.1-rc3 (commit 4231949) trims them; `cake_lpr`
(commit 033aad5), the verified checker of Tan, Heule and Myreen, checks them. Of these tools only `cake_lpr` is
trusted. Route X's encoder builds part of its CNF with two cardinality encoders of the PySAT library (python-sat
1.9.dev25: `ITotalizer`, and `CardEnc.atleast` with the totalizer encoding), so those two are part of route X's
trusted base, like the rest of its encoder (§5). Elsewhere PySAT was used only for exploration and to find group
partitions, which are then checked directly.
`cake_lpr` exits with status 0 even when it rejects a proof, so our scripts accept only its exact output line
`s VERIFIED UNSAT`. A solver run again need not reproduce byte-identical proofs: what is checked is that `cake_lpr`
accepts a proof for each CNF with the expected SHA-256.

To rerun the certificates, see [`REPRODUCE.md`](../REPRODUCE.md) and [`reproduce.sh`](../reproduce.sh).
[`SPEC.md`](../SPEC.md) specifies the finite model for anyone who wants to write their own implementation.

## 5. The trust base

To accept Theorem 1 on the second bands one must accept the items below. The referee acceptances cited here and in §4
were given to earlier write-ups of the same arguments; the text printed here was written for version 2.0.0 (§2). No
referee report is published (§2).

1. the Lean proofs by others merged in the open-math-agents repository: the geometric step (Lemma 1), the first band,
   and the upper bounds, as checked by that project's automated kernel check;
2. Lemmas 2–4, written proofs given in full in §3 (earlier write-ups of Lemmas 3 and 4 were accepted by AI referees
   from two model families);
3. the assembly of the certificates into D(m) (§4.2, §4.4, §4.5 and Appendix A): written arguments, accepted by AI
   referees only. For m = 7 these were Codex and Gemini referees. For m = 6, the all-class route's identity was accepted
   by Codex and Gemini referees and its assembly by a Codex referee; the per-class route's assembly, before the review
   of this release, only by Claude referees (§4.4);
4. `cake_lpr` and its build;
5. that the CNF files say what §4 says. The encoders are unverified Python, and route X's includes two of PySAT's
   cardinality encoders (§4.6). For every m from 3 to 6, two independently written encoders, both included, produce
   instances that are all unsatisfiable; the second was written from a specification only, without reading the first.
   At m = 7, classes 3 and 5 rest on two included encoders, routes D and E, whose instances are all unsatisfiable.
   They share route D's case split and forbidden lists, which route E checks with its own code, and route E was
   written after route D, by an author who had read it. Route B's recorded verdicts corroborate them (its code is not
   included; for class 5 its case split differs from route D's). Classes 1 and 7 rest on route A and two exhaustive
   searches (routes D and E). This is corroboration, not a logical guarantee: two different mistakes could each make
   an instance unsatisfiable;
6. the lists of maximal valid sets (two enumeration methods agree at every m, and the independent routes re-derived
   them);
7. the refutations of the forbidden families: for m ≤ 6, exhaustive searches without a SAT solver by two separately
   written programs (one for cyclic, one for linear realisations); at m = 7, two separately written exhaustive searches
   (routes D and E), each of which refutes cyclic realisations of every family, with route D's linear search and its
   `cake_lpr` certificates as further checks (§2(j)); route B's refutation code is not included;
8. the case covers at m = 7 (argued in writing and refereed; the class-5 cover was also checked mechanically, by
   routes D and E separately);
9. D(2): the short argument of §4.3, also checked by brute force;
10. the scripts that run the checks and compare their results (`reproduce.sh`, `code/checks/compare_manifest.py`,
    `cnf_same.py` and `refute_lists.py`, and route D's `audit.py`): unverified glue, which decides whether
    `REPRODUCTION OK` is printed. They are short and can be read.

Not trusted: CaDiCaL, lrat-trim, and PySAT apart from the two encoders of item 5. No human has refereed any part of
this work. Nothing in this release is formalised in a proof assistant.

For the first bands, Theorem 1 rests only on links (b) and (c) of §2, both merged in Lean.

## 6. What is new and what is not

As far as we know, from the public record as it stood on 2026-12-10, re-checked for version 2.0.1 (version 2.0.0 used
the record of 2026-12-08). "Earlier" means published before version 2.0.0, which was released on 2026-12-10.

- **New:** the lower bound for 161 ≤ N ≤ 166, hence α(N) = 7π/8 there. No earlier public result covers these six
  values at any level of rigour, alone or combined with other public results (see the item on n = 8 below), and on
  2026-12-10 no public source other than this repository did.
- **First by level of checking:** for 81 ≤ N ≤ 84 and 161 ≤ N ≤ 168, where no Lean proof was public when version 2.0.0
  was released, nor on 2026-12-10, the proofs here are the first public proofs by SAT computation whose SAT steps are
  all checked by a verified proof checker. Before version 2.0.0 the public evidence there was a SAT and backtracking
  computation by Sean Hiseman (81–84; in his words, "none comes with an LRAT or Lean proof"; Christopher Hamilton had
  reported the maximum 80 at n = 7 on 2026-12-02, from exploratory runs that he did not publish, see n = 7 below),
  such a computation combined with the bounds for each class (167–168; see n = 8 below), or nothing (161–166). So
  outside 161–166 these are not the first proofs: they re-prove, with every SAT step checked, what computations
  without LRAT or Lean proofs had shown. Version 2.0.0 made this claim for 85–88 and 169–176 too, from the record of
  2026-12-08; that was out of date at its release, since Christopher Hamilton's Lean proof of 2026-12-09 (below)
  already covered them. Also, the second bands of n = 7 (81–128) and n = 8 (161–256) are each proved here, as a whole,
  for the first time with every SAT verdict checked by a verified proof checker.
- **Not new:**
  - every first band: `dynamicwebpaige` (pull request #159027, opened 2026-11-30; its file merged through #174897 on
    2026-12-03);
  - the upper bounds: Szekeres (1941) and Sendov (1995), in Lean by `graydeveloper01` (merged 2026-11-27); the values at
    N = 2^n − 1 and 2^n: Erdős and Szekeres (1960);
  - the second bands for n ≤ 5 (N ≤ 32): earlier public results include Lean proofs by `jerrylijize1224-star` (every
    N ≤ 32); §10 lists other earlier small cases;
  - the second band for n = 6 (41–64): first proved in public by Sean Hiseman's L(11) = 40 (2026-12-03), with N ≥ 49
    also covered by `dynamicwebpaige`'s general bound N ≤ 6·2^(n−3), merged the same day. The day before, Christopher
    Hamilton had reported the maximum 40 from exploratory runs that he did not publish, and his Lean bounds for each
    class (2026-12-02, below) add up to 41 at n = 6, so that with the reduction in his own development they already
    implied N ≥ 42, although nobody wrote the sum down before 2026-12-07 (Hiseman, below). `dynamicwebpaige`'s open
    pull request #187698 also proves the band in Lean, and so does Christopher Hamilton's Lean proof of the formula for
    every N ≤ 64 (2026-12-09, below);
  - the second band for n = 7 (81–128): first proved in public by Sean Hiseman's L(13) = 80 (2026-12-06), after
    Christopher Hamilton had reported the maximum 80 on 2026-12-02, from exploratory runs that he did not publish
    (below). Hiseman's README describes the method as "grade-by-grade SAT with core-guided refinement (grading by
    Ezio99), independently re-verified"; his paper says that "Every finite verdict below is an exhaustive SAT or
    backtracking check; none comes with an LRAT or Lean proof"; and in a note on the discussion board of the open step
    (2026-12-06) he writes that "All finite verdicts are SAT/backtracking/LP checks, not LRAT or Lean proofs". For
    N ≥ 89 there is also `Ezio99`'s Lean bound N ≤ 11·2^(n−4), and for N ≥ 97 `dynamicwebpaige`'s merged one. For
    N ≥ 85 the public record also had Christopher Hamilton's Lean bounds for each class (2026-12-02, below), which add
    up to 84 at n = 7, so that with the reduction in his own development they already implied N ≥ 85, although nobody
    wrote the sum down before 2026-12-07; `Ezio99`'s exhaustive computation that at most 84 maximal valid sets at
    m = 6 are pairwise compatible (2026-12-04), which bounds every labelling at n = 7 by 84; Hiseman's general written
    bound (2026-12-07; below), which at m = 6 gives L(13) ≤ 84; and, from 2026-12-09, Christopher Hamilton's Lean
    proof (below);
  - the second band for n = 8 above 166. Hiseman's general written bound (2026-12-07), evaluated at m = 7, gives
    L(15) ≤ 168; with `dynamicwebpaige`'s merged geometric step this covers N ≥ 169 (his own stated corollary gives
    N ≥ 171). His argument bounds each grade separately, at m = 7 by 15, 87, 63 and 3 for the grades 1, 3, 5 and 7;
    these bounds for each grade had been proved in Lean five days earlier by Christopher Hamilton (2026-12-02, below).
    With Hiseman's computation that at most 85 points have grade 3 at m = 7 (2026-12-06), this gives
    L(15) ≤ 15 + 85 + 63 + 3 = 166. So the public record already implied N ≥ 167, although nobody had written this
    down. Hamilton's Lean proof of 2026-12-09 covers N ≥ 169, `Ezio99`'s Lean bound N ≥ 177, and `dynamicwebpaige`'s
    merged bound N ≥ 193.
- **Christopher Hamilton's results.** In his repository erdos504-lean (Lean 4; run by its author, we have not built
  it), Christopher Hamilton (`hamiltoneyeinc`):
  - proved on 2026-12-02 (version 0.1.0), for the labellings of the geometric step, the bound
    ((2n − 1) − f)·|V_f| ≤ 2(2n − 1)·C(n − 1, f) on the number |V_f| of points of class f: the bound for each class
    that Sean Hiseman's general written bound sums, five days before Hiseman stated it;
  - stated in the same version, in a file header but without a proof there, the bound N ≤ 2^(n+1)/3 for these
    labellings for n ≥ 4, and reported in its research notes, from exploratory SAT/CP-SAT runs that it does not
    include and that are not machine-checked, exact maxima of 20, 40 and 80 points at n = 5, 6 and 7, and largest
    classes matching 2C(n − 1, f) + C(n − 2, f − 1) in all 11 pairs (n, f) he tested;
  - proved on 2026-12-09 (version 0.2.0, before our version 2.0.0): the sum of these bounds over the classes, each
    rounded down, as a bound on N, which equals Hiseman's general written bound (84 at n = 7 and 168 at n = 8), and
    3N < 2^(n+1); with them, α(N) = (1 − 1/n)π for every n ≥ 3 and every N ≤ 2^n above that sum, which covers
    85 ≤ N ≤ 128 and 169 ≤ N ≤ 256 but not 81–84 or 161–168; and the formula for every N ≤ 64.
- **The class profile.** Our earlier note on 33 ≤ N ≤ 40 recorded the numbers 2C(m, c) + C(m − 1, c − 1) as the class
  profile of the largest second-band configurations we had found (erdos-504-n33, version 1.0.0, 2026-12-01, §6: "We
  have no proof"). On 2026-12-02 Christopher Hamilton reported, from exploratory runs (above), that the largest classes
  he found matched 2C(n − 1, f) + C(n − 2, f − 1), which is this profile with m = n − 1 and c = f, in all 11 pairs
  (n, f) he tested. `Ezio99` computed the largest classes for labellings with the triangle condition for m ≤ 5 and
  conjectured these numbers as an upper bound for every class (2026-12-04), noting that the bound fails without the
  triangle condition. Sean Hiseman's addendum uses this grading, crediting him, and proves by computation the bounds 50
  and 17 for classes 3 and 5 at m = 6, which give L(13) = 80, and 85 for class 3 at m = 7 (2026-12-06). Theorem 6
  proves the bound for every class, for realisable families, by certificates for every m from 3 to 7 (a short
  argument gives m = 2; §4.3). The one per-class bound in it that was not public before is 57 for class 5 at m = 7;
  with the public bounds for the other classes it is exactly what gives 161 ≤ N ≤ 166. The bound is false for
  families that are only pairwise compatible (§4.1).
- **General bounds.** We claim no general bound. The best public bounds below 2^n for every n are others':
  `dynamicwebpaige`'s N ≤ 6·2^(n−3) (merged in Lean), `Ezio99`'s N ≤ 11·2^(n−4) (Lean, in his repository) and Sean
  Hiseman's written L(2m + 1) < (4/3)·2^m (2026-12-07), the first published proof of a bound of this form. On
  2026-12-02 Christopher Hamilton had stated such a bound, N ≤ 2^(n+1)/3, without a proof; he proved it in Lean, as
  3N < 2^(n+1), on 2026-12-09, with the sum of his bounds for each class (above).
- **Independent work.** The records of our first certifications were completed by 2026-12-01 and are covered by that
  day's timestamp (§9): for D(6), those of the per-class route (route A); for D(7), route A's classes 1 and 7 and route
  B's class-5 cubes. Route B's class-3 records are covered only through a hash prefix. A reader can check the date of
  that timestamp's root, but not, without its unpublished manifest, which files it covers. Route D's re-check of D(7)
  finished later that day; that timestamp holds only a draft of its summary, written before its class-5 run had
  finished. The timestamp of 2026-12-08 holds only files changed since about 2026-12-03, and shows only that they
  existed by 2026-12-08. Among them are later copies of some of route D's records (its final summary, its written
  argument, the two referee reports kept with it, and part of its code and data) and the log of a re-audit
  (2026-12-04) of route D's class-5 certificate manifest, which gives that manifest's SHA-256. Route X's own records are
  in none of our timestamps; its certificate (2026-12-02) is covered only through our status notes in the timestamps of
  2026-12-03 and 2026-12-08, which record it with the first 16 hex digits of the SHA-256 of its CNF and of its trimmed
  proof. Route E's records are in none of them (route E was written and run in the review of 2026-12-08, after the last
  timestamp). This is our own account of independent work, which a reader cannot check without the manifests (§9). We
  claim no priority over any result that others published first.

## 7. What we do not claim

- A proof of Erdős Problem #504. As far as we know (2026-12-10), Sendov's lower bound is still unproven on part of the
  second band for every n ≥ 9, starting at N = 321; it would follow from D(m) for every m ≥ 8 (§3.5), which is open.
- A converse of Proposition 5: we do not claim that the second-band lower bound implies D(m).
- A formal proof of our part. This release contains no Lean. Lean formalisations of the cases n ≤ 6 exist but are not
  part of it, and nothing here depends on them; there is no completed one for n = 7 or 8 (Christopher Hamilton's of
  2026-12-09 covers 85 ≤ N ≤ 128 and 169 ≤ N ≤ 256; §6).
- That the encoders or the written steps are correct beyond the checks described in §5. No human has refereed this
  work.
- The class caps for families that are only pairwise compatible: they are false there.
- Priority over any result that others published first.

## 8. The open part

D(m) is open for every m ≥ 8. By Proposition 5, proving it for all m ≥ 8 would settle the rest of Erdős Problem #504;
the converse is not known. The next case, D(8), would give α(N) = 8π/9 for 321 ≤ N ≤ 512; it is not proved. Others'
results already give this value for 339 ≤ N ≤ 512: at n = 9 the sum of the bounds for each class is 338 (our
evaluation), and above it the value follows from Sean Hiseman's general written bound with the merged geometric step,
and in Lean from Christopher Hamilton's theorem of 2026-12-09 (§6). So, as far as we know (2026-12-10),
321 ≤ N ≤ 338 is open.

[`STOPS.md`](../STOPS.md) is the companion chapter "Where the general proof stops", for anyone who wants to try the
open part. It sets out barriers to whole families of arguments, statements that looked useful and are false,
each with an explicit counterexample in [`witnesses/`](../witnesses/) and a solver-free checker in
[`checkers/`](../checkers/), the two global approaches we closed, and what a proof would need.

## 9. Timestamps

Three OpenTimestamps commitments, anchored in Bitcoin, are our record that files of this work existed by the dates
below. Each root is the SHA-256 of a manifest that lists the SHA-256 of every committed file. The three OpenTimestamps
proof files are in [`timestamps/`](../timestamps/), so a reader can check that each root was committed in the Bitcoin
blocks listed (the README says how). The manifests are not published, so a reader cannot check which files a root
covers, or what they contained. The commitments prove neither authorship nor correctness, and we claim no priority
from them over results that others published first.

| commitment | root (SHA-256 of the manifest) | Bitcoin block-header attestations (heights) | what it covers, in general terms |
|---|---|---|---|
| 2026-12-01, submitted about 12:29 UTC (142 files) | `d9892ba9bb57317eaa91ce0dca842657f0c5d6b311009179f270896669ed5b6f` | 978338, 978339, 978363, 978371 | the reduction to D(m), the formalisation files of that date, route A's per-class certificate records (every class for 3 ≤ m ≤ 6; classes 1 and 7 for m = 7), route B's class-5 records for m = 7, route B's class-3 records only through a hash prefix, and a draft of route D's summary (§6) |
| 2026-12-03, submitted about 03:51 UTC (1,520 files) | `69d1ba8947ab6ee114267447de78844e8f019359a040ec0f5cfab26eece35df7` | 978568, 978569, 978570, 978608 | the written work on the general case as of that date, with its referee reports, our status notes (§6), and our notes on Sendov's Lemma 4.1 |
| 2026-12-08, submitted about 14:15 UTC (55,222 files) | `94e47443aded2bef030e1d93c480dd10c1ce24d758a90309823ccee102a84d1b` | 979294, 979295, 979304, 979320 | our text files of at most 2 MB, and manifests and SHA-256 lists of at most 50 MB, changed since about 2026-12-03 (some folders skipped), as they stood then: the work on the general case (written arguments, referee reports, and computations with their code, logs and manifests), later copies of some of route D's records (§6), our status notes and the plan for this release; no CNF files or LRAT proofs |

## 10. Credits

Dates are those of the public record, in UTC.

**The problem and the classical results.**
- L. M. Blumenthal posed the problem (1939).
- G. Szekeres (1941): the construction giving α(2^n) ≤ (1 − 1/n)π, and a lower bound for 2^n + 1 points.
- P. Erdős and G. Szekeres (1960): α(2^n) = α(2^n − 1) = (1 − 1/n)π.
- Bl. Sendov (1992) showed that the guess of Erdős and Szekeres fails. Sendov (1995): the formula for every N ≥ 5, and
  the two- and three-cluster constructions that give its upper bounds. His lower bound rests on his Lemma 4.1, whose
  printed proof covers at most three clusters.

**The gap in Sendov's Lemma 4.1, as reported by others.**
- `CollinYuanjieRen`: the first public remark on the gap
  ([Justin Sun Prize PR #300](https://github.com/TheJustinSunPrize/awards/pull/300), 2026-09-16).
- `DF-dan`: an audit of the gap in both 1995 expositions, with an exact four-centre configuration
  ([jsp-000404-sendov-audit](https://github.com/DF-dan/jsp-000404-sendov-audit), 2026-09-20 and 2026-09-27).
- `hruss-software`: the audit `docs/MATH-CHECK.md`, counterexamples to Sendov's four-cluster maximum, and the
  equivalence of the lower bound with his weighted inequality
  ([blumenthal-angles PR #1](https://github.com/NoahPuckett-IO/blumenthal-angles/pull/1), 2026-10-14).
- Noah Puckett (`NoahPuckett-IO`): the one-dimensional model and the reduction to it, his Theorems A and B with their
  Lean proofs, and his statement (R) for n ≤ 3 in Lean and for n = 4 by computation
  ([blumenthal-angles](https://github.com/NoahPuckett-IO/blumenthal-angles)); and the request to mark #504 open
  ([teorth/erdosproblems #494](https://github.com/teorth/erdosproblems/issues/494), 2026-10-26).
- Eonwoo Yoo (`yooeonwoo`): Lean counterexamples to an intermediate count in Sendov's proof, with Lean proofs of the
  endpoints, the upper bounds and N = 5–8 ([erdos-504-sendov-lean](https://github.com/yooeonwoo/erdos-504-sendov-lean);
  Palomar entry PALOMAR-2026-11-30-000038).
- Li Xiang: exact counterexample families to the fixed-s induction in Lemma 4.1, checked in Lean
  ([doi:10.5281/zenodo.24705723](https://doi.org/10.5281/zenodo.24705723), 2026-12-01).
- Sean Hiseman (`SeanHiseman`): a review report questioning the listing of the second band as already solved
  ([open-math-agents issue #184706](https://github.com/lefttosolve2/open-math-agents/issues/184706), 2026-12-02).
- `Kino1994`: a proposal, in an open pull request, to mark formal-conjectures' statement of Sendov's formula as open
  ([formal-conjectures PR #9481](https://github.com/google-deepmind/formal-conjectures/pull/9481), 2026-12-07).

**The statement.**
- `ToshiDad` added Erdős Problem 504 to formal-conjectures, including the definition `minimaxAngle` that Theorem 1 uses
  ([formal-conjectures PR #5156](https://github.com/google-deepmind/formal-conjectures/pull/5156), merged
  2026-10-21), and proved in Lean the Szekeres (1941) bounds and the strict form of the Erdős–Szekeres theorem that the
  file links to ([ToshiDad/erdos-504](https://github.com/ToshiDad/erdos-504), 2026-08-25).

**Small cases, endpoints and upper bounds.**
- `superpilot69`: documented that erdosproblems.com and the introduction of Sendov's 1995 paper print the first-band
  formula with 1 in place of 2 (§1), and gave Lean upper-bound constructions for both branches of the formula
  ([Justin Sun Prize PR #42](https://github.com/TheJustinSunPrize/awards/pull/42), 2026-09-16).
- `zilan520`: α(N) for N = 5–10 and for every power of two, through a finite direction model
  ([Justin Sun Prize PR #100](https://github.com/TheJustinSunPrize/awards/pull/100), 2026-09-16).
- `loding-258`, with `hit1190100321`: every set of 11 points in the plane has an angle of at least 3π/4, so
  α(N) = 3π/4 for 11 ≤ N ≤ 15 ([Justin Sun Prize PR #647](https://github.com/TheJustinSunPrize/awards/pull/647),
  2026-09-17).
- `aznikline`: α(N) for N ≤ 8 and the upper bounds in Lean, and the full formula under one stated hypothesis
  ([jsp-000404-lean](https://github.com/aznikline/jsp-000404-lean); Justin Sun Prize
  [PR #5131](https://github.com/TheJustinSunPrize/awards/pull/5131), 2026-10-23).
- `jerrylijize1224-star`: α(N) for every N ≤ 32, and α(38), α(39) and α(40), in Lean
  ([jsp404-lean-partial](https://github.com/jerrylijize1224-star/jsp404-lean-partial), 2026-11-24 to 2026-12-09).
- Wang Keren (`Patr1ck2005`): α(39) = α(40) = 9π/11 in Lean, and the five-centre case of Sendov's inequality in a
  limiting model ([planar-angle-endpoints](https://github.com/Patr1ck2005/planar-angle-endpoints), 2026-11-21).
- `mavis-codee`: α(2^n) and α(2^n − 1) in Lean ([erdos-504-lean](https://github.com/mavis-codee/erdos-504-lean);
  [formal-conjectures PR #8189](https://github.com/google-deepmind/formal-conjectures/pull/8189), 2026-11-22).
- `ds-new`: Puckett's one-dimensional statement for n = 4 in Lean, so α(N) = 7π/9 for 17 ≤ N ≤ 20
  ([blumenthal-angles PR #5](https://github.com/NoahPuckett-IO/blumenthal-angles/pull/5), 2026-11-04).
- Jackie Chen (`Jackie1021`): Sendov's weighted inequality for four centres in a direction relaxation
  ([jsp000404-lean](https://github.com/Jackie1021/jsp000404-lean), 2026-10-04).
- Christopher Hamilton (`hamiltoneyeinc`): the classical theorems, the first band for every n, the upper part
  3·2^(n−2) < N ≤ 2^n of the second band for every n, and the complete formula for N ≤ 16, in Lean
  ([erdos504-lean](https://github.com/hamiltoneyeinc/erdos504-lean);
  [doi:10.5281/zenodo.24760131](https://doi.org/10.5281/zenodo.24760131), 2026-12-02), and for N ≤ 64 on 2026-12-09;
  his other work on the second band is listed below.
- The endpoints α(2^n) and α(2^n − 1) in Lean in the open-math-agents repository: `senamakel`
  ([#2036](https://github.com/lefttosolve2/open-math-agents/pull/2036),
  [#2320](https://github.com/lefttosolve2/open-math-agents/pull/2320)), `graydeveloper01`
  ([#3084](https://github.com/lefttosolve2/open-math-agents/pull/3084),
  [#3234](https://github.com/lefttosolve2/open-math-agents/pull/3234)) and `drobison00`
  ([#4274](https://github.com/lefttosolve2/open-math-agents/pull/4274)), all 2026-11-27.

**The Lean results this release builds on.**
- `graydeveloper01`: the reduction R1 of Sendov's statement to its two lower bounds, with Lean proofs of both upper
  bounds, the first-band one by a triangle-of-clusters construction of their own
  ([#4746](https://github.com/lefttosolve2/open-math-agents/pull/4746), merged 2026-11-27).
- `dynamicwebpaige`:
  - the first band for every n ([#159027](https://github.com/lefttosolve2/open-math-agents/pull/159027), opened
    2026-11-30; its file merged through [#174897](https://github.com/lefttosolve2/open-math-agents/pull/174897) on
    2026-12-03). Every first band in Theorem 1, and N = 257–320 in its Corollary, is theirs;
  - the labelling model with TB, NZ and WA, and the reduction of the second band to a bound on such labellings, which
    also proves n = 3 and N ≤ 6·2^(n−3) for every n
    ([#171404](https://github.com/lefttosolve2/open-math-agents/pull/171404); merged through
    [#174901](https://github.com/lefttosolve2/open-math-agents/pull/174901) on 2026-12-03);
  - the geometric step from a planar point set to such a labelling (Lemma 1), merged in the same pull request #174901.
    Our proof starts from it;
  - the crossing-graph and potential method of #159027;
  - a split of the open step by n, with Lean proofs for n = 4, 5 and 6
    ([#187698](https://github.com/lefttosolve2/open-math-agents/pull/187698), open).

**Other work on the second band.**
- Sean Hiseman (`SeanHiseman`): the preprint
  [erdos504-sendov-substitution](https://github.com/SeanHiseman/erdos504-sendov-substitution) (2026-12-03, with an
  addendum of 2026-12-06) and the notes in
  [SeanHiseman/open-math-agents](https://github.com/SeanHiseman/open-math-agents/tree/main/research/sendov-h1):
  - the first published proofs for the second band for n = 6 and n = 7: L(11) = 40 and L(13) = 80 (maxima that
    Christopher Hamilton had reported from exploratory runs on 2026-12-02, below), which give α(N) = 5π/6 for
    41 ≤ N ≤ 48 and α(N) = 6π/7 for 81 ≤ N ≤ 96. With earlier work by others he concluded that "Sendov's formula
    holds for every N ≤ 128";
  - the exact substitution capacity; the weighted inequality for configurations with at most seven centres and with
    at most seven odd arcs; at most 85 points of grade 3 at m = 7 (his K = 15);
  - the first published proof of a size bound of the form (4/3)·2^m,
    L(2m + 1) ≤ Σ_{k odd} ⌊2(2m + 1)/(2m + 1 − k)·C(m, k)⌋ < (4/3)·2^m, proved grade by grade (2026-12-07; on
    2026-12-02 Christopher Hamilton had stated a bound of this form without a proof, and had proved the bound for each
    grade in Lean, see below);
  - the Half Lemma route, L(K) ≤ 2·L(K − 2), which is open.
- `Ezio99` ([sendov-second-band](https://github.com/Ezio99/sendov-second-band), 2026-12-04): the bound
  N ≤ 11·2^(n−4) in Lean; the apex inequality
  ([open-math-agents PR #194230](https://github.com/lefttosolve2/open-math-agents/pull/194230)); the exact maximum 84
  of a pairwise compatible family at m = 6, that is without the triangle condition (Sean Hiseman had found a compatible
  family of 84); the largest classes for labellings with the triangle condition for m ≤ 5; and the per-class bound
  2C(m, c) + C(m − 1, c − 1), which he posed for labellings with the triangle condition, noting that it fails without
  it.
- Christopher Hamilton (`hamiltoneyeinc`), in [erdos504-lean](https://github.com/hamiltoneyeinc/erdos504-lean) (its
  Lean proofs run by its author; we have not built it):
  - in Lean, the bound ((2n − 1) − f)·|V_f| ≤ 2(2n − 1)·C(n − 1, f) on the number of points of class f, for the
    labellings of the geometric step (`flipLayer_stride_bound`, version 0.1.0, 2026-12-02): the bound for each grade
    that Sean Hiseman's size bound sums, five days before Hiseman's written version;
  - in the same version, without proofs there: the bound N ≤ 2^(n+1)/3 for these labellings for n ≥ 4, stated in a
    file header; and, in its research notes, from exploratory SAT/CP-SAT runs not included and not machine-checked,
    exact maxima of 20, 40 and 80 points at n = 5, 6 and 7, and largest classes matching
    2C(n − 1, f) + C(n − 2, f − 1) in all 11 pairs (n, f) tested (the class profile of §6);
  - in Lean, in version 0.2.0 ([tag v0.2.0](https://github.com/hamiltoneyeinc/erdos504-lean/tree/v0.2.0),
    2026-12-09): the sum of those bounds as a bound on the number of points (it equals Hiseman's size bound), and
    3N < 2^(n+1); α(N) = (1 − 1/n)π above that sum for every n ≥ 3 (`sendov_band_two_of_uniform_stride`), hence for
    85 ≤ N ≤ 128 and 169 ≤ N ≤ 256; and the formula for every N ≤ 64.
- `charlesbreeze`: a reduction that proves n = 4, 5 and the boundary-edge case for every n ≥ 6
  ([open-math-agents PR #201083](https://github.com/lefttosolve2/open-math-agents/pull/201083), 2026-12-05).
- `kokspudding`: a reduction of the open step to Hiseman's weighted inequality on prime configurations and the
  statement that contracting a module to one of its points does not lower the total weight
  ([open-math-agents PR #225085](https://github.com/lefttosolve2/open-math-agents/pull/225085), 2026-12-07; merged as
  [#238393](https://github.com/lefttosolve2/open-math-agents/pull/238393) on 2026-12-10).
- `absane`: a Lean proof of that statement on contracting modules, in a pull request that passed the project's
  automated check (not merged when we checked, on 2026-12-10)
  ([open-math-agents PR #243550](https://github.com/lefttosolve2/open-math-agents/pull/243550), 2026-12-10).
- `luizfneves404`: the clique formulation that Hiseman's search uses, and the observation that the counting model
  reaches Sendov's bound at n = 5 only with a triangle rule
  ([gist](https://gist.github.com/luizfneves404/5420835031b83ec83adcaa3b177df087), 2026-11-30); `DreamingOfClouds`
  (in a note on the discussion board of the open step, 2026-12-03) and `Ezio99` (2026-12-04) showed the same for the
  labelling model. `luizfneves404` also pointed Puckett's repository to pull request #159027
  ([blumenthal-angles issue #6](https://github.com/NoahPuckett-IO/blumenthal-angles/issues/6)).

**Tools.** `cake_lpr` (Yong Kiam Tan, Marijn Heule, Magnus Myreen and the CakeML developers); CaDiCaL and lrat-trim
(Armin Biere and co-authors); PySAT; Lean and Mathlib, for the merged proofs by others.

## 11. How this was produced

This work was produced by an AI agent pipeline (Claude Code, with Codex and Gemini) directed by **Jon Radoff**, who
takes responsibility for it.
- Claude (Anthropic; Claude Code agents): the research lead, Lemmas 3 and 4 and the written version of Lemma 1, the
  encoders and certification runs, the independent re-implementations, this note and
  [`STOPS.md`](../STOPS.md).
- Codex (OpenAI) and Gemini (Google): the normalisation lemma (found by each independently), and referee reports,
  written in fresh sessions, on the written steps. In STOPS.md, Gemini also gave the constructions behind R2 and R3
  and parts of the reduction for m ≥ 8 described in its section 3.1.
- Qualia, an AI research agent made by Quadrillion Labs: the covering idea behind the doubling route of STOPS.md
  (section 5.2), and the insertion idea noted in its section 6. The versions published here were re-derived and
  checked on our side.

Before the release of version 2.0.0, this note, the code and the data were reviewed by AI referees in fresh sessions,
in two rounds, each by Google Gemini and by a fresh Claude session. The fixes made after the second round were checked
again by both; the changes made after that check (most of them asked for by it), among them the text on the third
timestamp (§6, §9), were checked once more by Google Gemini and by a fresh Claude session. Their findings were fixed or
are stated in the text as limits of the release, except a few that we judged mistaken and a few minor ones in the
reproduction script, which version 2.0.1 fixes. The few edits made after that last check, most of them asked for by
it, were not reviewed again. The changes of version 2.0.1, which the README lists and which leave the written steps
as they were, were checked before its release only by two fresh Claude sessions, one for the facts and one for the
credits; the fixes made after that check were not reviewed again. The first round's Claude referee also wrote its own
encoder for the m = 7 cubes, which is included as route E. No human
refereed the work. §5 says exactly what was checked and how: a verified checker for the SAT proofs, separately written
second encoders for every m from 3 to 7 (at m = 7 for classes 3 and 5, written after the first by a referee who had read
it; classes 1 and 7 there are checked by exhaustive searches instead), and AI referees for the written steps. Errors are
ours; please report them by opening an issue in this repository.

## 12. How to cite

Please cite this repository; [`CITATION.cff`](../CITATION.cff) has the details, and the README has a BibTeX entry. The
note is licensed CC BY 4.0 ([`LICENSE-note.md`](../LICENSE-note.md)); the code and data are MIT
([`LICENSE`](../LICENSE)).

## References

- L. M. Blumenthal, *Metric methods in determinant theory*, Amer. J. Math. 61 (1939) 912–922.
- G. Szekeres, *On an extremum problem in the plane*, Amer. J. Math. 63 (1941) 208–210.
- P. Erdős, G. Szekeres, *On some extremum problems in elementary geometry*, Ann. Univ. Sci. Budapest. Eötvös Sect.
  Math. 3–4 (1960/61) 53–62.
- Bl. Sendov, *On a conjecture of P. Erdős and G. Szekeres*, C. R. Acad. Bulgare Sci. 45 (1992) 17–20.
- Bl. Sendov, *Minimax of the angles in a plane configuration of points*, Acta Math. Hungar. 69 (1995) 27–46,
  doi:[10.1007/BF01874605](https://doi.org/10.1007/BF01874605).
- Bl. Sendov, *Обязательные конфигурации точек на плоскости*, Fundam. Prikl. Mat. 1 (1995), no. 2, 491–516.
- Y. K. Tan, M. J. H. Heule, M. O. Myreen, *Verified propagation redundancy and compositional UNSAT checking in
  CakeML*, Int. J. Softw. Tools Technol. Transfer 25 (2023) 167–184 (`cake_lpr`).
- formal-conjectures, `FormalConjectures/ErdosProblems/504.lean`
  (https://github.com/google-deepmind/formal-conjectures).
- The open-math-agents repository, https://github.com/lefttosolve2/open-math-agents: pull requests #2036, #2320, #3084,
  #3234, #4274, #4746, #159027, #171404, #174897, #174901, #187698, #194230, #201083, #225085, #238393 and #243550, and
  issue #184706.
- S. Hiseman, *The second band of Blumenthal's minimax angle problem: exact substitution capacity, the weighted
  inequality for at most seven centers, and α_N = 5π/6 for 41 ≤ N ≤ 48* (preprint, 2026-12-03; addendum 2026-12-06),
  https://github.com/SeanHiseman/erdos504-sendov-substitution.
- S. Hiseman, research notes on the second band, among them the size bound of 2026-12-07,
  https://github.com/SeanHiseman/open-math-agents/tree/main/research/sendov-h1.
- C. Hamilton, erdos504-lean, https://github.com/hamiltoneyeinc/erdos504-lean: version 0.1.0 (2026-12-02),
  *erdos504-lean: Pure-Kernel Lean 4 Formalization of Erdős Problem #504 (Classical Theorems, Sendov Band 1 & Band 2
  Upper Half, and Planar/Transversal Reductions)*,
  doi:[10.5281/zenodo.24760131](https://doi.org/10.5281/zenodo.24760131); version 0.2.0 (2026-12-09), titled in its
  CITATION.cff *erdos504-lean: Partial Pure-Kernel Lean 4 Formalization toward Erdős Problem #504*,
  https://github.com/hamiltoneyeinc/erdos504-lean/tree/v0.2.0.
- J. Radoff, *Thirty-three points in the plane span an angle of at least 9π/11* (erdos-504-n33, version 1.0.0,
  2026-12-01), doi:[10.5281/zenodo.24702171](https://doi.org/10.5281/zenodo.24702171).

## Appendix A. The all-class route at m = 6

**Words, cuts, codes.** Write each maximal valid set P as its word over ℤ/L (§3.2). Its dots come in pairs x, x + M,
so they form a set Dots(P) of residues in ℤ/M, and the class of P is c = |Dots(P)|. Dots are never adjacent, not even
as residues mod M: if x and x + M + 1 were dots, so would be x + M, next to x + M + 1. Fix a cut
t ∈ {0, …, M − 1}. Slots and dominoes below are sets of residues mod M; letters such as P[t] and P[t − 1] are read at
those positions of ℤ/L.
- The *slots* S_i = {t + 2i + 1, t + 2i + 2}, i = 0, …, m − 1, partition ℤ/M ∖ {t}. A member P with no dot at t has the
  *code* (A, P[t]), where A is the set of slots that contain a dot of P (c slots). There are 2C(m, c) class-c codes.
- The *dominoes* E_j = {t + 2j, t + 2j + 1}, j = 1, …, m − 1, partition ℤ/M ∖ {t − 1, t, t + 1}. A member P with a dot
  at t has the *half-code* H(P), the set of dominoes that contain its other c − 1 dots, and the *orientation* + if
  P[t − 1] = F and − if P[t − 1] = T. There are C(m − 1, c − 1) class-c half-codes.

Two facts hold for any pairwise compatible family (no realisation is assumed): two distinct members never have the same
code, and two distinct members with the same orientation never have the same half-code. Both follow by reading the
letters of the two words from the cut onwards: equal codes (or equal half-codes and orientations) force equal letters at
every position where both words have a letter, so no position has F in one word and T in the other, and the two words
would not be compatible.

**The identity.** For a family F, a class c and a cut t, let n_c be the number of class-c members, δ_c(t) the number
of class-c codes carried by no member, h_c(t) the number of class-c half-codes carried by at least one member, and
both_c(t) the number carried by members of both orientations. Then, for every t,

    n_c = (2C(m, c) − δ_c(t)) + h_c(t) + both_c(t).

Summing over the odd c ≤ m (Σ_c 2C(m, c) = 2^m and Σ_c C(m − 1, c − 1) = 2^(m−2)), the inequality

    (S)   Σ_c max_t (δ_c(t) − both_c(t)) ≥ 0

holds if and only if N ≤ 2^m + Σ_c max_t h_c(t). (Since n_c does not depend on t, the identity gives
δ_c(t) − both_c(t) = h_c(t) − (n_c − 2C(m, c)) for every t, so both maxima are attained at the same cuts and
max_t (δ_c(t) − both_c(t)) = max_t h_c(t) − n_c + 2C(m, c); summing over c gives the equivalence.) Since
h_c(t) ≤ C(m − 1, c − 1), (S) implies N ≤ 10a. So **every
pairwise compatible family with more than 10a members violates (S)**. Theorem 8 then follows from the certificate
(§4.4, ingredient 2): no pairwise compatible family that avoids every image of O_1, …, O_8 violates (S) at m = 6.

**The eight families** (m = 6, M = 13, L = 26; one word per member, position 0 first; the same list is in
[`code/route_x/eight_families_m6.json`](../code/route_x/eight_families_m6.json)):

| family | class | members |
|---|---|---|
| O_1 | 5 | `.F.T.F.T.FFFF.T.F.T.F.TTTT`, `.F.T.FF.TT.FF.T.F.TT.FF.TT`, `.TT.FFF.T.F.T.FF.TTT.F.T.F`, `F.T.F.TT.FF.TT.F.T.FF.TT.F`, `F.T.F.TTTT.F.T.F.T.FFFF.T.` |
| O_2 | 5 | `.F.T.F.T.FFFF.T.F.T.F.TTTT`, `.F.TT.F.TT.FF.T.FF.T.FF.TT`, `F.T.F.TTTT.F.T.F.T.FFFF.T.`, `F.T.FF.T.FF.TT.F.TT.F.TT.F`, `FFF.T.F.T.F.TTTT.F.T.F.T.F` |
| O_3 | 3 | `.F.T.FFFFFFFF.T.F.TTTTTTTT`, `.FF.TT.FFFFFF.TT.FF.TTTTTT`, `F.TT.FFFFFF.TT.FF.TTTTTT.F`, `F.TTTT.FFFFF.T.FFFF.TTTTT.`, `FFF.T.FFFFF.TTTT.F.TTTTT.F` |
| O_4 | 3 | `.F.TTT.FFFFFF.T.FFF.TTTTTT`, `.FF.TTTT.FFFF.TT.FFFF.TTTT`, `F.TTTT.FFFF.TT.FFFF.TTTT.F`, `F.TTTTTT.FFF.T.FFFFFF.TTT.`, `FFF.TTT.FFF.TTTT.FFF.TTT.F` |
| O_5 | 3 | `.F.TTT.FFFFFF.T.FFF.TTTTTT`, `.FF.TTTT.FFFF.TT.FFFF.TTTT`, `.FFF.T.FFFFFF.TTT.F.TTTTTT`, `.FFFF.TT.FFFF.TTTT.FF.TTTT`, `F.TTTT.FFFF.TT.FFFF.TTTT.F`, `F.TTTTTT.FFF.T.FFFFFF.TTT.`, `FFF.TT.FFFF.TTTT.FF.TTTT.F`, `FFFFF.T.FFF.TTTTTT.F.TTT.F` |
| O_6 | 5 | `.F.T.F.T.FFFF.T.F.T.F.TTTT`, `.TTTT.F.T.F.T.FFFF.T.F.T.F`, `F.T.FF.TTT.F.T.F.TT.FFF.T.` |
| O_7 | 5 | `.F.T.F.T.FFFF.T.F.T.F.TTTT`, `.F.T.FF.TT.FF.T.F.TT.FF.TT`, `.T.FFFF.T.F.T.F.TTTT.F.T.F`, `F.T.F.TT.FF.TT.F.T.FF.TT.F`, `F.T.F.TTTT.F.T.F.T.FFFF.T.` |
| O_8 | 5 | `.F.T.F.T.FFFF.T.F.T.F.TTTT`, `.F.T.FF.TT.FF.T.F.TT.FF.TT`, `.FF.TT.F.T.FF.TT.FF.T.F.TT`, `.FFFF.T.F.T.F.TTTT.F.T.F.T`, `F.T.F.TTTT.F.T.F.T.FFFF.T.` |

Their rotation and reflection images number 52, 26, 26, 26, 26, 52, 52 and 52, which makes 312 in all. Each family is
pairwise compatible and has no cyclic realisation, and every one-member deletion of it has one. The eight were
found by minimising over a pool of 354 orbits of obstructions; we do not know whether fewer would do.

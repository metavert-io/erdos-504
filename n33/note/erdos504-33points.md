# Thirty-three points in the plane span an angle of at least 9π/11

**Jon Radoff** (results produced by an AI agent pipeline under his direction; see §8). Version 1.1.1, 2026-12-01 (v1.0, 2026-11-30; v1.1 adds the priority statement below; v1.1.1 adds credits to earlier work in §1.2 and §8).

## Summary

For a finite set P of points in the plane let A(P) be the largest angle ∠xzy over distinct x, z, y ∈ P, and let
α(N) be the infimum of A(P) over all N-point sets (it need not be attained). Blumenthal asked for α(N); Szekeres (1941) and Erdős and
Szekeres (1960) found α(2^m) = (1 − 1/m)π; Sendov (1995) published a formula for every N ≥ 5:

> α(N) = (1 − 2/(2m+1))π for 2^m < N ≤ 2^m + 2^(m−2), and α(N) = (1 − 1/(m+1))π for 2^m + 2^(m−2) < N ≤ 2^(m+1)
> (m ≥ 2; Sendov's Theorem 4.1, p. 42, where m is called n. Equation (1.1) on p. 27 misprints 2/(2m+1) as
> 1/(2m+1).)

Sendov's constructions (Lemma 4.3: two or three clusters of points) prove the upper bounds. The lower bounds rest on his Lemma 4.1, whose printed proof covers
only configurations with at most three clusters (§1.2). This note gives an independent proof of the lower bound
for the first open range of Sendov's formula, m = 5:

**Theorem 1 (written proof, no SAT solver).** Every set of 33 points in the plane has an angle of at least 17π/21.

**Theorem 2 (computer-assisted).** Every set of 33 points in the plane has an angle of at least 9π/11.

**Corollary.** α(N) = 9π/11 for 33 ≤ N ≤ 40.

The upper bound α(N) ≤ 9π/11 for N ≤ 40 is Sendov's three-cluster construction.

**Priority (v1.1).** The corollary is not new. On 2026-11-30 at 15:28 UTC, before this note was public,
`dynamicwebpaige` posted a Lean proof of the lower bound on the whole first band of Sendov's formula, for every m
(more than 2^m points span an angle of at least (1 − 2/(2m+1))π), as pull request #159027 to the open-math-agents
repository (file `proofs/Erdos504.erdos_504.variants.sendov.R1.H2.lean`, head `71b456e`; see References). It is not merged yet; we compiled it with that project's checker on 2026-12-01, and the Lean kernel
accepts it with the axioms propext, Classical.choice and Quot.sound only. Together with the constructions merged
there it gives α(N) = 9π/11 for 33 ≤ N ≤ 40 and the value on every later first band. Its method (a crossing graph
of the curves t ↦ ⟨p, e^{it}⟩, an uncrossing lemma for closed walks and an integer potential) is different from ours.
Our proof was found independently. We keep this note for its method: Theorem 1 is a written argument in Puckett's
one-dimensional model, and the proof of Theorem 2 establishes (★_{11/2}) of §2, which is Puckett's one-dimensional
statement (R) for n = 5 in his notation: stronger than the geometric bound, and not covered by the Lean proof.

Before that pull request, for N = 39 and N = 40 the corollary was already known: Wang Keren (GitHub `Patr1ck2005`, repository `planar-angle-endpoints`, file
`lean/enclosed/src/ThirtyNine.lean`, theorems `guaranteed_thirty_nine` and `alpha_thirty_nine`, and
`FortyExact.lean`, 2026-11-21; these theorems are not mentioned in that repository's README, and we have not built
them) proved α(39) = α(40) = 9π/11 in Lean, and `jerrylijize1224-star` (2026-11-26, `FortyExact.lean`) proved
α(40) = 9π/11 in Lean. Earlier lower bounds for 33 ≤ N ≤ 38:
(2117/2645)π ≈ 0.8004π, proved in Lean by `jerrylijize1224-star`, and 13π/16 = 0.8125π, which follows from Noah
Puckett's CP-SAT computations (largest family 32 on the grid (16, 3); not certified — his independent SAT check
left one case open — and stated in his notes to cover π/λ ≤ 16/3). Theorem 1 gives 17π/21 ≈ 0.8095π by a written
argument without a solver; Theorem 2, and the Lean proof above, supersede all of these.

Status: not refereed (the checks described below are our own and AI reviews), not formalised in a proof assistant. Theorem 1 uses one finite combinatorial lemma checked by
a 20-second exhaustive enumeration (§3.3). Theorem 2 rests in addition on 23 UNSAT certificates checked by the
formally verified LRAT checker `cake_lpr`, for CNF files produced by two separately written encoders (§5).

## 1. Background

### 1.1 Notation
Fix λ ∈ (0, π] and put t = π/λ. Measure directions in units of λ, so the circle of directions is ℝ/2tℤ and a
half-turn has length t. The condition "every angle of P is at most π − λ" is written A(P) ≤ π − λ.

If A(P) ≤ π − λ, then also A(P) ≤ π − λ′ for every λ′ ≤ λ. Hence it suffices to bound |P| when t lies in a band.

### 1.2 The gap in Sendov's Lemma 4.1
Sendov (Acta Math. Hungar. 69 (1995) 27–46) reduces the lower bound to Lemma 4.1 (pp. 37–40), a bound on
"generalized configurations" with s clusters, proved by induction on s. The cases s = 2 and s = 3 are argued. For
s = 4 (p. 39) the text only asserts where the maximum is attained, and for s ≥ 5 it says "Let the lemma be proved
for s − 1, then for s we have two cases" and lists claimed maximisers without using the induction hypothesis. Since
an arbitrary N-point set is the case s = N, the missing step is the whole lower bound. The claimed s = 4 maximiser
c.2 is also false: for u = 15/2 (Sendov's parameter: angles ≤ (1 − 2/u)π, here m = 3) the four centres (−1, 0), (1, 0), (0, 1/2), (0, 0.51) give weight
4 + 4 + 1 + 1 = 10 > 9 = 2^m + 2^(m−3) (the lemma's final bound, 10, survives).

This was found before us. `CollinYuanjieRen` remarked on it in Justin Sun Prize PR #300 (2026-09-16), with a
weight-10 profile at u = 15/2 (their t = 15/4). `DF-dan` (github.com/DF-dan/jsp-000404-sendov-audit) found the same
gap in the Russian exposition (Fundam. Prikl. Mat. 1 (1995) 491–516, Lemma 4.12; 2026-09-20) and in Lemma 4.1
of the Acta paper (2026-09-27), and certified a four-centre configuration of weight 10 at u = 15/2 in exact rational
arithmetic.
`hruss-software` gave a full audit (`docs/MATH-CHECK.md` in github.com/NoahPuckett-IO/blumenthal-angles, PR #1,
2026-10-14), including two s = 4 counterexamples (the one above, and 20 > 18 at u = 9.99) and the observation that
the Russian exposition has the same gap. `yooeonwoo` gave Lean
counterexamples to the s.2 maxima. Wang Keren (`Patr1ck2005`) proved, in a limiting model, that configurations
with at most five centres satisfy Sendov's bound. We re-read pp. 28–41 of the paper and agree with the audit.

Sendov's formula is still believed (no counterexample is known; extensive searches by `hruss-software` and by us
reach the bound and never exceed it). What was missing is a proof of the lower bound for 2^m < N ≤ 2^(m+1),
m ≥ 5, except for the cases cited above. The first band, 2^m < N ≤ 2^m + 2^(m−2), is now covered for every m by the
Lean proof of pull request #159027.

## 2. The one-dimensional model (Puckett)

This section restates results of Noah Puckett (github.com/NoahPuckett-IO/blumenthal-angles, `docs/STEP5-NOTES.md`,
the sections titled "Attempt 3" and "Attempt 4", 2026-10-15 to 2026-10-21; formalised there in Lean as `card_le_of_statementR`,
`card_le_of_c_eq_one`, `card_le_two_of_c_eq` and `exists_witness`). We re-derived each proof.

**Definitions.** A *member* (for a given t) is a function σ: ℝ/2tℤ → {+1, −1} with σ(x + t) = −σ(x) whose runs
(maximal arcs of constant sign) all have length ≥ 1. Two members σ, τ are *compatible* if σ = −τ on some open arc of
length 1. A *family* is a set of pairwise compatible members. The *class* c(σ) is the number of sign changes of σ
in a half-turn. It is odd (because σ(x + t) = −σ(x)) and c ≤ t (c runs of length ≥ 1 fill a half-turn).

**Proposition 2.1 (reduction; Puckett).** If A(P) ≤ π − λ, then P has at most as many points as some family of
members for t = π/λ.

*Proof.* For p ∈ P let V(p) ⊂ ℝ/2tℤ be the set of directions from p to the other points, labelled +, and
V(p) + t the antipodal directions, labelled −; let W(p) be their union. A direction v(p, q) ∈ V(p) and an
antipodal direction v(p, r) + t are π − ∠qpr ≥ λ apart (t ≥ 1 apart if q = r), i.e. **points of W(p) with opposite labels are at
distance ≥ 1** (in particular no direction carries both labels). Following the Lean version, let σ_p(x) be the
label of the last point of W(p) at or before x + 1/2 (going round the circle). Shifting x by t maps W(p) onto
itself with the labels exchanged, so σ_p(x + t) = −σ_p(x). σ_p changes sign only where x + 1/2 reaches a point w
whose predecessor in W(p) has the other label; for consecutive such points w₁, w₂, the point w₂ and its
predecessor (which is at or after w₁) are ≥ 1 apart, so w₂ − w₁ ≥ 1 and every run has length ≥ 1. For p ≠ q put
x = v(p, q); it is in V(p) (label +) and, as v(q, p) + t, in V(q) + t (label −). For y in the open arc
(x − 1/2, x + 1/2), every point of W(p) in [x, y + 1/2] lies within distance < 1 after x and so has label +; hence
σ_p(y) = +1, and likewise σ_q(y) = −1. So σ_p and σ_q are opposite on an open arc of length 1; in particular
p ↦ σ_p is injective and its image is a family. ∎

So it suffices to prove: **(★_T) every family for t < T has at most 32 members**, with T = 21/4 for Theorem 1 and
T = 11/2 for Theorem 2. (If a 33-point set had A(P) < π − π/T, put λ = π − A(P) > π/T; then t = π/λ < T and
33 ≤ 32.) A family for t is also a family for every t′ ≥ t (rescale the circle by t′/t ≥ 1), so it suffices to
treat t ∈ [5, T). Then the classes are 1, 3 and 5, and we write 𝓕 = 𝓕₁ ⊔ 𝓕₃ ⊔ 𝓕₅.

**Lemma 0 (Puckett; also Gemini).** If σ and τ are compatible, they are opposite on an open arc of length 1 on
which neither changes sign.

*Proof.* Let B be an open arc of length 1 with σ = −τ on B. Each of σ, τ changes sign at most once in B (runs ≥ 1),
and since στ is constant on B they change at the same points. If neither changes in B, take B. Otherwise both
change at some y ∈ B; neither changes in (y − 1, y), and σ = −τ just left of y, so take (y − 1, y). ∎

**Theorem A (Puckett).** |𝓕₁| ≤ ⌊2t⌋. For t < 11/2 this is ≤ 10.

*Proof.* A class-1 member is +1 exactly on a half-open half-turn [u, u + t). For two of them, with u-values at
circular distance d ≤ t on ℝ/2tℤ, the product is −1 exactly on two antipodal arcs of length d. So they are
compatible iff d ≥ 1, and a circle of length 2t holds at most ⌊2t⌋ points pairwise ≥ 1 apart. ∎

**Theorem B (Puckett).** If n is odd and t = n + ε with 0 ≤ ε < 1/2, a family of class-n members has at most 2
members. For n = 5 and t < 11/2: |𝓕₅| ≤ 2.

*Proof.* Work on the half-turn circle T = ℝ/tℤ, where each member has n sign changes, consecutive ones between
1 and 1 + ε apart. Suppose f, g, h are pairwise compatible. By Lemma 0 there is an arc A = (a, a + 1) on which f
and g do not change and f = −g. The changes y₁ < … < y_n of f after a satisfy a + k ≤ y_k ≤ a + t − (n − k) =
a + k + ε, so each *slot* Σ_k = [a + k, a + k + ε] (1 ≤ k ≤ n) holds exactly one change of f, and likewise of g.
Put G_k = (a + k + ε, a + k + 1) for 1 ≤ k ≤ n − 1 and G₀ = (a + ε, a + 1 − ε) ⊂ A (non-empty as 2ε < 1); since f
and g change once in each slot and nowhere else, f = −g on every G_k. By Lemma 0 for (f, h) there is an arc
A′ = (b, b + 1) free of changes of f and h with h = −f; it lies in one run of f, so b ∈ [y_k, y_{k+1} − 1] ⊂ Σ_k for
some k, or b ∈ [a − ε, a + ε]; either way A′ ⊃ G_k for some k (G₀ in the second case), and there h = −f = g with no
change of h. In the same way h = −g, with no change of h, on some G_j, so j ≠ k. G_k and G_j cut T into two closed
arcs R₁, R₂ containing all changes of h; say R₁ contains s of the slots (1 ≤ s ≤ n − 1). R₁ consists of its s slots and
what lies between them — s − 1 gaps of length 1 − ε, or, if G₀ lies inside R₁, s − 2 such gaps plus G₀ and its two
flanking pieces of length ε — and, if R₁ borders G₀, one more piece of length ε. In every case
|R₁| ≤ (s − 1) + 2ε < s, so R₁ holds at most s changes of h. The product hg is +1 on G_k and −1 on G_j, so it changes sign an odd number of times
in R₁; as g changes s times there, h changes a number ≢ s mod 2 of times in R₁, hence at most s − 1. Likewise at
most n − s − 1 in R₂: in all at most n − 2 < n changes. Contradiction. ∎

Therefore **(★_T) follows from |𝓕₃| ≤ 20 for t ∈ [5, T).** The rest of the note proves this.

**Jump sequences.** A class-c member is described by a strictly increasing sequence (x_k)_{k∈ℤ} with
x_{k+c} = x_k + t, x_{k+1} − x_k ≥ 1, and σ = (−1)^k on (x_k, x_{k+1}). The sequence is determined up to shifting
the index by an even number.

**Lemma 2.2 (necessary condition for compatibility; Gemini).** If σ and τ (jump
sequences x, z) are compatible, then for every integer r there is a k with |x_k − z_{k+2r}| ≥ 1.

*Proof.* Suppose |x_k − z_{k+2r}| < 1 for all k; re-index z so that r = 0. By Lemma 0 some run (x_i, x_{i+1}) of σ
and some run (z_j, z_{j+1}) of τ of opposite signs (so j + 1 ≡ i mod 2) overlap in an interval of length ≥ 1,
that is, z_{j+1} ≥ x_i + 1 and x_{i+1} ≥ z_j + 1. If j + 1 ≤ i, then z_{j+1} ≤ z_i < x_i + 1. If j + 1 > i, then
j + 1 ≥ i + 2, so z_j ≥ z_{i+1} > x_{i+1} − 1. Either way a contradiction. ∎

## 3. Proof of Theorem 1: |𝓕₃| ≤ 20 for t ∈ [5, 21/4)

Write t = 5 + δ with 0 ≤ δ < 1/2.

### 3.1 Slicing (Gemini)
For θ ∈ ℝ/tℤ let B(θ) be the set of members of 𝓕₃ with a sign change in [θ, θ + 1) (positions taken mod t).
A member has three sign changes mod t, pairwise at distance ≥ 1, so the windows (x_k − 1, x_k] are disjoint and

  ∫_{ℝ/tℤ} |B(θ)| dθ = 3 |𝓕₃|.                                                                                (3.1)

### 3.2 The slice embeds in a cylinder (Gemini; checked line by line)
Put L = t − 2, P = t − 1, C = 2P = 8 + 2δ and H = t − 3 = 2 + δ.

**Lemma 3.1.** B(θ) embeds in the flat cylinder (ℝ/Cℤ) × [0, H] so that distinct members go to points at
ℓ₁-distance ≥ 2, i.e. d_C(s₁, s₂) + |w₁ − w₂| ≥ 2, where d_C is the distance on ℝ/Cℤ.

*Proof.* Rotate so that θ = 0. Split B(0) into B⁺ (an even-indexed change x₀ ∈ [0, 1); then
x₁ ≥ 1, x₂ ≥ 2, x₂ ≤ x₀ + t − 1 < t) and B⁻ (an odd-indexed change z₁ ∈ [0, 1); then z₂ ≥ 1, z₃ ≥ 2,
z₃ ≤ z₁ + t − 1 < t, z₀ = z₃ − t). Define Q(σ) = (x₁ − 1, x₂ − 2) on B⁺ and Q(τ) = (z₃ − t, z₂ − 2) on B⁻. Both
land in the strip {(x, y) : 0 ≤ y − x ≤ L − 1}; on B⁺ the first coordinate is in [0, L), on B⁻ in [−L, 0).
We show ‖Q(p) − Q(q) − n(P, P)‖_∞ ≥ 1 for distinct p, q and every n ∈ ℤ.
1. p, q ∈ B⁺: for n = 0, |x₀ − x₀′| < 1 and Lemma 2.2 (r = 0) give max(|x₁ − x₁′|, |x₂ − x₂′|) ≥ 1; for |n| ≥ 1
   the first coordinates differ by more than P − L = 1.
2. p, q ∈ B⁻: the same, with |z₁ − z₁′| < 1.
3. σ ∈ B⁺, τ ∈ B⁻: the difference of first coordinates lies in (0, 2L), which settles n ≤ −1 and n ≥ 2
   (2P − 2L = 2). For n = 0: if ‖Q(σ) − Q(τ)‖_∞ < 1 then |x₂ − z₂| < 1 and x₁ < z₃ − t + 2, whence
   0 < x₀ − z₀ < 1 and 0 < x₁ − z₁ < 1, contradicting Lemma 2.2 with r = 0. For n = 1:
   Q(τ) + (P, P) = (z₃ − 1, z₂ + t − 3); if the distance is < 1 then |x₁ − z₃| < 1 and z₂ < x₂ − t + 2, whence
   0 < z₂ − x₀ < 1 and 0 < z₁ + t − x₂ < 1, contradicting Lemma 2.2 with r = 1.

The map (x, y) ↦ (s, w) = (x + y, y − x) takes the strip modulo ℤ(P, P) to (ℝ/Cℤ) × [0, H] and turns
max(|Δx|, |Δy|) ≥ 1 into |Δs| + |Δw| ≥ 2. ∎

### 3.3 Thirteen points do not fit (Codex)
**Lemma 3.2 (finite lemma).** Every circular sequence of 13 real numbers has a *bitonic* circular subsequence of 7
terms: starting at a minimum, it first increases and then decreases back (weakly).

*Proof (exhaustive enumeration).* Break ties consistently, so the entries are distinct ranks. A circular
permutation and its reversal have the same bitonic subsequences, and exactly one of them has 0, 2, 1 in that
circular order, so it suffices to start from (0, 2, 1) and insert the values 3, 4, …, 12 in turn into every
circular gap, keeping only permutations with no 7-term bitonic subsequence. A new 7-term bitonic subsequence must
contain the new largest value n; removing n leaves a 6-term subsequence of the old entries, read from the insertion
point, that first decreases and then increases. The program `code/finite_lemma/bitonic13.py` (exact integer bit sets) finds
1, 3, 12, 60, 344, 2,040, 11,264, 50,816, 145,408 and 178,176 survivors for lengths 3 to 12, and **none for 13**
(about 20 s). Its logic was validated against brute force for smaller versions
(`code/finite_lemma/bitonic_validate.py`), and a re-implementation with a different valley test
(`code/finite_lemma/bitonic_indep.py`) reproduced every count. ∎

**Lemma 3.3.** A set X ⊂ (ℝ/Cℤ) × [0, H] with pairwise ℓ₁-distance ≥ 2 has at most 12 points when C + 2H < 14.

*Proof.* Take 13 points, list them by circular order of s, and choose by Lemma 3.2 seven of them,
(s₁, w₁), …, (s₇, w₇) in circular order, whose heights are bitonic. With g_i ≥ 0 the forward advance from s_i to
s_{i+1} (indices mod 7), Σ g_i ≤ C and d_C(s_i, s_{i+1}) ≤ g_i, while Σ |w_{i+1} − w_i| = 2(max w − min w) ≤ 2H.
Summing the seven separations gives 14 ≤ C + 2H, a contradiction. ∎

Here C + 2H = 12 + 4δ < 14. So |B(θ)| ≤ 12 for every θ and every t ∈ [5, 11/2).                             (3.2)

### 3.4 Conclusion
By (3.1) and (3.2), 3|𝓕₃| ≤ 12t, so |𝓕₃| ≤ 4t < 21 when t < 21/4. With §2, every family for t < 21/4 has at
most 10 + 20 + 2 = 32 members, which is (★_{21/4}) and proves Theorem 1. ∎

For 21/4 ≤ t < 11/2 the average only gives |𝓕₃| ≤ 21; Theorem 2 removes the last member by a finite computation.

## 4. Theorem 2: a finite problem

We show that **no family of 21 class-3 members exists for any t ∈ [5, 11/2)**. With §2 this gives (★_{11/2}) and
Theorem 2.

### 4.1 Skeletons (Gemini's reduction)
Put a = 11/t, so 2 < a ≤ 11/5. Scaling by a turns the circle into ℝ/22ℤ, a half-turn into 11 and every run into a
run of length ≥ a > 2. A class-3 member then has six sign changes y₀ < … < y₅ in [0, 22) with y_{k+3} = y_k + 11
and alternating directions (an *up* change goes from −1 to +1). Its *skeleton* is the list of cells ⌊y_k⌋ ∈ ℤ/22ℤ
with their directions; the fractional parts φ = y_k − ⌊y_k⌋ (equal for k and k + 3) are attached to the
*incidences* (member, ⌊y_k⌋ mod 11). The cells mod 11 of a skeleton form a 3-subset of ℤ/11ℤ with no two cells
adjacent, and there are two choices of directions, so there are 77 · 2 = 154 skeletons. (We number them
2L + p, where L is the lexicographic rank of the sorted cell set in {0, …, 10} and p = 0 if the change in its
smallest cell is up.)

**Lemma 4.1 (necessary conditions).** In a family of class-3 members for some t ∈ [5, 11/2):
1. *Internal.* Consecutive change cells of a member differ by ≥ 2 (mod 22); if by exactly 2, the later change
   has the larger φ.
2. *Pairs.* For two members and each bijection k ↦ k + r between their changes that preserves cyclic order and
   direction, let D_k ∈ (−11, 11] be the signed cell difference of the k-th pair. Some k has |D_k| ≥ 3, or
   |D_k| = 2 and the change lying two cells later has the larger φ. If every |D_k| ≤ 1 for some r, the two
   members are not compatible.
3. *Distinct.* Distinct members have distinct skeletons.
4. *Direction of the inequalities.* Every inequality in 1–2 has the form φ(cell x) < φ(cell x + 2) (mod 11).
5. *Window.* For every j ∈ ℤ/11ℤ at most 12 members have a change in cell j or j + 1 (mod 11).
6. *Lemma A.* If some cell of ℤ/11ℤ contains no change of any member, the family has at most 20 members.

*Proof.* 1. A gap y_{k+1} − y_k ≥ a > 2 forces ⌊y_{k+1}⌋ − ⌊y_k⌋ ≥ 2, and if this is 2 then
φ_{k+1} − φ_k ≥ a − 2 > 0. 2. Suppose all six matched pairs were at circular distance < a. Lift both members to increasing
sequences on ℝ and choose the lift so that |y₀ − z_r| < a. Consecutive changes of a member are at least a and at
most 11 − 2a apart (three gaps ≥ a fill a half-turn of 11), so the lifted differences d_k = y_k − z_{k+r} change by
at most 11 − 3a from k to k + 1; from |d_k| < a this gives |d_{k+1}| < 11 − 2a < 22 − a, so d_{k+1} lies in the
same translate (−a, a) of the circular condition. Hence |y_k − z_{k+r}| < a for all k, contradicting Lemma 2.2
(scaled by a). So some matched pair is at circular distance ≥ a > 2. A cell difference of absolute value ≥ 3
always gives distance > 2, one of 2 gives distance > 2 exactly when the later φ is larger, and one of ≤ 1 gives
distance < 2. 3. The same skeleton with r = 0 has all D_k = 0. 4. Both kinds of
inequality compare a change in cell x with one in cell x + 2. 5. Cells j and j + 1 form [j, j + 2) ⊂ [j, j + a),
which is the window [θ, θ + 1) at θ = j/a in the original units; apply (3.2). 6. Pair the ten other cells into
five adjacent pairs. A member's three changes lie in three different pairs (two changes of a member are at
distance > 2, so never in one pair of adjacent cells), so its *word* — which three pairs, and the direction of its first change — takes at most 2·C(5, 3) = 20
values. Two members with the same word have, for the matching bijection, every pair of changes within one pair of
adjacent cells, hence at distance < 2 < a: not compatible (Lemma 2.2). ∎

By 4, every directed cycle of inequalities advances by 2 mod 11 at each step, so it has length divisible by 11 and
passes through cell 0. So a family of 21 class-3 members gives 21 skeletons, pairwise satisfying condition 2, with
real numbers φ ∈ [0, 1) on their incidences satisfying every inequality of 1 and one chosen inequality for each
pair condition of 2 — and the chosen inequalities have no directed cycle — together with the window bound 5 and,
since 21 > 20, every cell occupied (6). (Lemma 4.1 needs only the easy half of the shift criterion, so the finite
problem is a relaxation; that is the direction the proof uses. For N = 20 a satisfying assignment does decode
into a genuine family, §5.3, so the relaxation is not vacuous.)

### 4.2 The CNF
Variables: sel[s] for the 154 skeletons; act[e] for each potential inequality e between incidences;
reach[u][v] for u an incidence in cell 0 ("v can be reached from u along active inequalities"). Clauses:
- ¬sel[s] ∨ ¬sel[s′] when condition 2 fails outright (1,254 of the 11,781 pairs);
- for each remaining pair and shift with max |D_k| = 2: ¬sel[s] ∨ ¬sel[s′] ∨ (act of the inequalities allowed by 2)
  (2,750 clauses);
- ¬sel[s] ∨ act[e] for the internal inequalities of 1;
- reach[u][v] ⇐ act[u → v] and reach[u][v] ⇐ reach[u][w] ∧ act[w → v], and ¬reach[u][u] (no cycle through cell 0);
- Σ sel ≥ 21, and for each j, Σ sel over skeletons with a change in cell j or j + 1 ≤ 12 (totalizer encodings);
- for each cell x, the clause "some selected skeleton has a change in cell x" (Lemma A).

A family as above satisfies every clause (put act = "both skeletons selected and the inequality holds", reach =
reachability along a non-empty path of active inequalities, and the counters to the true counts). So **if the CNF is unsatisfiable, no 21-member family
exists.**

### 4.3 Symmetry and the case split
Rotation by one cell (y ↦ y + 1 on ℝ/22ℤ) maps families to families and acts on skeletons with 7 orbits of 22.
Number the orbits by their smallest skeleton index (representatives 0, 2, 4, 6, 8, 14, 16). If a counterexample
exists, rotate it so that it contains the representative of the first orbit it meets. So it suffices to refute:
- *orbit i* (i = 1, …, 6): contains the representative of orbit i and no skeleton of orbits 0, …, i − 1;
- *orbit 0*: contains skeleton 0 = (0, 2, 4) — split further into 17 cubes, fixing in/out for some of the 13
  skeletons 69, 99, 105, 107, 127, 14, 61, 75, 125, 4, 22, 29, 35 (in "tuple form", the cells of three consecutive
  changes starting at the first up change in [0, 11): (5,9,12), (5,9,13), (6,9,13), (6,10,13), (6,10,14), (0,3,6),
  (4,9,12), (6,9,12), (6,9,14), (0,2,6), (0,4,6), (4,9,11), (5,9,11)). The 17 cubes partition all 2^13 in/out
  assignments (listed in `code/pieces.txt`).

That is 23 pieces. Each piece is the CNF of §4.2 plus unit clauses.

## 5. Certificates and checks

### 5.1 Two encoders
- **Encoder A** (`code/encoder_a/`) was written during the research. It encodes the same conditions with pysat's
  cardinality encodings, with two harmless differences: Lemma A is stated as "at most 20 selected skeletons avoid
  cell x" (also implied by Lemma 4.1(6), applied to the members avoiding x), and its reachability clauses include internal inequalities without the
  selection literal (one skeleton's internal inequalities can never close a cycle, since a cycle needs 11 steps). The orbit pieces 1–6 use lazy cycle cuts instead of reachability clauses; only orbit 1
  needed any (818 recorded cuts, appended to its CNF). `code/encoder_a/check_cuts.py` checks that encoder A's
  recorded literal-to-inequality map is a bijection onto encoder B's 4,070 pair inequalities and that every cut is
  a genuine directed cycle. The 17 orbit-0 leaves use reachability clauses.
- **Encoder B** (`code/encoder_b/enc2.py`) was written afterwards from the specification in §4 only, without
  reading encoder A. It uses plain Python, its own totalizer, reachability clauses for every piece, and no cuts.

They agree on everything they share: 154 skeletons, 10,527 compatible pairs, 2,750 pair disjunctions over the
same 4,070 pair inequalities, the orbit representatives, and the case units of all 46 CNFs.

### 5.2 Results
Every one of the 23 pieces is unsatisfiable **for both encoders**:
- Encoder A: DRAT proofs checked by `drat-trim` ("s VERIFIED") and LRAT proofs checked by `cake_lpr`
  ("s VERIFIED UNSAT"), 2026-11-30.
- Encoder B: solved by CaDiCaL 3.1.0 with LRAT output, trimmed by `lrat-trim`, checked by `cake_lpr`
  ("s VERIFIED UNSAT"), 2026-11-30.

A third certification of the 17 orbit-0 leaves, with another encoding that does not use Lemma A (it counts
"at least 21 of 28 groups of mutually incompatible skeletons" instead of 21 skeletons), was also checked by
`cake_lpr` (2.55 GB of proofs instead of 21.2 GB); it is not part of this package.

Tools: CaDiCaL 3.1.0 (commit e4d9bd9); for encoder A also CaDiCaL 1.5.3 and Glucose 4 through python-sat and
drat-trim built from Heule's source; lrat-trim 0.2.1-rc3 (commit 4231949); cake_lpr (commit 033aad5).

`cake_lpr` is the LRAT checker of Tan, Heule and Myreen, verified in HOL4 and compiled with CakeML. The SAT
solvers, `drat-trim` and `lrat-trim` are not trusted. Per-piece sizes, times and SHA-256 hashes are in
`expected/`. (Encoder A: 15.8 GB of DRAT and 21.2 GB of trimmed LRAT. Encoder B: 27.6 GB of trimmed LRAT, 40.3 GB
before trimming; 4.4 CPU-hours of solving on a shared machine; every `cake_lpr` check ran with an 8 GB heap,
20 minutes in all.)

### 5.3 Checks of the encoding
- Known maxima reproduced by encoder B on the same model: 2·C(m, c) = 6, 2, 8, 8, 10, 2 for
  (m, c) = (3, 1), (3, 3), (4, 1), (4, 3), (5, 1), (5, 5) (SAT at the maximum, UNSAT one above), and 20 is SAT for
  (5, 3).
- The satisfying assignment for 20 members at (5, 3) decodes (topological order of the active inequalities, t just
  below 11/2) into 20 members that are pairwise compatible by the exact definition — the encoding is not vacuous.
- Soundness tests against the exact definition of compatibility, at random t ∈ [5, 11/2): for 40,000 random
  member pairs and 40,000 near-coincident pairs (which exercise the |D| = 2 inequalities; 4,491 forced
  disjunctions), every compatible pair has an edge and satisfies its pair clauses (both tests), the internal clauses hold
  (`soundtest.py pairs`), and equal skeletons are never compatible (`neartest.py`, and `soundtest.py pairs` as run
  by `reproduce.sh`); for random greedy families of 8–10 members, encoder
  B's CNF with N = the family size, the windows and the reachability clauses (without Lemma A and case units,
  which concern 21-member families) is satisfied with sel, act and reach fixed to the family's values
  (`soundtest.py random`). (`reproduce.sh` repeats these tests with 20,000 pairs of each kind.) A fresh-context AI referee (a Claude subagent with no part in the research)
  re-derived §2–§4, wrote its own tests (120,000 pairs; 10 whole-CNF family tests, including 20-member families that fill
  every window exactly; these scripts are not part of this package) and found no violation. Codex, in its review, exhaustively checked both totalizer
  halves up to 8 inputs and evaluated every base clause on genuine families at t = 5, 21/4 and 5.499999.
- The case split: rotation invariance of all constraints, the orbit partition and the cube partition were checked
  by encoder A's `check_split.py`, by encoder B's own orbit computation, and by `code/checks/check_cases.py`
  (written by the referee from scratch), which also compares the unit clauses of all 46 CNFs with their cases.

### 5.4 Trusted base
To accept Theorem 2 one must accept:
1. the written arguments: Proposition 2.1, Lemma 0 and Theorems A and B (Puckett; proved above, and formalised in
   Lean in his repository, which we did not build), Lemma 2.2, §3.1–3.3 and Lemma 4.1;
2. the exhaustive enumeration of Lemma 3.2 (two implementations agree);
3. `cake_lpr`, the verified checker, and its build;
4. that the CNF files say what §4.2–4.3 say. Before encoder B was written, this rested on a single program
   (encoder A, with pysat). Now two separately written programs produce CNFs that are all unsatisfiable, they agree
   on every shared quantity (skeletons, edges, the 4,070 pair inequalities, the case units), and an AI referee
   re-derived the chain geometry → 1-D model → skeletons → CNF. This is strong corroboration, not a logical
   guarantee: two different mistakes could each make a CNF unsatisfiable.

Theorem 1 needs only items 1–2 (without Lemma 4.1).

## 6. Context and what remains
- α(41) = 5π/6 (the second band at m = 5: 41 points force an angle of 5π/6) is open; the 1-D model is not enough
  there (`hruss-software` found a local-model configuration beating the bound), so triangle conditions are needed.
- m = 6 (65 points ⇒ 11π/13) and every later first band follow from the Lean proof of pull request #159027. In
  Puckett's one-dimensional model our method would need the class-3 and class-5 bounds at m = 6, which are open there.
- The extremal configurations we found numerically have rigid class profiles: 2·C(m, c) points of class c in the
  first band, and 2·C(m, c) + C(m − 1, c − 1) in the second (m = 3, …, 7). We have no proof.
- Our class-3 bound (20) is sharp. Wang Keren's Lean proof for N = 39 uses the bound 26 for the middle class.

## 7. Reproducing
See `README.md`. In short: `./reproduce.sh quick` re-generates every CNF from both encoders and compares SHA-256
hashes, re-runs the case-split checks, the finite lemma and the soundness tests, and checks the small certificates;
`./reproduce.sh full` also re-solves all 23 pieces with CaDiCaL and checks each proof with `cake_lpr` (hours).

## 8. Credits and how this was produced
- **Prior work.** L. M. Blumenthal (the problem); G. Szekeres (1941) and P. Erdős and G. Szekeres (1960) (the case
  N = 2^m and Szekeres's construction); Bl. Sendov (1992, 1995; the formula and the upper-bound constructions).
- **blumenthal-angles** (github.com/NoahPuckett-IO/blumenthal-angles). `hruss-software`: the audit of Sendov's
  Lemma 4.1, the s = 4 counterexamples, the equivalence of the lower bound with Sendov's weighted inequality (W), numerics and the Cover Lemma conjecture, the Lean
  statement (PR #1, 2026-10-14). Noah Puckett: the Lean upper bounds, the reduction to the 1-D model (Attempt 3,
  2026-10-15), Theorems A and B and Lemma 0 (Attempt 4, 2026-10-20), Attempt 5, and the Lean formalisation of the
  reduction and of Theorems A and B (commits signed `NeptuneIO-10`, 2026-10-20/21). `ds-new`: the 1-D statement for n = 4, i.e. α(N) = 7π/9 for 17 ≤ N ≤ 20, in Lean
  (open PR #5, 2026-11-04).
- **The first proof of this result.** `dynamicwebpaige` (open-math-agents pull request #159027, 2026-11-30): a Lean proof of
  the first band of Sendov's formula for every m, using the constructions of `graydeveloper01`'s merged reduction.
  `luizfneves404` pointed Puckett's repository to it (blumenthal-angles issue #6) and `cappuch` reported that it compiles.
- **Other work on this problem.** `CollinYuanjieRen` (Justin Sun Prize PR #300, 2026-09-16); `zilan520` (Justin Sun
  Prize PR #100, 2026-09-16: a finite direction model derived from the geometry); `DF-dan`
  (github.com/DF-dan/jsp-000404-sendov-audit, 2026-09-20 and 2026-09-27: an audit of the same gap in both
  expositions, a four-centre counterexample to the s = 4 maximiser claim at u = 15/2 certified in exact arithmetic,
  an exact audit of the PR #100 direction model and a Lean certificate for one branch of its N = 17 case); `jerrylijize1224-star`
  (α(N) for N ≤ 32 and α(40) in Lean; the interval for 33 ≤ N ≤ 39); Wang Keren (`Patr1ck2005`) (α(39) and α(40) in
  Lean; the five-centre result); `yooeonwoo` (Lean counterexamples to Lemma 4.1's s.2 maxima); Jackie Chen
  (`Jackie1021`) (Sendov's weighted inequality for four centres in a direction relaxation).
- **AI models.** Gemini (Google): the slicing identity (3.1), Lemma 3.1, Lemma 2.2 (as part of its exact shift
  criterion) and the skeleton reduction of §4.1. Codex (OpenAI): Lemma 3.2 with its enumeration and Lemma 3.3.
  Claude (Anthropic; Claude Code agents): the research lead, Lemma A and the "+2" structure of §4.1, the SAT
  encodings, the case split, both encoders, the certification, the referee checks and this note. Codex and Gemini
  also reviewed the note and code blind.
- The work was directed by **Jon Radoff**, who takes responsibility for it. Errors are ours; please report them.

## References
- L. M. Blumenthal, *Metric methods in determinant theory*, Amer. J. Math. 61 (1939) 912–922 (Sendov's [1]).
- G. Szekeres, *On an extremum problem in the plane*, Amer. J. Math. 63 (1941) 208–210.
- P. Erdős, G. Szekeres, *On some extremum problems in elementary geometry*, Ann. Univ. Sci. Budapest. Eötvös Sect.
  Math. 3–4 (1960/61).
- Bl. Sendov, *On a conjecture of P. Erdős and G. Szekeres*, C. R. Acad. Bulgare Sci. 45 (1992) 17–20.
- Bl. Sendov, *Minimax of the angles in a plane configuration of points*, Acta Math. Hungar. 69 (1995) 27–46.
- Bl. Sendov, *Обязательные конфигурации точек на плоскости*, Fundam. Prikl. Mat. 1 (1995), no. 2, 491–516.
- Y. K. Tan, M. J. H. Heule, M. O. Myreen, *Verified propagation redundancy and compositional UNSAT checking in
  CakeML*, Int. J. Softw. Tools Technol. Transfer 25 (2023) 167–184 (`cake_lpr`).
- github.com/NoahPuckett-IO/blumenthal-angles (commits 44059867 … 7a0c3ec3, 2026-10-14 to 2026-10-21; PR #5 open).
- github.com/lefttosolve2/open-math-agents, pull request #159027 (`dynamicwebpaige`, head 71b456e, opened 2026-11-30;
  not merged as of 2026-12-01), and the merged reduction `reductions/Erdos504.erdos_504.variants.sendov.R1.lean`.
- github.com/jerrylijize1224-star/jsp404-lean-partial (commit 678f69d6, 2026-11-26).
- github.com/Patr1ck2005/planar-angle-endpoints (commit 213c1b26, 2026-11-21; `lean/enclosed/src/ThirtyNine.lean`,
  `FortyExact.lean`, `FiveCenterPublic.lean`).
- github.com/yooeonwoo/erdos-504-sendov-lean (commit 6337ae27, 2026-11-29); github.com/Jackie1021/jsp000404-lean.

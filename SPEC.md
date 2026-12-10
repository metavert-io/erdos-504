# The finite model: specification for an independent implementation

*About this file (added for the release, 2026-12-08 UTC).* Below the line is the specification from which route C was
written (see [`REPRODUCE.md`](REPRODUCE.md)): an independent re-implementation of the finite checks for m = 3, 4, 5,
later extended to m = 6 with the same definitions, by an agent that saw none of the other routes' code (for m = 6 it
read some of their data files, as claims to check). Route D (m = 7) was written from the same definitions, likewise
without the other routes' code. Route E (m = 7), a second encoder for route D's cubes, was written later from the
same definitions (as the note states them) by a referee of this release, who had read the other routes' code. The
text below is unchanged except that two local tool paths were replaced by the tool names and a pointer to
`reproduce.sh`, an internal label was dropped from its title, and one word was changed in the definition of the
class, without changing its meaning.

How it connects to the result:
- m ≥ 2, M = 2m + 1, L = 2M, and the band index is n = m + 1. With a = 2^(m−3), the number 10a = 2^m + 2^(m−2) is
  5, 10, 20, 40, 80, 160 for m = 2, …, 7.
- What this specification calls *TB-realisable* is what the note calls a *linear realisation* (§3.2). The note states
  **D(m)** for cyclic realisations: no family of 10a + 1 distinct maximal valid sets has one (§3.5). By the note's
  Lemma 4 every linear realisation yields a cyclic one, so D(m) also rules out TB-realisable families of that size,
  which is the form the geometric result needs. The targets 21 (m = 4) and 41 (m = 5) in the claims are 10a + 1.
- The note in [`note/`](note/) gives the written argument that D(m), together with the geometric step of
  `dynamicwebpaige` ([open-math-agents pull request #174901](https://github.com/lefttosolve2/open-math-agents/pull/174901)),
  gives Sendov's lower bound on the second band of n = m + 1: α(N) ≥ (1 − 1/n)π for 2^(n−1) + 2^(n−3) < N ≤ 2^n.
  That reduction runs one way. Proving D(m) for every m ≥ 8 would settle the rest of Erdős Problem #504; no converse is
  proved. This repository's code checks D(2), …, D(7) only; it does not re-check the written steps.

---

# Specification for an independent implementation

Integers m ≥ 2, M = 2m + 1, L = 2M. Work in ℤ/L.

## Objects
- **Valid set:** S ⊂ ℤ/L, S ≠ ∅, with no x, y ∈ S (x = y allowed) such that x − y ≡ M − 1, M or M + 1 (mod L).
  **Maximal** valid set: no element of ℤ/L∖S can be added keeping validity.
- **Compatible:** S, T valid with S ∩ (T + M) ≠ ∅ (where T + M = {t + M mod L}).
  (Symmetric: S ∩ (T + M) ≠ ∅ ⇔ T ∩ (S + M) ≠ ∅.)
- **Label family:** a set of pairwise compatible maximal valid sets.
- **Class** of a valid set S: list the residues of S (label "F") and of S + M (label "T") in cyclic order on ℤ/L
  (they are disjoint); the number of label changes around the circle is 2c with c odd; c is the class.

## TB-realisability of a family S_0, …, S_{N−1}
The family is *TB-realisable* if there exist a total order of its members (write p ≺ q, "p below q") and an integer
ℓ{p,q} for each unordered pair, such that:
1. (residue) if p ≺ q then ℓ{p,q} mod L ∈ S_q ∩ (S_p + M);
2. for every three members with p ≺ q ≺ r (q is the *middle* one):
   - (TB) min(ℓ{p,q}, ℓ{q,r}) ≤ ℓ{p,r} ≤ max(ℓ{p,q}, ℓ{q,r});
   - (NZ) |ℓ{p,q} − ℓ{q,r}| ≥ 2;
3. (CL) for every member p and two other members q, r: call the pair {p,x} of *type F at p* if x ≺ p and of
   *type T at p* if p ≺ x. Then |ℓ{p,q} − ℓ{p,r}| ≤ M − 2 if the two pairs have the same type at p, and ≤ M if
   different types.
(Since every label differs from every other by at most 2M, one may assume all labels lie in [0, 4M).)

## Claims to check (m = 4: target 21; m = 5: target 41)
(A) Count the maximal valid sets (we found 78 for m = 4 and 198 for m = 5) and their classes.
(B) The families listed in `cores.txt` (each line: m, then the members as strings of length L over {F,T,.}, where
    position x is F if x ∈ S, T if x ∈ S + M, '.' otherwise) are NOT TB-realisable. Check each by your own method
    (a SAT encoding of your own design AND, for families of ≤ 6 members, an exhaustive search without a SAT solver).
(C) Let G be the graph on maximal valid sets with edges between compatible sets. Let F be the set of all images of
    the families in `cores.txt` under the dihedral group of ℤ/L (x ↦ x + r and x ↦ −x + r, r ∈ ℤ/L), keeping only
    images all of whose members are maximal valid sets. Claim: G has no clique of size `target` that contains no
    member of F as a subset. Check with your own SAT encoding (your own cardinality encoding, no library
    cardinality encoders), write the CNF in DIMACS, solve it with the CaDiCaL binary (version 3.1.0) with `--lrat`,
    trim with `lrat-trim`, and check with `cake_lpr`; the exact commands are in `reproduce.sh` (function
    `check_cnf`).
    Do the same (DIMACS + LRAT + cake_lpr) for each core's realisability CNF in (B).
Also: (D) sanity checks: for m = 3 the maximum clique of G is 10, and some size-10 clique IS TB-realisable (find
one, print the order and labels, and verify all conditions directly).

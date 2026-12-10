# Sendov's minimax-angle formula for 5 ≤ N ≤ 256 (Erdős Problem #504)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24702170.svg)](https://doi.org/10.5281/zenodo.24702170)

**What this is.** How wide must the widest angle be among N points in the plane? Blumenthal asked this, and in 1995
Bl. Sendov published a formula for every N ≥ 5. The lower-bound half of his proof, however, rests on a lemma whose
printed proof covers only configurations of at most three clusters, as others pointed out before us. This repository
proves Sendov's formula for every N from 5 to 256, with computer proofs checked by a formally verified checker,
together with results by others. It also maps where a proof for all N gets stuck.

## Two parts

This repository, `erdos-504`, holds two pieces of our work on the problem:

- **Sendov's formula for 5 ≤ N ≤ 256**, new in version 2.0.0: the top level of the repository, described on this
  page.
- **Thirty-three points force an angle of 9π/11**, in [`n33/`](n33/): our earlier proof that α(N) = 9π/11 for
  33 ≤ N ≤ 40, with its own note, code, certificates and reproduction script. It takes another route (Noah
  Puckett's one-dimensional model, 154 "skeletons" and SAT certificates for CNFs from two encoders), and its written
  part alone gives the weaker bound 17π/21, with no SAT solver. The range 33–40 is one of the first bands below, so
  the result is not new: it was first proved in Lean by others, for every first band, by `dynamicwebpaige` (see
  [`n33/README.md`](n33/README.md)). This proof was versions 1.0.0 to 1.1.1 of the repository, then named
  `erdos-504-n33`; version 2.0.0 moved it into `n33/` and changed only its README. Its last stand-alone version is
  the tag [`v1.1.1`](https://github.com/metavert-io/erdos-504/tree/v1.1.1), where its old links still work.

## The result

Let α(N) be the minimax angle as formal-conjectures defines it (`Erdos504.minimaxAngle`): the supremum of all
α ∈ [0, π] such that every set of N points of the plane contains three pairwise distinct points x, z, y with
∠xzy ≥ α. For 5 ≤ N ≤ 256, with n the integer such that 2^(n−1) < N ≤ 2^n,

> α(N) = (1 − 2/(2n − 1))π if N ≤ 2^(n−1) + 2^(n−3), and α(N) = (1 − 1/n)π otherwise.

With a theorem of `dynamicwebpaige`, the formula then holds for every 5 ≤ N ≤ 320; the first case not proved, as far
as we know (on 2026-12-10), is N = 321. The precise statement, the proof and the credits are in
[`note/NOTE.md`](note/NOTE.md).

| N | α(N) | lower bound | how it is checked |
|---|---|---|---|
| 5, 9–10, 17–20, 33–40, 65–80, 129–160 (the first bands) | (1 − 2/(2n − 1))π | `dynamicwebpaige` | Lean, merged in the open-math-agents repository |
| 6–8, 11–16, 21–32, 41–64 | 2π/3, 3π/4, 4π/5, 5π/6 | this repository; proved earlier by others | a short argument, also checked by enumeration (6–8); SAT proofs checked by `cake_lpr`, two encoders for each case (11–64) |
| 81–128 | 6π/7 | this repository; first proved in public by Sean Hiseman | SAT proofs checked by `cake_lpr`, two routes |
| 161–256 | 7π/8 | this repository; 161–166 had no earlier public proof | SAT proofs checked by `cake_lpr`, two encoders (the second written later, in review); a third route's results recorded |

The upper bounds are Szekeres's and Sendov's; `graydeveloper01` proved both in Lean (merged in the same repository),
the first-band one with a triangle-of-clusters construction of their own.

## What is new and what is not

As far as we know, from the public record as it stood on 2026-12-10 (re-checked for version 2.0.1; version 2.0.0 used
the record of 2026-12-08). "Earlier" means published before version 2.0.0, which was released on 2026-12-10.

- **New:** α(N) = 7π/8 for 161 ≤ N ≤ 166. No earlier public source covered these six values at any level of rigour,
  alone or combined with others, and on 2026-12-10 no public source other than this repository did. The nearest
  public results cover N ≥ 167: two results of Sean Hiseman (a computation of 2026-12-06 that bounds class 3 at n = 8
  by 85, and written bounds of 2026-12-07 for each class, which Christopher Hamilton (`hamiltoneyeinc`) had already
  proved in Lean on 2026-12-02, for the labellings of the geometric step) give this when they are combined with
  `dynamicwebpaige`'s merged geometric step, although nobody had written the combination down. These bounds for each
  class, with that step, give N ≥ 169.
- **First by level of checking:** for 81 ≤ N ≤ 84 and 161 ≤ N ≤ 168, where no Lean proof was public when version 2.0.0
  was released, nor on 2026-12-10, the proofs here are the first public proofs by SAT computation whose SAT steps are
  all checked by a verified proof checker. Before version 2.0.0 the public evidence there was a SAT and backtracking
  computation by Sean Hiseman (81–84; in his words, "none comes with an LRAT or Lean proof"; Christopher Hamilton had
  reported the maximum 80 at n = 7 on 2026-12-02, from exploratory runs that he did not publish), such a computation
  combined with the bounds for each class (167–168), or nothing (161–166). So outside 161–166 these are not the first
  proofs: they re-prove, with every SAT step checked, what computations without LRAT or Lean proofs had shown. Version
  2.0.0 made this claim for 85–88 and 169–176 too; that was out of date at its release, since a Lean proof by
  Christopher Hamilton (below) already covered them. This is also the first single proof of each whole second band,
  81 ≤ N ≤ 128 and 161 ≤ N ≤ 256, in which every SAT verdict is checked by a verified proof checker.
- **Not new:** the rest of the theorem was proved first by others, or followed from their published results: every
  first band, by `dynamicwebpaige`; the upper bounds, which are Szekeres's and Sendov's (in Lean by `graydeveloper01`);
  the second bands up to N = 64, by several authors; 81–128, first proved in full by Sean Hiseman (2026-12-06), whose
  README describes his method as "grade-by-grade SAT with core-guided refinement (grading by Ezio99), independently
  re-verified"; 167–168, by combining his results as above; and 169–256, by the bounds for each class (in Lean by
  Christopher Hamilton, 2026-12-02; in writing, with their sum, by Sean Hiseman, 2026-12-07) with the merged geometric
  step (from N = 169), by Lean bounds of `Ezio99` (from 177) and of `dynamicwebpaige` (from 193), and by Hamilton's
  Lean proof of 2026-12-09 (from 169).
- **Christopher Hamilton's Lean proof of 2026-12-09** (in his repository; run by its author, we have not built it):
  α(N) = (1 − 1/n)π for every n ≥ 3 and every N ≤ 2^n above the sum of the bounds for each class that he had proved
  on 2026-12-02. The same file proves in Lean that this sum, which equals Sean Hiseman's written bound (84 at n = 7 and
  168 at n = 8), bounds the number of points, and that 3N < 2^(n+1). It covers 85 ≤ N ≤ 128 and 169 ≤ N ≤ 256, but
  not 81–84 or 161–168.
- **The class profile:** our earlier note on 33 ≤ N ≤ 40 (2026-12-01) recorded the class sizes
  2C(m, c) + C(m − 1, c − 1) of the largest configurations we had found. On 2026-12-02 Christopher Hamilton recorded
  that the largest classes in his exploratory SAT/CP-SAT runs, which he did not publish, matched these numbers in all
  11 cases he tested. `Ezio99`, who had computed the largest classes for m ≤ 5, posed them as a bound on each class
  for labellings with the triangle condition (2026-12-04). Sean Hiseman then proved by computation (SAT and
  backtracking, without LRAT or Lean proofs) the bounds 50 and 17 for classes 3 and 5 at m = 6 and 85 for class 3 at
  m = 7 (2026-12-06). Our certificates prove these bounds for every m from 3 to 7 (a short argument gives m = 2), for
  every family with a realisation; the one bound for a class here that was not public before is 57 for class 5 at
  m = 7. As `Ezio99` noted, the bound fails without the triangle condition: it fails for families that are only
  pairwise compatible.

We claim no priority over any result that others published first. Details: note §6.

## How sure we are

- The finite cases are SAT computations, except the smallest (N = 6–8), which has a short written proof. Every SAT
  proof was checked by `cake_lpr`, a proof checker that is itself formally verified. The scripts accept only its exact
  output line `s VERIFIED UNSAT`.
- The programs that turn the finite statements into SAT instances are ordinary Python, not verified. For m = 3 to 6
  this repository includes a second program for each case, written independently from a specification only, and
  every instance from both is unsatisfiable. For m = 7 it includes two encoders for the two large classes. The
  second was written later, by a fresh Claude session reviewing this release: from the definitions, with its own code,
  but after reading the first, and on the first one's case split, which it checks itself. Every instance from both is
  unsatisfiable. A third, earlier route certified the same bounds; only its per-case results are included. This is
  corroboration, not a guarantee.
- The written steps (from the geometry to the finite statement, and from the certificates back to it) were checked by
  AI referees only: earlier write-ups by referees from OpenAI Codex and Google Gemini, except where note §5 says
  otherwise, and the text published here, before the release of version 2.0.0, in two rounds, each by Google Gemini
  and a fresh Claude session. The fixes made after the second round were checked again by both; the changes made after
  that check (most of them asked for by it), among them the text on the third timestamp, were checked once more by
  Google Gemini and a fresh Claude session. The few edits made after that last check, most of them asked for by it,
  were not reviewed again. The changes of version 2.0.1 (below), which leave the written steps as they were, were
  checked before its release only by two fresh Claude sessions, one for the facts and one for the credits; the fixes
  made after that check were not reviewed again. The referee reports are not published, so this is our account, not
  evidence you can check; the written steps are short and given in full in the note. No human has refereed any of
  this.
- The geometric step, the first band and the upper bounds are by others, machine-checked in Lean and merged in a public
  repository.
- Nothing in this release is formalised in a proof assistant.
- You can rerun the certificates yourself (see Reproducing).

## How the proof works

1. If all angles among N points are smaller than (1 − 1/n)π, the pairs of points can be labelled with 2n − 1 labels so
   that three simple rules hold on every triple (`dynamicwebpaige`'s geometric step, merged in Lean).
2. Each point's labels, read around a circle of 2(2n − 1) positions, form a "valid set", which can be enlarged to a
   maximal one. Different points give different, pairwise "compatible" maximal valid sets, and the labels realise them
   (the projection lemma).
3. So it suffices to show that no family of more than 2^(n−1) + 2^(n−3) maximal valid sets has such a realisation: a
   finite statement, called D(m), with m = n − 1.
4. Maximal valid sets fall into classes 1, 3, 5, …. The certificates show that, for 3 ≤ m ≤ 7 (m = 2 is a short
   argument), a realisable family has at most 2C(m, c) + C(m − 1, c − 1) members of class c; these numbers add up to
   exactly 2^(n−1) + 2^(n−3).
5. Each class bound is a finite problem. After small sub-families that can never be realised are excluded, a SAT solver
   proves it and `cake_lpr` checks the proof. For m = 7 the two largest classes are split into thousands of cases.
6. For m = 6 the leading route uses just eight small forbidden families and no split by class; the per-class caps of
   step 4 give a second proof.

## Where the general proof stops

D(m) is open for every m ≥ 8. Proving it for all m ≥ 8 would settle Sendov's formula for every N. The reduction runs
one way only, so a counterexample to D(m) would not by itself disprove the formula. [`STOPS.md`](STOPS.md) is written
for anyone who wants to try: it sets out barriers to whole families of arguments, natural lemmas that turn
out to be false (each with a counterexample in [`witnesses/`](witnesses/) and a solver-free checker in
[`checkers/`](checkers/)), the global approaches we closed, and what a proof would need. The next case, D(8), would
give α(N) = 8π/9 for 321 ≤ N ≤ 512. Datasets are in [`data/`](data/).

## Reproducing

See [`REPRODUCE.md`](REPRODUCE.md). In short, `./reproduce.sh quick` (minutes) reruns the small cases end to end and a
sample of the large ones, comparing every regenerated CNF file with its expected SHA-256 (route X's as clause
multisets); `./reproduce.sh full` also regenerates and checks every certificate for m = 7, with both encoders (about
9 core-hours). The tools are CaDiCaL 3.1.0, lrat-trim 0.2.1-rc3 and `cake_lpr`; REPRODUCE.md pins their commits.
The large proofs are not shipped (for m = 7 they total about 50 GB with route D's encoder, 45 GB with route E's
and about 500 GB on route B). A solver need not reproduce them byte for byte: what is checked is that `cake_lpr`
accepts a proof for each CNF with the expected hash.

## Layout

| path | contents |
|---|---|
| [`note/NOTE.md`](note/NOTE.md) | the note: Theorem 1, the reduction, the certificates, the trust base, what is new, credits |
| [`STOPS.md`](STOPS.md) | where the general proof stops |
| [`SPEC.md`](SPEC.md) | the finite model, specified for independent implementations |
| [`REPRODUCE.md`](REPRODUCE.md), [`reproduce.sh`](reproduce.sh) | how to rerun the certificates |
| [`code/`](code/) | the encoders and checks of each route |
| [`certificates/`](certificates/) | CNF files, expected hashes and per-case records |
| [`witnesses/`](witnesses/), [`checkers/`](checkers/) | the counterexamples of STOPS.md and their checkers |
| [`data/`](data/) | datasets |
| [`timestamps/`](timestamps/) | the OpenTimestamps proof files of the three commitments below |
| [`n33/`](n33/) | the 33-point proof (versions 1.0.0 to 1.1.1): its note, code, certificates and reproduction script |

## Timestamps

Three OpenTimestamps commitments, anchored in Bitcoin, are our record that files of this work existed by 2026-12-01,
by 2026-12-03 and by 2026-12-08 (roots `d9892ba9…5b6f`, `69d1ba89…5df7` and `94e47443…4d1b`; note §9 gives the full
roots and the block heights). Each root is the SHA-256 of a manifest that lists the SHA-256 of every committed file.
The three OpenTimestamps proof files are in [`timestamps/`](timestamps/); the manifests are not published.

- **What you can check:** that each root was committed in the Bitcoin blocks listed, and so existed by then. With
  the OpenTimestamps client (`pip install opentimestamps-client`), `ots info` prints a file's root and, for each
  block, the merkle root that the block's header must have; compare these with the headers from any Bitcoin node or
  block explorer. With a Bitcoin node (a local Bitcoin Core, or a remote one given as `ots --bitcoin-node URL verify …`),
  `ots verify` does this for you. Give it the root with `-d`, since it otherwise wants the manifest file:

  ```
  ots info timestamps/manifest-2026-12-01.sha256.ots
  ots verify -d d9892ba9bb57317eaa91ce0dca842657f0c5d6b311009179f270896669ed5b6f timestamps/manifest-2026-12-01.sha256.ots
  ots verify -d 69d1ba8947ab6ee114267447de78844e8f019359a040ec0f5cfab26eece35df7 timestamps/manifest-2026-12-03.sha256.ots
  ots verify -d 94e47443aded2bef030e1d93c480dd10c1ce24d758a90309823ccee102a84d1b timestamps/manifest-2026-12-08.sha256.ots
  ```

- **What you cannot check:** which files a root covers, or what they contained. Without the manifests nothing in
  this release can be matched to a root. The commitments prove neither authorship nor correctness, and we claim no
  priority from them.

## Credits

This release builds on others' work: chiefly `dynamicwebpaige` (the first band, the labelling model and the geometric
step), `graydeveloper01` (the upper bounds in Lean), Sean Hiseman (L(11) = 40 and L(13) = 80, which first proved the
second bands for n = 6 and 7 in public, his computations of bounds for classes 3 and 5, and the first published proof
of a general bound of the form (4/3)·2^(n−1)), Christopher Hamilton (`hamiltoneyeinc`; in Lean, the bounds for each
class that this bound sums, and the second band above their sum; and exploratory computations of the largest
labellings and their class profile, reported on 2026-12-02), `Ezio99` (the bound N ≤ 11·2^(n−4) in Lean, and the
class profile posed as a bound on each class), `ToshiDad` (the statement of the problem in formal-conjectures), and
the earlier work on the gap in Sendov's proof by `CollinYuanjieRen`, `DF-dan`, `hruss-software`, Noah Puckett and
others. The full list, with links, is in note §10.

## How this was made

This work was produced by an AI agent pipeline (Claude Code, with Codex and Gemini) **directed by Jon Radoff**. Claude
(Anthropic) led the research and wrote the encoders, the certification runs, the independent re-checks and the texts;
Codex (OpenAI) and Gemini (Google) contributed lemmas and refereed the written steps in fresh sessions, and Gemini gave
the constructions behind R2 and R3 in [`STOPS.md`](STOPS.md) and parts of the reduction described there. The covering
idea behind the doubling route in STOPS.md came from Qualia, an AI research agent made by Quadrillion Labs; the
version published here was re-derived and checked on our side. No human refereed any of it. Errors are ours; please
report them as issues.

## Changes in 2.0.1

Version 2.0.1 changes no result, certificate, encoder or dataset.
- "What is new and what is not" (above and in note §6), the credits (note §10) and the citation metadata now follow a
  re-check of the public record on 2026-12-10. A Lean proof by Christopher Hamilton, published on 2026-12-09, before
  version 2.0.0, covers 85–88 and 169–176, so the claim to be first by level of checking is now made only for 81–84
  and 161–168. His Lean proof of the bounds for each class (2026-12-02) is credited beside Sean Hiseman's written
  version of them, and so are the exploratory computations reported in his research notes of that day (the largest
  labellings for n = 5, 6 and 7, and their class profile). Hiseman's results are now called the first published
  proofs of L(11) = 40 and L(13) = 80 and of a size bound of the form (4/3)·2^(n−1), since Hamilton had reported those
  maxima and stated a bound of that form earlier, without proof. `kokspudding`'s reduction is cited with its merged
  pull request, `absane`'s open pull request for its second step is credited, and so is `jerrylijize1224-star`'s
  α(38). The new range, 161 ≤ N ≤ 166, and the first case not proved, N = 321, are unchanged.
- Note §7 and §8: the first case not proved is dated, and §8 adds that others' results already give α(N) = 8π/9 for
  339 ≤ N ≤ 512, so that at n = 9 only 321 ≤ N ≤ 338 is open, as far as we know. Note §2, §5 and §11 and "How sure
  we are" say which text was reviewed before which version.
- `reproduce.sh`: the five minor points that version 2.0.0's final check left for later are fixed: its header states
  the rule for relative work-folder paths, and an empty WORKDIR counts as none given; SHARD=01/k counts as shard 1; a
  relative TMPDIR gives an absolute work folder; an exported CDPATH no longer changes where `cd` goes; and the SHA-256
  check of route X's eight families also runs without python-sat. The first four could at worst make a run stop or
  fail; the last left one input file unchecked in runs without python-sat. The guard tests pass, and a fresh
  `./reproduce.sh quick` and a run without python-sat each ended with `REPRODUCTION OK`.
- REPRODUCE.md credits the upper bounds to the constructions of Szekeres and Sendov, `data/README.md` says that only
  part of the second band of every n ≥ 9 is open, as the note does, and `n33/README.md` says that the top level has
  held Sendov's formula since version 2.0.0. The Zenodo description states both licences.

## Licence and citation

Code and data: MIT, © 2026 Metavert LLC ([`LICENSE`](LICENSE)). The notes (`note/`, `n33/note/` and `STOPS.md`):
CC BY 4.0, © 2026 Jon Radoff ([`LICENSE-note.md`](LICENSE-note.md)). Please cite this repository (see
[`CITATION.cff`](CITATION.cff)); doi:[10.5281/zenodo.24702170](https://doi.org/10.5281/zenodo.24702170) covers all
its versions and resolves to the latest:

```bibtex
@misc{radoff2026sendov256,
  author       = {Radoff, Jon},
  title        = {Sendov's minimax-angle formula for $5 \le N \le 256$ ({Erd\H{o}s} Problem \#504):
                  second-band certificates, reductions, and where the general proof stops},
  year         = {2026},
  howpublished = {\url{https://github.com/metavert-io/erdos-504}},
  doi          = {10.5281/zenodo.24702170},
  note         = {Version 2.0.1}
}
```

To cite the 33-point proof alone, see [`n33/README.md`](n33/README.md).

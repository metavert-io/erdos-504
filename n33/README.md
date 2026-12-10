# Erdős Problem #504: thirty-three points force an angle of 9π/11

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24717443.svg)](https://doi.org/10.5281/zenodo.24717443)

> **Part of [erdos-504](../README.md).** The top level of the repository holds Sendov's formula for 5 ≤ N ≤ 256
> (since version 2.0.0). This folder holds the 33-point proof as it was published in versions 1.0.0 to 1.1.1, when the
> repository was named `erdos-504-n33`; version 2.0.0 moved it here and changed only this README (the DOI badge, this
> paragraph and the licence and citation section). Its last stand-alone version is the tag
> [`v1.1.1`](https://github.com/metavert-io/erdos-504/tree/v1.1.1), where its old links still work. The rest of this
> folder describes others' work as it stood on 2026-12-01; since then, pull request #159027's file has been merged,
> through pull request #174897 on 2026-12-03 (see [`../note/NOTE.md`](../note/NOTE.md)). Paths below are relative to
> this folder: run `./reproduce.sh` here, or `n33/reproduce.sh` from the top level.

**Result.** Every set of 33 points in the plane contains three points x, z, y with ∠xzy ≥ 9π/11. Together with
Sendov's construction this gives **α(N) = 9π/11 for 33 ≤ N ≤ 40**, where α(N) is the infimum of the largest angle
over N-point planar sets. A written proof that needs no SAT solver gives the weaker bound 17π/21 for 33 points.
**This is an independent proof of a result first proved by others; see Priority below.**

This is the problem of Blumenthal, Erdős and Szekeres listed as [Erdős Problem #504](https://www.erdosproblems.com/504).
Sendov (1995) published a formula for α(N) for every N ≥ 5, but the lower-bound half rests on his Lemma 4.1, whose
printed proof stops after three clusters; the gap had been pointed out before us (see Credits). The range
33 ≤ N ≤ 40 is the first one Sendov's argument leaves open.

**Priority (added in v1.1).** The result is not new. On 2026-11-30 at 15:28 UTC, hours before this repository was
made public, `dynamicwebpaige` opened [pull request #159027](https://github.com/lefttosolve2/open-math-agents/pull/159027) in the
open-math-agents repository with a Lean proof of the lower bound on the whole first band of
Sendov's formula, for every m: more than 2^m points always span an angle of at least (1 − 2/(2m+1))π. With the
constructions already merged in that project, this gives α(N) = 9π/11 for 33 ≤ N ≤ 40, and the value on every later
first band (for example 11π/13 for 65 ≤ N ≤ 80). The pull request is not merged yet; we compiled it with the
project's checker on 2026-12-01, and the Lean kernel accepts it with the standard axioms only. Before it, N = 39 and
N = 40 had been proved in Lean by Wang Keren and, for N = 40, by `jerrylijize1224-star`. Our proof was found
independently and at about the same time, by a different method: Noah Puckett's one-dimensional model, a written
bound of 17π/21, a finite reduction to 154 "skeletons", and SAT certificates for CNFs from two separately written
encoders. It also proves Puckett's one-dimensional statement (R) for n = 5, which is stronger than the geometric
bound and is not covered by the Lean proof. We keep this repository public for that method.

Status: our proof is computer-assisted. It has **not** been refereed, and we have **not** formalised it in a proof
assistant (the statement itself is proved in Lean by pull request #159027; see Priority). The full argument is in [`note/erdos504-33points.md`](note/erdos504-33points.md).

## The proof in six lines

1. *Reduction* (Noah Puckett). If every angle of P is ≤ π − λ, the points of P give a family of odd ±1 functions on
   a circle of length 2t, t = π/λ, with runs ≥ 1, pairwise opposite on some arc of length 1. For t < 11/2 the
   functions have 1, 3 or 5 sign changes per half-turn ("classes").
2. *Classes 1 and 5* (Puckett's Theorems A and B): at most 10 and at most 2 members. So it suffices to show that
   class 3 has at most 20 members.
3. *Slices* (Gemini, Codex): the class-3 members with a sign change in a window of length 1 embed in a cylinder of
   circumference 8 + 2δ and height 2 + δ with ℓ₁-distances ≥ 2, so at most 12 of them (a 13 → 7 bitonic lemma,
   checked by exhaustive enumeration). Averaging over windows gives 20 for t < 21/4: **every 33-point set has an
   angle ≥ 17π/21**.
4. *Skeletons.* For 21/4 ≤ t < 11/2, scaling by 11/t turns a 21-member class-3 family into 21 of 154 "skeletons"
   with strict inequalities between fractional parts, at most 12 in each window and every cell used.
5. *SAT.* Rotation symmetry and a cube split give 23 cases. Each is unsatisfiable, with an LRAT proof checked by
   the verified checker `cake_lpr`, for CNFs from **two separately written encoders**.
6. Hence class 3 has ≤ 20 members for all t < 11/2, every family has ≤ 32 members, and 33 points force 9π/11.

## Trusted base

To accept the 9π/11 theorem you need: the written lemmas (reduction, Theorems A and B — formalised in Lean in
Puckett's repository —, the slicing and cylinder lemmas, the skeleton conditions, Lemma A); the exhaustive
enumeration behind the 13 → 7 lemma (two programs agree); `cake_lpr` and its build; and that the CNFs say what the
note says. For the last point, two encoders written separately (A during the research with python-sat; B
afterwards from the specification only, no dependencies) produce CNFs that are **all** unsatisfiable and agree on
every shared quantity, and a fresh-context AI referee (a Claude subagent) re-derived the chain geometry → 1-D model
→ skeletons → CNF. That is strong corroboration, not a logical guarantee. The SAT solvers, `drat-trim`
and `lrat-trim` are not trusted. The 17π/21 theorem needs only the written lemmas and the enumeration.

## Reproducing

Requirements: Python ≥ 3.10; [CaDiCaL](https://github.com/arminbiere/cadical) 3.1.0 (commit e4d9bd9);
[lrat-trim](https://github.com/arminbiere/lrat-trim) (0.2.1-rc3, commit 4231949);
[cake_lpr](https://github.com/tanyongkiam/cake_lpr) (commit 033aad5); optionally [python-sat](https://pypi.org/project/python-sat/) to regenerate encoder A's
CNFs. Tested on macOS (Apple silicon) with Python 3.15.1.

```
CADICAL=/path/cadical LRAT_TRIM=/path/lrat-trim CAKE_LPR=/path/cake_lpr ./reproduce.sh quick
./reproduce.sh full        # also solves and checks the 15 large pieces: about 5 CPU-hours in all
```

`quick` (a few minutes) runs the finite lemma three ways, regenerates all 23 CNFs from both encoders and compares
their SHA-256 with [`expected/`](expected/), re-checks the case split independently, calibrates encoder B on
known maxima, tests it for soundness against the exact definition of the model, and solves and checks the 8 small
pieces with `cake_lpr`. `full` also solves the 15 large pieces (5–37 minutes each with CaDiCaL on one core of a shared machine, 4.4
CPU-hours in all; LRAT proofs of 0.8–3.1 GB after trimming; `cake_lpr` ran with an 8 GB heap on every piece, and the script retries
with 24 and 32 GB if the heap runs out). With
`CERTS=<folder>` the script additionally checks every certificate in that folder; a missing certificate is an
error. The script
ends with `REPRODUCTION OK`. `cake_lpr` exits 0 even when it rejects a proof, so the script only accepts the exact
line `s VERIFIED UNSAT`.

**Certificates.** The CNFs of both encoders are in [`certificates/`](certificates/) (0.65 MB and 0.45 MB as xz
tarballs; `reproduce.sh` also regenerates them and compares SHA-256). The LRAT proofs are too large for GitHub
(encoder A: 21.2 GB after trimming); `reproduce.sh full` regenerates and checks them, and
[`expected/`](expected/) lists, for every piece and both encoders, the solver and checker results with the SHA-256
of each CNF and proof. A proof found again by a solver need not be byte-identical to ours; what is checked is
that `cake_lpr` accepts a proof for each CNF with the expected hash. (A folder of proofs
regenerated with `reproduce.sh full` can be checked again with `CERTS=<folder> ./reproduce.sh quick`.)

## Layout

| path | contents |
|---|---|
| `note/erdos504-33points.md` | the note: both theorems, all proofs, credits |
| `code/finite_lemma/` | the 13 → 7 bitonic lemma: Codex's enumeration, a brute-force validation, an independent re-implementation |
| `code/encoder_b/` | encoder B (`enc2.py`, no dependencies) and its soundness tests against the exact definition |
| `code/encoder_a/` | encoder A (python-sat), its rotation-invariance checks and orbit 1's 818 recorded cycle cuts |
| `code/checks/check_cases.py` | independent check of the case split |
| `code/pieces.txt` | the 23 cases |
| `certificates/` | the 46 CNFs (both encoders) as xz tarballs |
| `expected/` | SHA-256 of all 46 CNFs; per-piece solver and checker results of both certification runs |
| `reproduce.sh` | the reproduction script |

## Credits

- L. M. Blumenthal (the problem); G. Szekeres (1941) and P. Erdős and G. Szekeres (1960) (the dyadic case); Bl. Sendov
  (1995; the formula and the constructions giving the upper bounds).
- [NoahPuckett-IO/blumenthal-angles](https://github.com/NoahPuckett-IO/blumenthal-angles): `hruss-software` (PR #1:
  the audit of Sendov's Lemma 4.1, s = 4 counterexamples, the Lean statement); **Noah Puckett** (the reduction to
  the 1-D model, Theorems A and B, Lemma 0, their Lean formalisation; commits signed `NeptuneIO-10`); `ds-new` (PR #5).
- `CollinYuanjieRen` (Justin Sun Prize PR #300, the first public remark on the gap); `DF-dan`
  ([jsp-000404-sendov-audit](https://github.com/DF-dan/jsp-000404-sendov-audit), 2026-09-20 and 2026-09-27: an audit
  of the gap in both 1995 expositions); `zilan520` (Justin Sun Prize PR #100, the direction model); `jerrylijize1224-star`
  (α(N) for N ≤ 32 and α(40) in Lean); Wang Keren (`Patr1ck2005`) (α(39) and α(40) in Lean); `yooeonwoo`, Jackie Chen
  (`Jackie1021`) (related Lean results).
- `dynamicwebpaige` (open-math-agents pull request #159027, 2026-11-30, linked under Priority: a Lean proof of
  the first band of Sendov's formula for every m, which includes this result); `luizfneves404`, who pointed
  Puckett's repository to it (blumenthal-angles issue #6), and `cappuch`, who reported that it compiles.
- AI models: Gemini (slicing, the cylinder embedding, the skeleton reduction), Codex (the 13 → 7 lemma), Claude
  (research lead, encodings, encoders, certification, the note). Codex and Gemini also reviewed the work blind.

This work was produced by an AI agent pipeline (Claude Code, with Codex and Gemini) **directed by Jon Radoff**.

## Licence and citation

Code and data: MIT, © 2026 Metavert LLC ([`LICENSE`](../LICENSE)). The note: CC BY 4.0, © 2026 Jon Radoff
([`LICENSE-note.md`](../LICENSE-note.md)).

To cite the 33-point proof, please cite version 1.1.1, its last stand-alone version:
doi:[10.5281/zenodo.24717443](https://doi.org/10.5281/zenodo.24717443) (v1.0.0:
[10.5281/zenodo.24702171](https://doi.org/10.5281/zenodo.24702171); v1.1.0:
[10.5281/zenodo.24714847](https://doi.org/10.5281/zenodo.24714847)).
doi:[10.5281/zenodo.24702170](https://doi.org/10.5281/zenodo.24702170) covers all versions of the repository, 2.0.0
included, and resolves to the latest; the repository's citation file is the top-level
[`CITATION.cff`](../CITATION.cff).

```bibtex
@misc{radoff2026n33,
  author       = {Radoff, Jon},
  title        = {Thirty-three points in the plane span an angle of at least $9\pi/11$: {Erd\H{o}s} Problem \#504
                  ({Sendov}'s minimax angle) for $33 \le N \le 40$},
  year         = {2026},
  howpublished = {\url{https://github.com/metavert-io/erdos-504/tree/v1.1.1}},
  doi          = {10.5281/zenodo.24717443},
  note         = {Version 1.1.1}
}
```

Version 1.1.0 (2026-12-01) adds the priority statement and the credit to pull request #159027; version 1.1.1
(2026-12-01) adds credits for earlier work on the gap (`DF-dan`, Justin Sun Prize PR #100). The mathematics and the
code are unchanged. Version 2.0.0 moved this proof into `n33/`, unchanged apart from this README, and added Sendov's
formula for 5 ≤ N ≤ 256 at the top level.

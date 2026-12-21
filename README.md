# Entropy of quantum surfaces in Lean 4

The current checkpoint, `stage-8`, adds [Uniqueness](Uniqueness.lean) and [ten typed applications](UniquenessChecks.lean). It proves a strict comparison for successive exponential averages and a sufficient condition for a simple unique zero of an infinite weighted score. It also checks the downward lattice crossing, local stability of a simple root and two bounds in the normalized volume equation. The [scope register](LEAN_PROGRESS.md) identifies the analytic assumptions that remain external, including the interval certificate.

The preceding checkpoint, `stage-7`, adds [Crossing](Crossing.lean) and [13 typed applications](CrossingChecks.lean). The limiting infinite series in the upper endpoint analysis has a unique zero at two. This is checked independently of the map asymptotics. Other checked steps include a bound for the Mellin comparison, the one-split test with explicit rows, a complex weighted inverse estimate and a lattice crossing rule allowing a tie. The [scope register](LEAN_PROGRESS.md) distinguishes these results from the analytic estimates still required for the random-map theorems.

The preceding checkpoint, `stage-6`, adds [Reversal](Reversal.lean) and [eleven typed applications](ReversalChecks.lean). The [scope register](LEAN_PROGRESS.md) covers the infinite-kernel comparison, the Gamma-function bound at the threshold, the two-sided bias cancellation and the weighted identity used to locate the first positive step in the fourth paper draft. The analytic expansions, probabilistic inputs and identification of the first positive coefficient are written proofs.

The preceding checkpoint, `stage-5`, adds [Perimeter](Perimeter.lean) and [ten typed examples](PerimeterChecks.lean). The new proofs cover the fixed-depth sign once the expansion is established, positivity of the kernel correction, the comparison at the equality of powers and several implications of the simultaneous and exact-count arguments. The [scope record](LEAN_PROGRESS.md) states which hypotheses still require mathematical proofs outside Lean.

The preceding checkpoint, `stage-4`, adds [MapSize](MapSize.lean) and [13 typed examples](MapSizeChecks.lean). It checks parts of the second disk and planar-map draft, including the passage from comparisons at fixed ratios to adjacent increments, and a criterion for infinitely many decreases at exact vertex counts. See the [theorem-by-theorem record](LEAN_PROGRESS.md) for the required probabilistic estimates. The two full scaling theorems remain written mathematics.

This repository tracks the parts of the entropy project checked in Lean. The first checkpoint, `stage-1`, brings three earlier sets of lemmas together with new work on the four-part paper *Entropy of quantum surfaces from cuts and marked points*.

The key result from stage 1 is [the sharp bound for a distance-weighted pair](DistancePair.lean). For two samples from the same probability, weight the pair by its distance and normalize. The expected log of the explicit joint-to-marginal density ratio is at most log 2. For a genuine metric and positive finite mean distance, equality holds exactly when two distinct points carry the whole base probability. See [a metric-space specialization](SurfaceChecks.lean).

The [calculus and convergence module](SurfaceEntropy.lean) proves scaling, the product rule, finite refinement and convergence from a summable estimate. The estimate for a CLE disk, the construction of quantum surfaces and the limits for triangles are written research arguments outside this checkpoint.

The second checkpoint, `stage-2`, adds [the disk review](DiskReview.lean) and [results beyond the disk](Beyond.lean). These include the projected convergence estimate given the probabilistic inputs, the null exceptional set for the bump minors, two Fourier estimates, a weighted series criterion, and the strict comparison under a product coupling. The [additional examples](StageChecks.lean) check both logarithmic endpoints. See the proof map for what remains analytic.

The third checkpoint, `stage-3`, adds [Exploration](Exploration.lean) and [eight statement checks](ExplorationChecks.lean). The main new argument is strict gain or loss for a pair with equal marginals, using only a strict tangent inequality and integrability. This is the comparison step for the tagged areas. Other statements handle the effect of forgetting a generation, stopped counts, frequency integrability, two forest blocks, omitted entropy and fixed depths on growing maps. The probabilistic identifications and the full convergence theorems remain outside Lean.

## Read the evidence

- [Proof map and verification scope](LEAN_PROGRESS.md)
- [Statement inventory, axiom report, kernel replay and input hashes](verification.txt)
- [Manuscript checks and limitations](MANUSCRIPT_REVIEW.md)
- [Applications](APPLICATIONS.md) and [open problems](OPEN_PROBLEMS.md)

## Reproduce

Use Python 3.9 or later, Git and Lean with Lake on the PATH. The [toolchain](lean-toolchain) and [dependency manifest](lake-manifest.json) pin the compiler and mathlib. After cloning, run these commands from the repository root.

```sh
lake exe cache get
python3 verify.py --check
```

The first command populates the mathlib build cache on a new checkout. The verifier builds every declared target with warnings treated as errors, checks the mathlib checkout, audits named declarations, prints their statements and replays all project modules with Lean's kernel checker. The default replay calls the bundled LeanChecker replayFromImports on every project module after checking the build inventory. Add `--replay-cli` to use the slower command-line module discovery instead. The comparison ignores the compiler banner's architecture line. The script checks the compiler version separately. To produce a new record after reviewing changes, run `python3 verify.py` and inspect the diff.

## Research workflow

Draft a plan for review before starting a new direction. After approval, write the proof in the paper, audit its assumptions and normalization, and only then translate the sound statements. Document which hypotheses Lean still takes as inputs. Update the registers, repeat the checks in a fresh project directory, and tag verified releases. The repository contains formal work and shareable scope notes only.

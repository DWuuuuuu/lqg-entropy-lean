# Lean progress

## Stage 1 · 21 December 2026

This is the first checkpoint in the separate entropy repository. Lean 4.37.0 uses mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The project has 82 named theorems, 14 definitions, one structure and 50 typed examples. The first three proof modules predate this checkpoint. The two new modules contribute 24 theorems. Counts describe the code, never a percentage of a paper.

| File | Theorems | Definitions and structures | Examples | Scope |
|---|---:|---:|---:|---|
| [LQGEntropy](LQGEntropy.lean) | 36 | 9 | 0 | Finite entropy partitions, triangle thresholds, analytic estimates and measure lemmas |
| [TriangleRefinements](TriangleRefinements.lean) | 11 | 0 | 0 | Reference laws, limits and parameter inequalities |
| [EntropyBridges](EntropyBridges.lean) | 11 | 0 | 0 | Integral and limit arguments, including an abstract log bound |
| [SurfaceEntropy](SurfaceEntropy.lean) | 9 | 1 | 0 | Differentiation, finite refinement, centering and convergence |
| [DistancePair](DistancePair.lean) | 15 | 5 | 0 | Pair law, expectation bound and exact equality case |
| [Checks](Checks.lean), [ReviewChecks](ReviewChecks.lean), [Examples](Examples.lean), [SurfaceChecks](SurfaceChecks.lean) | 0 | 0 | 50 | 19, 12, 11 and 8 compiled uses respectively |

## Mapping to the written proof

References below refer to the research draft dated 21 December 2026. The TeX source for this map has SHA-256 `ea85fdc652d12323ba7fc2af291f026525a1f152065c29c7c781ed78b8cac7c8`. The first three modules also support earlier work on related questions. The [generated inventory](verification.txt) records the exact Lean types.

| Paper | Lean declarations | What is proved |
|---|---|---|
| I, equation (2.1) | `SurfaceEntropy.entropy`, `product`, `scale`, `constant_factor` | Real differentiation at one. The two scalings have different effects. No construction of a chaos derivative. |
| II, Propositions 3.1–3.2 | `finite_refinement`, `pooled_cut`, `center_cut`, `LQGEntropy.refinement` | Positive finite families, algebra after the derivative loss is supplied, and discrete zero-mass rows. The analytic cut estimate and infinite family are external. |
| III, Theorem 4.1, Appendices B–E | `LQGEntropy.cutoff_iff`, `mixture_sigmaFinite`, `no_restoration`, `corner_pole`, `pole_mean_error` | Parameter tests and implications of specified measure or moment hypotheses. The triangle disintegration and Gaussian inputs are external. |
| III, Proposition 5.1 and §5.2 | `TriangleRefinements.limiting_charges`, `EntropyBridges.slope_stability`, `mean_remainder` | Charge identities and deterministic bounds. Shell bias and asymptotic independence of fields are external. |
| III, Theorem 5.2 | `DistancePair.pair_probability`, `reciprocal_means`, `distance_bound`, `distance_eq_iff_two` | Probability normalization, log integrability within the bound, two expectations, upper bound and both directions of the equality case. Distance, mean, degree, and log ratio are explicit. No abstract relative entropy API identification is claimed. |
| III, Corollary 5.3 | `EntropyBridges.marginal_cost_limit` | Consequence of the information chain and limits. Saturation on random triangles remains external. |
| IV, Theorem 1.1 and §7 | `center_cut`, `summable_remainder`, `geometric_remainder` | Common centering and both convergence modes from an explicit expectation estimate. No CLE law or rate estimate is postulated as a new axiom. |
| IV, Theorem 8.1 | `ratio_derivative_positive` | The strict algebraic inequality used in the rank argument. The field translation and density theorem remain external. |

The formal mean is a real Bochner integral. Its strict positivity implies integrability by Lean's convention that a nonintegrable function has integral zero. The upper bound only requires a measurable nonnegative symmetric kernel satisfying the triangle inequality. The equivalence adds vanishing on the diagonal and strict separation. Positive mean rules out concentration at one point. The analytic convergence theorem uses measurable integrable differences and a summable bound on the absolute first moments.

## Verification and reuse

The six earlier files preserve the project proofs and examples with module export declarations for the pinned toolchain. The project imports mathlib and the local modules. The verifier records the source and configuration hashes and checks all nine module names against the complete replay output with multiplicity. Named declaration dependencies are restricted to `propext`, `Classical.choice` and `Quot.sound`. No project-specific postulates are admitted. The second build compiles the project sources from scratch with a shared cache of pinned mathlib dependencies. See [review](MANUSCRIPT_REVIEW.md) before interpreting the results.

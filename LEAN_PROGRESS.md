# Lean progress

## Stage 3 · 21 December 2026

The cumulative project has **111 named theorems, 14 definitions, one structure, 66 typed examples and 14 modules**. Ten theorems and eight checks are new. The manuscript is *Entropy of nested loops on quantum disks and random planar maps*, source SHA-256 `9846e1e2ff8cb17838cd9c9ed3c2e8973cb2eaa5e7c2c5aa61f9db6aac02c876`. The core labels 1.1, 8.1 and 8.5 are preserved. The proofs in Sections 5 to 7 now precede the density arguments. The earlier multi-generation Fourier argument has been replaced.

| Written target | Checked in [Exploration](Exploration.lean) | Inputs and limits |
|---|---|---|
| Theorem 8.5 | `forget_generation` uses contraction and the tower property for complex-valued functions. `band_product` bounds a finite product. `stopped_counts` bounds the mean squared contraction by the exceptional probability plus the deterministic-time count transform. `frequency_integrability` gives a common full event and integrable norms for countably many frequency weights. | Supply the characteristic kernels and independence, the stable jump law with its tilt, the early-hit and Poisson bounds and the integrable mean envelopes. Inversion and the conditional densities are written proofs. |
| Theorem 9.1 and Corollary 9.2 | `strict_tangent`, `stationary_gain`, `stationary_loss`. Take X and Y to be consecutive log areas, f the conditional tilt in log coordinates and G its primitive. No exchangeability assumption. | Supply equality in distribution, almost sure inequality, a derivative with the strict order and both integrability hypotheses. The tagged disk construction, its identification with entropy, and the exact limits remain external. |
| Lemma 10.2 | `two_blocks` proves the inverse-weight comparison for nonnegative counts. | The forest representation, independence, asymptotics and volume estimate remain external. |
| Theorem 10.1 and Corollary 10.3 | `omitted_cells` handles finite tails including zero masses. `fixed_window` converts convergence of the centered means and strict limiting gaps to all depths in a fixed finite window. | Supply the power sum estimates, the cascade and volume convergence, and the joint limit. No comparison of consecutive map sizes is proved. |

The [typed checks](ExplorationChecks.lean) include the quadratic tangent test, the empty band, an unbalanced forest, exponent 7/8, a stopped count at contraction 1/2 and a window through four increments. The tangent proof uses Mathlib's mean value theorem, and equality of expectations follows from `IdentDistrib`. No additional external code was vendored. Two kernel replays, one from a fresh project using the same pinned dependency cache, gave identical [records](verification.txt) with SHA-256 `275f40680531996e80406f32229298a5e09e68b3dbdb97016d79ee96130e0648`. The verifier audited all 126 named declarations.

## Stage 2 · 21 December 2026

The cumulative project has **101 named theorems, 14 definitions, one structure, 58 typed examples and 12 modules**. The additions are 19 named theorems and 8 examples. Counts concern this library. Neither paper has been completely formalized.

| Manuscript | New Lean statements | Remaining inputs |
|---|---|---|
| Disk §6, §7 and Theorem 1.1 | [DiskReview](DiskReview.lean) proves `radius_slope`, `cut_projection`, `division_bound` and `projected_reconstruction`. The last result proves convergence in mean and almost surely after conditional projection. | Give the cosine transform, the centered cut identity, the moment and integrability bounds, and the conditional zero mean. The law of the disk and uniqueness are written arguments. |
| Disk Theorem 8.1 and Proposition 8.3 | `simple_zeros_countable`, `minor_derivative`, `rank_failure_null` and `bump_rank`. These prove that the minors cannot vanish together on a set of positive product measure under the bump identities. | Construct the test integrals, justify their derivatives and positivity, apply changes of variables and transfer along Gaussian translations. |
| Disk Theorem 8.5 | `band_mass` and `band_decay` turn retained squared lengths into an exponential bound on a finite product of absolute characteristic functions. | Conditional independence, the mass outside the band, and Fourier inversion are external. |
| Companion §§2–4 | [Beyond](Beyond.lean) proves `half_strip`, `loss_telescope` and `free_arc_margin`. | The radius formula, curvature convention, analytic extension and conditional density proof are external. |
| Companion §§5–6 | `threshold`, `barrier_summable` and `level_criterion` include the almost sure equivalence for each fixed logarithmic exponent, using the earlier divergence proof and the upper estimate on a countable cover. | Supply measured nonnegative levels, a uniform integral bound on each barrier event and the probability estimate for small values. Identifying Fourier weights, pair energies and KL costs with these levels remains analytic. |
| Companion §7 | `small_power`, `bead_summable` and `pick_gain` prove summability from a power sum and strict expected information gain from positive integrable log factors with a multiplier in (0,1). | The Poisson intensity and product coupling, the existence of these log moments, and summation of the charged masses are written proofs. |

The source map uses the disk revision with SHA-256 `2be5c6f6bf84ff62bcf0285afc7b47619522353683e10864a1c5f90ee710cb39` and the companion with SHA-256 `f6af47b0b50271e0948864b533b6c3a114c8020b75ada0ea08b56d43eefb35b7`. The project pins Lean 4.37.0 and the same mathlib revision as stage 1. All 116 named declarations passed the axiom audit. Two complete builds and kernel replays produced the same [record](verification.txt), SHA-256 `e02df6b7fa27484e049f28653bf171eaba7affeae3f611794fd14f029d49975d`. The second directory started with no project objects and reused the dependency checkout and build cache.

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

## Stage 1 mapping to the written proof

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

## Stage 1 verification and reuse

The six earlier files preserve the project proofs and examples with module export declarations for the pinned toolchain. The project imports mathlib and the local modules. The verifier records the source and configuration hashes and checks all nine module names against the complete replay output with multiplicity. Named declaration dependencies are restricted to `propext`, `Classical.choice` and `Quot.sound`. No project-specific postulates are admitted. The second build compiles the project sources from scratch with a shared cache of pinned mathlib dependencies. See [review](MANUSCRIPT_REVIEW.md) before interpreting the results.

# Lean progress

## Stage 9 · 22 December 2026

The ninth draft of *Entropy of Nested Loops on Quantum Disks and Random Planar Maps* gives an analytic proof of Theorem 14.13. [AnalyticProfile](AnalyticProfile.lean) implements the comparison from Lemma 14.14 and its use in Proposition 14.12. [Four examples](AnalyticProfileChecks.lean) test normalization, a derivative on a restricted level set, the first positive rate and the index shift.

| Declaration | Conclusion | Inputs |
| --- | --- | --- |
| `center` | Centering the integral subtracts the level exactly | Positive rate and integrability |
| `crossing` | Existence and separation of a crossing | Continuity, negative derivative at a fixed level, strict tail, positive weight and centered integral |
| `step` | Strict gain at the next real rate | Integrability at both rates and the derivative and tail tests |
| `down` | Every strict drop starts at or below the threshold | Apply the comparison at positive integer rates indexed by j + 1 |
| `unique` | Unique simple zero with negative derivative | In addition, existence, continuity, the two weighted series, an above-level term, antitone slopes and strict cost |

Both builds replayed 26 modules. The [report](verification.txt) has SHA-256 `cceb90735ea47693d83892bbec1cfb0b33da7f0f16e8a3f893b823d438bc8b3b`. The fresh directory reused the pinned dependency checkout and produced an identical report. See [current scope](MANUSCRIPT_REVIEW.md) before citing the result.

## Stage 8 · 21 December 2026

The target is the sixth draft of *Entropy of Nested Loops on Quantum Disks and Random Planar Maps*. The TeX SHA-256 is `4b87ea1ff44f09af2916eb6d281fe5ec0dbc5daea4228d1809a216af65d2a3ab`. The [Lean report](verification.txt) has SHA-256 `6e234442db8310d716856f16f396315079bce1cd1f44655e430173dff2f1b779`. The paper's separate interval checker has SHA-256 `7a22ebdbf948888be1a03e0f52ad676edac6e1396b75f6c489e5ec2e65119761`. Lean does not import or trust that computation.

[Uniqueness](Uniqueness.lean) adds 15 named theorems and [ten typed examples](UniquenessChecks.lean). The cumulative inventory is 188 theorems, 18 definitions, one structure and 123 examples. All 24 modules replayed. The 207 named declarations passed the axiom check. A fresh project directory with the same pinned dependency checkout produced a byte-identical report.

| Paper | Checked statement | Hypotheses still supplied |
| --- | --- | --- |
| 14.7 | `downward_cut` and the earlier `Crossing.lattice_cut` give the two orientations and the restriction on ties. | The local estimates on the normalized coefficients and exclusion of the other depths. |
| 14.9 and 14.11 | `stable_zero` gives existence, uniqueness and simplicity on the chosen bracket. Stage 7 treats the limiting series at two and the algebra of the other endpoint. | Uniform value and derivative estimates, the signs outside that bracket and the identification of the map score. |
| 14.10 | `half_mass`, `absorb`, `normalized_error` check the operator mass comparison, absorption and a small denominator bound. | Uniform lattice, density and volume estimates. |
| 14.12 | `ratio_step` gives the derivative induction step. `above`, `score_slope`, `no_second` and `one_simple` prove the sufficient criterion including the infinite sums and passage to a unique simple zero. | The recurrence identification, convergence and derivative identity for the actual weights, pole signs, source growth and downward step test. |
| 14.13 and 14.14 | `positive_tail`, `tilt`, `profile_step` and `profile_down` prove the exponential comparison and downward step test from a continuous profile decreasing up to a cutoff and strictly below threshold afterwards. `envelope` proves the interior test when the convex derivative starts nonpositive. | Map-to-profile identity, integrability, exact elliptic formulas, all profile estimates and the computer-assisted inequalities. |
| 14.15 through 14.17 | These remain written arguments. | In particular the uniform bounded remainder in 14.17 has no Lean proof here. |

The index in `profile_down` and `one_simple` starts at zero. Index j there represents half-perimeter j + 1. For the paper take w(j,x) = (j+1) exp(−(j+1)x), c(j) = (j+1)/(j+2). To use `one_simple`, supply the unnormalized weighted score with weights, their logarithmic slopes and the positive cost from differentiating the moving level. The theorem requires derivative data only at zeros and continuity on the open interval.

## Stage 7 · 21 December 2026

Target the fifth draft of *Entropy of Nested Loops on Quantum Disks and Random Planar Maps*, TeX SHA-256 `ad818ddd0a30957c1ca6478b3ced6e7588e2099674316174e658c42237d29175`. The [report](verification.txt) has SHA-256 `71e4d13bf4d3534a4330d1dae541efeafb70821c8ce5d30a2a5581cbd2231534`. Stage 6 pins the preceding draft. The discrete entropy comparison is specific to this paper.

[Crossing](Crossing.lean) adds 17 named theorems, four definitions and [13 typed examples](CrossingChecks.lean). The cumulative inventory is 173 theorems, 18 definitions, one structure and 113 examples. The workspace and a fresh project build produced identical reports. All 22 modules replayed and 192 named declarations passed the existing axiom check.

| Paper | Lean result | Boundary |
|---|---|---|
| Theorem 14.1 | `meeting_sign` proves the sign when a finite tail block dominates the error. Stage 6 has `Reversal.first_scale`. | Requires the signed coefficient decomposition and the tail lower estimate. |
| Lemma 14.4 | `cell_error` proves the two unit-cell bounds, including the logarithmic derivative in the perimeter. | The weight asymptotic, summation and Mellin arguments are external. |
| Proposition 14.5 | `row`, `dual`, `dual_invariant`, `one_split` specialize Stage 6 to the tilted matrix and derive cancellation from three forced equations. | Supply positivity, ordered sequences, the forced row sums and summability of the centered error and data. The analytic coefficient and the total weight formula still need identification. |
| Lemma 14.6 | `inverse_bound` proves the estimate for a complex equation with a real positive majorant kernel. | Requires the weighted row bound, residual estimate and membership in the weighted space. |
| Theorem 14.7 | `lattice_cut` gives the exact integer threshold and identifies the only possible tie inside a monotone normalized window. | The sign and difference estimates on the Hermite windows are analytic inputs. |
| Theorem 14.9 | `telescope`, `sum_two`, `sum_exists`, `score_strict`, `unique_zero` give the actual infinite-series result on the open interval. `tan_scale` and `half_depth` give the ratio limit for convergent roots. | The series proof is unconditional. The uniform split estimate and convergence of the regularized score with one derivative remain written arguments. |
| Theorem 14.11 | `onset_zero` solves the limiting scalar equation. | Convergence to the equation and stability of zeros remain analytic inputs. |

Corollary 14.8 and Proposition 14.12 remain outside Lean. The tests include an empty range, points strictly on each side of the unique root, a tied depth, a genuinely complex right hand side and positive integer half-perimeters. Nothing here formalizes the entire signed saddle point calculation or the law of a random map.

The pinned Mathlib [nonnegative series criterion](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Topology/Algebra/InfiniteSum/ENNReal.lean#L578), [ordered sums](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Topology/Algebra/InfiniteSum/Order.lean#L137) and [norm comparison](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Normed/Group/InfiniteSum.lean#L125) supply standard ingredients. Local source, typed searches and public Lean documentation and GitHub searches for the infinite-sum and planar-map comparisons did not identify an existing formalization of this entropy statistic.

## Stage 6 · 21 December 2026

Target the fourth draft of *Entropy of Nested Loops on Quantum Disks and Random Planar Maps*, TeX SHA-256 `4f2c6312f573e28e4b7596c5e64b9f09122fb1a24928191a85f360134289f2f1`. The [report](verification.txt) has SHA-256 `abbfa3334aea844b3851a5a472b28a26b366e36dd377ff55e3ec300535457ed7`. The preceding third edition is pinned by Stage 5. These discrete perimeter arguments have no matching statement in the earlier thesis or its SLE welding paper.

[Reversal](Reversal.lean) adds 16 named proofs and [ReversalChecks](ReversalChecks.lean) adds 11 typed applications. In total there are 156 theorems, 14 definitions, one structure, 100 examples and 20 replayed modules. Both fresh and workspace builds gave the same report. The axiom audit covered 171 named declarations with the existing allowance of `propext`, `Classical.choice` and `Quot.sound`.

| Paper target | Declaration in Reversal | External input or limitation |
|---|---|---|
| Lemma 13.3 | `weighted_residual` proves the relative bound for a nonnegative matrix with summable rows on the indicated weights. It iterates a pointwise majorant and sends the geometric tail to zero. | Provide the exact and error row equations, a weight with contraction factor below one, membership of the error and the residual estimate. This strengthens the Stage 5 abstract order argument. |
| Lemma 13.4 | `strict_gap` derives strict contraction and its lower bound. | Supply positivity, finiteness and the Fatou inequality. Stage 5 treats the subsequent scalar bound. |
| Lemma 13.5 | `uniform_cancellation` gives the uniform remainder bound for the main rational factor, including the equal-endpoint ratio. `gamma_lower` and `gamma_endpoint` bound the explicit ratio in the paper. | Supply the integral for M(0), its upper comparison from W ≤ 1 and the uniform analytic remainders. |
| Theorem 13.1 | `normalized_slope` derives the scaled slope from a nonvanishing leading coefficient, a positive scale with known limiting slope and two vanishing errors. | Need estimates for both the value and the scaled forward difference. The theorem allows a separate error sequence. |
| Corollary 13.7 | `opposite_brackets` combines the threshold bound and Stage 5 comparisons under a common leading scale. | Requires the two signed expansions and the two slope limits. |
| Corollary 13.8 | `mixed_bias` and `mixed_bound` cancel the leading term and propagate an error bound. | Apply separately to values and to scaled differences at fixed depth. Variance is outside the statement. |
| Proposition 14.5 | `kernel_symmetry`, `invariant_weights`, `weighted_fubini`, `invariant_cancel`, `coefficient_test` establish the reversible weighting and extract the coefficient after subtracting the growing solution. | Use K = r T₀, μᵢ = ρᵢ/i. The input f of the last three theorems is the smaller remainder. Provide the harmonic sequences, their asymptotics, positivity, the remainder equation and single weighted summability. Lean derives absolute convergence of the double sum. |
| Theorems 1.7 and 14.1 | `first_scale` and `below_window` deduce the leading scale and separation below the window from the location estimate. | The Mellin and saddle estimates, existence and order of the zero and the integer first-positive argument are outside Lean. |

Checked existing Stage 5 declarations, the installed Mathlib revision `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, and the documentation for [Gamma monotonicity](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Gamma/BohrMollerup.html) and [summation of nonnegative double series](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Algebra/InfiniteSum/Real.html). Used `Real.Gamma_strictAntiOn_Ioc`, `Real.pi_lt_four`, `summable_prod_of_nonneg`, `Summable.tsum_comm`, `hasSum_le` and the geometric limit. Searched for Lean formalizations of CLE entropy, loop quadrangulation perimeter and the Mellin resolvent. No matching end-to-end proof was identified. Examples include one-state iteration, equality of the two tree parameters, both signs in the threshold bracket, a countable invariant kernel and log half-perimeter.

## Stage 5 · 21 December 2026

The target is the third draft of *Entropy of Nested Loops on Quantum Disks and Random Planar Maps*, TeX SHA-256 `d456d19fbb841333727a08ad35ea745788750d08d4c9be6688cf59d148b12a52`. The [Lean report](verification.txt) has SHA-256 `d71502408d3aa01b61e23a030761581bd62b653dad3600830946aafed25372fd`. There is no counterpart of the fixed-depth sign comparison in the earlier thesis or welding paper. Stage 4 remains the record for the preceding edition.

[Perimeter](Perimeter.lean) adds 12 named theorems and [PerimeterChecks](PerimeterChecks.lean) adds 10 typed examples. The full project has 140 named theorems, 14 definitions, one structure, 89 examples and 18 replayed modules. The axiom audit covers all 155 named declarations and permits only `propext`, `Classical.choice` and `Quot.sound`. A clean build with the pinned dependency cache and the workspace build produced identical reports.

| Target | Checked in namespace Perimeter | Required inputs |
|---|---|---|
| 11.1 | `centered_limit` combines the scalar limits and cancels the pointed shift in the final centering. | This deterministic result can be used after a joint representation. It does not supply the probabilistic coupling, moment bounds or the limit law. |
| 12.1 | `window_gain` gives a strict adjacent sign for a varying coefficient bounded below away from zero. | Supply the normalized increment estimate and lower bound. Stage 4 gives a separate secant estimate. |
| 12.3 and (12.5) | `split_means` bounds the finite sum after conditional factorization and Jensen. `weighted_counts` gives the vanishing truncated mean under nonsummability of the ordinary weights and summability after weighting by entropy. | The actual moments, conditional Jensen estimate, tail and support statements remain external. Stage 4 derives the infinitely many decreases. |
| 12.4 | `shared_prefix` compares two sequences in a pseudometric space under separate approximations and convergence to zero of each fixed pair distance. | Use an L1 distance for coupled variables. Supply the common initial segment, the fixed-depth difference bound and uniform integrability. |
| 13.3 and 13.4 | `positive_inverse` uses order comparisons of the residual with constants and action on constants. `contraction_error` gives the deterministic supremum estimate. | Supply a positive resolvent on the indicated inputs, the analytic error bounds and strict contraction. No global inverse on arbitrary unbounded sequences is assumed. |
| 13.5 | `correction_positive` proves the strict power comparison for all ratios in (0,1) using the exponential tangent. `endpoint_loss` checks the sign at equal exponents under the stated bound on M(0). | The endpoint value at ratio zero is elementary. Gamma estimates and the integral identification of M are in the article. |
| 1.6, 13.1 and 13.7 | `threshold` puts the exponent crossover at 24/7. `sign_of_slope` and `fixed_bracket` convert the scaled difference and nonzero signed correction to actual adjacent inequalities. | Both asymptotic inputs, including control of the first difference, must be supplied. Apply twice with a common limit to compare the two stopping conventions. |

The search included existing project declarations and the pinned Mathlib revision in the report. Checked the real exponential and power identities, [logarithmic tangent](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Log/Basic.html), divergence of nonnegative partial sums, `Tendsto.div_atTop`, real power monotonicity and the metric convergence criterion. The examples include parameter values 3, 24/7 and 18/5 and both directions of the bracket. The model-dependent claims in the paper have not been formalized end to end.

## Stage 4 · 21 December 2026

The cumulative build contains **128 named theorems, 14 definitions, one structure, 79 typed examples and 16 replayed modules**. The 17 new statements are in [MapSize](MapSize.lean) with [13 typed checks](MapSizeChecks.lean). The [verification report](verification.txt) gives the exact signatures.

The target is the second research draft of *Entropy of Nested Loops on Quantum Disks and Random Planar Maps*. Source SHA-256 `e4e562785b33315cf5f81464694351f9f32531d791a84ca9872cc3e7bc9bc078`. Lean report SHA-256 `d0388c9b6cef8a13aab784b6a09b8e912ae8b8678002a40e5933f97891205729`. The earlier thesis and its companion have no counterparts for these discrete theorems. No external mathematical manuscript is bundled here.

| Draft target | Checked implication in namespace MapSize | Required inputs and exclusions |
|---|---|---|
| Theorem 9.1 and Corollary 9.2 | `tagged_square` turns a mixed expectation into negative half the mean squared difference for two identically distributed reals, with square and product integrability. Stage 3 supplies the stationary strict inequalities. | Supply the tagged disk law, the entropy identity and differentiation of the tilt. |
| Theorem 10.1 | `omitted_limit` controls an omitted expectation from a full limit and an eventual lower bound on a retained sum. `transfer_limit` is a two-index approximation lemma in a pseudometric space. | Supply finite-coordinate convergence, exhaustion, truncation, inverse moments and a suitable metric. The forest is external. |
| Theorem 11.1 and Lemma 11.5 | `potential_sum` telescopes the depth potential. `capped_count` relates the two truncations. `terminal_limit` gives convergence from band oscillation tending to zero for each width and a vanishing overshoot bound. | The prelimit decomposition, concentration, pointed count and lattice estimates, slow variation and stopping estimates are external. |
| Theorem 12.1 | `slope_control`, `first_difference`, `adjacent_from_secant`, `transfer_limit` and `positive_step` give the deterministic comparison, a limit criterion and a sign criterion. | Apply on a translated block with a spare endpoint for the last second difference. Supply Lemma 12.2, the fixed-ratio limit and a positive lower bound for the limiting coefficient to infer a strict sign. |
| Theorem 12.3 | `large_address` and `address_entropy` bound the entropy numerator on a finite set of counts at least one. `positive_test` treats the positive part of the power test. `arbitrarily_small` and `downward_steps` give small values and infinitely many strict drops under the series hypotheses. | Use weights equal to the volume probability times its r-th power. Supply the divergent and finite moments, unbounded positivity and eventually consecutive support, omitting or filling a finite prefix. |
| Corollary 12.4 | `complementary_gains` adds limits of errors around moving profiles. `centered_reversal` gives an eventual strict upper bound for the normalized depth gain. | Supply the two profiles and the lower bound for the transition probability. |

Search and replay on 21 December 2026 used the preceding repository modules and pinned Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The real logarithm inequality, finite sums, series comparison, identical distributions, metric limits and completeness are imported. Checked the types of `IdentDistrib.integral_eq`, `Metric.cauchySeq_iff'`, `cauchySeq_tendsto_of_complete` and the convergence combinators against the local toolchain. See the [Mathlib Cauchy API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/MetricSpace/Cauchy.html). No external Lean implementation of the application was relied upon. The ordinary and clean project builds with pinned dependencies returned identical reports. The axiom audit covers 143 named declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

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

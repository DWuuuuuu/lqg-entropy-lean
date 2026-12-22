# Applications of the checked results

## Stage 9 · 22 December 2026

The [exponential comparison](AnalyticProfile.lean) applies to every positive real rate and allows the profile to rise and fall below the chosen threshold. In the map argument the rates are positive integers. At a strict drop the earlier average is bounded above by the threshold. This supplies the condition used in the weighted uniqueness criterion without checking the averages one index at a time.

## Stage 8 · 21 December 2026

1. A centered exponential average with a decreasing profile above a fixed level cannot step down from that level. The formal proof even allows a nonmonotone tail below the level. This avoids an index cutoff for the discrete comparison.
2. The sign test for a weighted score uses the negative term from differentiating the moving level. This makes weak monotonicity of the logarithmic slopes sufficient. The formal proof works with convergent infinite sums.
3. The envelope test rules out positive interior excursions from negative endpoints when the derivative is convex and initially nonpositive. The mean-value identity is supplied as a hypothesis.

## Stage 7 · 21 December 2026

1. Theorem 14.9 compares the first increasing depth with the transition depth near the upper endpoint. The checked series evaluation identifies the only candidate, and `Crossing.half_depth` turns convergence of the rescaled zero into the limiting fraction. This avoids numerical root finding for the limiting equation.
2. Theorem 14.7 counts changes at integer depths even when there is a tie. The checked `Crossing.lattice_cut` uses any positive normalization that makes the local sequence strictly increasing. Reversing the sign handles a downward change.
3. The operator estimate `Crossing.inverse_bound` applies to complex data on any index type. It eliminates the unknown initial bound on the solution by iterating a nonnegative majorant. It still requires a strict contraction on the chosen weight.

## Stage 6 · 21 December 2026

- **Leading bias cancellation, Corollary 13.8.** With the same map and depth, count stopped addresses both ways. Weight the grouped value by the ratio of the singleton coefficient to the grouping loss. The leading terms cancel for every fixed positive depth. This gains one power of the logarithm in the mean error. The [typed application](ReversalChecks.lean) uses the Gamma bound and a common remainder envelope. It gives no variance claim.
- **Where to compare two perimeters, Proposition 14.5.** A weighted average of one-split observations at different sizes specifies the coefficient used in the first-positive-depth test. The growing solution must be subtracted before applying the invariant series. The joint summability proof in [Reversal](Reversal.lean) removes the need to assume convergence of a signed double series separately. Quantitative evaluation requires bounds on the input means and the tail of the series.

## Stage 5 · 21 December 2026

- The written fixed-depth law predicts opposite directions of approach to the disk mean on the two sides of 24/7. A convergence statement alone cannot give an adjacent comparison. The Lean result `fixed_bracket` requires the additional scaled difference limit.
- At 24/7 recording a stopped gasket together versus recording each vertex gives opposite fixed-depth biases. The positive continuum correction and the grouped loss are separated in the proof.
- The exact-count moment gap gives a vanishing truncated weighted mean. This consequence can be applied to any nonnegative sequence of weights with the two series properties in `weighted_counts`.

## Stage 4 · 21 December 2026

- **Consecutive sizes.** For a sum of a smooth part and a remainder, `adjacent_from_secant` controls the discrepancy between the secant and the first step by the length times the second-difference bound plus twice the remainder's first-difference bound. `transfer_limit` handles the two limits. The estimate prevents treating a convergent ratio comparison alone as a proof of monotonicity.
- **Complementary gains.** After normalizing by the boundary and depth scales, the two gains approach complementary functions of the same moving parameter. `complementary_gains` gives the sum limit even when the parameter has no limit. `centered_reversal` requires a positive lower bound on the profile. The analytic profiles and map estimates are inputs.
- **Exact counts.** The finite entropy bound `address_entropy` and the series result `downward_steps` can be used outside random maps. The latter requires a divergent series of nonnegative weights, convergence after weighting by the observed mean and positive means at unbounded sizes. It does not imply convergence of the whole sequence.

## Stage 3 · 21 December 2026

- **Strict direction from identical marginals.** A backward affine representation of tagged area makes the conditional weight a strictly monotone function of log area. Subtract the primitive at two consecutive log areas. Identical marginals cancel its expectation and strict tangency fixes the sign. High value for the centered entropy question, short once the tagged law is established. The analytic comparison is checked by `stationary_gain` and `stationary_loss`.
- **Monotonicity through a fixed depth.** The discrete model inherits any finite collection of strict limiting gaps by convergence of means. `fixed_window` proves this last implication. Perimeter and depth cannot be interchanged. The entropy of a vertex label on a fixed map is at most the log number of vertices. The proof of convergence of means uses a separate forest argument.
- **Averaging over loop information.** A pathwise smooth conditional density can lose regularity in a mixture. Control the expected modulus of each weighted Fourier transform first. The tower and Fubini steps are checked. Quantitative smoothing, the conditional entropic central limit application and the generation prediction formula are still written arguments.

The cascade and volume inputs are from [Chen, Curien and Maillard](https://arxiv.org/abs/1702.06916) and [Aïdékon, Da Silva and Hu](https://arxiv.org/abs/2402.04827). [Ang and Gwynne, Theorem 3.11](https://arxiv.org/pdf/2308.11835#page=15) identifies the first-generation lengths. Applications to the disk are separate from these known inputs.

## Stage 1 · 21 December 2026

**A sharp dependence test.** For independent samples from a probability, weight by their distance and assign symmetric labels. The density ratio to the product of marginals is the normalized distance divided by the product of the two normalized mean distances. Integrating the triangle inequality gives the reciprocal-degree majorant. Both terms have mean one under the tilted pair. The log tangent at two gives the expected-log bound. Equality forces support on two points by saturation of the averaged triangle inequality. The reverse implication holds for every positive split of mass on the two points.

This is the strongest transferable statement in this stage. [DistancePair](DistancePair.lean) proves it for the explicit integral and [SurfaceChecks](SurfaceChecks.lean) applies it to arbitrary second-countable metric spaces with their Borel structure. The proof works whenever the kernel itself is a distance, including powers of a distance between zero and one. Checking that the power is a metric and identifying a triangle's conditional distribution are separate steps. The application is inexpensive once those steps are available. The probability law and the sharpness argument go beyond the earlier expected-log lemma.

**A change of units test.** An experiment that multiplies its partition function by a positive constant raised to the current exponent preserves the entropy. A fixed factor adds its logarithm. This follows by a single derivative and is useful for detecting normalization errors in area and perimeter conventions. The product and finite refinement results are standard consequences of differentiation.

**A convergence test.** Summable absolute first moments give convergence of the errors to zero in mean absolute value and almost surely. No independence between generations is needed. This standard argument is usable for both the projected and the decorated limits once the estimates exist.

The search compared the triangle law in [Ang, Sun and Yu](https://arxiv.org/abs/2211.04580), the earlier marking calculation in [Wu](https://arxiv.org/abs/2302.13992) and general distance-bias and mutual-information terminology. A theorem under a different formulation may exist. There is no claim of priority for the abstract inequality.

## Stage 2 · 21 December 2026

**Recovering a conditional observable.** Apply [projected_reconstruction](DiskReview.lean) to errors already centered by the deterministic slope. A geometric bound for a moment of the numerator and the dual moment of the reciprocal area suffice, even when these variables depend on each other. The [two band estimates](DiskReview.lean) can then be used separately in the proposed conditional density argument.

**Distinguishing two endpoints.** In [level_criterion](Beyond.lean), take the logarithmic shift to be zero for the normalizing constant and one for the information cost. With the probabilistic estimates supplied, the thresholds become −1/2 and −3/2. The [test cases](StageChecks.lean) check that equality diverges for both series and that −1 lies between them.

**Comparing sampling rules.** If a size-biased share is multiplied by a factor strictly between zero and one, then its expected negative logarithm strictly increases assuming integrability. The comparison does not require independent factors. The identification of the sample laws is a separate calculation in the paper.

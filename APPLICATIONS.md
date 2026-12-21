# Applications of the checked results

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

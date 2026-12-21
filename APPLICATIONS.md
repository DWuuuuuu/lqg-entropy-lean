# Applications of the checked results

## Stage 1 · 21 December 2026

**A sharp dependence test.** For independent samples from a probability, weight by their distance and assign symmetric labels. The density ratio to the product of marginals is the normalized distance divided by the product of the two normalized mean distances. Integrating the triangle inequality gives the reciprocal-degree majorant. Both terms have mean one under the tilted pair. The log tangent at two gives the expected-log bound. Equality forces support on two points by saturation of the averaged triangle inequality. The reverse implication holds for every positive split of mass on the two points.

This is the strongest transferable statement in this stage. [DistancePair](DistancePair.lean) proves it for the explicit integral and [SurfaceChecks](SurfaceChecks.lean) applies it to arbitrary second-countable metric spaces with their Borel structure. The proof works whenever the kernel itself is a distance, including powers of a distance between zero and one. Checking that the power is a metric and identifying a triangle's conditional distribution are separate steps. The application is inexpensive once those steps are available. The probability law and the sharpness argument go beyond the earlier expected-log lemma.

**A change of units test.** An experiment that multiplies its partition function by a positive constant raised to the current exponent preserves the entropy. A fixed factor adds its logarithm. This follows by a single derivative and is useful for detecting normalization errors in area and perimeter conventions. The product and finite refinement results are standard consequences of differentiation.

**A convergence test.** Summable absolute first moments give convergence of the errors to zero in mean absolute value and almost surely. No independence between generations is needed. This standard argument is usable for both the projected and the decorated limits once the estimates exist.

The search compared the triangle law in [Ang, Sun and Yu](https://arxiv.org/abs/2211.04580), the earlier marking calculation in [Wu](https://arxiv.org/abs/2302.13992) and general distance-bias and mutual-information terminology. A theorem under a different formulation may exist. There is no claim of priority for the abstract inequality.

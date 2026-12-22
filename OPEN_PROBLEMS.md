# Open problems and formalization queue

## Stage 9 · 22 December 2026

* Prove the weighted Mellin inversion estimates, including the cancellation at coincident poles in Lemma 14.4.
* Control the scaled difference after integration against the volume law in Lemma 14.6.
* Instantiate the derivative and tail assumptions of [AnalyticProfile](AnalyticProfile.lean) from Appendix A and the profile bounds in Section 14.
* Construct the weighted score and its derivative from the map split, including existence of a zero, then link its sign to the map coefficients.

The interval work listed in earlier stages refers to an older argument.

## Stage 8 · 21 December 2026

* The sixth draft proposes a computer-assisted proof of global uniqueness for the grouped model. Independently audit the elliptic continuation and directed interval bounds. Formalize those inputs before treating the full assertion as checked by Lean.
* The upper and lower endpoint laws concern iterated limits. Determine what control survives for a parameter varying with perimeter. At fixed parameter, investigate the exceptional rounding window and exact ties.
* The quantitative uniform split formula has a bounded remainder after subtraction of the full geometric correction and the logarithmic gasket term. Determine whether this remainder has a limit uniformly near the two endpoints.

## Historical Stage 7 · 21 December 2026

* Determine uniqueness on the full open parameter interval. Proposition 14.12 reduces a sufficient condition to downward steps of the centered discrete source. An effective last possible step and rigorous enclosures on the preceding indices would be useful.
* For formal verification, prioritize the passage from the regularized coefficient with uniform derivative control to one simple zero. The infinite series itself has a checked unique zero in [Crossing](Crossing.lean).
* Bound the analytic continuation and the Cauchy integral uniformly in the approach to the Gaussian transition. The weighted inverse and quadrature estimates are checked, while their application to the transformed map law is external.

## Stage 6 · 21 December 2026

The first question of Stage 5 now has an implicit location in the fourth draft, Theorem 14.1. The following questions remain.

1. Use Proposition 14.5 to bound the first zero numerically with rigorous tail errors. Is it simple and unique? A simple first zero alone does not rule out later changes.
2. Determine the next signed term in the mixed estimator at the threshold and the effect of computing both entropies on one map on its variance. The earlier singleton question below the threshold and the exact-count question remain open.
3. Formalize the quadrature error and the continuum eigenprofile. The new weighted comparison does not provide either of these inputs. Next connect the time-zero harmonic pair to the invariant series formula and formalize the positive-power change at the coalescing pole.

## Stage 5 · 21 December 2026

The fixed-depth question from Stage 4 now has a written solution for grouped addresses. The new formal statements check selected implications. The analytic estimates still need independent scrutiny.

1. For parameters above 24/7 locate the depth at which the perimeter sign changes and test for uniqueness. An asymptotic for each fixed depth does not give a uniform crossover.
2. Below 24/7 determine the first nonzero correction under singleton stopping. The logarithmic loss from grouping is absent.
3. Prove or disprove ordinary convergence at every exact vertex count, beyond the weighted mean and the zero lower limit.
4. In Lean, prioritize the integral comparison for the two critical powers, a quantitative Riemann-sum bound, and the positive inverse on the appropriate weighted sequence space.

## Previous Questions

## Stage 4 · 21 December 2026

1. At each **fixed** positive depth, determine the first nonzero term in the difference of unpointed means at consecutive half-perimeters. The written uniform leading term vanishes in this regime. It proves eventual strict increase inside and above the transition.
2. At fixed boundary and depth, test whether the conditional mean tends to zero through all vertex counts. The moment gap proves only a zero lower limit and infinitely many strict decreases.
3. Quantify the approach to the terminal gasket cost and locate the first reversal of the centered depth gain. The written comparison gives no uniqueness theorem for the maximizing depth.
4. For Lean, prioritize a finite conditional Jensen estimate for the entropy-weighted moment, the forest Laplace mixture bounds and centered marks. General triangle weights, spheres and annuli require separate probabilistic inputs.

## Prior Queue

Stage 3, 21 December 2026. The research questions and the library tasks below have different status.

The earlier conditional smoothness question is addressed in the revised written Theorem 8.5 by an expected Fourier modulus bound. It still needs independent mathematical review. Lean checks parts of that bound. The next formal target is the change-of-measure estimate from the stopped-count lemma.

## Research questions

1. For the ordinary dilute Boltzmann model at fixed depth and one fixed rule for residual cells, is mean loop entropy monotone in the half-perimeter? The new disk draft proves a limit and strict centered increases in depth through any fixed window for sufficiently large maps. Test the perimeter comparison with the forest representation. The outside vertex convention can change the comparison.
2. How does an annulus evolve under an exploration that keeps both boundary lengths and the modulus? The equal-modulus cut supplies an explicit calibration. A branching law would require additional analysis.
3. Which other triples of weights admit a conditional experiment with a metric gap? The one-bit proof requires a triangle inequality and does not apply to an arbitrary power above one.
4. Can the distribution of a single sampled bead at fixed perimeter be extended to a tractable description of the whole partition? Can deterministic level averages on cones or wedges have a limit despite the failure of deterministic additive centering?

The nearest inputs checked for the disk are [Miller, Sheffield and Werner](https://arxiv.org/abs/2002.05698), [Holden and Lehmkuehler](https://arxiv.org/abs/2204.09905) and [Ang, Cai, Sun and Wu](https://arxiv.org/abs/2107.01788). For the triangle see [Ang, Sun and Yu](https://arxiv.org/abs/2211.04580) and [Rémy and Zhu](https://arxiv.org/abs/2002.05625). These are starting points for comparison. The search does not establish priority.

## Formalization tasks

- Relate the explicit expected log ratio to the library relative entropy for the product of the two pushforward marginals. Derive binary data processing under a realized partition.
- Extend finite refinement to countably many cells, with absolute convergence and a derivative-exchange hypothesis stated explicitly.
- Formalize the centered independent-mark inequality for exponent between one and two. Connect the estimate to the hypotheses of the projection theorem, which now handles inverse-area moments and conditional expectations.
- Treat the disk law, coordinate-invariant chaos and CLE exploration kernel as substantial mathematical dependencies. Keep their hypotheses visible until each is constructed.

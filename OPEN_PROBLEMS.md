# Open problems and formalization queue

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

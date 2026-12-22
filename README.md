# Entropy of Quantum Surfaces in Lean 4

Formal proofs accompanying Da Wu’s *Entropy of Nested Loops on Quantum Disks and Random Planar Maps* and related work on quantum surfaces.

**[Stage 9](https://github.com/DWuuuuuu/lqg-entropy-lean/tree/stage-9)** connects the continuous crossing argument in Section 14 to a uniqueness criterion for a weighted score. The library also covers entropy identities, tagged areas, discrete maps and limits under explicit hypotheses. It provides a partial formalization. The probabilistic models, the analytic estimates of Appendix A and the full sign reversal theorem remain outside Lean.

## Start with the Crossing Argument

For a continuous profile $D$ on the positive half-line, consider the normalized exponential average

$$M(p)=p\int_0^\infty e^{-px}D(x)\,dx.$$

Assume the profile is strictly below a threshold $T$ on a tail and has negative derivative wherever its value is at least $T$. If the integrals converge absolutely at rates $p>0$ and $p+1$, then

$$M(p)\ge T \quad\Longrightarrow\quad M(p+1)>M(p).$$

The proof uses the unique crossing of the level $M(p)$ and the sign of the change of density across it. The derivative is unrestricted below $T$.

| Start here | What Lean proves |
| --- | --- |
| [AnalyticProfile](AnalyticProfile.lean) · [examples](AnalyticProfileChecks.lean) | Normalization, the derivative criterion, the strict comparison and a conditional unique simple zero |
| [Uniqueness](Uniqueness.lean) · [Crossing](Crossing.lean) | Exponential tilting, infinite weighted sums and lattice crossings |
| [Reversal](Reversal.lean) · [Perimeter](Perimeter.lean) · [MapSize](MapSize.lean) | Kernel bounds, sign tests, moving depth and size comparisons |
| [Exploration](Exploration.lean) · [DiskReview](DiskReview.lean) | Tagged areas, refinements, projections and frequency estimates |
| [LQGEntropy](LQGEntropy.lean) · [SurfaceEntropy](SurfaceEntropy.lean) · [TriangleRefinements](TriangleRefinements.lean) | Entropy identities and extensions to other surfaces under stated inputs |

See the [proof map](LEAN_PROGRESS.md), [mathematical scope](MANUSCRIPT_REVIEW.md), [applications](APPLICATIONS.md) and [open problems](OPEN_PROBLEMS.md). Earlier entries describe the corresponding historical tags.

## Reproduce Stage 9

Use Git, Python 3.9 or later and Lean with Lake on the PATH. The [toolchain](lean-toolchain) pins Lean 4.37.0. The [manifest](lake-manifest.json) pins Mathlib and its dependencies.

```sh
git clone --branch stage-9 --depth 1 https://github.com/DWuuuuuu/lqg-entropy-lean.git
cd lqg-entropy-lean
lake exe cache get
python3 verify.py --check
```

The [verification record](verification.txt) lists 193 theorems, 20 definitions including structures, 127 typed examples and 26 replayed modules. The verifier treats build warnings as errors and checks the Mathlib revision. It audits all 213 named declarations against `propext`, `Classical.choice` and `Quot.sound`, prints their statements, checks the module inventory and calls LeanChecker on each project module. The comparison skips the architecture-dependent compiler banner and checks the compiler version separately. To use LeanChecker’s command-line entry point, add `--replay-cli`.

## Related Work

[The SLE Bubble Measure via Conformal Welding of Quantum Surfaces](https://arxiv.org/abs/2302.13992) and [Topics in Random Conformal Geometry](https://arxiv.org/abs/2612.21438) give mathematical background. The welding theorems in those works are outside the scope of this library.

# Manuscript review

## Stage 9 · 22 December 2026

In the ninth draft the profile may turn below the threshold. Lemma 14.14 only requires a negative derivative at or above the threshold. The [formal argument](AnalyticProfile.lean) proves the normalized comparison and composes it with the score test. Its assumptions include the sign and regularity of the profile, existence of a score zero and the weighted score representation. The concrete verification of these assumptions is an analytic argument in the paper.

Lemmas 14.4 and 14.6, the model-specific estimates in the proof of Theorem 14.13 and the elliptic and operator calculations in Appendix A have no complete formalization here. Earlier notes about an interval calculation describe a previous proof. The ninth draft uses analytic comparisons instead.

## Stage 8 · 21 December 2026

The sign of the perimeter increment is an assertion about adjacent boundary half-perimeters at fixed loop parameter, for the unpointed ensemble with one address for each stopped gasket. The auxiliary score instead uses a pointed first split. Reversing this distinction changes the problem.

The paper now treats the two endpoint scales analytically and global uniqueness by a continuous comparison with separate interval estimates. A normal approximation alone would miss the sign because the reversal occurs before the Gaussian window. A finite list of downward steps cannot establish the global criterion. The transfer in [Uniqueness](Uniqueness.lean) works for all integer indices, provided the profile bounds and identities hold. Certification of those hypotheses, including the continuous parameter ranges, remains outside Lean.

## Stage 7 · 21 December 2026

The first increasing depth has two distinct inputs. The coefficient test concerns the whole-map pointed split. Its sign is reversed after unpointing and taking the adjacent perimeter difference. The fifth draft keeps the forward difference outside the normalization and tracks the discrete cell error before Mellin inversion. The subtracted solution in Proposition 14.5 is essential, since the unsubtracted leading power fails absolute summability against the dual weight.

The width of an uncertainty interval about a root does not count crossings. Theorem 14.7 controls a first difference of normalized coefficients and treats the approach to the transition from below. Theorem 14.9 then studies the limiting series. Its simple zero alone would not rule out other zeros of the approximating functions near the endpoints. The written proof regularizes both ends and controls a derivative before drawing that conclusion. See [the exact Lean coverage](LEAN_PROGRESS.md).

## Stage 6 · 21 December 2026

**S6.1 · Applied, third to fourth draft.** In 13.3 retain the constant by taking the large index limit at a fixed positive parameter. The signed residual and the weight for the positive inverse are now explicit. In 13.4 the lower-limit inequality gives a strict gap. In 13.5 the full rational factor retains the outer derivative. At equal powers the singleton correction is positive but smaller than the grouped loss. No change in the conclusions of 13.1 or 13.7. See [the exact formal coverage](LEAN_PROGRESS.md).

**S6.2 · Added in the fourth draft.** Corollary 13.8 uses the common coefficient at the threshold to cancel the first bias. Section 14 uses the least depth where the ordinary grouped mean increases from p to p+1. The earlier fixed-depth error constants alone cannot locate this depth. The new argument controls the iteration and the analytic errors on circles of generation weights. Independent checking should focus on Lemmas 14.4 and 14.6 and the coefficient estimates at the coincident powers and at a possibly multiple zero. The original SLE manuscripts have no version of this size comparison.

## Stage 5 · 21 December 2026

The third draft keeps Theorems 11.1, 12.1, 12.3 and Corollary 12.4. It spells out centering under pointing, inverse moments in the marked sum, the order of the two limits, and joint approximation at successive depths. Equation (12.5) is a weighted average at fixed boundary. It gives no pointwise limit at all exact vertex counts.

The new Section 13 uses the [rigid critical resolvent](https://arxiv.org/abs/1106.0153) and the [one-point generating function](https://arxiv.org/abs/1809.02012). The significant analytic steps are the two-power discrete approximation in Lemma 13.3, the volume parameter in Lemma 13.4, the sign estimate in Lemma 13.5 and the control of scaled first differences. The formal record specifies what was encoded and which steps remain in the paper. This is an internal review. Neither the build nor the search establishes publication priority.

## Stage 4 · 21 December 2026

The second edition of *Entropy of Nested Loops on Quantum Disks and Random Planar Maps* retains the core numbering through Section 10. No parallel theorem in the earlier thesis or its welding companion supplies this discrete model. The [formal register](LEAN_PROGRESS.md) records the source digest.

- Theorem 9.1 needs the area tilt of the ordinary disk. Distinguish a point sampled after area bias from a point on an ordinary disk. The tagged sequence has equal marginals. Its reversibility is unnecessary.
- Theorem 10.1 is joint through a fixed number of levels. One must prove convergence of expected power sums, control discarded addresses, unpoint the gasket and control small total volumes. Total volume convergence alone would be insufficient.
- Theorem 11.1 treats both scales growing. The written proof uses the pointed count law, a terminal reward, centered sums and a lattice correction. In Theorem 12.1 the analytic input for an adjacent step is Lemma 12.2. For fixed positive depth the sign remains unresolved even after the leading asymptotic is known.
- In Theorem 12.3 the boundary stays fixed. The entropy-weighted series converges at an exponent where the volume moment diverges. The support is eventually consecutive. This gives infinitely many downward steps without proving an ordinary conditional limit.
- In Corollary 12.4 neighboring depths on the same map use the same initial generations. Marginal convergence to two equal laws would not suffice to subtract their random limits.

The new Lean work verifies the named implications in the register. The model constructions, the analytic estimates and their application to the manuscript remain open formalization tasks. No priority claim follows from the build.

## Stage 3 · 21 December 2026

The disk article retains the three main numbers from the four-part revision. The map section is new. The earlier SLE paper and thesis do not provide these map or disk identifications. The [progress record](LEAN_PROGRESS.md) specifies the exact edition and formal scope.

| ID | Compared locations | Finding | Remaining check |
|---|---|---|---|
| S3.1 | Earlier §8 Theorem 8.5 and current Theorem 8.5 | The earlier first-generation mixture gives absolute continuity. Smoothness after forgetting that generation needs an averaged estimate. The new argument counts jumps on a deterministic interval outside an early-hit event. | Verify stable-law identification, time tilt, independent child kernels and inversion in the written proof. |
| S3.2 | Earlier Corollary 8.2 and current Theorem 9.1 | The limit of the mean alone gave no sign at finite depth. The new proof uses the tagged backward recursion and an integrable strict tangent gap. | Check the area weighting and tag law analytically. The comparison step is formal. |
| S3.3 | New §10 | Coordinate convergence alone misses small cells. Bound their power sum and inverse volume before passing to entropy. The finite window conclusion takes the mean convergence as input. | Full discrete model external. An ordering for fixed resolution at consecutive perimeters is unsettled here. |
| S3.4 | Earlier sampling corollary and current §11 | A conditional weak limit for finite depths does not imply relative entropy convergence. Apply the iid entropic central limit theorem to infinite continuations only. | Estimator and probability kernels remain external. |

## Historical checks

Stage 1, 21 December 2026. The four-part article is a research draft. Its elementary and probabilistic implications can be checked separately. There is no submitted edition of the four-part article in this review. The older thesis and companion SLE paper provide background on erasing boundary marks. They do not state the disk reconstruction or conditional mutual information limit.

| ID | Location | Finding and action | Verification still needed |
|---|---|---|---|
| S1 | I §2, II §3 | A compact Wick derivative cannot simply be integrated up to the disk boundary. Use the whole-disk projection in §7. Separate the fixed multiplier from the parameter-dependent multiplier. | Both scaling statements are checked. Analytic continuation is a written argument. |
| S2 | II §3 and IV §7 | The mass of a child uses its own radius. A term from the lost radius is necessary. Verify exponential tails, countable summation and centering before applying the finite identity. | Lean starts the pooled calculation at the derivative relation. |
| S3 | III §§4–5 and Appendix B | The sorted pair and the pair labelled by a fair coin have the same restoration cost against corresponding references. Mutual information here uses the latter. The two-point equality case needs positive mean and separation. | Lean proves the sharp explicit integral inequality and equality characterization. The measure-theoretic identification with the conditional triangle experiment is written. |
| S4 | IV §§6–8 | The offspring product law is conditional on the length tree. The projection in (7.1) instead conditions on the original disk. The inverse area is used when leaving the area-weighted estimate. | Lean checks the last convergence implication. Check the two conditionings and chart versions independently. |

If the article changes, recompare the normalized sampling laws, derivative variable, reference law, hypotheses and endpoints against the exported types before advancing the tag. None of these checks confers peer review or establishes novelty.

## Stage 2 · 21 December 2026

| ID | Location | Review finding | Formal scope |
|---|---|---|---|
| S5 | Disk Theorem 1.1 | Use the recursion multiplied by area throughout the candidate class. Its assumptions only give weighted integrability. Normalize each child before using the common version of its tested mass. | The last projected convergence step and the factor of two in the slope are checked. |
| S6 | Disk Theorem 8.1 | Along the first shift the derivative of one minor is positive at joint zeros. Countable line sections suffice. | The null-set implication is checked. No Gaussian field or density change is constructed. |
| S7 | Disk §§8.2–8.3 | A single exploration leaves an error. The proof first establishes nonconstancy, then moment bounds and conditional absolute continuity. Smoothness is obtained with the additional first generation fixed. | Two frequency-band estimates are formal. The full regularity argument is external. |
| S8 | Companion §§2–9 | Separate the fixed-modulus law, fixed-parameter endpoint, two bead sampling rules and specified infinite windows. | The formal contributions are listed in [the map](LEAN_PROGRESS.md). In particular the multiplier law and the regularity of complex chaos are external. |

The first article and companion remain research drafts. Check the stored manuscript hashes before reusing section numbers.

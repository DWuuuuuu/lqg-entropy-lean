module

public import Exploration

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

example {X Y : Ω → ℝ} (h : IdentDistrib X Y μ μ) (hn : ∀ᵐ w ∂μ, X w ≠ Y w)
    {G f : ℝ → ℝ} (hd : ∀ t, HasDerivAt G (f t) t) (hf : StrictAnti f)
    (hg : Integrable (G ∘ X) μ) (hi : Integrable (fun w => f (X w) * (Y w - X w)) μ) :
    0 < ∫ w, f (X w) * (Y w - X w) ∂μ :=
  Exploration.stationary_gain h hn hd hf hg hi

example : -4 - (-1 : ℝ) < (-2 : ℝ) * (2 - 1) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-2*x) x := by
    have d : HasDerivAt (fun t : ℝ => t ^ 2) (2*x) x := by
      convert (hasDerivAt_id' x).pow 2 using 1
      simp
    rw [neg_mul]
    exact d.neg
  have ha : StrictAnti (fun t : ℝ => -2*t) := fun _ _ h => by dsimp; linarith
  convert Exploration.strict_tangent hd ha (show (1 : ℝ) ≠ 2 by norm_num) using 1 <;> norm_num

example : ((1 + ((0 : ℝ) + 1))⁻¹) ^ 2 ≤ (1 + (0 : ℝ))⁻¹ * (1 + (1 : ℝ))⁻¹ :=
  Exploration.two_blocks (by norm_num) (by norm_num)

example : ∏ _i ∈ (∅ : Finset ℕ), (1/2 : ℝ) ≤ (1/2 : ℝ) ^ (∅ : Finset ℕ).card :=
  Exploration.band_product ∅ (by simp) (by simp)

example {I : Finset ℕ} {z : ℕ → ℝ} (h : ∀ i ∈ I, 0 ≤ z i) :
    ∑ i ∈ I, z i * (-log (z i)) ≤ (∑ i ∈ I, z i ^ (1 - (1/8 : ℝ))) / (1/8 : ℝ) :=
  Exploration.omitted_cells I (by norm_num) (by norm_num) h

example {b : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (hc : ∀ k, Tendsto (fun p => b p k) atTop (𝓝 (B k)))
    (hi : ∀ k, B k < B (k+1)) :
    ∀ᶠ p in atTop, ∀ k < 4, b p k < b p (k+1) :=
  Exploration.fixed_window hc hi 4

example {E : Set Ω} (he : MeasurableSet E)
    {N J : Ω → ℕ} (hc : ∀ w ∉ E, J w ≤ N w)
    (hn : Integrable (fun w => (1/2 : ℝ) ^ (2 * N w)) μ)
    (hj : Integrable (fun w => (1/2 : ℝ) ^ (2 * J w)) μ) :
    (∫ w, (1/2 : ℝ) ^ (2 * N w) ∂μ) ≤ μ.real E + ∫ w, (1/2 : ℝ) ^ (2 * J w) ∂μ :=
  Exploration.stopped_counts he (by norm_num) (by norm_num) hc hn hj

example (F : ℕ → Ω × ℝ → ℂ)
    (hm : ∀ j, AEStronglyMeasurable (F j) (μ.prod volume))
    (hs : ∀ j, ∀ᵐ t ∂(volume : Measure ℝ), Integrable (fun w => F j (w,t)) μ)
    (ha : ∀ j, Integrable (fun t => ∫ w, ‖F j (w,t)‖ ∂μ) volume) :
    ∀ᵐ w ∂μ, ∀ j, Integrable (fun t => F j (w,t)) volume :=
  (Exploration.frequency_integrability F hm hs ha).1

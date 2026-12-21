module

public import DiskReview
public import Beyond
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.IdentDistrib

@[expose] public section

/-! Entropy of nested CLE cells on a quantum disk, Sections 8 to 10.
These are abstract implications. The disk and map laws appear in the article. -/

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ENNReal

noncomputable section
namespace Exploration

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Simultaneous pathwise frequency integrability from averaged bounds.
Use F j for the conditional transform times frequency to the power j.
Fourier inversion is separate. -/
theorem frequency_integrability [IsProbabilityMeasure μ]
    (F : ℕ → Ω × ℝ → ℂ)
    (hm : ∀ j, AEStronglyMeasurable (F j) (μ.prod volume))
    (hs : ∀ j, ∀ᵐ t ∂(volume : Measure ℝ), Integrable (fun w => F j (w,t)) μ)
    (ha : ∀ j, Integrable (fun t => ∫ w, ‖F j (w,t)‖ ∂μ) volume) :
    (∀ᵐ w ∂μ, ∀ j, Integrable (fun t => F j (w,t)) volume) ∧
    ∀ j, Integrable (fun w => ∫ t, ‖F j (w,t)‖ ∂volume) μ := by
  have full (j : ℕ) : Integrable (F j) (μ.prod volume) :=
    (integrable_prod_iff' (hm j)).mpr ⟨hs j, ha j⟩
  exact ⟨ae_all_iff.mpr (fun j => (full j).prod_right_ae),
    fun j => (integrable_prod_iff (hm j) |>.mp (full j)).2⟩

/-- Multiplying the bounds from any finite selection of cells. -/
theorem band_product {ι : Type*} (I : Finset ι) {z : ι → ℝ} {ρ : ℝ}
    (hz : ∀ i ∈ I, 0 ≤ z i) (hu : ∀ i ∈ I, z i ≤ ρ) :
    ∏ i ∈ I, z i ≤ ρ ^ I.card := by
  simpa using (Finset.prod_le_prod₀ hz hu : (∏ i ∈ I, z i) ≤ ∏ _i ∈ I, ρ)

/-- Strict tangent inequality in log coordinates. -/
theorem strict_tangent {G f : ℝ → ℝ} (hd : ∀ t, HasDerivAt G (f t) t)
    (hf : StrictAnti f) {x y : ℝ} (hne : x ≠ y) :
    G y - G x < f x * (y - x) := by
  have hc : Continuous G := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c,hc',hs⟩ := exists_hasDerivAt_eq_slope G f h hc.continuousOn (fun t _ => hd t)
    exact (div_lt_iff₀ (sub_pos.mpr h)).mp (hs ▸ hf hc'.1 : (G y - G x) / (y - x) < f x)
  · obtain ⟨c,hc',hs⟩ := exists_hasDerivAt_eq_slope G f h hc.continuousOn (fun t _ => hd t)
    have hlt := (lt_div_iff₀ (sub_pos.mpr h)).mp
      (show f x < (G x - G y) / (x - y) by rw [← hs]; exact hf hc'.2)
    rw [mul_sub] at hlt ⊢
    linarith

/-- Apply to the logarithms of two consecutive tagged areas.
Equal marginals suffice, even for a nonreversible coupling. -/
theorem stationary_gain [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hxy : IdentDistrib X Y μ μ) (hne : ∀ᵐ w ∂μ, X w ≠ Y w)
    {G f : ℝ → ℝ} (hd : ∀ t, HasDerivAt G (f t) t) (hf : StrictAnti f)
    (hg : Integrable (G ∘ X) μ)
    (hi : Integrable (fun w => f (X w) * (Y w - X w)) μ) :
    0 < ∫ w, f (X w) * (Y w - X w) ∂μ := by
  have hc : Continuous G := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have he := hxy.comp hc.measurable
  have hj := (he.integrable_iff.mp hg).sub hg
  let d : Ω → ℝ := (fun w => f (X w) * (Y w - X w)) - (G ∘ Y - G ∘ X)
  have hp : ∀ᵐ w ∂μ, 0 < d w :=
    hne.mono fun _ hw => sub_pos.mpr (strict_tangent hd hf hw)
  have hpos : 0 < ∫ w, d w ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) (hi.sub hj)).mpr
    have hu : Function.support d =ᵐ[μ] Set.univ := by
      filter_upwards [hp] with w hw
      exact iff_of_true (show w ∈ Function.support d from hw.ne') (Set.mem_univ w)
    rw [measure_congr hu, measure_univ]
    exact zero_lt_one
  unfold d at hpos
  rw [integral_sub' hi hj, integral_sub' (he.integrable_iff.mp hg) hg, he.integral_eq,
    sub_self, sub_zero] at hpos
  exact hpos

/-- Unpointing using two independent halves of the forest. -/
theorem two_blocks {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((1 + (x + y))⁻¹) ^ 2 ≤ (1 + x)⁻¹ * (1 + y)⁻¹ := by
  rw [inv_pow, ← mul_inv]
  exact inv_anti₀ (by positivity) (by nlinarith [mul_nonneg hx hy])

/-- Entropy carried by omitted cells is controlled by a lower power sum.
Missing cells may have zero mass. -/
theorem omitted_cells {ι : Type*} (I : Finset ι) {z : ι → ℝ} {a : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hz : ∀ i ∈ I, 0 ≤ z i) :
    ∑ i ∈ I, z i * (-log (z i)) ≤ (∑ i ∈ I, z i ^ (1 - a)) / a := by
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  rcases (hz i hi).eq_or_lt with h | h
  · simp [← h, Real.zero_rpow (sub_pos.mpr ha').ne']
  · exact Beyond.small_power h ha

/-- Eventual positivity of every centered increment up to a fixed depth.
The two inputs are convergence of the means and the strict continuum result. -/
theorem fixed_window {b : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (hc : ∀ k, Tendsto (fun p => b p k) atTop (𝓝 (B k)))
    (hi : ∀ k, B k < B (k+1)) (K : ℕ) :
    ∀ᶠ p in atTop, ∀ k < K, b p k < b p (k+1) := by
  induction K with
  | zero => exact Eventually.of_forall fun _ k hk => by omega
  | succ k ih =>
    filter_upwards [ih, (hc k).eventually_lt (hc (k+1)) (hi k)] with p hp h
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
    · exact hp j hj'
    · exact hj' ▸ h

/-- A bound on the averaged modulus persists under coarser conditioning. -/
theorem forget_generation {Ω' : Type*} {m₀ : MeasurableSpace Ω'}
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {m₁ m₂ : MeasurableSpace Ω'}
    (hs : m₁ ≤ m₂) (ht : m₂ ≤ m₀) (f : Ω' → ℂ) :
    (∫ w, ‖ν[f | m₁] w‖ ∂ν) ≤ ∫ w, ‖ν[f | m₂] w‖ ∂ν := by
  calc
    _ = ∫ w, ‖ν[ν[f | m₂] | m₁] w‖ ∂ν := by
      apply integral_congr_ae
      filter_upwards [condExp_condExp_of_le (μ := ν) (f := f) hs ht] with w hw
      rw [hw]
    _ ≤ _ := integral_norm_condExp_le _

/-- The stopping event need not be independent of either count. -/
theorem stopped_counts [IsProbabilityMeasure μ] {E : Set Ω} (he : MeasurableSet E)
    {N J : Ω → ℕ} {ρ : ℝ} (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    (hc : ∀ w ∉ E, J w ≤ N w)
    (hn : Integrable (fun w => ρ ^ (2 * N w)) μ)
    (hj : Integrable (fun w => ρ ^ (2 * J w)) μ) :
    (∫ w, ρ ^ (2 * N w) ∂μ) ≤ μ.real E + ∫ w, ρ ^ (2 * J w) ∂μ := by
  have hi : Integrable (E.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator he
  rw [← integral_indicator_one he, ← integral_add hi hj]
  apply integral_mono hn (hi.add hj)
  intro w
  change ρ ^ (2 * N w) ≤ E.indicator (1 : Ω → ℝ) w + ρ ^ (2 * J w)
  by_cases hw : w ∈ E
  · rw [Set.indicator_of_mem hw]
    exact (pow_le_one₀ hr hu).trans (le_add_of_nonneg_right (pow_nonneg hr _))
  · rw [Set.indicator_of_notMem hw, zero_add]
    exact pow_le_pow_of_le_one hr hu (Nat.mul_le_mul_left 2 (hc w hw))

/-- The reverse sign for a strictly increasing tilt. -/
theorem stationary_loss [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hxy : IdentDistrib X Y μ μ) (hne : ∀ᵐ w ∂μ, X w ≠ Y w)
    {G f : ℝ → ℝ} (hd : ∀ t, HasDerivAt G (f t) t) (hf : StrictMono f)
    (hg : Integrable (G ∘ X) μ)
    (hi : Integrable (fun w => f (X w) * (Y w - X w)) μ) :
    (∫ w, f (X w) * (Y w - X w) ∂μ) < 0 := by
  have hf' : StrictAnti (fun t => -f t) := fun _ _ h => neg_lt_neg (hf h)
  have hi' : Integrable (fun w => -f (X w) * (Y w - X w)) μ := by
    simp only [neg_mul]
    exact hi.neg
  have h := stationary_gain (G := -G) hxy hne (fun t => (hd t).neg) hf' hg.neg hi'
  simpa only [neg_mul, integral_neg, neg_pos] using h

end Exploration

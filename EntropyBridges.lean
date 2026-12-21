module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
namespace EntropyBridges

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- On a set of positive measure, the successful levels must contribute an
unbounded integral if the deterministic weights are not summable. -/
theorem bounded_levels_null [IsFiniteMeasure μ]
    {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hd : ¬ Summable w)
    {X : ℕ → Ω → ℝ} (hx : ∀ n, Measurable (X n)) (hp : ∀ n x, 0 ≤ X n x)
    (hq : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in atTop, μ.real {x | X n x < c} ≤ δ)
    {E : Set Ω} (he : MeasurableSet E) {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ x ∈ E, ∀ s : Finset ℕ, ∑ i ∈ s, w i * X i x ≤ M) :
    μ E = 0 := by
  by_contra h
  have ha : 0 < μ.real E := lt_of_le_of_ne (by positivity)
    (fun a => h ((measureReal_eq_zero_iff).mp a.symm))
  obtain ⟨c, hc, hq'⟩ := hq (μ.real E / 2) (by positivity)
  obtain ⟨k, hk⟩ := eventually_atTop.1 hq'
  let S (i : ℕ) := E ∩ {x | c ≤ X (i+k) x}
  have hs (i : ℕ) : MeasurableSet (S i) :=
    he.inter (measurableSet_le measurable_const (hx _))
  have hl (i : ℕ) : μ.real E / 2 ≤ μ.real (S i) := by
    have sub : E ⊆ S i ∪ {x | X (i+k) x < c} := by
      intro x hxe
      rcases le_or_gt c (X (i+k) x) with hle | hlt
      · exact Or.inl ⟨hxe, hle⟩
      · exact Or.inr hlt
    have hh := (measureReal_mono (μ := μ) sub).trans (measureReal_union_le _ _)
    linarith [hk (i+k) (Nat.le_add_left k i)]
  let g (i : ℕ) := (S i).indicator (fun _ => w (i+k) * c)
  have gi (i : ℕ) : Integrable (g i) μ := (integrable_const _).indicator (hs i)
  apply hd
  apply (summable_nat_add_iff k).mp
  apply summable_of_sum_range_le (c := (μ.real Set.univ * M) / (μ.real E / 2 * c))
    (fun n => hw _)
  intro n
  let t := Finset.range n
  have hb' (x : Ω) : ∑ i ∈ t, g i x ≤ M := by
    by_cases hxE : x ∈ E
    · have inj : Function.Injective (fun i : ℕ => i+k) :=
        fun _ _ eq => Nat.add_right_cancel eq
      have b := hb x hxE (t.image (fun i => i+k))
      rw [Finset.sum_image inj.injOn] at b
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) b
      change g i x ≤ w (i+k) * X (i+k) x
      by_cases hi : x ∈ S i
      · simpa only [g, Set.indicator_of_mem hi] using
          mul_le_mul_of_nonneg_left hi.2 (hw (i+k))
      · simpa only [g, Set.indicator_of_notMem hi] using mul_nonneg (hw (i+k)) (hp (i+k) x)
    · have hne (i : ℕ) : x ∉ S i := fun h' => hxE h'.1
      simpa only [g, Set.indicator_of_notMem (hne _), Finset.sum_const_zero] using hm
  have b := integral_mono (integrable_finsetSum t (fun i _ => gi i))
    (integrable_const M) hb'
  rw [integral_finsetSum t (fun i _ => gi i), integral_const, smul_eq_mul] at b
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) b
  dsimp only [g]
  rw [integral_indicator_const _ (hs i), smul_eq_mul]
  exact (show w (i+k) * (μ.real E / 2 * c) = μ.real E / 2 * (w (i+k) * c)
    by ring).le.trans (mul_le_mul_of_nonneg_right (hl i) (mul_nonneg (hw _) hc.le))

/-- No independence of different levels is required. -/
theorem ae_divergent [IsFiniteMeasure μ]
    {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hd : ¬ Summable w)
    {X : ℕ → Ω → ℝ} (hx : ∀ n, Measurable (X n)) (hp : ∀ n x, 0 ≤ X n x)
    (hq : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in atTop, μ.real {x | X n x < c} ≤ δ) :
    ∀ᵐ x ∂μ, ¬ Summable (fun n => w n * X n x) := by
  let E (j : ℕ) := ⋂ s : Finset ℕ, {x | ∑ i ∈ s, w i * X i x ≤ (j : ℝ)}
  have he (j : ℕ) : MeasurableSet (E j) := by
    apply MeasurableSet.iInter
    intro s
    exact measurableSet_le (Finset.measurable_fun_sum s
      (fun i _ => measurable_const.mul (hx i))) measurable_const
  have hn (j : ℕ) : μ (E j) = 0 :=
    bounded_levels_null hw hd hx hp hq (he j) (M := j) (by positivity)
      (fun _ h _ => Set.mem_iInter.mp h _)
  rw [ae_iff]
  apply measure_mono_null _ (measure_iUnion_null hn)
  intro x hh
  have ht : Summable (fun n => w n * X n x) := not_not.mp hh
  obtain ⟨j, hj⟩ := exists_nat_gt (∑' n, w n * X n x)
  exact Set.mem_iUnion.mpr ⟨j, Set.mem_iInter.mpr fun s =>
    (ht.sum_le_tsum s (fun n _ => mul_nonneg (hw n) (hp n x))).trans hj.le⟩

/-- The complementary upper bound can be checked on a countable cover of
almost all outcomes. The majorant may depend on the covering event. -/
theorem ae_finite_on_cover
    {Y : ℕ → Ω → ℝ≥0∞} (hy : ∀ n, Measurable (Y n))
    {A : ℕ → Set Ω} (ha : ∀ j, MeasurableSet (A j)) (hc : ∀ᵐ x ∂μ, ∃ j, x ∈ A j)
    (hb : ∀ j, (∑' n, ∫⁻ x in A j, Y n x ∂μ) ≠ ∞) :
    ∀ᵐ x ∂μ, (∑' n, Y n x) < ∞ := by
  have hj (j : ℕ) : ∀ᵐ x ∂μ, (∑' n, (A j).indicator (Y n) x) < ∞ := by
    have hs (n : ℕ) : Measurable ((A j).indicator (Y n)) := (hy n).indicator (ha j)
    apply ae_lt_top (Measurable.tsum hs)
    rw [lintegral_tsum (fun i => (hs i).aemeasurable)]
    simpa only [lintegral_indicator (ha j)] using hb j
  filter_upwards [hc, ae_all_iff.mpr hj] with x hmem hall
  obtain ⟨j, hx⟩ := hmem
  simpa only [Set.indicator_of_mem hx] using hall j

/-- A two-sided estimate at a moving point. G is the log moment in the
comparison model, and a constant shift in G cancels from both increments. -/
theorem slope_stability {F G : ℝ → ℝ} {S : Set ℝ} {t h e a b : ℝ}
    (hf : ConvexOn ℝ S F) (hd : DifferentiableAt ℝ F t) (hh : 0 < h)
    (hl : t-h ∈ S) (ht : t ∈ S) (hr : t+h ∈ S)
    (em : |F (t-h) - G (t-h)| ≤ e) (ec : |F t - G t| ≤ e)
    (ep : |F (t+h) - G (t+h)| ≤ e)
    (lo : (a-b)*h ≤ G t - G (t-h)) (hi : G (t+h) - G t ≤ (a+b)*h) :
    |deriv F t - a| ≤ b + 2*e/h := by
  have left := hf.slope_le_deriv hl ht (by linarith) hd
  have right := hf.deriv_le_slope ht hr (by linarith) hd
  rw [slope_def_field, show t - (t - h) = h by ring, div_le_iff₀ hh] at left
  rw [slope_def_field, show t + h - t = h by ring, le_div_iff₀ hh] at right
  have em' := abs_le.mp em
  have ec' := abs_le.mp ec
  have ep' := abs_le.mp ep
  rw [abs_le]
  constructor
  · rw [neg_add, ← sub_eq_add_neg, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hh]
    linarith
  · rw [← sub_le_iff_le_add', le_div_iff₀ hh]
    linarith

/-- Pointwise comparison behind the bound on dependence in C+. -/
theorem product_envelope {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)/2 ≤ 2 * ((1+x)/2 * ((1+y)/2)) := by
  nlinarith [mul_nonneg hx hy]

/-- If Q is a reference density and P ≤ C Q, positive relative entropy
is bounded by a constant times the positive part of the density error. -/
theorem kl_control {p q c : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : p ≤ c*q) :
    p * Real.log (p/q) ≤ c * |p-q| := by
  calc
    _ ≤ p * (p/q - 1) := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hp hq)) hp.le
    _ = (p/q) * (p-q) := by rw [mul_sub, mul_sub, div_mul_cancel₀ _ hq.ne']; ring
    _ ≤ (p/q) * |p-q| := mul_le_mul_of_nonneg_left (le_abs_self _) (div_pos hp hq).le
    _ ≤ c * |p-q| := mul_le_mul_of_nonneg_right ((div_le_iff₀ hq).mpr hc) (abs_nonneg _)

/-- The finite part of the logarithmic derivative. The pole has residue
c in the notation of the manuscript (the sum over both vertices). -/
theorem mean_remainder {c b d e : ℝ} (he : e ≠ 0) (hc : c + e*b ≠ 0) :
    (c/e^2+d)/(c/e+b) - 1/e = (e*d-b)/(c+e*b) := by
  have h : c/e + b = (c+e*b)/e := by
    rw [add_div, mul_div_cancel_left₀ _ he]
  rw [h, div_div_eq_mul_div]
  apply (sub_eq_iff_eq_add).2
  rw [add_comm _ (1/e)]
  field_simp
  ring

/-- Conversion between the finite parts of the total and marginal costs. -/
theorem marginal_cost_limit {K D I R : ℕ → ℝ} {c : ℝ}
    (hchain : ∀ n, K n = 2 * D n + I n)
    (hk : Tendsto (fun n => K n - R n) atTop (𝓝 c))
    (hi : Tendsto I atTop (𝓝 (Real.log 2))) :
    Tendsto (fun n => D n - R n / 2) atTop (𝓝 ((c - Real.log 2) / 2)) := by
  have h := (hk.sub hi).div_const 2
  apply h.congr'
  filter_upwards with n
  rw [hchain]
  ring

/-- A metric triangle inequality integrated against the third point
gives k ≤ a+b. This bounds the joint to marginal density ratio. -/
theorem distance_ratio {k a b Z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : 0 < Z) (h : k ≤ a+b) :
    Z*k/(a*b) ≤ Z/a + Z/b := by
  have hh := mul_le_mul_of_nonneg_left h hz.le
  field_simp
  linarith

/-- The supporting line of log at 2. -/
theorem log_tangent_two {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ x / 2 + (Real.log 2 - 1) := by
  have b := Real.log_le_sub_one_of_pos (half_pos hx)
  rw [Real.log_div hx.ne' (by norm_num)] at b
  linarith

/-- Expectation under the pair probability. The two reciprocal degree
terms have unit expectation. The likelihood ratio must be positive here
only almost everywhere under this probability. -/
theorem one_bit_bound [IsProbabilityMeasure μ] {f a b : Ω → ℝ}
    (hf : Integrable (fun x => Real.log (f x)) μ)
    (ha : Integrable a μ) (hb : Integrable b μ)
    (ma : ∫ x, a x ∂μ = 1) (mb : ∫ x, b x ∂μ = 1)
    (hp : ∀ᵐ x ∂μ, 0 < f x) (h : ∀ᵐ x ∂μ, f x ≤ a x + b x) :
    ∫ x, Real.log (f x) ∂μ ≤ Real.log 2 := by
  have hab : Integrable (fun x => a x + b x) μ := ha.add hb
  have hi := (hab.div_const 2).add (integrable_const (μ := μ) (Real.log 2 - 1))
  have hr : ∀ᵐ x ∂μ, Real.log (f x) ≤
      (a x + b x) / 2 + (Real.log 2 - 1) := by
    filter_upwards [hp, h] with x hx he
    exact (log_tangent_two hx).trans (by linarith)
  have hm := integral_mono_ae hf hi hr
  change (∫ x, Real.log (f x) ∂μ) ≤
    ∫ x, (a x + b x) / 2 + (Real.log 2 - 1) ∂μ at hm
  rw [integral_add (hab.div_const 2) (integrable_const _),
      integral_div, integral_add ha hb, ma, mb, integral_const] at hm
  simp only [probReal_univ, one_smul] at hm
  linarith

end EntropyBridges

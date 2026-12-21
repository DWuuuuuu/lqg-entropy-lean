module

public import EntropyBridges
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! The distance-weighted pair of Part III. The base probability need not
be diffuse. Work with an explicitly measurable kernel on the product. -/

open MeasureTheory Real Filter
open scoped ENNReal

noncomputable section
namespace DistancePair

variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]
  {k : X × X → ℝ}

/-- A finite symmetric nonnegative kernel obeying the triangle inequality.
Zero away from the diagonal is allowed here. -/
structure Kernel (k : X × X → ℝ) : Prop where
  meas : Measurable k
  nn : ∀ x y, 0 ≤ k (x,y)
  symm : ∀ x y, k (x,y) = k (y,x)
  tri : ∀ x y z, k (x,y) ≤ k (x,z) + k (z,y)

def degree (m : Measure X) (k : X × X → ℝ) (x : X) := ∫ y, k (x,y) ∂m

def mean (m : Measure X) (k : X × X → ℝ) := ∫ z, k z ∂m.prod m

def pair (m : Measure X) (k : X × X → ℝ) : Measure (X × X) :=
  (m.prod m).withDensity (fun z => ENNReal.ofReal (k z / mean m k))

def ratio (m : Measure X) (k : X × X → ℝ) (z : X × X) :=
  mean m k * k z / (degree m k z.1 * degree m k z.2)

theorem degree_measurable (m : Measure X) [IsProbabilityMeasure m]
    (h : Kernel k) : Measurable (degree m k) := by
  have he : StronglyMeasurable (Function.uncurry (fun x y => k (x,y))) :=
    h.meas.stronglyMeasurable
  exact (he.integral_prod_right (ν := m)).measurable

theorem section_integrable (h : Kernel k) (hz : 0 < mean m k) (x : X) :
    Integrable (fun y => k (x,y)) m := by
  have hi : Integrable k (m.prod m) := Integrable.of_integral_ne_zero hz.ne'
  obtain ⟨z, hzi⟩ := hi.prod_right_ae.exists
  apply ((integrable_const (μ := m) (k (x,z))).add hzi).mono'
    (h.meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact Eventually.of_forall fun y => by
    change ‖k (x,y)‖ ≤ k (x,z) + k (z,y)
    rw [Real.norm_eq_abs, abs_of_nonneg (h.nn x y)]
    exact h.tri x y z

theorem triangle_average (h : Kernel k) (hz : 0 < mean m k) (x y : X) :
    k (x,y) ≤ degree m k x + degree m k y := by
  have hi := section_integrable h hz
  have ht : (fun _ : X => k (x,y)) ≤ (fun z => k (x,z) + k (y,z)) := by
    intro z
    dsimp only
    rw [h.symm y z]
    exact h.tri x y z
  have hh := integral_mono (integrable_const _) ((hi x).add (hi y)) ht
  simp only [Pi.add_apply] at hh
  rw [integral_add (hi x) (hi y)] at hh
  simpa [degree] using hh

theorem degree_positive (h : Kernel k) (hz : 0 < mean m k) (x : X) :
    0 < degree m k x := by
  have hi : Integrable k (m.prod m) := Integrable.of_integral_ne_zero hz.ne'
  have hd : Integrable (degree m k) m := hi.integral_prod_left
  have ht : degree m k ≤ (fun y => k (x,y) + degree m k x) := by
    intro y
    unfold degree
    have hh := integral_mono (section_integrable h hz y)
      ((integrable_const (k (x,y))).add (section_integrable h hz x))
      (show (fun z => k (y,z)) ≤ (fun z => k (x,y) + k (x,z)) from
        fun z => by rw [h.symm x y]; exact h.tri y z x)
    simp only [Pi.add_apply] at hh
    rw [integral_add (integrable_const _) (section_integrable h hz x)] at hh
    simpa using hh
  have hh := integral_mono hd ((section_integrable h hz x).add (integrable_const _)) ht
  simp only [Pi.add_apply] at hh
  rw [integral_add (section_integrable h hz x) (integrable_const _)] at hh
  have he : (∫ y, degree m k y ∂m) = mean m k := (integral_prod k hi).symm
  rw [he] at hh
  simp only [integral_const, probReal_univ, one_smul] at hh
  change mean m k ≤ degree m k x + degree m k x at hh
  linarith

omit [IsProbabilityMeasure m] in
theorem pair_probability (h : Kernel k) (hz : 0 < mean m k) :
    IsProbabilityMeasure (pair m k) := by
  have hi : Integrable k (m.prod m) := Integrable.of_integral_ne_zero hz.ne'
  rw [isProbabilityMeasure_iff, pair, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (Eventually.of_forall fun z => div_nonneg (h.nn z.1 z.2) hz.le), integral_div]
  change ENNReal.ofReal (mean m k / mean m k) = 1
  rw [div_self hz.ne', ENNReal.ofReal_one]

omit [IsProbabilityMeasure m] in
theorem weighted_integral (h : Kernel k) (hz : 0 < mean m k) (f : X × X → ℝ) :
    (∫ z, f z ∂pair m k) = ∫ z, k z / mean m k * f z ∂m.prod m := by
  rw [pair, integral_withDensity_eq_integral_toReal_smul
    (h.meas.div_const _).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    have hn : 0 ≤ k z := h.nn z.1 z.2
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg hn hz.le), smul_eq_mul]

/-- A normalized row of the kernel has integral one even for atoms. -/
theorem row_integral (h : Kernel k) (hz : 0 < mean m k) :
    (∫ z, k z / degree m k z.1 ∂m.prod m) = 1 := by
  have hp := degree_positive h hz
  have he (x : X) : (∫ y, k (x,y) / degree m k x ∂m) = 1 := by
    rw [integral_div]
    exact div_self (hp x).ne'
  have hi : Integrable (fun z => k z / degree m k z.1) (m.prod m) := by
    have hm : Measurable (fun z : X × X => k z / degree m k z.1) :=
      h.meas.div ((degree_measurable m h).comp measurable_fst)
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall (fun x => (section_integrable h hz x).div_const (degree m k x)), ?_⟩
    have hn (x y : X) : ‖k (x,y) / degree m k x‖ = k (x,y) / degree m k x :=
      (Real.norm_eq_abs _).trans (abs_of_nonneg (div_nonneg (h.nn x y) (hp x).le))
    simp only [hn, he]
    exact integrable_const _
  rw [integral_prod _ hi]
  simp [he]

/-- The two expectations in the log tangent bound follow from the pair law. -/
theorem reciprocal_means (h : Kernel k) (hz : 0 < mean m k) :
    (∫ z, mean m k / degree m k z.1 ∂pair m k) = 1 ∧
    (∫ z, mean m k / degree m k z.2 ∂pair m k) = 1 := by
  rw [weighted_integral h hz, weighted_integral h hz]
  constructor
  · refine Eq.trans ?_ (row_integral h hz)
    apply integral_congr_ae
    filter_upwards with z
    rw [div_mul_div_cancel₀ hz.ne']
  · refine Eq.trans ?_ ((integral_prod_swap (μ := m) (ν := m)
      (fun z => k z / degree m k z.1)).trans (row_integral h hz))
    apply integral_congr_ae
    filter_upwards with z
    rw [div_mul_div_cancel₀ hz.ne']
    exact congrArg (fun t => t / degree m k z.2) (h.symm z.1 z.2)

/-- The diagonal, and any other points with zero kernel, are pair-null. -/
theorem pair_positive (h : Kernel k) (hz : 0 < mean m k) :
    ∀ᵐ z ∂pair m k, 0 < ratio m k z := by
  rw [pair, ae_withDensity_iff (h.meas.div_const _).ennreal_ofReal]
  filter_upwards with z hn
  have hp := degree_positive h hz
  have hk : 0 < k z := by
    by_contra! ht
    exact hn (ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg ht hz.le))
  exact div_pos (mul_pos hz hk) (mul_pos (hp _) (hp _))

/-- Integrability of the reciprocal likelihood uses its cancellation with
the sampling density. No lower distance estimate is needed. -/
theorem inverse_integrable (h : Kernel k) (hz : 0 < mean m k) :
    Integrable (fun z => (ratio m k z)⁻¹) (pair m k) := by
  have hD := degree_measurable m h
  have hi : Integrable k (m.prod m) := Integrable.of_integral_ne_zero hz.ne'
  have hd : Integrable (degree m k) m := hi.integral_prod_left
  have hp := degree_positive h hz
  have hr : Measurable (ratio m k) :=
    (measurable_const.mul h.meas).div
      ((hD.comp measurable_fst).mul (hD.comp measurable_snd))
  rw [pair, integrable_withDensity_iff (h.meas.div_const _).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply ((hd.mul_prod hd).div_const (mean m k ^ 2)).mono'
    (hr.inv.mul (h.meas.div_const _).ennreal_ofReal.ennreal_toReal).aestronglyMeasurable
  filter_upwards with z
  have hn : 0 ≤ k z := h.nn z.1 z.2
  have h1 := hp z.1
  have h2 := hp z.2
  change ‖(ratio m k z)⁻¹ * (ENNReal.ofReal (k z / mean m k)).toReal‖ ≤
    degree m k z.1 * degree m k z.2 / mean m k ^ 2
  rw [Real.norm_eq_abs, ENNReal.toReal_ofReal (div_nonneg hn hz.le), ratio]
  rw [abs_of_nonneg (by positivity)]
  rcases hn.eq_or_lt with hk | hk
  · rw [← hk, zero_div, mul_zero]
    positivity
  · apply le_of_eq
    field_simp

/-- The explicit expected log likelihood against the product of the two
degree-biased marginals is bounded by one bit. -/
theorem distance_bound (h : Kernel k) (hz : 0 < mean m k) :
    (∫ z, log (ratio m k z) ∂pair m k) ≤ log 2 := by
  have := pair_probability h hz
  obtain ⟨ma, mb⟩ := reciprocal_means h hz
  have ha := Integrable.of_integral_ne_zero (ma.trans_ne one_ne_zero)
  have hb := Integrable.of_integral_ne_zero (mb.trans_ne one_ne_zero)
  have hp := degree_positive h hz
  have hd (z : X × X) : ratio m k z ≤
      mean m k / degree m k z.1 + mean m k / degree m k z.2 :=
    EntropyBridges.distance_ratio (hp _) (hp _) hz (triangle_average h hz z.1 z.2)
  have hh := pair_positive h hz
  apply EntropyBridges.one_bit_bound _ ha hb ma mb hh (Eventually.of_forall hd)
  have hD := degree_measurable m h
  have hr : Measurable (ratio m k) :=
    (measurable_const.mul h.meas).div
      ((hD.comp measurable_fst).mul (hD.comp measurable_snd))
  apply ((ha.add hb).add (inverse_integrable h hz)).mono' hr.log.aestronglyMeasurable
  filter_upwards [hh] with z hz'
  change ‖log (ratio m k z)‖ ≤
    mean m k / degree m k z.1 + mean m k / degree m k z.2 + (ratio m k z)⁻¹
  have hi := inv_pos.mpr hz'
  have hm := log_le_sub_one_of_pos hi
  rw [Real.log_inv] at hm
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hd z, log_le_sub_one_of_pos hz']

/-- The deterministic obstruction in the equality argument. Two
simultaneous equality orientations force the opposite edge to vanish. -/
theorem triangle_equality_obstruction {a b c : ℝ} (hab : a = b + c)
    (hbc : b = a + c) : c = 0 := by
  linarith

/-- Equality in the information bound forces the averaged triangle
inequality to be sharp for almost every positive pair. -/
theorem equality_saturates (h : Kernel k) (hz : 0 < mean m k)
    (he : (∫ z, log (ratio m k z) ∂pair m k) = log 2) :
    ∀ᵐ z ∂m.prod m, 0 < k z → k z = degree m k z.1 + degree m k z.2 := by
  have := pair_probability h hz
  let a (z : X × X) := mean m k / degree m k z.1
  let b (z : X × X) := mean m k / degree m k z.2
  let G (z : X × X) := (a z + b z) / 2 + (log 2 - 1) - log (ratio m k z)
  obtain ⟨ma, mb⟩ := reciprocal_means h hz
  have ha : Integrable a (pair m k) := Integrable.of_integral_ne_zero (ma.trans_ne one_ne_zero)
  have hb : Integrable b (pair m k) := Integrable.of_integral_ne_zero (mb.trans_ne one_ne_zero)
  have hi := Integrable.of_integral_ne_zero (he.trans_ne (log_pos (by norm_num)).ne')
  have hab : Integrable (fun z => a z + b z) (pair m k) := ha.add hb
  have hc : Integrable (fun z => (a z + b z) / 2 + (log 2 - 1)) (pair m k) :=
    (hab.div_const 2).add (integrable_const _)
  have hp := degree_positive h hz
  have hd (z : X × X) : ratio m k z ≤ a z + b z :=
    EntropyBridges.distance_ratio (hp _) (hp _) hz (triangle_average h hz z.1 z.2)
  have hn : 0 ≤ᵐ[pair m k] G := by
    filter_upwards [pair_positive h hz] with z hh
    change 0 ≤ (a z + b z) / 2 + (log 2 - 1) - log (ratio m k z)
    linarith [EntropyBridges.log_tangent_two hh, hd z]
  have hI : ∫ z, G z ∂pair m k = 0 := by
    unfold G
    rw [integral_sub hc hi, integral_add (hab.div_const 2) (integrable_const _),
      integral_div, integral_add ha hb, he]
    change ((∫ z, mean m k / degree m k z.1 ∂pair m k) +
      (∫ z, mean m k / degree m k z.2 ∂pair m k)) / 2 + _ - _ = 0
    rw [ma, mb]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have hG := (integral_eq_zero_iff_of_nonneg_ae hn (show Integrable G (pair m k)
    from hc.sub hi)).mp hI
  have hsat : ∀ᵐ z ∂pair m k, k z = degree m k z.1 + degree m k z.2 := by
    filter_upwards [hG, pair_positive h hz] with z hg hh
    change (a z + b z) / 2 + (log 2 - 1) - log (ratio m k z) = 0 at hg
    have ht : ratio m k z = a z + b z := by
      linarith [EntropyBridges.log_tangent_two hh, hd z]
    have h1 := hp z.1
    have h2 := hp z.2
    unfold a b ratio at ht
    field_simp at ht
    linarith
  rw [pair, ae_withDensity_iff (h.meas.div_const _).ennreal_ofReal] at hsat
  filter_upwards [hsat] with z ht
  exact fun hk => ht (ENNReal.ofReal_pos.mpr (div_pos hk hz)).ne'

theorem supported_on_two (h : Kernel k) (hz : 0 < mean m k)
    (diag : ∀ x, k (x,x) = 0) (sep : ∀ x y, x ≠ y → 0 < k (x,y))
    (he : (∫ z, log (ratio m k z) ∂pair m k) = log 2) :
    ∃ x y : X, x ≠ y ∧ ∀ᵐ z ∂m, z = x ∨ z = y := by
  have hp := degree_positive h hz
  have hg := Measure.ae_ae_of_ae_prod (equality_saturates h hz he)
  obtain ⟨x, hx⟩ := hg.exists
  have hex : ∃ y, x ≠ y ∧
      (0 < k (x,y) → k (x,y) = degree m k x + degree m k y) ∧
      (∀ᵐ z ∂m, 0 < k (y,z) → k (y,z) = degree m k y + degree m k z) := by
    by_contra hn
    have hall : ∀ᵐ y ∂m, x = y := by
      filter_upwards [hx, hg] with y hy hy'
      exact Classical.byContradiction fun hxy => hn ⟨y, hxy, hy, hy'⟩
    have hx0 : ∀ᵐ y ∂m, k (x,y) = 0 := by
      filter_upwards [hall] with y hy
      rw [← hy]
      exact diag x
    have : degree m k x = 0 := by
      unfold degree
      simpa using integral_congr_ae (f := fun y => k (x,y)) (g := fun _ => 0) hx0
    exact (hp x).ne' this
  obtain ⟨y, hxy, hh, hy⟩ := hex
  have hk := hh (sep x y hxy)
  have hi : Integrable (fun z => k (x,z) + k (y,z)) m :=
    (section_integrable h hz x).add (section_integrable h hz y)
  have hn : 0 ≤ᵐ[m] fun z => k (x,z) + k (y,z) - k (x,y) := by
    filter_upwards with z
    exact sub_nonneg.mpr (by rw [h.symm y z]; exact h.tri x y z)
  have heq : (∫ z, k (x,z) + k (y,z) - k (x,y) ∂m) = 0 := by
    rw [integral_sub hi (integrable_const _),
        integral_add (section_integrable h hz x) (section_integrable h hz y)]
    simp only [integral_const, probReal_univ, one_smul]
    exact sub_eq_zero.mpr hk.symm
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hn (hi.sub (integrable_const _))).mp heq
  refine ⟨x, y, hxy, ?_⟩
  filter_upwards [hx, hy, hzero] with z h1 h2 h3
  by_contra! hne
  have he1 : k (x,z) = degree m k x + degree m k z := h1 (sep x z (Ne.symm hne.1))
  have he2 : k (y,z) = degree m k y + degree m k z := h2 (sep y z (Ne.symm hne.2))
  change k (x,z) + k (y,z) - k (x,y) = 0 at h3
  linarith [hp z]

/-- For a genuine distance the expected log ratio reaches one bit exactly
on a two-point support. Positive mean excludes a single atom. -/
theorem distance_eq_iff_two (h : Kernel k) (hz : 0 < mean m k)
    (diag : ∀ x, k (x,x) = 0) (sep : ∀ x y, x ≠ y → 0 < k (x,y)) :
    (∫ z, log (ratio m k z) ∂pair m k) = log 2 ↔
      ∃ x y : X, x ≠ y ∧ ∀ᵐ z ∂m, z = x ∨ z = y := by
  refine ⟨supported_on_two h hz diag sep, ?_⟩
  rintro ⟨x, y, _, hs⟩
  have := pair_probability h hz
  have hi : Integrable k (m.prod m) := Integrable.of_integral_ne_zero hz.ne'
  have hd : Integrable (degree m k) m := hi.integral_prod_left
  have hp := degree_positive h hz
  have he : mean m k * k (x,y) = 2 * (degree m k x * degree m k y) := by
    have hh : (fun z => degree m k z * k (x,y)) =ᵐ[m]
        (fun z => k (x,z) * degree m k y + k (y,z) * degree m k x) := by
      filter_upwards [hs] with z hzz
      rcases hzz with rfl | rfl
      · simp only [diag, zero_mul, zero_add, h.symm y z]
        ring
      · simp only [diag, zero_mul, add_zero]
        ring
    have hi' := integral_congr_ae hh
    rw [integral_add ((section_integrable h hz x).mul_const _)
      ((section_integrable h hz y).mul_const _), integral_mul_const, integral_mul_const,
      integral_mul_const] at hi'
    have hz' : (∫ z, degree m k z ∂m) = mean m k := (integral_prod k hi).symm
    rw [hz'] at hi'
    change mean m k * k (x,y) =
      degree m k x * degree m k y + degree m k y * degree m k x at hi'
    linarith
  have ha : ∀ᵐ z ∂m.prod m, z.1 = x ∨ z.1 = y := Measure.quasiMeasurePreserving_fst.ae hs
  have hb : ∀ᵐ z ∂m.prod m, z.2 = x ∨ z.2 = y := Measure.quasiMeasurePreserving_snd.ae hs
  have hall : ∀ᵐ z ∂pair m k, ratio m k z = 2 := by
    rw [pair, ae_withDensity_iff (h.meas.div_const _).ennreal_ofReal]
    filter_upwards [ha, hb] with z h1 h2
    rcases z with ⟨a, b⟩
    change a = x ∨ a = y at h1
    change b = x ∨ b = y at h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · simp [diag]
    · exact fun _ => (div_eq_iff (mul_pos (hp _) (hp _)).ne').mpr he
    · intro _
      apply (div_eq_iff (mul_pos (hp _) (hp _)).ne').mpr
      rw [h.symm, mul_comm (degree m k a)]
      exact he
    · simp [diag]
  calc
    _ = ∫ _ : X × X, log 2 ∂pair m k := integral_congr_ae (hall.mono fun z hz' =>
      congrArg Real.log hz')
    _ = _ := by simp

end DistancePair

module

public import SurfaceEntropy
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-! Parts IV and V. No field or CLE law is assumed by the calculus lemmas.
The projected limit takes the cut and moment estimates as hypotheses. -/

open MeasureTheory Filter Topology Real
open scoped ENNReal

noncomputable section
namespace DiskReview

/-- The change from the length exponent s to the area exponent q gives
the factor two and the negative sign on the derivative of the transform. -/
theorem radius_slope {a : ℝ} (h : cos a ≠ 0) :
    HasDerivAt (fun q : ℝ => cos a / cos (a - π * (2 * q)))
      (-(2 * π * tan a)) 1 := by
  have h1 := ((hasDerivAt_id' (1 : ℝ)).const_mul 2).const_mul π
  have h2 := ((hasDerivAt_const (1 : ℝ) a).sub h1).cos
  have hn : cos (a - π * (2 * 1)) ≠ 0 := by
    rw [mul_one, mul_comm π, cos_sub_two_pi]
    exact h
  have h3 := (hasDerivAt_const (1 : ℝ) (cos a)).div h2 hn
  apply h3.congr_deriv
  simp only [Pi.sub_apply, mul_one, mul_comm π 2, cos_sub_two_pi, sin_sub_two_pi, tan_eq_sin_div_cos]
  field_simp
  ring

/-- On a line in parameter space a simple zero is isolated. The set of
simple zeros is countable even if other zeros accumulate. -/
theorem simple_zeros_countable (f : ℝ → ℝ) :
    {x | f x = 0 ∧ ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt f d x}.Countable := by
  apply IsLindelof.countable_of_isDiscrete IsLindelof.of_coe
  rw [isDiscrete_iff_nhdsNE]
  rintro x ⟨_, d, hn, hd⟩
  rw [inf_principal_eq_bot]
  have ht : ∀ᶠ y in 𝓝[≠] x, f y ≠ 0 := hd.eventually_ne hn
  exact ht.mono fun _ hy hbad => hy hbad.1

/-- Along the f direction the g tests are unchanged. Here Z and M are
the two f tests and e and b are the corresponding square tests. -/
theorem minor_derivative {M Z : ℝ → ℝ} {x γ b e : ℝ} (c k : ℝ)
    (hm : HasDerivAt M (γ * b) x) (hz : HasDerivAt Z (γ * (e + b)) x) :
    HasDerivAt (fun t => Z t * c - M t * k) (γ * ((e * c - b * k) + b * c)) x := by
  apply ((hz.mul_const c).sub (hm.mul_const k)).congr_deriv
  ring

/-- Rank failure has zero product measure. The first coordinate can
encode the other two shift parameters or any sigma-finite slices. -/
theorem rank_failure_null {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (U V : Y × ℝ → ℝ) (hU : Measurable U) (hV : Measurable V)
    (h : ∀ y t, V (y,t) = 0 → ∃ d : ℝ, 0 < d ∧
      HasDerivAt (fun s => U (y,s)) d t) :
    ∀ᵐ z ∂ν.prod (volume : Measure ℝ), ¬ (U z = 0 ∧ V z = 0) := by
  have hs : MeasurableSet {z | ¬ (U z = 0 ∧ V z = 0)} :=
    ((measurableSet_eq_fun hU measurable_const).inter
      (measurableSet_eq_fun hV measurable_const)).compl
  rw [Measure.ae_prod_iff_ae_ae hs]
  refine Eventually.of_forall fun y => ?_
  have hh := (simple_zeros_countable (fun s => U (y,s))).measure_zero volume
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hh] with t ht
  rintro ⟨hu, hv⟩
  obtain ⟨d, hd, hd'⟩ := h y t hv
  exact ht ⟨hu, d, hd.ne', hd'⟩

/-- Full rank off a product-null set under the exact derivative identities
of the bump tests. The fixed g row may vary across different slices. -/
theorem bump_rank {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (M Z B E : Y × ℝ → ℝ) (c k : Y → ℝ) {γ : ℝ} (hg : 0 < γ)
    (hM : Measurable M) (hZ : Measurable Z) (hB : Measurable B)
    (hE : Measurable E) (hc : Measurable c) (hk : Measurable k)
    (hb : ∀ z, 0 < B z) (hp : ∀ y, 0 < c y)
    (dm : ∀ y t, HasDerivAt (fun s => M (y,s)) (γ * B (y,t)) t)
    (dz : ∀ y t, HasDerivAt (fun s => Z (y,s)) (γ * (E (y,t) + B (y,t))) t) :
    ∀ᵐ z ∂ν.prod (volume : Measure ℝ),
      ¬ (Z z * c z.1 - M z * k z.1 = 0 ∧ E z * c z.1 - B z * k z.1 = 0) := by
  apply rank_failure_null ν (fun z => Z z * c z.1 - M z * k z.1)
    (fun z => E z * c z.1 - B z * k z.1)
    ((hZ.mul (hc.comp measurable_fst)).sub (hM.mul (hk.comp measurable_fst)))
    ((hE.mul (hc.comp measurable_fst)).sub (hB.mul (hk.comp measurable_fst)))
  intro y t hv
  refine ⟨_, ?_, minor_derivative (c y) (k y) (dm y t) (dz y t)⟩
  change E (y,t) * c y - B (y,t) * k y = 0 at hv
  rw [hv, zero_add]
  exact mul_pos hg (mul_pos (hb _) (hp _))

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : MeasurableSpace Ω}

/-- Conditional projection of the centered cut identity. X is the
observed entropy minus its linear growth, R the centered radius loss. -/
theorem cut_projection (hm : m ≤ m₀) {X T R D : Ω → ℝ}
    (hT : StronglyMeasurable[m] T) (ht : Integrable T μ) (hr : Integrable R μ)
    (hd : Integrable D μ) (h : X =ᵐ[μ] T + R - D)
    (hc : μ[R | m] =ᵐ[μ] 0) :
    μ[X | m] - T =ᵐ[μ] -μ[D | m] := by
  have hh := (condExp_congr_ae (m := m) h).trans (condExp_sub (ht.add hr) hd m)
  have hh' := condExp_add ht hr m
  rw [condExp_of_stronglyMeasurable hm hT ht] at hh'
  filter_upwards [hh, hh', hc] with x h1 h2 h3
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at *
  linarith

omit [IsProbabilityMeasure μ] in
/-- This is the division by the random total area in the proof of the
disk limit. The factors need no independence. -/
theorem division_bound {p q : ℝ} (hpq : p.HolderConjugate q)
    {Y I : Ω → ℝ} (hy : MemLp Y (ENNReal.ofReal p) μ) (hi : MemLp I (ENNReal.ofReal q) μ) :
    (∫ x, |Y x * I x| ∂μ) ≤
    (∫ x, |Y x| ^ p ∂μ) ^ (1 / p) * (∫ x, |I x| ^ q ∂μ) ^ (1 / q) := by
  simp_rw [abs_mul]
  exact integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ => abs_nonneg _) hy.abs hi.abs

/-- Full last step of the disk theorem. The rate is derived after
projection from a p-moment of the unnormalized remainder and a dual
moment of the reciprocal area. X is the already detrended observation. -/
theorem projected_reconstruction (hm : m ≤ m₀) {X R Y : ℕ → Ω → ℝ} {T I : Ω → ℝ}
    {C r p q : ℝ} (hpq : p.HolderConjugate q) (hp : 0 < p) (hC : 0 ≤ C)
    (hr : 0 ≤ r) (hr1 : r < 1)
    (hT : StronglyMeasurable[m] T) (ht : Integrable T μ)
    (hi : MemLp I (ENNReal.ofReal q) μ) (hy : ∀ n, MemLp (Y n) (ENNReal.ofReal p) μ)
    (hd : ∀ n, Integrable (Y n * I) μ) (hu : ∀ n, Integrable (R n) μ)
    (hc : ∀ n, μ[R n | m] =ᵐ[μ] 0)
    (hcut : ∀ n, X n =ᵐ[μ] T + R n - Y n * I)
    (hb : ∀ n, (∫ x, |Y n x| ^ p ∂μ) ≤ C * r ^ n) :
    Tendsto (fun n => ∫ x, |μ[X n | m] x - T x| ∂μ) atTop (𝓝 0) ∧
    ∀ᵐ x ∂μ, Tendsto (fun n => μ[X n | m] x) atTop (𝓝 (T x)) := by
  have hh (n : ℕ) := cut_projection (m₀ := m₀) (μ := μ) hm hT ht (hu n) (hd n) (hcut n) (hc n)
  have hm' (n : ℕ) : Measurable[m₀] (fun x => μ[X n | m] x - T x) :=
    (((stronglyMeasurable_condExp (μ := μ) (f := X n)).mono hm).measurable.sub (hT.mono hm).measurable)
  have hi' (n : ℕ) : Integrable (fun x => μ[X n | m] x - T x) μ :=
    integrable_condExp.sub ht
  let D := (∫ x, |I x| ^ q ∂μ) ^ (1 / q)
  have hd' : 0 ≤ D := Real.rpow_nonneg
    (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _
  refine @SurfaceEntropy.geometric_remainder Ω m₀ μ (T := T) (X := fun n => μ[X n | m])
    (C := C ^ (1 / p) * D) hm' hi' (r := r ^ (1 / p))
    (Real.rpow_nonneg hr _) (Real.rpow_lt_one hr hr1 (by positivity)) ?_
  intro n
  calc
    _ = ∫ x, |μ[Y n * I | m] x| ∂μ := by
      apply integral_congr_ae
      filter_upwards [hh n] with x hx
      change μ[X n | m] x - T x = - μ[Y n * I | m] x at hx
      rw [hx, abs_neg]
    _ ≤ ∫ x, |(Y n * I) x| ∂μ := integral_abs_condExp_le _
    _ ≤ (∫ x, |Y n x| ^ p ∂μ) ^ (1 / p) * D := division_bound (m₀ := m₀) (μ := μ) hpq (hy n) hi
    _ ≤ (C * r ^ n) ^ (1 / p) * D :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
        (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) (hb n)
        (by positivity)) hd'
    _ = _ := by
      rw [Real.mul_rpow hC (pow_nonneg hr _), ← Real.rpow_natCast_mul hr,
        mul_comm (n : ℝ), Real.rpow_mul_natCast hr]
      ring


/-- The retained perimeters at level j give squared-frequency mass at least
exp (j/8). The exceptional set estimate is a separate probabilistic input. -/
theorem band_mass {ι : Type*} (I : Finset ι) (w : ι → ℝ) (j t : ℝ)
    (ht : exp j ≤ |t|) (hw : ∀ i ∈ I, exp (-7 * j / 4) ≤ w i)
    (hs : exp (-j / 8) ≤ ∑ i ∈ I, w i) :
    exp (j / 8) ≤ ∑ i ∈ I, (t * w i) ^ 2 := by
  have ht' : exp j ^ 2 ≤ t ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (exp_pos j).le ht 2
  calc
    _ = exp j ^ 2 * exp (-7 * j / 4) * exp (-j / 8) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ exp j ^ 2 * exp (-7 * j / 4) * ∑ i ∈ I, w i :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hi' := hw i hi
      have hi'' := (exp_pos _).le.trans hi'
      rw [mul_pow, sq (w i), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul ht' hi' (exp_pos _).le (sq_nonneg _)) hi''

/-- Fourier decay given conditional independence of the retained factors,
their small-argument estimates, and the two size and mass bounds. -/
theorem band_decay {ι : Type*} (I : Finset ι) (w a : ι → ℝ) (j t c : ℝ)
    (ht : exp j ≤ |t|) (hw : ∀ i ∈ I, exp (-7 * j / 4) ≤ w i)
    (hs : exp (-j / 8) ≤ ∑ i ∈ I, w i) (hc : 0 < c)
    (ha : ∀ i ∈ I, 0 ≤ a i)
    (hb : ∀ i ∈ I, a i ≤ exp (-c * (t * w i) ^ 2)) :
    ∏ i ∈ I, a i ≤ exp (-c * exp (j / 8)) := by
  have hm := band_mass I w j t ht hw hs
  calc
    _ ≤ ∏ i ∈ I, exp (-c * (t * w i) ^ 2) := Finset.prod_le_prod₀ ha hb
    _ = exp (-c * ∑ i ∈ I, (t * w i) ^ 2) := by
      rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm (by linarith))

end DiskReview

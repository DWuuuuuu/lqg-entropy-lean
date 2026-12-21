module

public import LQGEntropy
public import EntropyBridges
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! Deterministic calculus and probability consequences of the written proofs.
The convergence theorems take an explicit remainder estimate as input. -/

open MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section
namespace SurfaceEntropy

/-- Evaluate only on families positive and differentiable at one. -/
def entropy (B : ℝ → ℝ) : ℝ := log (B 1) - deriv B 1 / B 1

theorem product {B C : ℝ → ℝ} (hb : 0 < B 1) (hc : 0 < C 1)
    (db : DifferentiableAt ℝ B 1) (dc : DifferentiableAt ℝ C 1) :
    entropy (fun q => B q * C q) = entropy B + entropy C := by
  unfold entropy
  rw [(db.hasDerivAt.fun_mul dc.hasDerivAt).deriv, log_mul hb.ne' hc.ne']
  field_simp
  ring

theorem scale {B : ℝ → ℝ} {c : ℝ} (hb : 0 < B 1) (hc : 0 < c)
    (db : DifferentiableAt ℝ B 1) :
    entropy (fun q => c ^ q * B q) = entropy B := by
  have hd := (Real.hasStrictDerivAt_const_rpow hc 1).hasDerivAt
  rw [product (by simpa using hc) hb hd.differentiableAt db]
  have he : entropy (fun q : ℝ => c ^ q) = 0 := by
    unfold entropy
    rw [hd.deriv]
    simp only [Real.rpow_one, mul_div_cancel_left₀ _ hc.ne', sub_self]
  rw [he, zero_add]

/-- A constant multiplier differs from a multiplier raised to q. -/
theorem constant_factor {B : ℝ → ℝ} {c : ℝ} (hb : 0 < B 1) (hc : 0 < c)
    (db : DifferentiableAt ℝ B 1) :
    entropy (fun q => c * B q) = log c + entropy B := by
  have hd := hasDerivAt_const (1 : ℝ) c
  rw [product (B := fun _ => c) hc hb hd.differentiableAt db]
  simp [entropy, hd.deriv]

/-- The derivative of the pooled family gives the label cost and the
mass-weighted cost inside cells. Omit identically zero cells. -/
theorem finite_refinement {ι : Type*} [Fintype ι] [Nonempty ι] (B : ι → ℝ → ℝ)
    (hp : ∀ i, 0 < B i 1) (hd : ∀ i, DifferentiableAt ℝ (B i) 1) :
    entropy (fun q => ∑ i, B i q) =
      LQGEntropy.shannon (fun i => B i 1 / ∑ j, B j 1) +
      ∑ i, B i 1 / (∑ j, B j 1) * entropy (B i) := by
  have ht : 0 < ∑ i, B i 1 := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  have deriv_sum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hd i).hasDerivAt)
  unfold entropy LQGEntropy.shannon
  rw [deriv_sum.deriv, ← Finset.sum_add_distrib]
  let a := ∑ i, B i 1
  have eq (i : ι) :
      negMulLog (B i 1 / a) + B i 1 / a * (log (B i 1) - deriv (B i) 1 / B i 1) =
        (B i 1 * log a - deriv (B i) 1) / a := by
    have ha : 0 < a := ht
    have hi := hp i
    unfold negMulLog
    rw [log_div hi.ne' ha.ne']
    field_simp
    ring
  change log a - (∑ i, deriv (B i) 1) / a = _
  trans ∑ i, (B i 1 * log a - deriv (B i) 1) / a
  · rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change log a - _ / a = (a * log a - _) / a
    rw [sub_div, mul_div_cancel_left₀ _ (show a ≠ 0 from ht.ne')]
  · exact Finset.sum_congr rfl fun i _ => (eq i).symm

/-- The analytic cutting argument provides the derivative difference. -/
theorem pooled_cut {B C : ℝ → ℝ} {d t : ℝ} (hp : 0 < B 1) (hc : C 1 = B 1)
    (h : deriv B 1 - deriv C 1 = d * B 1 * t) :
    entropy C - entropy B = d * t := by
  unfold entropy
  rw [hc]
  field_simp
  linarith

/-- Area-biased centering removes exactly one common constant. -/
theorem center_cut {ι : Type*} [Fintype ι] (w T : ι → ℝ) (H S c r : ℝ)
    (hw : ∑ i, w i = 1) (h : H + ∑ i, w i * T i - S = r) :
    H + ∑ i, w i * (T i - c) - (S - c) = r := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw]
  linarith

/-- The Jacobian argument uses the derivative of D[f]/A[f] when the
ratios for f and its square agree. -/
theorem ratio_derivative_positive {a b d e g : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (h : d / a = e / b) :
    0 < g * ((e + b) / a - d * b / a ^ 2) := by
  have h' := (div_eq_div_iff ha.ne' hb.ne').mp h
  rw [h']
  field_simp
  nlinarith [mul_pos ha hb]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Summability of expected absolute errors yields both L¹ convergence
and almost sure convergence on the same measure space. -/
theorem summable_remainder {X : ℕ → Ω → ℝ} {T : Ω → ℝ}
    (hm : ∀ n, Measurable (fun x => X n x - T x))
    (hi : ∀ n, Integrable (fun x => X n x - T x) μ)
    (hs : Summable fun n => ∫ x, |X n x - T x| ∂μ) :
    Tendsto (fun n => ∫ x, |X n x - T x| ∂μ) atTop (𝓝 0) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => X n x) atTop (𝓝 (T x)) := by
  refine ⟨hs.tendsto_atTop_zero, ?_⟩
  let Y (n : ℕ) (x : Ω) := ENNReal.ofReal |X n x - T x|
  have hY (n : ℕ) : Measurable (Y n) := by
    simpa only [Y, Real.norm_eq_abs] using (hm n).norm.ennreal_ofReal
  have ht : ∀ᵐ x ∂μ, (∑' n, Y n x) < ∞ := by
    apply ae_lt_top (Measurable.tsum hY)
    rw [lintegral_tsum (fun n => (hY n).aemeasurable)]
    have he (n : ℕ) : ∫⁻ x, Y n x ∂μ = ENNReal.ofReal (∫ x, |X n x - T x| ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n).abs
        (Eventually.of_forall (fun x => abs_nonneg _))).symm
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => integral_nonneg (fun x => abs_nonneg _)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ht] with x hx
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := (ENNReal.summable_toReal hx.ne).tendsto_atTop_zero
  simpa only [Y, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs] using hh

/-- Use this with X n equal to the projected entropy less n times its rate. -/
theorem geometric_remainder {X : ℕ → Ω → ℝ} {T : Ω → ℝ} {C r : ℝ}
    (hm : ∀ n, Measurable (fun x => X n x - T x))
    (hi : ∀ n, Integrable (fun x => X n x - T x) μ)
    (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ n, (∫ x, |X n x - T x| ∂μ) ≤ C * r ^ n) :
    Tendsto (fun n => ∫ x, |X n x - T x| ∂μ) atTop (𝓝 0) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => X n x) atTop (𝓝 (T x)) := by
  apply summable_remainder hm hi
  exact Summable.of_nonneg_of_le (fun n => integral_nonneg (fun x => abs_nonneg _)) h
    ((summable_geometric_of_lt_one hr hr').mul_left C)

end SurfaceEntropy

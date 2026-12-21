module

public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Auxiliary statements for the review of quantum triangles.
The probability is ordered as (side data, surface). No field construction is assumed. -/

open InformationTheory Real MeasureTheory ProbabilityTheory Filter Topology

noncomputable section
namespace TriangleRefinements

section Reference
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X] [StandardBorelSpace X]
  [Nonempty X] (P : Measure (T × X)) [IsProbabilityMeasure P]
  (Q : Measure T) [IsProbabilityMeasure Q]

/-- KL against any independent reference splits into the marginal KL and mutual information.
Both terms are extended nonnegative reals. No integrability hypothesis is needed. -/
theorem reference_chain :
    klDiv P (Q.prod P.snd) =
      klDiv P.fst Q + klDiv P (P.fst.prod P.snd) := by
  simpa only [P.disintegrate P.condKernel, Measure.compProd_const] using
    klDiv_compProd_eq_add P.fst Q P.condKernel (Kernel.const T P.snd)

/-- In particular the genuine marginal gives a minimizing reference. -/
theorem marginal_optimal :
    klDiv P (P.fst.prod P.snd) ≤ klDiv P (Q.prod P.snd) := by
  rw [reference_chain P Q]
  exact le_add_self

end Reference

/-- The power-law comparison on the simplex, after integrating the long coordinate. -/
theorem blind_integral {e : ℝ} (he : 0 < e) :
    4 * (∫ x in (0:ℝ)..(1/2), x^(e-1) * (1-2*x)) =
      4 * (2:ℝ)^(-e) / (e*(1+e)) := by
  have h1 : -1 < e - 1 := by linarith
  have h2 : -1 < e := by linarith
  have hp : 0 < e + 1 := by linarith
  have hpow : (1/2:ℝ)^e = (2:ℝ)^(-e) := by
    rw [one_div, Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2), Real.rpow_neg (by norm_num)]
  have hh : (∫ x in (0:ℝ)..(1/2), x^(e-1) * (1-2*x)) =
      ∫ x in (0:ℝ)..(1/2), (x^(e-1) - 2*x^e) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    have heq : x ^ (e-1) * x = x ^ e := by
      rw [← Real.rpow_add_one (ne_of_gt hx.1), sub_add_cancel]
    dsimp only
    rw [← heq]
    ring
  rw [hh, intervalIntegral.integral_sub
        (intervalIntegral.intervalIntegrable_rpow' h1)
        ((intervalIntegral.intervalIntegrable_rpow' h2).const_mul 2),
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl h1),
      integral_rpow (Or.inl h2), sub_add_cancel, Real.zero_rpow he.ne',
      Real.zero_rpow hp.ne', Real.rpow_add_one (by norm_num : (1/2:ℝ) ≠ 0), hpow]
  have hq : 0 < 1+e := by linarith
  field_simp
  ring

/-- Sharp power bound used on short conditional intervals, including an empty interval. -/
theorem interval_entropy {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) (hd1 : d < 1) :
    negMulLog x ≤ x ^ d / (Real.exp 1 * (1-d)) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Real.zero_rpow hd.ne']
  have h := Real.log_le_sub_one_of_pos
    (div_pos (Real.rpow_pos_of_pos hx (d-1)) (Real.exp_pos 1))
  rw [Real.log_div (Real.rpow_pos_of_pos hx _).ne' (Real.exp_pos _).ne',
      Real.log_rpow hx, Real.log_exp, sub_le_sub_iff_right] at h
  have h' := mul_le_mul_of_nonneg_right ((le_div_iff₀ (Real.exp_pos 1)).mp h) hx.le
  rw [← Real.rpow_add_one hx.ne', sub_add_cancel] at h'
  rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) (sub_pos.mpr hd1)), negMulLog_def]
  nlinarith only [h']

/-- At the limiting charges the sum equals twice Q. All three weights are thick. -/
theorem limiting_charges {g : ℝ} (hg : 0 < g) (hg' : g < 2) :
    2/g+g+2/g = 2*(2/g+g/2) ∧
    2+g^2-g*(2/g) = g^2 ∧ 2+g^2-g*g = 2 ∧
    g^2/2 < g^2 ∧ g^2/2 < 2 := by
  have hg2 : 0 < g^2 := by positivity
  refine ⟨by ring, ?_, by ring, by linarith, ?_⟩
  · field_simp
    ring
  · nlinarith

/-- The finite-part limit after cancellation of the pole. Here u is epsilon times
the order derivative of the bounded remainder and m is the mean transfer term. -/
theorem finite_correction {ι : Type*} {l : Filter ι}
    {e b u m : ι → ℝ} {c B M : ℝ} (hc : 0 < c)
    (he : Tendsto e l (𝓝 0)) (hb : Tendsto b l (𝓝 B))
    (hu : Tendsto u l (𝓝 0)) (hm : Tendsto m l (𝓝 M)) :
    Tendsto (fun i => (u i - b i) / (c + e i * b i) - m i) l (𝓝 (-B / c - M)) := by
  have hd : Tendsto (fun i => c + e i * b i) l (𝓝 c) := by
    simpa only [zero_mul, add_zero] using
      ((tendsto_const_nhds (x := c)).add (he.mul hb))
  simpa only [zero_sub, Pi.div_apply] using (((hu.sub hb).div hd hc.ne').sub hm)


/-- Lower endpoint of the perimeter regime when kappa = 4*x and W < 2. -/
theorem lower_perimeter {x w : ℝ} (hx : 0 < x) :
    (1-x)/x - (2+4*x-w)/(4*x) < (w/2-x)/x ↔ 2-4*x < w := by
  have h : (1-x)/x - (2+4*x-w)/(4*x) - (w/2-x)/x =
      (2-4*x-w)/(4*x) := by field_simp; ring
  rw [← sub_neg, h, div_lt_iff₀ (by positivity), zero_mul, sub_neg]

/-- Lower collision parameter from the original gap exponent, kappa = 4*x. -/
theorem collision_order {x w : ℝ} (hx : 0 < x) :
    -(w-2)*(w+2-4*x)/(4*(4*x)) = ((1-x)^2-(w/2-x)^2)/(4*x) := by
  field_simp
  ring

/-- At high real charge, the power q_*=1/y is the endpoint. Here x = y². -/
theorem barrier_exponents {y : ℝ} (hy : 1/2 < y) (hy' : y < 1) :
    1/y < min (2:ℝ) (1/y^2) ∧
    (1+y^2)-(1-y)^2 = 2*y ∧
    y^2*(1/y)^2 - (1/y)*(2*y) = -1 := by
  have h : 0 < y := by linarith
  refine ⟨lt_min ((div_lt_iff₀ h).mpr (by linarith))
    ((div_lt_div_iff₀ h (by positivity)).mpr (by nlinarith)), by ring, ?_⟩
  field_simp
  ring

/-- Detuning at the upper fixed Renyi order. -/
theorem upper_detuning (x e : ℝ) :
    1+x-2*x*e - (1+x)*(1-(1+x)*e+x*e^2) =
      e*((1+x^2)-x*(1+x)*e) := by ring

/-- The Wick factors in (F.1) leave exactly the real critical tilt.
The identity concerns deterministic Gaussian exponents only. -/
theorem wick_exponent (a w t r : ℝ) (ha : a^2 = 1/2) :
    -(a^2+w^2)*t + (2*a*r-(a^2-w^2)*t) = 2*a*r-t := by
  rw [ha]
  ring

end TriangleRefinements

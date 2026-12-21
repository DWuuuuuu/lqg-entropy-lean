module

public import SurfaceEntropy
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

open MeasureTheory Filter Real
open scoped ENNReal
noncomputable section
namespace Beyond

/-- Left substrip at half modulus. The angle is π times relative height. -/
theorem half_strip {x : ℝ} (hx : sin x ≠ 0) :
    sin (2 * x) / 2 / sin x = cos x := by
  rw [sin_two_mul]
  field_simp

theorem loss_telescope {d u v : ℝ} (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) :
    log (d / u) + log (u / v) = log (d / v) := by
  rw [log_div hd.ne' hu.ne', log_div hu.ne' hv.ne', log_div hd.ne' hv.ne']
  ring

theorem free_arc_margin {k p : ℝ} (hk : 0 < k) (hp : 1 / 2 < p) (hq : p < 2 / k) :
    1 < (2 + k / 2) * p - k * p ^ 2 := by
  have ha := sub_pos.mpr ((lt_div_iff₀ hk).mp hq)
  have hb := mul_pos (sub_pos.mpr hp) ha
  nlinarith

/-- Taking a logarithmic moment adds one to the exponent. -/
theorem threshold (z b : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) ^ (z + b - 1 / 2)) ↔ z < -1 / 2 - b := by
  rw [Real.summable_nat_rpow]
  constructor <;> intro h <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The level random variables include the square-root normalization.
The barrier events cover almost all samples. No mutual independence is needed. -/
theorem barrier_summable {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hs : Summable w)
    {X : ℕ → Ω → ℝ} (hx : ∀ n, Measurable (X n)) (hp : ∀ n x, 0 ≤ X n x)
    {A : ℕ → Set Ω} (ha : ∀ j, MeasurableSet (A j)) (hc : ∀ᵐ x ∂μ, ∃ j, x ∈ A j)
    (hb : ∀ j, ∃ c : ℝ, ∀ n, (∫⁻ x in A j, ENNReal.ofReal (X n x) ∂μ) ≤ ENNReal.ofReal c) :
    ∀ᵐ x ∂μ, Summable (fun n => w n * X n x) := by
  let Y := fun (n : ℕ) (x : Ω) => ENNReal.ofReal (w n) * ENNReal.ofReal (X n x)
  have hy (n : ℕ) : Measurable (Y n) :=
    measurable_const.mul (hx n).ennreal_ofReal
  have hsum (j : ℕ) : (∑' n, ∫⁻ x in A j, Y n x ∂μ) ≠ ∞ := by
    obtain ⟨c, h⟩ := hb j
    apply ne_of_lt
    calc
      _ ≤ ∑' n, ENNReal.ofReal (w n) * ENNReal.ofReal c := by
        apply tsum_le_tsum
        intro n
        dsimp [Y]
        rw [lintegral_const_mul _ (hx n).ennreal_ofReal]
        exact mul_le_mul_right (h n) _
      _ < ∞ := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hw hs]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  filter_upwards [EntropyBridges.ae_finite_on_cover hy ha hc hsum] with x h
  apply (ENNReal.summable_toReal h.ne).congr
  intro n
  simp only [Y, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw n),
    ENNReal.toReal_ofReal (hp n x)]

/-- The almost sure classification for a fixed log exponent. For the cost
use b = 1 and for normalization use b = 0. Field estimates remain inputs. -/
theorem level_criterion [IsFiniteMeasure μ] (z b : ℝ)
    {X : ℕ → Ω → ℝ} (hx : ∀ n, Measurable (X n)) (hp : ∀ n x, 0 ≤ X n x)
    {A : ℕ → Set Ω} (ha : ∀ j, MeasurableSet (A j)) (hc : ∀ᵐ x ∂μ, ∃ j, x ∈ A j)
    (hb : ∀ j, ∃ c : ℝ, ∀ n, (∫⁻ x in A j, ENNReal.ofReal (X n x) ∂μ) ≤ ENNReal.ofReal c)
    (hq : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in atTop, μ.real {x | X n x < c} ≤ δ) :
    ∀ᵐ x ∂μ, Summable (fun n : ℕ => (n : ℝ) ^ (z + b - 1 / 2) * X n x) ↔
      z < -1 / 2 - b := by
  have hw (n : ℕ) : 0 ≤ (n : ℝ) ^ (z + b - 1 / 2) :=
    Real.rpow_nonneg (by positivity) _
  by_cases h : z < -1 / 2 - b
  · filter_upwards [barrier_summable hw ((threshold z b).mpr h) hx hp ha hc hb] with x hx'
    exact iff_of_true hx' h
  · filter_upwards [EntropyBridges.ae_divergent hw (mt (threshold z b).mp h) hx hp hq] with x hx'
    exact iff_of_false hx' h

theorem small_power {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    x * (-log x) ≤ x ^ (1 - a) / a := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-a))
  rw [Real.log_rpow hx, Real.rpow_neg hx.le] at h
  rw [le_div_iff₀ ha, Real.rpow_sub hx, Real.rpow_one, div_eq_mul_inv]
  nlinarith [mul_le_mul_of_nonneg_left h hx.le]

/-- Any countable collection of positive bead shares. -/
theorem bead_summable {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) (hu : ∀ i, p i ≤ 1)
    {a : ℝ} (ha : 0 < a) (hs : Summable (fun i => p i ^ (1 - a))) :
    Summable (fun i => p i * (-log (p i))) := by
  exact Summable.of_nonneg_of_le
    (fun i => mul_nonneg (hp i).le (neg_nonneg.mpr (Real.log_nonpos (hp i).le (hu i))))
    (fun i => small_power (hp i) ha) (hs.div_const a)

/-- Strict increase of the expected information under the product coupling.
The law of the coupling must be established independently. -/
theorem pick_gain [IsProbabilityMeasure μ] {B D : Ω → ℝ}
    (hb : ∀ᵐ x ∂μ, 0 < B x) (hd : ∀ᵐ x ∂μ, 0 < D x ∧ D x < 1)
    (hi : Integrable (fun x => -log (B x)) μ) (hj : Integrable (fun x => -log (D x)) μ) :
    (∫ x, -log (B x) ∂μ) < ∫ x, -log (B x * D x) ∂μ := by
  have hg : ∀ᵐ x ∂μ, 0 < -log (D x) :=
    hd.mono fun _ h => neg_pos.mpr (Real.log_neg h.1 h.2)
  have hj' : 0 < ∫ x, -log (D x) ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae (hg.mono fun _ h => h.le) hj).mpr
    have he : Function.support (fun x => -log (D x)) =ᵐ[μ] Set.univ := by
      filter_upwards [hg] with x hx
      exact iff_of_true (show x ∈ Function.support (fun x => -log (D x))
        from hx.ne') (Set.mem_univ x)
    rw [measure_congr he, measure_univ]
    exact zero_lt_one
  calc
    _ < (∫ x, -log (B x) ∂μ) + ∫ x, -log (D x) ∂μ := lt_add_of_pos_right _ hj'
    _ = _ := by
      rw [← integral_add hi hj]
      apply integral_congr_ae
      filter_upwards [hb, hd] with x hx hy
      rw [Real.log_mul hx.ne' hy.1.ne']
      ring

end Beyond

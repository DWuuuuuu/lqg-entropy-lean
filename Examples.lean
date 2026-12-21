module

public import EntropyBridges

@[expose] public section

open MeasureTheory Filter Topology EntropyBridges
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {w : ℕ → ℝ} {X : ℕ → Ω → ℝ}

example (hw : ∀ n, 0 ≤ w n) (hd : ¬ Summable w)
    (hx : ∀ n, Measurable (X n)) (hp : ∀ n x, 0 ≤ X n x)
    (hq : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
       ∀ᶠ n in atTop, μ.real {x | X n x < c} ≤ δ)
    {E : Set Ω} (he : MeasurableSet E)
    (hb : ∀ x ∈ E, ∀ s : Finset ℕ, ∑ i ∈ s, w i * X i x ≤ 1) :
    μ E = 0 := bounded_levels_null hw hd hx hp hq he zero_le_one hb

example (hw : ∀ n, 0 ≤ w n) (hd : ¬ Summable w)
    (hx : ∀ n, Measurable (X n)) (hp : ∀ n x, 0 ≤ X n x)
    (hq : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
       ∀ᶠ n in atTop, μ.real {x | X n x < c} ≤ δ) :
    ∀ᵐ x ∂μ, Tendsto (fun N => ∑ i ∈ Finset.range N, w i * X i x) atTop atTop := by
  filter_upwards [ae_divergent hw hd hx hp hq] with x h
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := fun i => w i * X i x) (fun i => mul_nonneg (hw i) (hp i x))).mp h

example {Y : ℕ → Ω → ℝ≥0∞} (hy : ∀ n, Measurable (Y n))
    (hb : (∑' n, ∫⁻ x, Y n x ∂μ) ≠ ∞) :
    ∀ᵐ x ∂μ, (∑' n, Y n x) < ∞ := by
  apply ae_finite_on_cover hy (A := fun _ => Set.univ) (fun _ => MeasurableSet.univ)
  · exact ae_of_all _ fun x => ⟨0, Set.mem_univ x⟩
  · intro j
    simpa only [Measure.restrict_univ] using hb

example {F G : ℝ → ℝ} {h e a b : ℝ}
    (hf : ConvexOn ℝ Set.univ F) (hd : DifferentiableAt ℝ F 1) (hh : 0 < h)
    (er : ∀ t, |F t - G t| ≤ e)
    (lo : (a-b)*h ≤ G 1 - G (1-h)) (hi : G (1+h) - G 1 ≤ (a+b)*h) :
    |deriv F 1 - a| ≤ b + 2*e/h :=
  slope_stability hf hd hh (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
    (er _) (er _) (er _) lo hi

example (x : ℝ) : (x^2+0)/2 ≤ 2*((1+x^2)/2*((1+0)/2)) :=
  product_envelope (sq_nonneg x) le_rfl

example {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : p ≤ 2*q) :
    p * Real.log (p/q) ≤ 2*|p-q| := kl_control hp hq hc

example {c b d e : ℝ} (he : 0 < e) (hc : 0 < c + e*b) :
    (c/e^2+d)/(c/e+b) - 1/e = (e*d-b)/(c+e*b) :=
  mean_remainder he.ne' hc.ne'

example {K D I : ℕ → ℝ} {c : ℝ}
    (hchain : ∀ n, K n = 2 * D n + I n)
    (hk : Tendsto (fun n => K n - n) atTop (𝓝 c))
    (hi : Tendsto I atTop (𝓝 (Real.log 2))) :
    Tendsto (fun n => D n - n / 2) atTop (𝓝 ((c - Real.log 2) / 2)) :=
  marginal_cost_limit (R := fun n => n) hchain hk hi

example {x y a b Z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < Z)
    (hx : |x-y| ≤ a+b) : Z*|x-y|/(a*b) ≤ Z/a + Z/b :=
  distance_ratio ha hb hz hx

example : Real.log 2 ≤ (2:ℝ) / 2 + (Real.log 2 - 1) :=
  log_tangent_two (by norm_num)

example {k a b : Ω → ℝ} {Z : ℝ} (hz : 0 < Z)
    (hpos : ∀ᵐ x ∂μ, 0 < k x ∧ 0 < a x ∧ 0 < b x)
    (htri : ∀ᵐ x ∂μ, k x ≤ a x + b x)
    (hf : Integrable (fun x => Real.log (Z*k x/(a x*b x))) μ)
    (ha : Integrable (fun x => Z/a x) μ) (hb : Integrable (fun x => Z/b x) μ)
    (ma : ∫ x, Z/a x ∂μ = 1) (mb : ∫ x, Z/b x ∂μ = 1) :
    ∫ x, Real.log (Z*k x/(a x*b x)) ∂μ ≤ Real.log 2 := by
  apply one_bit_bound (f := fun x => Z*k x/(a x*b x)) hf ha hb ma mb
  · filter_upwards [hpos] with x hx
    exact div_pos (mul_pos hz hx.1) (mul_pos hx.2.1 hx.2.2)
  · filter_upwards [hpos, htri] with x hx ht
    exact distance_ratio hx.2.1 hx.2.2 hz ht

module

public import SurfaceEntropy
public import DistancePair

@[expose] public section

open MeasureTheory Filter Topology Real

noncomputable section

example {c : ℝ} (hc : 0 < c) :
    SurfaceEntropy.entropy (fun q => c ^ q * 1) = 0 := by
  have h := SurfaceEntropy.scale (B := fun _ => 1) (by norm_num) hc
    (differentiableAt_const _)
  simpa [SurfaceEntropy.entropy] using h

example {B : ℝ → ℝ} (h : 0 < B 1) (hd : DifferentiableAt ℝ B 1) :
    SurfaceEntropy.entropy (fun q => B q * B q) = 2 * SurfaceEntropy.entropy B := by
  rw [SurfaceEntropy.product h h hd hd, two_mul]

example {B : Fin 3 → ℝ → ℝ} (h : ∀ i, 0 < B i 1)
    (hd : ∀ i, DifferentiableAt ℝ (B i) 1) :
    SurfaceEntropy.entropy (fun q => ∑ i, B i q) =
    LQGEntropy.shannon (fun i => B i 1 / ∑ j, B j 1) +
      ∑ i, B i 1 / (∑ j, B j 1) * SurfaceEntropy.entropy (B i) :=
  SurfaceEntropy.finite_refinement B h hd

example {B C : ℝ → ℝ} (h : 0 < B 1) (hc : C 1 = B 1) (hd : deriv B 1 = deriv C 1) :
    SurfaceEntropy.entropy C = SurfaceEntropy.entropy B := by
  apply sub_eq_zero.mp
  simpa using SurfaceEntropy.pooled_cut (d := 0) (t := 0) h hc (by simp [hd])

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ} {T : Ω → ℝ}
    (hm : ∀ n, Measurable (fun x => X n x - T x))
    (hi : ∀ n, Integrable (fun x => X n x - T x) μ)
    (h : ∀ n, (∫ x, |X n x - T x| ∂μ) ≤ 3 * (1 / 2 : ℝ) ^ n) :
    ∀ᵐ x ∂μ, Tendsto (fun n => X n x) atTop (𝓝 (T x)) :=
  (SurfaceEntropy.geometric_remainder hm hi (by norm_num) (by norm_num) h).2

example {m : Measure ℝ} [IsProbabilityMeasure m]
    (hz : 0 < DistancePair.mean m (fun z => dist z.1 z.2)) :
    IsProbabilityMeasure (DistancePair.pair m (fun z => dist z.1 z.2)) := by
  apply DistancePair.pair_probability _ hz
  exact ⟨(continuous_fst.dist continuous_snd).measurable,
    fun _ _ => dist_nonneg, dist_comm, fun x y z => dist_triangle x z y⟩

example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {m : Measure X} [IsProbabilityMeasure m]
    (hz : 0 < DistancePair.mean m (fun z => dist z.1 z.2)) :
    (∫ z, log (DistancePair.ratio m (fun w => dist w.1 w.2) z)
      ∂DistancePair.pair m (fun w => dist w.1 w.2)) = log 2 ↔
      ∃ x y : X, x ≠ y ∧ ∀ᵐ z ∂m, z = x ∨ z = y := by
  apply DistancePair.distance_eq_iff_two _ hz dist_self (fun _ _ h => dist_pos.mpr h)
  exact ⟨(continuous_fst.dist continuous_snd).measurable,
    fun _ _ => dist_nonneg, dist_comm, fun x y z => dist_triangle x z y⟩

example {a b g : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) :
    0 < g * ((0 + b) / a - 0 * b / a ^ 2) :=
  SurfaceEntropy.ratio_derivative_positive ha hb hg (by simp)

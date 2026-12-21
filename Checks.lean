module

public import LQGEntropy

@[expose] public section

open Real MeasureTheory LQGEntropy

-- The exact side and bulk criteria use the two different exponents.
example (k w : ℝ) (hk : 0 < k) (hk4 : k < 4) (hw : 2 ≤ w) :
    (w-2)*(w+2-k)/(4*k) < w/2-k/4 ↔
      w < (3*k + Real.sqrt (5*k^2-8*k+16))/2 := by
  simpa only [one_mul, (printed_roots k).1, theta, drift] using
    cutoff_iff hk hk4 hw (show (0:ℝ) ≤ 1 by norm_num)

example (k w : ℝ) (hk : 0 < k) (hk4 : k < 4) (hw : 2 ≤ w) :
    (w-2)*(w+2-k)/(4*k) < 2*(w/2-k/4) ↔
      w < (5*k + Real.sqrt (17*k^2-8*k+16))/2 := by
  simpa only [(printed_roots k).2, theta, drift] using
    cutoff_iff hk hk4 hw (show (0:ℝ) ≤ 2 by norm_num)

-- At the first boundary the second test still succeeds.
example : ¬ ((4/(3:ℝ)-1) - epsilon 3 5 < 4/3-1) ∧ theta 3 5 < drift 3 5 := by
  norm_num [epsilon, theta, drift]

-- Exact failure of the strict pair condition at its moving endpoint.
example (k : ℝ) (hk : 0 < k) (hk4 : k < 4) :
    ¬ theta k (cutoff k 1) < drift k (cutoff k 1) := by
  have hw : 2 ≤ cutoff k 1 := by linarith [(cutoff_order hk hk4).1]
  simpa only [one_mul, lt_self_iff_false, iff_false] using
    cutoff_iff hk hk4 hw (show (0:ℝ) ≤ 1 by norm_num)

example : ¬ theta 3 8 < drift 3 8 ∧ theta 3 8 < 2 * drift 3 8 := by
  norm_num [theta, drift]

-- Endpoints of the side calculation and the uniform integral.
example : three 0 0 1 = 0 := by simp [three]

example : (∫ x in (0:ℝ)..1, -x * log x - (1-x)*log (1-x)) = 1/2 := by
  simpa only [binEntropy_eq_negMulLog_add_negMulLog_one_sub', negMulLog_def,
    neg_mul, sub_eq_add_neg] using uniform_entropy

example : (∫ x in (0:ℝ)..(1/2), (1-x/(1/2)) * (1-x/(1-1/2))) = 1/6 := by
  rw [short_integral (by norm_num) (by norm_num)]
  norm_num

-- A zero-mass parent may have an entirely empty child row.
example (q : Bool → Bool → ℝ) (hq : ∑ b, q true b = 1) :
    let p : Bool → ℝ := fun i => if i then 1 else 0
    shannon (fun a : Bool × Bool => p a.1 * q a.1 a.2) =
      shannon p + ∑ i, p i * shannon (q i) := by
  intro p
  apply refinement
  intro i hi
  cases i
  · simp [p] at hi
  · exact hq

-- At the midpoint the conditional expectation is exactly one sixth.
example : (∫ w, min ((1/2:ℝ) * w.1) ((1-1/2:ℝ) * w.2) ∂unitPair) = 1/6 := by
  change (∫ w, cutMin (1/2) w ∂unitPair) = 1/6
  rw [cut_mean (by norm_num) (by norm_num)]
  norm_num

-- Check both endpoints of the survival identity.
example : unitPair.real {u | 0 < cutMin (1/3) u} = 1 := by
  rw [cut_survival (by norm_num) (by norm_num) le_rfl,
    Set.indicator_of_mem (show (0:ℝ) ∈ Set.Icc 0 (1/3) by norm_num)]
  norm_num

example : unitPair.real {u | 1/3 < cutMin (1/3) u} = 0 := by
  rw [cut_survival (by norm_num) (by norm_num) (by norm_num),
    Set.indicator_of_mem (show (1/3:ℝ) ∈ Set.Icc 0 (1/3) by norm_num)]
  norm_num

open scoped ENNReal

-- A genuine probability mixture without a sigma-finite base assumption.
example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (τ : Measure Y) [SigmaFinite τ] (P : X → Measure Y)
    [∀ x, IsProbabilityMeasure (P x)]
    (hm : ∀ E, MeasurableSet E → Measurable (fun x => P x E))
    (he : ∀ E, MeasurableSet E → τ E = ∫⁻ x, P x E ∂μ) :
    SigmaFinite μ := mixture_sigmaFinite P hm he

-- A nonzero finite output cannot be restored from the endpoint measure.
example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (τ : Measure Y) [IsProbabilityMeasure τ]
    (hz : ∀ E, MeasurableSet E → μ E = 0 ∨ μ E = ∞)
    (P : X → Measure Y) [∀ x, IsProbabilityMeasure (P x)]
    (hm : ∀ E, MeasurableSet E → Measurable (fun x => P x E)) :
    ¬ (∀ E, MeasurableSet E → τ E = ∫⁻ x, P x E ∂μ) :=
  no_restoration (by simp [← Measure.measure_univ_eq_zero]) hz P hm

-- The corner increment uses coefficient zero on the third term.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℂ} {δ : ℝ} {G U V : Ω → ℝ} (hu : Measurable U) (hv : Measurable V)
    (hg : Integrable G μ)
    (h : ∀ᵐ ω ∂μ, ∀ z ∈ Metric.ball r δ,
      ‖Complex.exp (z * log (U ω)) - Complex.exp (z * log (V ω))‖ ≤ G ω) :
    DifferentiableOn ℂ
      (fun z => ∫ ω, Complex.exp (z * log (U ω)) - Complex.exp (z * log (V ω)) ∂μ)
      (Metric.ball r δ) := by
  simpa only [zero_mul, sub_zero] using
    centered_powers_holomorphic (c := r) (R := δ) 0 hu hv hv hg
      (by simpa only [zero_mul, sub_zero] using h)

-- Exact limiting tilt, with the outer parameter on its lower margin.
example (χ a b q v : ℝ) (hc : 0 < χ) (hb : b = 1+3*χ/4) (hq : χ*q = a)
    (hv : 0 < v) (hv' : v ≤ 1/8) :
    χ*v^2-a*v+(2*χ*q-(a+χ/2))*v < 0 ∧ χ*v^2-(b-(1+χ/2))*v < 0 := by
  obtain ⟨hi,ho,hs⟩ := shell_margins hc hb.ge hq.le hv hv'
  exact ⟨hi.trans_lt hs, ho.trans_lt hs⟩

-- At q=r the geometric ratio is one, excluding a finite sum.
example : ¬ Summable (fun n : ℕ => Real.exp (-(0:ℝ)) ^ n) := by
  rw [summable_geometric_iff_norm_lt_one]
  simp

-- Left and right endpoint powers are both used in the envelope.
example (V R r d δ u : ℝ) (hV : 0 < V) (hR : 0 < R) (hδ : 0 ≤ δ)
    (hd : 0 ≤ d) (hu : d ≤ u) :
    V ^ (r+δ-d) * R ^ d ≤
      (V ^ (r-δ-d) + V ^ (r+δ-d)) * (1 + R ^ u) :=
  vertex_envelope hV hR (by linarith) le_rfl hd hu

-- A constant pole with a nonzero regular part.
example (e : ℝ) (he : 0 < e) (he' : e ≤ 1) :
    |(2/e^2+0)/(2/e+1)-1/e| ≤ 2*(1+e*0)/2 :=
  pole_mean_error (by norm_num) he (by norm_num) (by norm_num) (by linarith)

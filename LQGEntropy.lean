module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Entropy of finite quantum-length partitions and the triangle calculations.
The theorems accept deterministic weights, measures or moment estimates explicitly.
No identification of a field law is made here. -/

open Real MeasureTheory Filter Topology

noncomputable section
namespace LQGEntropy

/-- Shannon entropy in nats. Probability vectors in applications may have zeros. -/
def shannon {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i, negMulLog (p i)

/-- Finite entropy refinement. A zero-mass row need not be normalized.
The identity is algebraic and also applies to unnormalized parent masses. -/
theorem refinement {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : ι → κ → ℝ) (hq : ∀ i, p i ≠ 0 → ∑ j, q i j = 1) :
    shannon (fun x : ι × κ => p x.1 * q x.1 x.2) =
      shannon p + ∑ i, p i * shannon (q i) := by
  unfold shannon
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : p i = 0
  · simp [hp]
  simp_rw [negMulLog_mul]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hq i hp, one_mul]

/-- Integration gives the matching change of normalizer for any gap law. -/
theorem scale_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : Ω → ℝ) (hg : ∀ x, 0 ≤ g x) {A : ℝ} (hA : 0 < A) (s : ℝ) :
    (∫ x, (A * g x) ^ s ∂μ) = A ^ s * ∫ x, (g x) ^ s ∂μ := by
  simp_rw [Real.mul_rpow hA.le (hg _)]
  exact integral_const_mul _ _

/-- Conditional exponents for QT(2,2,W) after eliminating the root charge. -/
def theta (k w : ℝ) := (w-2)*(w+2-k)/(4*k)
def drift (k w : ℝ) := w/2-k/4
def epsilon (k w : ℝ) := (2+k-w)/k
def cutoff (k c : ℝ) := ((1+2*c)*k + Real.sqrt ((k-4)^2 + (2*c*k)^2))/2

theorem charge_conversion {g : ℝ} (hg : 0 < g) (w : ℝ) :
    let Q := 2/g + g/2
    let β := g + (2-w)/g
    let k := g^2
    β/g = epsilon k w ∧
    1 - β/2 * (Q-β/2) = theta k w ∧
    g*(Q-β)/2 = drift k w ∧
    (2*Q-2*g-β)/g = (4/k-1) - epsilon k w := by
  dsimp [epsilon, theta, drift]
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

/-- Comparison of the zero-mode power with the ordinary-corner moment index. -/
theorem perimeter_iff {k : ℝ} (hk : 0 < k) (w : ℝ) :
    (4/k-1) - epsilon k w < 4/k-1 ↔ w < 2+k := by
  rw [sub_lt_self_iff, epsilon, lt_div_iff₀ hk]
  constructor <;> intro h <;> linarith

/-- The lower quadratic root lies strictly below the entire branch W ≥ 2. -/
theorem cutoff_iff {k w c : ℝ} (hk : 0 < k) (hk4 : k < 4)
    (hw : 2 ≤ w) (hc : 0 ≤ c) :
    theta k w < c * drift k w ↔ w < cutoff k c := by
  let D := (k-4)^2 + (2*c*k)^2
  have hd : 0 ≤ D := by unfold D; positivity
  have hs : 2*c*k ≤ Real.sqrt D := by
    have he : (2*c*k)^2 ≤ D := by unfold D; nlinarith [sq_nonneg (k-4)]
    exact (Real.sqrt_sq (by positivity : 0 ≤ 2*c*k)).symm.le.trans (Real.sqrt_le_sqrt he)
  have hl : -Real.sqrt D < 2*w - (1+2*c)*k := by linarith
  have poly : (2*w-(1+2*c)*k)^2 - D =
      4*((w-2)*(w+2-k) - c * drift k w * (4*k)) := by unfold D drift; ring
  calc
    theta k w < c * drift k w ↔ (2*w-(1+2*c)*k)^2 < D := by
      rw [theta, div_lt_iff₀ (by positivity)]
      constructor <;> intro h <;> linarith
    _ ↔ |2*w-(1+2*c)*k| < Real.sqrt D := by
      conv_lhs => rhs; rw [← Real.sq_sqrt hd]
      rw [sq_lt_sq, abs_of_nonneg (Real.sqrt_nonneg D)]
    _ ↔ w < cutoff k c := by
      rw [abs_lt, and_iff_right hl]
      change (2*w - (1+2*c)*k < Real.sqrt D ↔ w < ((1+2*c)*k + Real.sqrt D)/2)
      constructor <;> intro h <;> linarith

/-- The strict order shows that both intervening weight intervals are nonempty. -/
theorem cutoff_order {k : ℝ} (hk : 0 < k) (hk4 : k < 4) :
    2+k < cutoff k 1 ∧ cutoff k 1 < cutoff k 2 := by
  constructor
  · rw [← cutoff_iff hk hk4 (by linarith) (by norm_num)]
    unfold theta drift
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hk]
  · have h : (k-4)^2 + (2*1*k)^2 ≤ (k-4)^2 + (2*2*k)^2 := by nlinarith [sq_nonneg k]
    unfold cutoff
    apply div_lt_div_of_pos_right _ (by norm_num)
    exact add_lt_add_of_lt_of_le (by linarith) (Real.sqrt_le_sqrt h)

/-- The two expanded radicals as printed in the entropy note and the thesis. -/
theorem printed_roots (k : ℝ) :
    cutoff k 1 = (3*k + Real.sqrt (5*k^2-8*k+16))/2 ∧
    cutoff k 2 = (5*k + Real.sqrt (17*k^2-8*k+16))/2 := by
  unfold cutoff
  constructor <;> ring_nf

/-- The extra entropy of splitting a residual mass into two sides. -/
theorem split {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLog x + negMulLog y =
      negMulLog (x+y) + (x+y) * binEntropy (x / (x+y)) := by
  by_cases h : x+y = 0
  · have a : x = 0 := by linarith
    have b : y = 0 := by linarith
    simp [a,b]
  have hx' : (x+y) * (x/(x+y)) = x := mul_div_cancel₀ _ h
  have hy' : (x+y) * (1-x/(x+y)) = y := by rw [mul_sub, hx']; ring
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have f := negMulLog_mul (x+y) (x/(x+y))
  have g := negMulLog_mul (x+y) (1-x/(x+y))
  rw [hx'] at f
  rw [hy'] at g
  linarith only [f,g]

def three (x y z : ℝ) := negMulLog x + negMulLog y + negMulLog z

/-- Page 11. No ordering is required and zero shares are allowed. -/
theorem split_bounds {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x + y + z = 1) :
    binEntropy z ≤ three x y z ∧ three x y z ≤ binEntropy z + binEntropy x := by
  have hh : 0 ≤ x + y := by linarith
  have he : (x+y) * (x/(x+y)) = x := by
    rcases hh.eq_or_lt with h | h
    · rw [← h, zero_mul]
      linarith
    · exact mul_div_cancel₀ _ h.ne'
  have hq : x/(x+y) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg hx hh, ?_⟩
    rcases hh.eq_or_lt with h | h
    · simp [← h]
    · rw [div_le_iff₀ h]
      linarith
  have conc := strictConcave_binEntropy.concaveOn.2 hq
      (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩) hh hz hs
  simp only [smul_eq_mul, binEntropy_zero, mul_zero, add_zero, he] at conc
  have id : three x y z = binEntropy z + (x+y) * binEntropy (x/(x+y)) := by
    rw [three, split hx hy, binEntropy_eq_negMulLog_add_negMulLog_one_sub z,
      show 1-z=x+y by linarith]
    ring
  rw [id]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hh (binEntropy_nonneg hq.1 hq.2)),
    add_le_add_right conc _⟩

/-- The uniform limit integral, first on one side. -/
theorem entropy_integral : (∫ x in (0:ℝ)..1, negMulLog x) = 1/4 := by
  let F : ℝ → ℝ := fun x => x * negMulLog x / 2 + x^2 / 4
  have hcont : Continuous F :=
    (continuous_id.mul continuous_negMulLog |>.div_const 2).add
      ((continuous_id.pow 2).div_const 4)
  have hd : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt F (negMulLog x) x := by
    intro x hx
    have dx := hasDerivAt_id' x
    have d := ((dx.mul (hasDerivAt_negMulLog hx.1.ne')).div_const 2).add
      ((dx.pow 2).div_const 4)
    convert d using 1
    simp [negMulLog_def]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont.continuousOn hd
      (continuous_negMulLog.intervalIntegrable 0 1)]
  norm_num [F]

theorem uniform_entropy : (∫ x in (0:ℝ)..1, binEntropy x) = 1/2 := by
  have hs : Continuous (fun x : ℝ => negMulLog (1-x)) :=
    continuous_negMulLog.comp (continuous_const.sub continuous_id)
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub',
    intervalIntegral.integral_add (continuous_negMulLog.intervalIntegrable 0 1)
      (hs.intervalIntegrable 0 1), intervalIntegral.integral_comp_sub_left negMulLog 1,
    sub_self, sub_zero, entropy_integral]
  norm_num

/-- The constant is explicit, and the zero endpoint is included. -/
theorem binary_power {x d : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hd : 0 < d) (hd1 : d < 1) :
    binEntropy x ≤ (1 + 1 / (1-d)) * x ^ d := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Real.zero_rpow hd.ne']
  have he : x ^ (d-1) * x = x ^ d := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  have hs := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (d-1))
  rw [Real.log_rpow hx] at hs
  have h := mul_le_mul_of_nonneg_right hs hx.le
  rw [sub_mul (x ^ (d-1)) 1, he] at h
  have h1 : negMulLog x ≤ x^d / (1-d) := by
    rw [le_div_iff₀ (by linarith), negMulLog_def]
    nlinarith only [h, hx]
  have h2 := negMulLog_le_one_sub_self (sub_nonneg.mpr hx1)
  have hp : x ≤ x^d := Real.self_le_rpow_of_le_one hx.le hx1 hd1.le
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_mul, one_mul,
    div_mul_eq_mul_div, one_mul]
  linarith only [hp,h1,h2]

/-- A finite error estimate for the side law. It needs a single integral test
on the surviving large side and a small moment of the shrinking side. -/
theorem mean_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x y z : Ω → ℝ) {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (hs : ∀ᵐ w ∂μ, 0 ≤ x w ∧ 0 ≤ y w ∧ 0 ≤ z w ∧ x w + y w + z w = 1)
    (hS : Integrable (fun w => three (x w) (y w) (z w)) μ)
    (hB : Integrable (fun w => binEntropy (z w)) μ)
    (hP : Integrable (fun w => x w ^ d) μ) :
    |(∫ w, three (x w) (y w) (z w) ∂μ) - 1/2| ≤
      |(∫ w, binEntropy (z w) ∂μ) - (∫ u in (0:ℝ)..1, binEntropy u)| +
        (1 + 1/(1-d)) * ∫ w, x w ^ d ∂μ := by
  let C := 1 + 1/(1-d)
  have lo := integral_mono_ae hB hS (by
    filter_upwards [hs] with w hw
    exact (split_bounds hw.1 hw.2.1 hw.2.2.1 hw.2.2.2).1)
  have hi := integral_mono_ae hS (hB.add (hP.const_mul C)) (by
    filter_upwards [hs] with w hw
    obtain ⟨hx,hy,hz,he⟩ := hw
    exact (split_bounds hx hy hz he).2.trans
      (add_le_add_right (binary_power hx (by linarith) hd hd1) _))
  simp only [Pi.add_apply] at hi
  rw [integral_add hB (hP.const_mul C), integral_const_mul] at hi
  rw [uniform_entropy, add_comm (|_ - (1:ℝ)/2|)]
  apply le_trans (abs_sub_le _ (∫ w, binEntropy (z w) ∂μ) _)
  rw [abs_of_nonneg (sub_nonneg.mpr lo)]
  exact add_le_add_left (sub_le_iff_le_add'.mpr hi) _

/-- The ratio of two moments follows from a common nonzero residue along both
paths. This is the scalar step of page 8. It does not assert the residue. -/
theorem pole_ratio {ι : Type*} {l : Filter ι} {e m n : ι → ℝ} {c t : ℝ}
    (hc : 0 < c) (ht : t < 1) (he : ∀ᶠ i in l, 0 < e i)
    (hden : Tendsto (fun i => e i * m i) l (𝓝 c))
    (hnum : Tendsto (fun i => ((1-t)*e i) * n i) l (𝓝 c)) :
    Tendsto (fun i => n i / m i) l (𝓝 (1/(1-t))) := by
  have h := (hnum.div hden hc.ne').div_const (1-t)
  rw [div_self hc.ne'] at h
  apply h.congr'
  filter_upwards [he] with i hi
  have h1 : 0 < 1-t := by linarith
  change ((1-t)*e i*n i)/(e i*m i)/(1-t) = n i / m i
  by_cases hm : m i = 0
  · simp [hm]
  field_simp

/-- Inverting the finite-root chart in the thesis on the sector x < 0 < y
turns its weight into a power of half the gap. -/
theorem inverse_chart {x y : ℝ} (hx : x < 0) (hy : 0 < y) (s : ℝ) :
    ((-2*x*y)/(y-x)) ^ (-s) = (((-1/x)-(-1/y))/2)^s := by
  have hx' := hx.ne
  have hy' := hy.ne'
  have hd : 0 < y-x := by linarith
  have h : 0 < (-2*x*y)/(y-x) :=
    div_pos (mul_pos (mul_pos_of_neg_of_neg (by norm_num) hx) hy) hd
  rw [Real.rpow_neg h.le, ← Real.inv_rpow h.le]
  congr 1
  field_simp
  ring

/-- The random-cut conditional survival integral on page 11. -/
theorem short_integral {h : ℝ} (hh : 0 < h) (hu : h ≤ 1/2) :
    (∫ x in (0:ℝ)..h, (1-x/h)*(1-x/(1-h))) = h/2-h^2/(6*(1-h)) := by
  have h1 : 0 < 1-h := by linarith
  let F : ℝ → ℝ := fun x => x - x^2/(2*h*(1-h)) + x^3/(3*h*(1-h))
  have hd : ∀ x ∈ Set.Ioo 0 h, HasDerivAt F ((1-x/h)*(1-x/(1-h))) x := by
    intro x _
    have dx := hasDerivAt_id' x
    convert (dx.sub ((dx.pow 2).div_const (2*h*(1-h)))).add
      ((dx.pow 3).div_const (3*h*(1-h))) using 1
    field_simp
    ring
  have hf : Continuous F := by unfold F; fun_prop
  have hi : Continuous (fun x : ℝ => (1-x/h)*(1-x/(1-h))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le hf.continuousOn hd
    (hi.intervalIntegrable 0 h)]
  unfold F
  field_simp
  ring

theorem short_bound {h : ℝ} (hh : 0 < h) (hu : h ≤ 1/2) :
    h/3 ≤ ∫ x in (0:ℝ)..h, (1-x/h)*(1-x/(1-h)) := by
  rw [short_integral hh hu, le_sub_comm, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hu)]

/-- With arbitrary piece values, the correction from a two-stage finite
cut equals the sum of the first correction and the weighted child corrections. -/
def cutCost {ι : Type*} [Fintype ι] (p v : ι → ℝ) (parent : ℝ) :=
  shannon p + (∑ i, p i * v i) - parent

theorem cost_refinement {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : ι → κ → ℝ) (hq : ∀ i, p i ≠ 0 → ∑ j, q i j = 1)
    (v : ι → ℝ) (r : ι → κ → ℝ) (parent : ℝ) :
    cutCost (fun a : ι × κ => p a.1 * q a.1 a.2) (fun a => r a.1 a.2) parent =
      cutCost p v parent + ∑ i, p i * cutCost (q i) (r i) (v i) := by
  unfold cutCost
  rw [refinement p q hq, Fintype.sum_prod_type]
  simp_rw [mul_sub, mul_add, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- Coordinate invariance of the normalized density for a pair of boundary
points. Positivity of the real integral rules out a divergent normalizer. -/
theorem chart_invariance (μ : Measure (ℝ × ℝ)) {A : ℝ}
    (hA : 0 < A) (B s : ℝ)
    (hZ : 0 < ∫ p, |p.2-p.1|^s ∂μ) (u v : ℝ) :
    |(A*v+B)-(A*u+B)|^s / (∫ p, |(A*p.2+B)-(A*p.1+B)|^s ∂μ) =
    |v-u|^s / (∫ p, |p.2-p.1|^s ∂μ) := by
  have he (x y : ℝ) : |(A*y+B)-(A*x+B)| = A * |y-x| := by
    rw [show A*y+B-(A*x+B)=A*(y-x) by ring, abs_mul, abs_of_pos hA]
  simp_rw [he]
  rw [scale_moment μ (fun p => |p.2-p.1|) (fun _ => abs_nonneg _) hA,
      Real.mul_rpow hA.le (abs_nonneg (v-u))]
  have hp := Real.rpow_pos_of_pos hA s
  field_simp

open Set

/-- Lebesgue probability on the unit square, for two independent uniforms. -/
def unitPair : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).prod volume).restrict (Icc 0 1 ×ˢ Icc 0 1)

def cutMin (h : ℝ) (u : ℝ × ℝ) := min (h*u.1) ((1-h)*u.2)

theorem unitPair_mass : unitPair.real univ = 1 := by
  rw [unitPair, measureReal_restrict_apply MeasurableSet.univ, univ_inter,
    measureReal_prod_prod, Real.volume_real_Icc_of_le zero_le_one]
  norm_num

/-- Exact survival function for the shorter adjacent share conditional
on a cut with smaller parent fraction h, including the zero tail. -/
theorem cut_survival {h t : ℝ} (hh : 0 < h) (hu : h ≤ 1/2) (ht : 0 ≤ t) :
    unitPair.real {u | t < cutMin h u} =
      (Icc 0 h).indicator (fun x => (1-x/h)*(1-x/(1-h))) t := by
  have h1 : 0 < 1-h := by linarith
  have he : {u | t < cutMin h u} = Ioi (t/h) ×ˢ Ioi (t/(1-h)) := by
    ext u
    simp only [mem_ofPred_eq, cutMin, lt_min_iff, mem_prod, mem_Ioi,
      div_lt_iff₀ hh, div_lt_iff₀ h1]
    rw [mul_comm h u.1, mul_comm (1-h) u.2]
  have cap (c : ℝ) (hc : 0 ≤ c) : Ioi c ∩ Icc 0 1 = Ioc c 1 := by
    ext u
    exact ⟨fun a => ⟨a.1, a.2.2⟩, fun a => ⟨a.1, (hc.trans a.1.le), a.2⟩⟩
  rw [he, unitPair,
    measureReal_restrict_apply (measurableSet_Ioi.prod measurableSet_Ioi), prod_inter_prod,
    cap _ (div_nonneg ht hh.le), cap _ (div_nonneg ht h1.le),
    measureReal_prod_prod, Real.volume_real_Ioc, Real.volume_real_Ioc]
  by_cases hth : t ≤ h
  · rw [indicator_of_mem (show t ∈ Icc 0 h from ⟨ht,hth⟩),
       max_eq_left (sub_nonneg.mpr ((div_le_iff₀ hh).mpr (by linarith))),
       max_eq_left (sub_nonneg.mpr ((div_le_iff₀ h1).mpr (by linarith)))]
  · rw [indicator_of_notMem (show t ∉ Icc 0 h from fun a => hth a.2),
       max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hh).mpr (by linarith))), zero_mul]

theorem cut_mean {h : ℝ} (hh : 0 < h) (hu : h ≤ 1/2) :
    (∫ u, cutMin h u ∂unitPair) = h/2 - h^2/(6*(1-h)) := by
  have hc : Continuous (cutMin h) := by unfold cutMin; fun_prop
  have he : Integrable (cutMin h) unitPair :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hn : 0 ≤ᵐ[unitPair] cutMin h := by
    unfold unitPair
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with u hu'
    exact le_min (mul_nonneg hh.le hu'.1.1) (mul_nonneg (by linarith) hu'.2.1)
  rw [he.integral_eq_integral_meas_lt hn, ← short_integral hh hu,
      intervalIntegral.integral_of_le hh.le]
  have hinter : Ioi (0:ℝ) ∩ Icc 0 h = Ioc 0 h := by
    ext x
    exact ⟨fun a => ⟨a.1, a.2.2⟩, fun a => ⟨a.1, a.1.le, a.2⟩⟩
  conv_rhs => rw [← hinter, ← setIntegral_indicator measurableSet_Icc]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  exact cut_survival hh hu (le_of_lt hx)

theorem cut_mean_lower {h : ℝ} (hh : 0 < h) (hu : h ≤ 1/2) :
    h/3 ≤ ∫ u, cutMin h u ∂unitPair := by
  rw [cut_mean hh hu, ← short_integral hh hu]
  exact short_bound hh hu

/-- Integrate the two conditional error terms after inserting their branch densities.
    This checks the scalar identity in the fixed-cut total variation calculation. -/
theorem cut_error_integral {h : ℝ} (hh : 0 < h) (hu : h ≤ 1/2) :
    (∫ x in (0:ℝ)..h,
        (((1-h)-x)*(h+x)+(h-x)*((1-h)+x))/(h*(1-h))) =
      4 * ∫ u, cutMin h u ∂unitPair := by
  have h1 : 0 < 1-h := by linarith
  let F : ℝ → ℝ := fun x => 2*x - 2*x^3/(3*h*(1-h))
  let f : ℝ → ℝ := fun x => (((1-h)-x)*(h+x)+(h-x)*((1-h)+x))/(h*(1-h))
  have hd : ∀ x ∈ Set.Ioo 0 h, HasDerivAt F (f x) x := by
    intro x _
    have dx := hasDerivAt_id' x
    convert (dx.const_mul (2:ℝ)).sub (((dx.pow 3).const_mul (2:ℝ)).div_const (3*h*(1-h))) using 1
    unfold f
    field_simp
    ring
  have hf : Continuous F := by unfold F; fun_prop
  have hi : Continuous f := by unfold f; fun_prop
  change (∫ x in (0:ℝ)..h, f x) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le hf.continuousOn hd
    (hi.intervalIntegrable 0 h), cut_mean hh hu]
  unfold F
  field_simp
  ring

/-! The projection step in §3.3. K x is the law of the whole marked
representative given x. The base measure is arbitrary. -/
open scoped ENNReal

/-- A probability mixture with sigma-finite output has sigma-finite input.
This uses only kernel evaluations and the identities on measurable sets. -/
theorem mixture_sigmaFinite {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {τ : Measure Y} [SigmaFinite τ]
    (K : X → Measure Y) [∀ x, IsProbabilityMeasure (K x)]
    (hm : ∀ E, MeasurableSet E → Measurable (fun x => K x E))
    (h : ∀ E, MeasurableSet E → τ E = ∫⁻ x, K x E ∂μ) : SigmaFinite μ := by
  let S (n : ℕ) := {x | (1:ℝ≥0∞)/2 ≤ K x (spanningSets τ n)}
  have hhalf : (1:ℝ≥0∞)/2 < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  have hpos : (1:ℝ≥0∞)/2 ≠ 0 := (ENNReal.half_pos one_ne_zero).ne'
  apply Measure.sigmaFinite_of_countable (Set.countable_range S)
  · rintro _ ⟨n,rfl⟩
    have hn := measurableSet_spanningSets τ n
    apply lt_of_le_of_lt (meas_ge_le_lintegral_div (μ := μ)
      (hm _ hn).aemeasurable hpos (hhalf.trans ENNReal.one_lt_top).ne)
    rw [← h _ hn]
    exact ENNReal.div_lt_top (measure_spanningSets_lt_top τ n).ne hpos
  rw [Set.sUnion_range, Set.eq_univ_iff_forall]
  intro x
  have hm' : Monotone (spanningSets τ) := fun _ _ hle => spanningSets_mono hle
  have ht := tendsto_measure_iUnion_atTop (μ := K x) hm'
  rw [iUnion_spanningSets, measure_univ] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_const_lt hhalf).exists
  exact Set.mem_iUnion.mpr ⟨n,hn.le⟩

/-- The endpoint obstruction applies on arbitrary measurable spaces. -/
theorem no_restoration {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {τ : Measure Y} [SigmaFinite τ] (ht : τ ≠ 0)
    (hzero : ∀ E, MeasurableSet E → μ E = 0 ∨ μ E = ∞)
    (K : X → Measure Y) [∀ x, IsProbabilityMeasure (K x)]
    (hm : ∀ E, MeasurableSet E → Measurable (fun x => K x E)) :
    ¬ (∀ E, MeasurableSet E → τ E = ∫⁻ x, K x E ∂μ) := by
  intro h
  let : SigmaFinite μ := mixture_sigmaFinite K hm h
  have hnull : ∀ n, μ (spanningSets μ n) = 0 := fun n =>
    (hzero _ (measurableSet_spanningSets μ n)).resolve_right
      (measure_spanningSets_lt_top μ n).ne
  have hz := measure_iUnion_null hnull
  rw [iUnion_spanningSets, Measure.measure_univ_eq_zero] at hz
  apply ht
  rw [← Measure.measure_univ_eq_zero, h _ MeasurableSet.univ, hz, lintegral_zero_measure]

/-- Cauchy estimate with room for a disk about the evaluation point. -/
theorem disk_derivative_bound {f : ℂ → ℂ} {c w : ℂ} {R ρ M : ℝ}
    (hρ : 0 < ρ) (hw : ρ + dist w c < R)
    (hd : DifferentiableOn ℂ f (Metric.ball c R))
    (hb : ∀ z ∈ Metric.ball c R, ‖f z‖ ≤ M) :
    ‖deriv f w‖ ≤ M / ρ := by
  have hs := Metric.closedBall_subset_ball' hw
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
    (hd.diffContOnCl_ball hs) (fun z hz => hb z (hs (Metric.sphere_subset_closedBall hz)))

/-- Holomorphy of the expected difference on a disk. Apply to the entire
sample differences in §§4–5, using one integrable envelope on a common
full-measure event. Derivative measurability is explicit for powers. -/
theorem dominated_moment_holomorphic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : ℂ} {R : ℝ} {G : Ω → ℝ} (F : ℂ → Ω → ℂ)
    (hG : Integrable G μ)
    (hm : ∀ z ∈ Metric.ball c R, AEStronglyMeasurable (F z) μ)
    (hdm : ∀ z ∈ Metric.ball c R,
      AEStronglyMeasurable (fun ω => deriv (fun w => F w ω) z) μ)
    (hf : ∀ᵐ ω ∂μ, DifferentiableOn ℂ (fun z => F z ω) (Metric.ball c R) ∧
      ∀ z ∈ Metric.ball c R, ‖F z ω‖ ≤ G ω) :
    DifferentiableOn ℂ (fun z => ∫ ω, F z ω ∂μ) (Metric.ball c R) := by
  intro z hz
  let ρ := (R - dist z c) / 3
  have hl := Metric.mem_ball.mp hz
  have hρ : 0 < ρ := by unfold ρ; linarith
  have hroom : ∀ w ∈ Metric.ball z ρ, ρ + dist w c < R := by
    intro w hw
    have hdist := Metric.mem_ball.mp hw
    have he : 3 * ρ = R - dist z c := by unfold ρ; ring
    linarith [dist_triangle w z c]
  have hm' : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) μ :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) (fun w hw => hm w hw)
  have hi := hG.mono' (hm z hz) (hf.mono fun _ h => h.2 z hz)
  have hb : ∀ᵐ ω ∂μ, ∀ w ∈ Metric.ball z ρ,
      ‖deriv (fun y => F y ω) w‖ ≤ G ω / ρ := by
    filter_upwards [hf] with ω h w hw
    exact disk_derivative_bound hρ (hroom w hw) h.1 h.2
  have hd : ∀ᵐ ω ∂μ, ∀ w ∈ Metric.ball z ρ,
      HasDerivAt (fun y => F y ω) (deriv (fun y => F y ω) w) w := by
    filter_upwards [hf] with ω h w hw
    have hw' : w ∈ Metric.ball c R := Metric.mem_ball.mpr (by linarith [hroom w hw])
    exact (h.1.differentiableAt (Metric.isOpen_ball.mem_nhds hw')).hasDerivAt
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun w ω => deriv (fun y => F y ω) w)
    (Metric.ball_mem_nhds z hρ) hm' hi (hdm z hz) hb (hG.div_const ρ) hd
  exact key.2.differentiableAt.differentiableWithinAt

/-- The cancellation is inside the expectation. Taking k = 0 covers the
increment in Lemma 4.1. Taking k = 1 covers Proposition 5.1. No individual
moment at the pole is assumed finite. Applications use positive X,Y,Z. -/
theorem centered_powers_holomorphic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : ℂ} {R : ℝ} {G : Ω → ℝ} {X Y Z : Ω → ℝ} (k : ℂ)
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hG : Integrable G μ)
    (h : ∀ᵐ ω ∂μ, ∀ z ∈ Metric.ball c R,
      ‖Complex.exp (z * Real.log (X ω)) - Complex.exp (z * Real.log (Y ω))
        - k * Complex.exp (z * Real.log (Z ω))‖ ≤ G ω) :
    DifferentiableOn ℂ (fun z => ∫ ω, Complex.exp (z * Real.log (X ω)) -
      Complex.exp (z * Real.log (Y ω)) - k * Complex.exp (z * Real.log (Z ω)) ∂μ)
      (Metric.ball c R) := by
  let P (V : Ω → ℝ) (z : ℂ) (ω : Ω) := Complex.exp (z * Real.log (V ω))
  let D (V : Ω → ℝ) (z : ℂ) (ω : Ω) := P V z ω * (1 * (Real.log (V ω) : ℂ))
  let F (z : ℂ) (ω : Ω) := P X z ω - P Y z ω - k * P Z z ω
  have hp (V : Ω → ℝ) (z : ℂ) (ω : Ω) :
      HasDerivAt (fun w => P V w ω) (D V z ω) z :=
    ((hasDerivAt_id' z).mul_const (Real.log (V ω) : ℂ)).cexp
  have hd (z : ℂ) (ω : Ω) : HasDerivAt (fun w => F w ω)
      (D X z ω - D Y z ω - k * D Z z ω) z :=
    ((hp X z ω).sub (hp Y z ω)).sub ((hp Z z ω).const_mul k)
  apply dominated_moment_holomorphic F hG
  · intro z _
    apply Measurable.aestronglyMeasurable
    unfold F P
    fun_prop
  · intro z _
    simp_rw [fun ω => (hd z ω).deriv]
    apply Measurable.aestronglyMeasurable
    unfold D P
    fun_prop
  · filter_upwards [h] with ω hω
    exact ⟨(fun z _ => (hd z ω).differentiableAt.differentiableWithinAt), hω⟩

/-- Limiting coefficient of the meromorphic moment in (4.2).
N includes the initial scale factor, so N r = d(r). -/
theorem corner_pole {χ r : ℂ} {N : ℂ → ℂ}
    (ha : χ * r ≠ 0) (hN : ContinuousAt N r) :
    Tendsto (fun z => (r-z) * (N z / (1-Complex.exp (χ*z^2-(χ*r)*z))))
      (𝓝[≠] r) (𝓝 (N r / (χ*r))) := by
  let f : ℂ → ℂ := fun z => Complex.exp (χ*z^2-(χ*r)*z)
  have h0 : χ*r^2-(χ*r)*r = 0 := by ring
  have hf : HasDerivAt f (χ*r) r := by
    have dz := hasDerivAt_id' r
    have he := (((dz.pow 2).const_mul χ).sub (dz.const_mul (χ*r))).cexp
    simp only [Pi.sub_apply, Pi.pow_apply, h0, Complex.exp_zero] at he
    convert he using 1
    ring
  have hs := (tendsto_nhdsWithin_of_tendsto_nhds hN.tendsto).div hf.tendsto_slope ha
  refine hs.congr' (Filter.Eventually.of_forall ?_)
  intro z
  change N z / slope f r z = _
  rw [slope_def_field, div_div_eq_mul_div]
  unfold f
  change N z * (z-r) / (Complex.exp (χ*z^2-(χ*r)*z) - Complex.exp (χ*r^2-χ*r*r)) =
      (r-z) * (N z / (1-Complex.exp (χ*z^2-(χ*r)*z)))
  rw [h0, Complex.exp_zero, ← neg_sub 1 (Complex.exp _), ← neg_sub r z, div_neg]
  ring

/-- The near and far shell estimates, retaining a strict common rate
for the choices in §4.2. The variable b is the exterior drift. -/
theorem shell_margins {χ a b q v : ℝ} (hc : 0 < χ)
    (hb : 1+3*χ/4 ≤ b) (hq : χ*q ≤ a)
    (hv : 0 < v) (hv' : v ≤ 1/8) :
    χ*v^2-a*v+(2*χ*q-(a+χ/2))*v ≤ -(χ*v/8) ∧
    χ*v^2-(b-(1+χ/2))*v ≤ -(χ*v/8) ∧ -(χ*v/8) < 0 := by
  have h1 := mul_le_mul_of_nonneg_right hq hv.le
  have h2 := mul_le_mul_of_nonneg_right hb hv.le
  have h3 := mul_le_mul_of_nonneg_left hv' (mul_pos hc hv).le
  have h4 := mul_pos hc hv
  constructor
  · linarith only [h1,h3,h4]
  constructor
  · linarith only [h2,h3,h4]
  · linarith only [h4]

/-- Summing a family of nonnegative shell contributions under an
exponential upper bound. This excludes the default value of a divergent sum. -/
theorem mixed_geometric_bound {w : ℕ → ℝ} {C x : ℝ} (hx : 0 < x) (hc : 0 ≤ C)
    (h0 : ∀ n, 0 ≤ w n) (hw : ∀ n, w n ≤ C * Real.exp (-x) ^ n) :
    Summable w ∧ ∑' n, w n ≤ C * (1 + 1/x) := by
  have he := Real.exp_pos (-x)
  have hlt := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hs := (summable_geometric_of_lt_one he.le hlt).mul_left C
  have hw' := Summable.of_nonneg_of_le h0 hw hs
  refine ⟨hw', (hw'.tsum_le_tsum hw hs).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one he.le hlt]
  apply mul_le_mul_of_nonneg_left _ hc
  have hprod : (x+1) * Real.exp (-x) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) he.le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
  rw [← one_div, div_le_iff₀ (sub_pos.mpr hlt)]
  field_simp
  linarith only [hprod]

/-- Split the weight of the smaller vertex on a largest-vertex event. -/
theorem smaller_vertex_power {V W R q d : ℝ} (hV : 0 < V) (hW : 0 < W)
    (hle : W ≤ V) (hr : W ≤ R) (hd : 0 ≤ d) (hq : d ≤ q) :
    W ^ q ≤ V ^ (q-d) * R ^ d := by
  calc
    _ = W ^ (q-d) * W ^ d := by rw [← Real.rpow_add hW, sub_add_cancel]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hW.le hle (sub_nonneg.mpr hq))
      (Real.rpow_le_rpow hW.le hr hd)
      (Real.rpow_nonneg hW.le _) (Real.rpow_nonneg hV.le _)

/-- One integrable upper bound on the whole disk, including Re z ≥ r. -/
theorem vertex_envelope {V R q r d δ u : ℝ} (hV : 0 < V) (hR : 0 < R)
    (hlo : r-δ ≤ q) (hhi : q ≤ r+δ) (hd : 0 ≤ d) (hu : d ≤ u) :
    V ^ (q-d) * R ^ d ≤
      (V ^ (r-δ-d) + V ^ (r+δ-d)) * (1 + R ^ u) := by
  have hl : V ^ (q-d) ≤ V ^ (r-δ-d) + V ^ (r+δ-d) := by
    rcases le_total V 1 with hv | hv
    · exact (Real.rpow_le_rpow_of_exponent_ge hV hv (by linarith)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hV.le _))
    · exact (Real.rpow_le_rpow_of_exponent_le hv (by linarith)).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hV.le _))
  have hr : R ^ d ≤ 1 + R ^ u := by
    rcases le_total R 1 with hr | hr
    · exact (Real.rpow_le_one hR.le hr hd).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hR.le _))
    · exact (Real.rpow_le_rpow_of_exponent_le hr hu).trans
        (le_add_of_nonneg_left zero_le_one)
  exact mul_le_mul hl hr (Real.rpow_nonneg hR.le _) ((Real.rpow_nonneg hV.le _).trans hl)

/-- Logarithmic derivative at r-e with the field held fixed.
The hypotheses bound the two remainder values B and B' separately. -/
theorem pole_mean_error {c e B D M N : ℝ} (hc : 0 < c) (he : 0 < e)
    (hb : |B| ≤ M) (hd : |D| ≤ N) (hs : e*M ≤ c/2) :
    |(c/e^2+D)/(c/e+B)-1/e| ≤ 2*(M+e*N)/c := by
  have hlow : c/2 ≤ c+e*B := by
    have h := mul_le_mul_of_nonneg_left ((neg_le_abs B).trans hb) he.le
    linarith
  have hden : 0 < c+e*B := by linarith
  have hden' : 0 < c/e+B := by
    apply pos_of_mul_pos_left _ he.le
    convert hden using 1
    field_simp
  have hid : (c/e^2+D)/(c/e+B)-1/e = (e*D-B)/(c+e*B) := by
    field_simp
    ring
  have hn : |e*D-B| ≤ M+e*N := by
    have h := abs_sub (e*D) B
    rw [abs_mul, abs_of_pos he] at h
    linarith only [h, hb, mul_le_mul_of_nonneg_left hd he.le]
  rw [hid, abs_div, abs_of_pos hden, div_le_div_iff₀ hden hc]
  nlinarith only [mul_le_mul_of_nonneg_right hn hc.le,
    mul_le_mul_of_nonneg_left hlow ((abs_nonneg _).trans hn)]

/-- The L1 step in (5.2). No equality of the normalizing constants is needed. -/
theorem normalize_L1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hg0 : ∀ᵐ ω ∂μ, 0 ≤ g ω)
    (ha : 0 < ∫ ω, f ω ∂μ) (hb : 0 < ∫ ω, g ω ∂μ) :
    (∫ ω, |f ω / (∫ x, f x ∂μ) - g ω / (∫ x, g x ∂μ)| ∂μ) ≤
      2 * (∫ ω, |f ω - g ω| ∂μ) / (∫ x, f x ∂μ) := by
  let a := ∫ ω, f ω ∂μ
  let b := ∫ ω, g ω ∂μ
  let D := ∫ ω, |f ω - g ω| ∂μ
  change 0 < a at ha
  change 0 < b at hb
  have hD : |a-b| ≤ D := by
    unfold a b D
    rw [← integral_sub hf hg]
    exact abs_integral_le_integral_abs
  have hpt : ∀ᵐ ω ∂μ, |f ω/a-g ω/b| ≤ |f ω-g ω|/a + (|a-b|/(a*b))*g ω := by
    filter_upwards [hg0] with ω hw
    refine (abs_sub_le (f ω/a) (g ω/a) (g ω/b)).trans ?_
    rw [← sub_div, abs_div, abs_of_pos ha]
    have he : g ω/a-g ω/b = (b-a)/(a*b) * g ω := by field_simp
    rw [he, abs_mul, abs_of_nonneg hw, abs_div, abs_sub_comm b a,
        abs_of_pos (mul_pos ha hb)]
  have hint := ((hf.div_const a).sub (hg.div_const b)).abs
  have hint' := ((hf.sub hg).abs.div_const a).add (hg.const_mul (|a-b|/(a*b)))
  refine (integral_mono_ae hint hint' hpt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add ((hf.sub hg).abs.div_const a) (hg.const_mul (|a-b|/(a*b))),
    integral_div, integral_const_mul]
  change D/a+(|a-b|/(a*b))*b ≤ 2*D/a
  have he : |a-b|/(a*b)*b = |a-b|/a := by field_simp
  rw [he, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hD]) ha.le

end LQGEntropy
end

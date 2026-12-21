module

public import Perimeter
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

/-! Bounds for the discrete operator, volume change, and the first positive depth.
The map law, quadrature errors and analytic coefficient estimates are external. -/

open Real Filter Topology
noncomputable section
namespace Reversal

/-- The relative residual estimate in Lemma 13.3, by iterating a positive
series on a weight f. No bound on the inverse is assumed. Use the error
sequence e, residual d and exact solution w. The kernel may be infinite. -/
theorem weighted_residual {ι : Type*} {K : ι → ι → ℝ} {f w e d : ι → ℝ}
    {q ε C : ℝ} (hq : 0 ≤ q) (h1 : q < 1) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hK : ∀ i j, 0 ≤ K i j) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, Summable fun j => K i j * f j)
    (hbound : ∀ i, ∑' j, K i j * f j ≤ q * f i)
    (he : ∀ i, |e i| ≤ C * f i) (hd : ∀ i, |d i| ≤ ε)
    (hs : ∀ i, HasSum (fun j => K i j * w j) (w i - 1))
    (ht : ∀ i, HasSum (fun j => K i j * e j) (e i - d i)) (i : ι) :
    |e i| ≤ ε * w i := by
  have h : ∀ n : ℕ, ∀ k, |e k| ≤ ε * w k + C * q^n * f k := by
    intro n
    induction n with
    | zero =>
      intro k
      simpa only [pow_zero, mul_one] using
        (he k).trans (le_add_of_nonneg_left (mul_nonneg hε (hw k)))
    | succ n ih =>
      intro k
      have hc : 0 ≤ C * q^n := mul_nonneg hC (pow_nonneg hq n)
      have hmajor := ((hs k).mul_left ε).add ((hf k).hasSum.mul_left (C * q^n))
      have hh : |e k - d k| ≤ ε * (w k - 1) + C * q^n * (∑' j, K k j * f j) := by
        have hrow : ∀ j, |K k j * e j| ≤ ε * (K k j * w j) + C * q^n * (K k j * f j) := by
          intro j
          rw [abs_mul, abs_of_nonneg (hK k j)]
          refine (mul_le_mul_of_nonneg_left (ih j) (hK k j)).trans_eq ?_
          ring
        apply abs_le.mpr
        constructor
        · exact hasSum_le (fun j => (abs_le.mp (hrow j)).1) hmajor.neg (ht k)
        · exact hasSum_le (fun j => (abs_le.mp (hrow j)).2) (ht k) hmajor
      rw [pow_succ]
      have htri := abs_add_le (e k - d k) (d k)
      rw [sub_add_cancel] at htri
      linarith [hd k, mul_le_mul_of_nonneg_left (hbound k) hc]
  have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one hq h1).const_mul C
  have hl := ((htend.mul_const (f i)).const_add (ε * w i))
  simpa using ge_of_tendsto hl (Eventually.of_forall (fun n => h n i))

/-- The positive inhomogeneous term forces strict contraction in Lemma 13.4
once the lower-limit inequality has been obtained. -/
theorem strict_gap {a b M u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hl : a + b*u ≤ M*u) : a/u ≤ M-b ∧ b < M := by
  have hh : a/u ≤ M-b := (div_le_iff₀ hu).mpr (by linarith)
  exact ⟨hh, sub_pos.mp ((div_pos ha hu).trans_le hh)⟩

/-- The cancellation after integration of the volume change in Lemma 13.5,
including a remainder uniform in the ratio. Put x = r^δ, J = J(r). -/
theorem uniform_cancellation {b x J : ℝ} (hb : 0 ≤ b) (h : b ≤ 1/2)
    (hx : 0 ≤ x) (hJ : x ≤ J) (hu : J ≤ 1) :
    let y := (1-b*x)*(1-b)/((1-b)*(1-b*J)) - (1+b*(J-x))
    0 ≤ y ∧ y ≤ 2*b^2 := by
  have h0 : 0 < 1-b := by linarith
  have h1 : 1/2 ≤ 1-b*J := by nlinarith
  have h2 : 0 < 1-b*J := by linarith
  dsimp
  have hid : (1-b*x)*(1-b)/((1-b)*(1-b*J)) - (1+b*(J-x)) =
      b^2 * (J*(J-x)) / (1-b*J) := by
    field_simp
    ring
  rw [hid]
  have h3 : 0 ≤ J := hx.trans hJ
  have h4 : J*(J-x) ≤ 1 :=
    (mul_le_mul hu (show J-x ≤ 1 by linarith) (sub_nonneg.mpr hJ) zero_le_one).trans_eq
      (one_mul 1)
  constructor
  · exact div_nonneg (mul_nonneg (sq_nonneg b) (mul_nonneg h3 (sub_nonneg.mpr hJ))) h2.le
  · rw [div_le_iff₀ h2]
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg b),
      mul_le_mul_of_nonneg_left h1 (sq_nonneg b)]

/-- Strict version of the Gamma bound at both arguments in Lemma 13.5. -/
theorem gamma_lower {x : ℝ} (hx : 0 < x) (h1 : x < 1) : 1 < Gamma x := by
  have hg := Gamma_strictAntiOn_Ioc (show x ∈ Set.Ioc (0:ℝ) 1 from ⟨hx,h1.le⟩)
    (show (1:ℝ) ∈ Set.Ioc (0:ℝ) 1 by norm_num) h1
  rwa [Gamma_one] at hg

/-- An explicit bound using Mathlib's Gamma and real exponentiation. -/
theorem gamma_endpoint :
    √π * (2:ℝ) ^ (2/3:ℝ) / ((1+√3/2)*Gamma (5/6)*Gamma (2/3)) < 35/18 := by
  have hp : √π < 2 := (sqrt_lt' (by norm_num)).mpr (by linarith [pi_lt_four])
  have ht : (5:ℝ)/3 ≤ √3 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hpow : (2:ℝ) ^ (2/3:ℝ) < 8/5 := by
    apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [show (2/3:ℝ) * ↑(3:ℕ) = 2 by norm_num, Real.rpow_two]
  have hgt := gamma_lower (x:=5/6) (by norm_num) (by norm_num)
  have hgs := gamma_lower (x:=2/3) (by norm_num) (by norm_num)
  have hbase : 11/6 ≤ (1+√3/2) := by linarith
  have hd : 11/6 ≤ (1+√3/2)*Gamma (5/6)*Gamma (2/3) := by
    calc
      _ = 11/6 * 1 * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hbase hgt.le zero_le_one (by positivity))
        hgs.le zero_le_one (mul_nonneg (by positivity) (by linarith))
  rw [div_lt_iff₀ (by linarith : 0 < (1+√3/2)*Gamma (5/6)*Gamma (2/3))]
  linarith [mul_le_mul hp.le hpow.le (by positivity) (by norm_num : (0:ℝ) ≤ 2)]


/-- The leading profile scale and a smaller remainder may both be
differenced before taking their ratio. The two vanishing estimates
are separate assumptions. -/
theorem normalized_slope {h S E : ℕ → ℝ} {H a c : ℝ}
    (hh : ∀ n, h n = H + c * S n + E n) (hc : c ≠ 0)
    (hp : ∀ᶠ n in atTop, 0 < S n)
    (hv : Tendsto (fun n => E n/S n) atTop (𝓝 0))
    (hs : Tendsto (fun n : ℕ => (n:ℝ)*(S (n+1)-S n)/S n) atTop (𝓝 (-a)))
    (hd : Tendsto (fun n : ℕ => (n:ℝ)*(E (n+1)-E n)/S n) atTop (𝓝 0)) :
    Tendsto (fun n => (h n-H)/S n) atTop (𝓝 c) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*(h (n+1)-h n)/(h n-H)) atTop (𝓝 (-a)) := by
  have hm : Tendsto (fun n => (h n-H)/S n) atTop (𝓝 c) := by
    have hu := hv.const_add c
    rw [add_zero] at hu
    apply hu.congr'
    filter_upwards [hp] with n hn
    rw [hh n]
    field_simp
    ring
  refine ⟨hm, ?_⟩
  have hnum := ((hs.const_mul c).add hd).div hm hc
  rw [add_zero, mul_comm c, mul_div_cancel_right₀ _ hc] at hnum
  apply hnum.congr'
  filter_upwards [hp] with n hn
  dsimp
  rw [hh (n+1), hh n, ← mul_div_assoc, ← add_div, div_div_div_cancel_right₀ hn.ne']
  congr 1
  ring

/-- Corollary 13.7 using a common base scale. The positive prefactor
includes the normalization and all fixed-depth factors. -/
theorem opposite_brackets {h g S : ℕ → ℝ} {H M c : ℝ}
    (hc : 0 < c) (hp : ∀ᶠ n in atTop, 0 < S n) (hm : 0 < M)
    (hu : M ≤ √π * (2:ℝ) ^ (2/3:ℝ) / ((1+√3/2)*Gamma (5/6)*Gamma (2/3)))
    (he : Tendsto (fun n => (h n-H)/S n) atTop
      (𝓝 (c * (4*(1/2)/(2+1/3)*M - 5/3))))
    (ge : Tendsto (fun n => (g n-H)/S n) atTop
      (𝓝 (c * (4*(1/2)/(2+1/3)*M))))
    (hs : Tendsto (fun n : ℕ => (n:ℝ)*(h (n+1)-h n)/(h n-H)) atTop (𝓝 (-(1/3:ℝ))))
    (gs : Tendsto (fun n : ℕ => (n:ℝ)*(g (n+1)-g n)/(g n-H)) atTop (𝓝 (-(1/3:ℝ)))) :
    ∀ᶠ n in atTop, h n < h (n+1) ∧ h (n+1) < H ∧ H < g (n+1) ∧ g (n+1) < g n := by
  have ht := Perimeter.endpoint_loss (hu.trans_lt gamma_endpoint)
  have ha : (0:ℝ) < 1/3 := by norm_num
  have lo := (Perimeter.fixed_bracket ha hp he hs).1 (mul_neg_of_pos_of_neg hc (by linarith))
  have hi := (Perimeter.fixed_bracket ha hp ge gs).2 (by positivity)
  filter_upwards [lo,hi] with n l r
  exact ⟨l.1,l.2,r.1,r.2⟩

/-- Detailed balance for the time-zero kernel with matrix entry
i ρⱼ/(i+j) and weight ρᵢ/i. -/
theorem kernel_symmetry {i j : ℝ} (hi : 0 < i) (hj : 0 < j) (a b : ℝ) :
    (a/i)*(i/(i+j)*b) = (b/j)*(j/(j+i)*a) := by
  rw [add_comm j i]
  field_simp

/-- A reversible kernel and a positive harmonic sequence supply
the invariant weights in the one-split test. -/
theorem invariant_weights {ι : Type*} {K : ι → ι → ℝ} {μ f : ι → ℝ}
    (hs : ∀ i j, μ i * K i j = μ j * K j i)
    (hh : ∀ i, HasSum (fun j => K i j * f j) (f i)) (j : ι) :
    HasSum (fun i => μ i * f i * K i j) (μ j * f j) := by
  apply ((hh j).mul_left (μ j)).congr_fun
  intro i
  calc
    _ = μ i * K i j * f i := by ring
    _ = _ := by rw [hs i j]; ring

/-- Absolute convergence of the transformed double series follows
from a single weighted summability condition on the remainder. -/
theorem weighted_fubini {ι : Type*} {K : ι → ι → ℝ} {w f : ι → ℝ}
    (hn : ∀ i j, 0 ≤ w i * K i j) (hw : ∀ i, 0 ≤ w i)
    (hi : ∀ j, HasSum (fun i => w i * K i j) (w j))
    (hf : Summable fun i => w i * f i) :
    Summable (Function.uncurry fun j i => w i * K i j * f j) := by
  have hs (j) : HasSum (fun i => ‖w i * K i j * f j‖) (|w j * f j|) := by
    rw [abs_mul, abs_of_nonneg (hw j)]
    apply ((hi j).mul_right |f j|).congr_fun
    intro i
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn i j)]
  apply Summable.of_norm
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun j => (hs j).summable, ?_⟩
  simpa only [Function.uncurry_apply_pair, (hs _).tsum_eq] using
    (show Summable (fun j => ∑' i, ‖w i * K i j * f j‖) from by
      simp_rw [fun j => (hs j).tsum_eq]
      exact hf.abs)

/-- The cancellation in Proposition 14.5. The input f here is the
remainder after removal of the leading solution. -/
theorem invariant_cancel {ι : Type*} {K : ι → ι → ℝ} {w f : ι → ℝ}
    (hn : ∀ i j, 0 ≤ w i * K i j) (hw : ∀ i, 0 ≤ w i)
    (hi : ∀ j, HasSum (fun i => w i * K i j) (w j))
    (hf : Summable fun i => w i * f i) :
    HasSum (fun i => w i * (f i - ∑' j, K i j * f j)) 0 := by
  let g (j i : ι) := w i * K i j * f j
  have h : Summable (Function.uncurry g) := weighted_fubini hn hw hi hf
  have he : ∑' i, ∑' j, g j i = ∑' i, w i * f i := by
    rw [h.tsum_comm]
    exact tsum_congr (fun j => ((hi j).mul_right (f j)).tsum_eq)
  have hu : HasSum (fun i => ∑' j, g j i) (∑' i, w i * f i) :=
    he ▸ (show HasSum (fun i => ∑' j, g j i) (∑' i, ∑' j, g j i) from
      h.prod_symm.prod.hasSum)
  have hh := hf.hasSum.sub hu
  rw [sub_self] at hh
  apply hh.congr_fun
  intro i
  simp only [g, mul_sub, ← tsum_mul_left, mul_assoc]


/-- Extract the coefficient from the weighted sum of the one-split source.
The row equation is for the smaller remainder after removing the growing
solution, so the divergent leading solution is never summed. -/
theorem coefficient_test {ι : Type*} {K : ι → ι → ℝ} {w f u : ι → ℝ}
    {A c r v : ℝ} (hn : ∀ i j, 0 ≤ w i * K i j) (hw : ∀ i, 0 ≤ w i)
    (hi : ∀ j, HasSum (fun i => w i * K i j) (w j))
    (hf : Summable fun i => w i * f i)
    (hs : Summable w) (hp : 0 < ∑' i, w i)
    (hu : Summable fun i => w i * u i)
    (he : ∀ i, f i - ∑' j, K i j * f j = u i - (A/c + v*r/(1-r))) :
    A/c = (∑' i, w i * u i)/(∑' i, w i) - v*r/(1-r) := by
  have hh := invariant_cancel hn hw hi hf
  have hz := (hu.hasSum.sub (hs.hasSum.mul_right (A/c + v*r/(1-r))))
  have ht : (∑' i, w i * u i) - (∑' i, w i) * (A/c + v*r/(1-r)) = 0 := by
    apply hz.unique
    apply hh.congr_fun
    intro i
    rw [he i, mul_sub]
  rw [eq_sub_iff_add_eq, eq_div_iff hp.ne']
  linarith

/-- A bounded rounding error in an expansion with a square-root term
leaves the first-order location unchanged. -/
theorem first_scale {k X R : ℕ → ℝ} {C q y : ℝ}
    (hx : Tendsto X atTop atTop) (hc : ∀ᶠ i in atTop, |R i| ≤ C)
    (hk : ∀ᶠ i in atTop, k i = 1 + q * X i + y * √(X i) + R i) :
    Tendsto (fun i => k i / X i) atTop (𝓝 q) := by
  have h0 := hx.eventually (eventually_gt_atTop 0)
  have ht : Tendsto (fun i => R i/X i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds.div_atTop (a := -C) hx)
      (tendsto_const_nhds.div_atTop (a := C) hx)
    · filter_upwards [hc,h0] with i hi hp
      exact div_le_div_of_nonneg_right (abs_le.mp hi).1 hp.le
    · filter_upwards [hc,h0] with i hi hp
      exact div_le_div_of_nonneg_right (abs_le.mp hi).2 hp.le
  have hg : Tendsto (fun i => y / √(X i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hx)
  have hh : Tendsto (fun i => 1 / X i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hx
  have hm := (((hh.add_const q).add hg).add ht)
  simp only [zero_add, add_zero] at hm
  apply hm.congr'
  filter_upwards [h0,hk] with i hp hi
  have he := Real.sq_sqrt hp.le
  have hu := Real.sqrt_pos_of_pos hp
  rw [hi]
  field_simp
  nlinarith [congrArg (fun t => y*t) he]

/-- Consequence of the strict gap between the two depth scales. -/
theorem below_window {k X : ℕ → ℝ} {q l : ℝ} (hq : q < l)
    (hx : ∀ᶠ n in atTop, 0 < X n)
    (hk : Tendsto (fun n => k n / X n) atTop (𝓝 q)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, k n < (l-d)*X n := by
  refine ⟨(l-q)/2, by linarith, ?_⟩
  filter_upwards [hx, hk.eventually (gt_mem_nhds (show q < l-(l-q)/2 by linarith))]
    with n hn h
  exact (div_lt_iff₀ hn).mp h


/-- Corollary 13.8 at the level of the two deterministic expansions.
The same identity can be used on the scaled differences. -/
theorem mixed_bias {a : ℝ} (ha : 0 < a) (l t H e f : ℝ) :
    l/a * (H+(l-a)*t+e) + (1-l/a) * (H+l*t+f) =
      H + (l/a * e + (1-l/a) * f) := by
  field_simp
  ring

/-- The common error envelope survives the convex combination. -/
theorem mixed_bound {a l e f R : ℝ} (hl : 0 < l) (ha : l < a)
    (he : |e| ≤ R) (hf : |f| ≤ R) (t H : ℝ) :
    |l/a * (H+(l-a)*t+e) + (1-l/a) * (H+l*t+f) - H| ≤ R := by
  have hp := hl.trans ha
  have hm := (div_lt_one hp).mpr ha
  rw [mixed_bias hp, add_sub_cancel_left]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (div_pos hl hp), abs_of_pos (sub_pos.mpr hm)]
  linarith [mul_le_mul_of_nonneg_left he (div_pos hl hp).le,
    mul_le_mul_of_nonneg_left hf (sub_pos.mpr hm).le]
end Reversal

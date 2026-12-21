module

public import MapSize

@[expose] public section

/-! Deterministic parts of the simultaneous limit and the fixed-depth sign.
The distributional inputs, including the forest model, are external. -/

open Finset Filter Real Topology
noncomputable section
namespace Perimeter

/-- Combining the early, surviving and stopped terms of Theorem 11.1
after canceling the pointed mean shift. The letters U and A are log volumes. -/
theorem centered_limit {U Z J D F : ℕ → ℝ} {u a l c b d x : ℝ}
    (hu : Tendsto U atTop (𝓝 u))
    (hz : Tendsto Z atTop (𝓝 ((1-x)*(a-l-c))))
    (hj : Tendsto J atTop (𝓝 ((1-x)*(u-a+c-b))))
    (hd : Tendsto D atTop (𝓝 (x*d)))
    (hf : Tendsto F atTop (𝓝 x)) :
    Tendsto (fun i => U i - b - Z i - J i - D i + b * F i) atTop
      (𝓝 ((1-x)*l + x*(u-d))) := by
  have h := ((((hu.sub_const b).sub hz).sub hj).sub hd).add (hf.const_mul b)
  convert h using 2
  ring

/-- Averaged convergence with a divergent positive series of weights.
Take w n = n^r P(V=n) in the exact-count comparison. -/
theorem weighted_counts {w h : ℕ → ℝ} (hn : ∀ n, 0 ≤ w n) (hw : ¬ Summable w)
    (hs : Summable (fun i => w i * h i)) :
    Tendsto (fun n => (∑ i ∈ range n, w i * h i) / (∑ i ∈ range n, w i))
      atTop (𝓝 0) :=
  hs.tendsto_sum_tsum_nat.div_atTop
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg hn).mp hw)

/-- The sharp finite Jensen step after conditional factorization.
The hypotheses are inequalities on the realized conditional means. -/
theorem split_means {ι : Type*} (s : Finset ι) {u v : ι → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hu : ∀ i ∈ s, 0 ≤ u i)
    (hv : ∀ i ∈ s, 0 ≤ v i)
    (hc : ∀ i ∈ s, v i ≤ ∑ j ∈ s, u j) :
    ∑ i ∈ s, u i * (v i)^t ≤ (∑ i ∈ s, u i)^(1+t) := by
  rw [Real.rpow_add' (sum_nonneg hu) (by linarith : (1:ℝ)+t ≠ 0),
    Real.rpow_one, sum_mul]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hv i hi) (hc i hi) ht) (hu i hi)

/-- An eventual strictly positive coefficient bounds the error away from
the sign boundary. No limit of the coefficient itself is required. -/
theorem window_gain {h k c : ℕ → ℝ} {δ : ℝ} (hd : 0 < δ)
    (hl : ∀ᶠ n in atTop, δ ≤ c n)
    (he : Tendsto (fun n : ℕ => (n : ℝ) * (k n - h n) - c n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, h n < k n := by
  filter_upwards [hl, he.eventually (lt_mem_nhds (neg_lt_zero.mpr hd)),
      eventually_gt_atTop 0] with n hn hr hn'
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn'
  exact sub_pos.mp (pos_of_mul_pos_right (by linarith : 0 < (n:ℝ)*(k n-h n)) hp.le)

/-- Adjacent depths use the same initial segment. The distance estimate
applies to coupled variables in L1, with no common limit law assumed. -/
theorem shared_prefix {E : Type*} [PseudoMetricSpace E]
    {a b : ℕ → E} {u v : ℕ → ℕ → E}
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, dist (a n) (u j n) < ε)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, dist (b n) (v j n) < ε)
    (h : ∀ j, Tendsto (fun n => dist (u j n) (v j n)) atTop (𝓝 0)) :
    Tendsto (fun n => dist (a n) (b n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨j,hj,hk⟩ := ((ha _ hp).and (hb _ hp)).exists
  filter_upwards [hj, hk, (h j).eventually (gt_mem_nhds hp)] with n h1 h2 h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  rw [dist_comm (b n) (v j n)] at h2
  linarith [dist_triangle (a n) (u j n) (b n), dist_triangle (u j n) (v j n) (b n)]

/-- The switch in the two decay exponents, including the equality case. -/
theorem threshold {κ : ℝ} (hk : 0 < κ) :
    (3/2 - 4/κ ≤ 1 - 2*(3/2 - 4/κ)) ↔ κ ≤ 24/7 := by
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    field_simp
    linarith

/-- Positivity of the continuum correction in the one-loop calculation.
Here x is the ratio of the two tree parameters, d is the positive exponent. -/
theorem correction_positive {x d : ℝ} (hx : 0 < x) (hu : x < 1) (hd : 0 < d) :
    x ^ d < (2/(2+d)) * ((1 - x ^ ((2:ℝ)+d))/(1-x^2)) := by
  have hp := Real.rpow_pos_of_pos hx d
  have he := Real.add_one_lt_exp (ne_of_gt (neg_pos.mpr (mul_neg_of_neg_of_pos
    (Real.log_neg hx hu) hd)))
  rw [Real.exp_neg, ← Real.rpow_def_of_pos hx] at he
  have hlog := Real.log_le_sub_one_of_pos (sq_pos_of_pos hx)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have ht : (1 + d * (1-x^2)/2) * x ^ d < 1 := by
    have h1 : 1 + d * (1-x^2)/2 ≤ -(Real.log x*d) + 1 := by
      linarith [mul_le_mul_of_nonneg_right hlog hd.le]
    have h2 := mul_lt_mul_of_pos_right (h1.trans_lt he) hp
    rwa [inv_mul_cancel₀ hp.ne'] at h2
  have hden : 0 < 1-x^2 := by nlinarith
  have hd' : 0 < 2+d := by positivity
  rw [Real.rpow_add hx, Real.rpow_two]
  field_simp
  linarith

/-- The grouped-address loss is strictly larger at the common exponent. -/
theorem endpoint_loss {M : ℝ} (hM : M < 35/18) :
    0 < 5/3 - 4*(1/2 : ℝ)/(2+1/3) * M := by linarith

/-- Application to the resolvent on bounded input sequences. The two
comparisons concern only the residual and the two constant sequences.
This does not require an operator on all (possibly unbounded) inputs. -/
theorem positive_inverse {ι : Type*} (L : (ι → ℝ) → ι → ℝ)
    {r : ι → ℝ} {ε : ℝ} (hr : ∀ i, |r i| ≤ ε)
    (hm : ∀ a : ℝ, (r ≤ (fun _ => a) → L r ≤ L (fun _ => a)) ∧
      ((fun _ => a) ≤ r → L (fun _ => a) ≤ L r))
    (hc : ∀ a i, L (fun _ => a) i = a * L (fun _ => 1) i) (i : ι) :
    |L r i| ≤ ε * L (fun _ => 1) i := by
  have hi := (hm ε).1 (fun j => (abs_le.mp (hr j)).2) i
  have lo := (hm (-ε)).2 (fun j => (abs_le.mp (hr j)).1) i
  rw [hc] at hi
  rw [hc, neg_mul] at lo
  exact abs_le.mpr ⟨lo, hi⟩

/-- A finite Volterra-type error inequality. -/
theorem contraction_error {M B u e : ℝ} (hb : B < M)
    (h : M*u ≤ B*u + e) : u ≤ e/(M-B) := by
  apply (le_div_iff₀ (sub_pos.mpr hb)).mpr
  linarith

/-- Recover the direction of adjacent comparisons from the signed
correction and its logarithmic slope. No differentiation of an o term. -/
theorem sign_of_slope {h : ℕ → ℝ} {H a : ℝ} (ha : 0 < a)
    (hs : Tendsto (fun n : ℕ => (n:ℝ)*(h (n+1)-h n)/(h n-H)) atTop (𝓝 (-a))) :
    ∀ᶠ n in atTop, (h n < H ∧ h n < h (n+1)) ∨ (H < h n ∧ h (n+1) < h n) := by
  filter_upwards [hs.eventually (gt_mem_nhds (neg_lt_zero.mpr ha)),
    eventually_gt_atTop 0] with n hn hp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hp
  rcases div_neg_iff.mp hn with hh | hh
  · left
    exact ⟨sub_neg.mp hh.2, sub_pos.mp (pos_of_mul_pos_right hh.1 hn'.le)⟩
  · right
    exact ⟨sub_pos.mp hh.2, sub_neg.mp (neg_of_mul_neg_right hh.1 hn'.le)⟩

/-- Once the sign of the normalized correction is known, the next
value also lies on that side of the limit for every sufficiently large n. -/
theorem fixed_bracket {h s : ℕ → ℝ} {H a c : ℝ} (ha : 0 < a)
    (hp : ∀ᶠ n in atTop, 0 < s n)
    (he : Tendsto (fun n => (h n-H)/s n) atTop (𝓝 c))
    (hs : Tendsto (fun n : ℕ => (n:ℝ)*(h (n+1)-h n)/(h n-H)) atTop (𝓝 (-a))) :
    (c < 0 → ∀ᶠ n in atTop, h n < h (n+1) ∧ h (n+1) < H) ∧
    (0 < c → ∀ᶠ n in atTop, H < h (n+1) ∧ h (n+1) < h n) := by
  constructor
  · intro hc
    have hb : ∀ᶠ n in atTop, h n < H := by
      filter_upwards [hp, he.eventually (gt_mem_nhds hc)] with n hn hu
      exact sub_neg.mp ((div_neg_iff.mp hu).resolve_left (fun t => (not_lt.mpr hn.le) t.2)).1
    filter_upwards [hb, (tendsto_add_atTop_nat 1).eventually hb, sign_of_slope ha hs]
      with n h1 h2 h3
    exact ⟨(h3.resolve_right (fun t => (not_lt.mpr h1.le) t.1)).2, h2⟩
  · intro hc
    have hb : ∀ᶠ n in atTop, H < h n := by
      filter_upwards [hp, he.eventually (lt_mem_nhds hc)] with n hn hu
      exact sub_pos.mp ((div_pos_iff.mp hu).resolve_right (fun t => (not_lt.mpr hn.le) t.2)).1
    filter_upwards [hb, (tendsto_add_atTop_nat 1).eventually hb, sign_of_slope ha hs]
      with n h1 h2 h3
    exact ⟨h2, (h3.resolve_left (fun t => (not_lt.mpr h1.le) t.1)).2⟩

end Perimeter

module

public import Exploration

@[expose] public section

/-! Deterministic and series steps in the comparison of map sizes.
The distributional estimates in the paper are hypotheses where indicated. -/

open Real Finset Filter Topology
noncomputable section
namespace MapSize

/-- The entropy numerator left after removing a largest address of size M.
R counts vertices in the remaining addresses. -/
theorem large_address {M R : ℝ} (hm : 0 < M) (hr : 0 ≤ R) :
    M * log ((M + R) / M) ≤ R := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (add_pos_of_pos_of_nonneg hm hr) hm)) hm.le
  exact h.trans (le_of_eq (by field_simp; ring))

/-- Numerator of the entropy is the size times the entropy.
This bound holds for every distinguished cell i and integral or real counts ≥ 1. -/
theorem address_entropy {ι : Type*} [DecidableEq ι] (I : Finset ι)
    {v : ι → ℝ} (hv : ∀ j ∈ I, 1 ≤ v j) {i : ι} (hi : i ∈ I)
    {V : ℝ} (ht : ∑ j ∈ I, v j = V) :
    ∑ j ∈ I, v j * log (V / v j) ≤ (V - v i) * (1 + log V) := by
  have hp (j) (hj : j ∈ I) : 0 < v j := lt_of_lt_of_le zero_lt_one (hv j hj)
  have hle : v i ≤ V := ht ▸ single_le_sum (fun j hj => (hp j hj).le) hi
  have hV := lt_of_lt_of_le (hp i hi) hle
  have hmain : v i * log (V / v i) ≤ V - v i := by
    simpa only [add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right] using large_address (hp i hi) (sub_nonneg.mpr hle)
  have hs : ∑ j ∈ I.erase i, v j = V - v i :=
    eq_sub_of_add_eq ((sum_erase_add I v hi).trans ht)
  have hb : ∑ j ∈ I.erase i, v j * log (V / v j) ≤ (V - v i) * log V := by
    rw [← hs, Finset.sum_mul]
    apply sum_le_sum
    intro j hj
    have h := mem_of_mem_erase hj
    rw [log_div hV.ne' (hp j h).ne']
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (log_nonneg (hv j h))) (hp j h).le
  rw [← sum_erase_add I _ hi]
  linarith

/-- A divergent ordinary weighted moment and a finite entropy-weighted moment
exclude any eventual positive lower bound on the conditional means. -/
theorem arbitrarily_small {w h : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hd : ¬ Summable w) (hc : Summable (fun n => w n * h n))
    {δ : ℝ} (hδ : 0 < δ) (m : ℕ) : ∃ n ≥ m, h n < δ := by
  by_contra! hbad
  apply hd
  apply (summable_nat_add_iff m).mp
  have hs := (summable_nat_add_iff m).mpr hc
  apply Summable.of_nonneg_of_le (fun n => hw (n+m)) _ (hs.mul_left δ⁻¹)
  intro n
  change w (n+m) ≤ δ⁻¹ * (w (n+m) * h (n+m))
  rw [le_inv_mul_iff₀ hδ, mul_comm δ]
  exact mul_le_mul_of_nonneg_left (hbad (n+m) (by omega)) (hw _)

/-- The positivity assumption can be as weak as positivity at arbitrarily large sizes. -/
theorem downward_steps {w h : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hd : ¬ Summable w) (hc : Summable (fun n => w n * h n))
    (hp : ∀ m, ∃ n ≥ m, 0 < h n) (m : ℕ) : ∃ n ≥ m, h (n+1) < h n := by
  by_contra! hbad
  obtain ⟨i,hi,hi'⟩ := hp m
  obtain ⟨j,hj,hj'⟩ := arbitrarily_small hw hd hc hi' i
  have inc (k : ℕ) (hk : i ≤ k) : h i ≤ h k := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (hbad k (hi.trans hk))
  exact (not_lt_of_ge (inc j hj)) hj'

/-- Positive-part comparison used for the divergent moment test.
A is the expected sum of child powers and B the sum of expected child volumes. -/
theorem positive_test {x v c A B t y : ℝ} (hc : 0 ≤ c) (ht : 1 ≤ t) (hv : 0 ≤ v)
    (hy : 0 ≤ y) (hl : A - c * B ≤ y) (hb : B ≤ v)
    (ha : 0 < x - c * v → t * x ≤ A) :
    t * max (x - c * v) 0 ≤ y := by
  rcases le_or_gt (x - c * v) 0 with h | h
  · simpa [max_eq_right h] using hy
  rw [max_eq_left h.le, mul_sub]
  exact (sub_le_sub (ha h) ((mul_le_mul_of_nonneg_left hb hc).trans
    (le_mul_of_one_le_left (mul_nonneg hc hv) ht))).trans hl

/-- Convert a centered potential to an entropy by telescoping successive levels.
A j denotes the sum of cell volumes times the remaining pointed potential. -/
theorem potential_sum (A : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range k, (A (i+1) - A i) = A k - A 0 :=
  sum_range_sub A k

/-- Over n consecutive steps a bound on second differences controls
the error in replacing the first difference by a secant. -/
theorem slope_control (f : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A) (n : ℕ)
    (h : ∀ i < n, |(f (i+2) - f (i+1)) - (f (i+1) - f i)| ≤ A) :
    |(f n - f 0) - (n : ℝ) * (f 1 - f 0)| ≤ (n : ℝ)^2 * A := by
  let d (i : ℕ) := f (i+1) - f i
  have hb (i : ℕ) (hi : i < n) : |d i - d 0| ≤ (n : ℝ) * A := by
    rw [← sum_range_sub d i]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j ∈ range i, A := by
        apply Finset.sum_le_sum
        intro j hj
        exact h j ((mem_range.mp hj).trans hi)
      _ = (i : ℝ) * A := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) hA
  have hs : (f n - f 0) - (n : ℝ) * (f 1 - f 0) =
      ∑ i ∈ range n, (d i - d 0) := by
    rw [Finset.sum_sub_distrib]
    have ht : ∑ i ∈ range n, d i = f n - f 0 := sum_range_sub f n
    rw [ht]
    simp [d, mul_sub]
  rw [hs]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ range n, (n : ℝ) * A :=
      sum_le_sum fun i hi => hb i (mem_range.mp hi)
    _ = _ := by simp [sq, mul_assoc]

/-- The contribution treated using only a first difference estimate. -/
theorem first_difference (e : ℕ → ℝ) {B : ℝ} (n : ℕ)
    (h : ∀ i < n, |e (i+1) - e i| ≤ B) :
    |e n - e 0| ≤ (n : ℝ) * B := by
  rw [← sum_range_sub e n]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ range n, B := sum_le_sum fun i hi => h i (mem_range.mp hi)
    _ = _ := by simp

/-- Finite error estimate for the passage from macroscopic ratios to adjacent sizes. -/
theorem adjacent_from_secant (f e : ℕ → ℝ) {A B : ℝ} (hA : 0 ≤ A)
    {n : ℕ} (hn : 0 < n)
    (hf : ∀ i < n, |(f (i+2)-f (i+1)) - (f (i+1)-f i)| ≤ A)
    (he : ∀ i < n, |e (i+1) - e i| ≤ B) :
    |((f n + e n) - (f 0 + e 0)) / (n : ℝ) -
      ((f 1 + e 1) - (f 0 + e 0))| ≤ (n : ℝ) * A + 2 * B := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h1 := abs_le.mp (slope_control f hA n hf)
  have h2 := abs_le.mp (first_difference e n he)
  have h3 := abs_le.mp (he 0 hn)
  have h4 := mul_le_mul_of_nonneg_left h3.1 hn'.le
  have h5 := mul_le_mul_of_nonneg_left h3.2 hn'.le
  rw [div_sub' hn'.ne', abs_div, abs_of_pos hn', div_le_iff₀ hn', abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- A positive lower bound on the limiting slope is needed here. -/
theorem positive_step {p a b c : ℝ} (hp : 0 < p) (he : |p * (b-a) - c| < c) :
    a < b := by
  have h := (abs_lt.mp he).1
  by_contra! hn
  linarith [mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hn)]

/-- The exact identity behind the terminal, depth-dependent centering. -/
theorem capped_count (n k : ℕ) :
    (n : ℝ) - ((n-k : ℕ) : ℝ) = (k : ℝ) - ((k-n : ℕ) : ℝ) := by
  rcases le_total n k with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
    push_cast
    ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
    push_cast
    ring

/-- Pass to adjacent slopes by first fixing the ratio, then shrinking it.
The same argument applied in the Wasserstein metric handles truncations. -/
theorem transfer_limit {E : Type*} [PseudoMetricSpace E]
    {x b : ℕ → E} {y : ℕ → ℕ → E} {a : E}
    (hApprox : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, dist (x n) (y j n) < ε)
    (hFixed : ∀ j, Tendsto (y j) atTop (𝓝 (b j))) (hLimit : Tendsto b atTop (𝓝 a)) :
    Tendsto x atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨j,hj,hj'⟩ :=
    ((hApprox _ hthird).and (Metric.tendsto_nhds.mp hLimit _ hthird)).exists
  filter_upwards [hj, Metric.tendsto_nhds.mp (hFixed j) _ hthird] with n hn hn'
  linarith [dist_triangle (x n) (y j n) a, dist_triangle (y j n) (b j) a]

open MeasureTheory ProbabilityTheory

/-- Equal log-area marginals give the negative half-square response in Section 9.
The derivative identification and the tagged law are external. -/
theorem tagged_square {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (he : IdentDistrib X Y μ μ)
    (hx : Integrable (fun w => (X w)^2) μ)
    (hd : Integrable (fun w => X w * (Y w - X w)) μ) :
    (∫ w, X w * (Y w - X w) ∂μ) = -(1/2 : ℝ) * ∫ w, (Y w - X w)^2 ∂μ := by
  have hi := he.comp (u := fun z : ℝ => z^2) (by fun_prop)
  have hy : Integrable (fun w => (Y w)^2) μ := hi.integrable_iff.mp hx
  have eq : (∫ w, (X w)^2 ∂μ) = ∫ w, (Y w)^2 ∂μ := hi.integral_eq
  have alg : (fun w => (Y w - X w)^2) =
      fun w => ((Y w)^2 - (X w)^2) - 2 * (X w * (Y w - X w)) := by
    funext w
    ring
  have diff : Integrable (fun w => (Y w)^2 - (X w)^2) μ := hy.sub hx
  rw [alg, integral_sub diff (hd.const_mul 2), integral_sub hy hx,
    integral_const_mul, eq]
  ring

/-- A finite power tail is small if the full expectation and the retained
finite expectation have matching limits up to a small remainder. -/
theorem omitted_limit {T F : ℕ → ℝ} {t f ε : ℝ}
    (ht : Tendsto T atTop (𝓝 t))
    (hf : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, f - δ ≤ F n)
    (h : t - f < ε) :
    ∀ᶠ n in atTop, T n - F n < ε := by
  have hp : 0 < (ε - (t-f))/3 := by linarith
  filter_upwards [Metric.tendsto_nhds.mp ht _ hp, hf _ hp] with n h1 h2
  rw [Real.dist_eq, abs_lt] at h1
  linarith [h1.2]


/-- A terminal reward has a limit if the band oscillation vanishes
for each width and the overshoot estimate vanishes as the width grows.
The process and these estimates are mathematical inputs from Lemma 11.5. -/
theorem terminal_limit {d tail : ℕ → ℝ} {band : ℕ → ℕ → ℝ}
    (hBand : ∀ b, Tendsto (band b) atTop (𝓝 0))
    (hTail : Tendsto tail atTop (𝓝 0))
    (hStop : ∀ b M p, M < p → |d p - d M| ≤ band b M + tail b) :
    ∃ c, Tendsto d atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨b, hb⟩ := (hTail.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨M, hM⟩ := ((hBand b).eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨M, fun p hp => ?_⟩
  rcases hp.eq_or_lt with h | h
  · simpa [h] using hε
  rw [Real.dist_eq]
  exact (hStop b M p h).trans_lt (by linarith)

/-- The two scaled gains are complementary even if the profile has no
limit along the sequence of sizes and depths under consideration. -/
theorem complementary_gains {P K F : ℕ → ℝ}
    (hp : Tendsto (fun i => P i - F i) atTop (𝓝 0))
    (hk : Tendsto (fun i => K i - (1 - F i)) atTop (𝓝 0)) :
    Tendsto (fun i => P i + K i) atTop (𝓝 1) := by
  have ht := (hp.add hk).add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add, zero_add] at ht
  exact ht.congr (fun i => by ring)

/-- A common positive profile bound gives the strict reversal
of the centered mean even with a varying depth schedule. -/
theorem centered_reversal {K F : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hF : ∀ᶠ i in atTop, δ ≤ F i)
    (hk : Tendsto (fun i => K i - (1 - F i)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, K i < 1 := by
  filter_upwards [hF, hk.eventually (gt_mem_nhds hδ)] with i hi h
  linarith

end MapSize

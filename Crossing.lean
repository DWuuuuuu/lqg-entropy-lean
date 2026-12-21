module

public import Reversal

@[expose] public section

/-! The real series in the endpoint comparison, together with the transfer
steps used in Section 14. The probabilistic inputs and analytic asymptotics
are separate hypotheses wherever they are needed. -/

open Real Filter Topology
noncomputable section
namespace Crossing

/-- Summand in the limiting coefficient, starting at l = n + 1. -/
def term (a : ℝ) (n : ℕ) : ℝ := 4*a / ((2*(n:ℝ)+3)^2-a^2)

/-- Limiting coefficient before regularization by the endpoint factors. -/
def score (a : ℝ) : ℝ := (∑' n : ℕ, term a n) - 4*a/(a^2-1)

theorem denominator (n : ℕ) {a : ℝ} (ha : a ∈ Set.Ioo (1:ℝ) 3) :
    0 < (2*(n:ℝ)+3)^2-a^2 := by
  have hn : 0 ≤ (n:ℝ) := by positivity
  nlinarith [ha.1,ha.2]

theorem term_positive (n : ℕ) {a : ℝ} (ha : a ∈ Set.Ioo (1:ℝ) 3) :
    0 < term a n :=
  div_pos (mul_pos (by norm_num) (zero_lt_one.trans ha.1)) (denominator n ha)

/-- Exact finite identity, including an empty range. -/
theorem telescope (n : ℕ) :
    ∑ i ∈ Finset.range n, term 2 i =
      8/3 - 2/(2*(n:ℝ)+1) - 2/(2*(n:ℝ)+3) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have id : (2*(n:ℝ)+3)^2-2^2 = (2*n+1)*(2*n+5:ℝ) := by ring
    unfold term
    rw [id]
    field_simp
    ring

/-- No summability assumption is required. -/
theorem sum_two : HasSum (term 2) (8/3) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun n => (term_positive n (show (2:ℝ) ∈ Set.Ioo 1 3 by constructor <;> norm_num)).le)]
  simp_rw [telescope]
  have h (c : ℝ) : Tendsto (fun n : ℕ => (2:ℝ)*n+c) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (-c))] with n hn
    change -c ≤ (n:ℝ) at hn
    linarith
  have h1 := tendsto_const_nhds.div_atTop (a:=(2:ℝ)) (h 1)
  have h3 := tendsto_const_nhds.div_atTop (a:=(2:ℝ)) (h 3)
  simpa only [sub_zero] using ((tendsto_const_nhds (x:= (8:ℝ)/3)).sub h1).sub h3

/-- Comparison with the telescoping series on the entire open interval. -/
theorem sum_exists {a : ℝ} (ha : a ∈ Set.Ioo (1:ℝ) 3) : Summable (term a) := by
  have hd : 0 < 9 - a^2 := by nlinarith [ha.1,ha.2]
  apply Summable.of_nonneg_of_le (fun n => (term_positive n ha).le) _
    (sum_two.summable.mul_left (18/(9-a^2)))
  intro n
  have hx : 9 ≤ (2*(n:ℝ)+3)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hh : 0 < (2*(n:ℝ)+3)^2-2^2 := by linarith
  have hy := denominator n ha
  have hb : (9-a^2)*((2*(n:ℝ)+3)^2-2^2) ≤ 9*((2*(n:ℝ)+3)^2-a^2) := by
    nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hx)]
  unfold term
  field_simp
  nlinarith [ha.2, mul_le_mul_of_nonneg_left hb
    (show 0 ≤ a by linarith [ha.1]),
    mul_le_mul_of_nonneg_right ha.2.le hy.le]

theorem score_strict : StrictMonoOn score (Set.Ioo 1 3) := by
  intro a ha b hb hab
  have ha0 : 0 < a := zero_lt_one.trans ha.1
  have hb0 := ha0.trans hab
  have ht : ∀ n, term a n ≤ term b n := by
    intro n
    unfold term
    exact div_le_div₀ (by positivity) (by linarith) (denominator n hb) (by nlinarith)
  have hs := (sum_exists ha).tsum_le_tsum ht (sum_exists hb)
  have hd : 4*b/(b^2-1) < 4*a/(a^2-1) := by
    rw [div_lt_div_iff₀ (by nlinarith [hb.1]) (by nlinarith [ha.1])]
    nlinarith [mul_pos (sub_pos.mpr hab) (mul_pos ha0 hb0)]
  unfold score
  linarith

theorem two_zero : score 2 = 0 := by
  unfold score
  rw [sum_two.tsum_eq]
  norm_num

/-- The sole zero of the genuine infinite series in the limiting equation. -/
theorem unique_zero {a : ℝ} (ha : a ∈ Set.Ioo (1:ℝ) 3) :
    score a = 0 ↔ a = 2 := by
  rw [← two_zero]
  exact score_strict.injOn.eq_iff ha (by constructor <;> norm_num)

/-- Use the derivative at zero rather than assuming a small-angle estimate. -/
theorem tan_scale : Tendsto (fun x : ℝ => tan x / x) (𝓝[>] 0) (𝓝 1) := by
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
    (Real.hasDerivAt_tan (x:=0) (by simp)).tendsto_slope_zero_right

/-- The ratio of depths for x = πδ/2 and a converging to the limiting root. -/
theorem half_depth {x a : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝[>] 0)) (ha : Tendsto a atTop (𝓝 2)) :
    Tendsto (fun i => tan (x i) / tan (a i * x i)) atTop (𝓝 (1/2)) := by
  obtain ⟨hz,hp⟩ := tendsto_nhdsWithin_iff.mp hx
  have hp' := ha.eventually (lt_mem_nhds (show (0:ℝ) < 2 by norm_num))
  have hy : Tendsto (fun i => a i * x i) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ha.mul hz, ?_⟩
    filter_upwards [hp,hp'] with i hi hj
    exact mul_pos hj hi
  have ht := (tan_scale.comp hx).div (ha.mul (tan_scale.comp hy)) (by norm_num)
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [hp,hp'] with i hi hj
  change 0 < x i at hi
  change tan (x i)/x i / (a i * (tan (a i*x i)/(a i*x i))) = _
  rw [← div_div, div_div (tan (x i)) (x i) (a i), mul_comm (x i),
    div_div_div_cancel_right₀ (mul_pos hj hi).ne']

/-- The lower endpoint equation, with w = the limiting bias fraction in the article. -/
theorem onset_zero {w x : ℝ} (hw : w < 1) (hx : 0 < x) :
    w - 1 + 1/x = 0 ↔ x = 1/(1-w) := by
  have h : 0 < 1-w := by linarith
  rw [eq_div_iff h.ne']
  field_simp
  constructor <;> intro he <;> linarith

/-- The tilted row at zero with positive half-perimeters p. -/
def row {ι : Type*} (p ρ : ι → ℝ) (r : ℝ) (i j : ι) : ℝ :=
  r * (p i / (p i + p j) * ρ j)

/-- The adjoint weight of the difference of the two exact sequences. -/
def dual {ι : Type*} (p ρ f g : ι → ℝ) (i : ι) : ℝ :=
  ρ i / p i * (g i - f i)

/-- The two forced equations imply the full invariant column sums. -/
theorem dual_invariant {ι : Type*} {p ρ f g : ι → ℝ} {r : ℝ}
    (hp : ∀ i, 0 < p i)
    (hf : ∀ i, HasSum (fun j => row p ρ r i j * f j) (f i - 1))
    (hg : ∀ i, HasSum (fun j => row p ρ r i j * g j) (g i - 1)) (j : ι) :
    HasSum (fun i => dual p ρ f g i * row p ρ r i j) (dual p ρ f g j) := by
  apply Reversal.invariant_weights (μ:=fun i => ρ i/p i) (f:=fun i => g i-f i)
  · intro k l
    unfold row
    rw [mul_left_comm _ r, mul_left_comm (ρ l / p l) r,
      Reversal.kernel_symmetry (hp k) (hp l)]
  · intro i
    simpa only [mul_sub, sub_sub_sub_cancel_right] using (hg i).sub (hf i)

/-- Proposition 14.5 conditional on the two sequence formulas, the source
equation and summability of the subtracted error. No separate hypothesis
of invariance or cancellation is used. -/
theorem one_split {ι : Type*} {p ρ f g u y : ι → ℝ} {r A c v : ℝ}
    (hp : ∀ i, 0 < p i) (hρ : ∀ i, 0 ≤ ρ i) (hr : 0 ≤ r) (ho : ∀ i, f i ≤ g i)
    (hf : ∀ i, HasSum (fun j => row p ρ r i j * f j) (f i - 1))
    (hg : ∀ i, HasSum (fun j => row p ρ r i j * g j) (g i - 1))
    (hy : ∀ i, HasSum (fun j => row p ρ r i j * y j) (y i - u i))
    (he : Summable fun i => dual p ρ f g i * (y i - (A/c+v*r/(1-r))*f i))
    (hs : Summable (dual p ρ f g)) (hz : 0 < ∑' i, dual p ρ f g i)
    (hu : Summable fun i => dual p ρ f g i * u i) :
    A/c = (∑' i, dual p ρ f g i * u i)/(∑' i, dual p ρ f g i) - v*r/(1-r) := by
  have hw : ∀ i, 0 ≤ dual p ρ f g i :=
    fun i => mul_nonneg (div_nonneg (hρ i) (hp i).le) (sub_nonneg.mpr (ho i))
  apply Reversal.coefficient_test _ hw (dual_invariant hp hf hg) he hs hz hu
  · intro i
    have ht := (hy i).sub ((hf i).mul_left (A/c+v*r/(1-r)))
    have hrow : HasSum (fun j => row p ρ r i j * (y j - (A/c+v*r/(1-r))*f j))
        (y i - u i - (A/c+v*r/(1-r))*(f i-1)) := by
      apply ht.congr_fun
      intro j
      ring
    rw [hrow.tsum_eq]
    ring
  · intro i j
    exact mul_nonneg (hw i) (mul_nonneg hr
      (mul_nonneg (div_nonneg (hp i).le (add_pos (hp i) (hp j)).le) (hρ j)))

/-- Quadrature error on [j,j+1] in the Mellin comparison. The first
quantity is the time-zero density divided by c₀, the second its derivative
in log p. This also supplies the bound needed at consecutive perimeters. -/
theorem cell_error {p j v : ℝ} (hp : 0 < p) (hj : 0 < j)
    (hl : j ≤ v) (hr : v ≤ j+1) :
    |p/(p+j)/j - p/(p+v)/v| ≤ 2/j^2 ∧
    |p/(p+j)^2 - p/(p+v)^2| ≤ 2/j^2 := by
  have hv := hj.trans_le hl
  have hb : 0 ≤ p/((p+j)*(p+v)) := by positivity
  have hi : p/((p+j)*(p+v)) ≤ 1/j := by
    rw [div_le_div_iff₀ (by positivity) hj]
    nlinarith [mul_pos hp hv, mul_pos hj hv]
  have he : 0 ≤ v-j := by linarith
  have hu : v-j ≤ 1 := by linarith
  have hk : (v-j)*(p/((p+j)*(p+v))) ≤ 1/j := by
    simpa using mul_le_mul hu hi hb zero_le_one
  constructor
  · have id : p/(p+j)/j - p/(p+v)/v =
        (v-j)*(p/((p+j)*(p+v))) / v + (p/(p+j)) * ((v-j)/(j*v)) := by
      field_simp
      ring
    have h₁ : (v-j)*(p/((p+j)*(p+v))) / v ≤ (1/j)/j :=
      div_le_div₀ (by positivity) hk hj hl
    have h₂ : (p/(p+j)) * ((v-j)/(j*v)) ≤ 1*(1/(j*j)) :=
      mul_le_mul ((div_le_one (by positivity)).mpr (by linarith))
        (div_le_div₀ zero_le_one hu (by positivity)
          (mul_le_mul_of_nonneg_left hl hj.le)) (by positivity) zero_le_one
    rw [id, abs_of_nonneg (by positivity)]
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  · have id : p/(p+j)^2 - p/(p+v)^2 =
        (v-j)*(p/((p+j)*(p+v))) * (1/(p+j)+1/(p+v)) := by
      field_simp
      ring
    have ha : 1/(p+j)+1/(p+v) ≤ 1/j+1/j :=
      add_le_add (one_div_le_one_div_of_le hj (by linarith))
        (one_div_le_one_div_of_le hj (by linarith))
    rw [id, abs_of_nonneg (by positivity)]
    exact (mul_le_mul hk ha (by positivity) (by positivity)).trans_eq (by ring)

/-- The weighted inverse at positive transform parameter. Only a finite
initial weight bound is required. In the application B contains t^ω,
and f is the weight at s₁. -/
theorem inverse_bound {ι : Type*} {K : ι → ι → ℝ} {Q : ι → ι → ℂ} {f : ι → ℝ} {e d : ι → ℂ}
    {q B C : ℝ} (hq : 0 ≤ q) (h1 : q < 1) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hf0 : ∀ i, 0 ≤ f i) (hK : ∀ i j, ‖Q i j‖ ≤ K i j)
    (hf : ∀ i, Summable fun j => K i j * f j)
    (hk : ∀ i, ∑' j, K i j * f j ≤ q * f i)
    (he : ∀ i, ‖e i‖ ≤ C * f i) (hd : ∀ i, ‖d i‖ ≤ B * f i)
    (ht : ∀ i, HasSum (fun j => Q i j * e j) (e i - d i)) (i : ι) :
    ‖e i‖ ≤ B/(1-q) * f i := by
  let D := B/(1-q)
  have hq' : 0 < 1-q := sub_pos.mpr h1
  have hD : 0 ≤ D := div_nonneg hB hq'.le
  have id : D*(1-q) = B := div_mul_cancel₀ B hq'.ne'
  have hh : ∀ n : ℕ, ∀ k, ‖e k‖ ≤ (D+C*q^n)*f k := by
    intro n
    induction n with
    | zero =>
      intro k
      have hk0 := hf0 k
      rw [pow_zero, mul_one, add_mul]
      exact (he k).trans (le_add_of_nonneg_left (mul_nonneg hD hk0))
    | succ n ih =>
      intro k
      have hc : 0 ≤ D+C*q^n := by positivity
      have hs := (hf k).hasSum.mul_left (D+C*q^n)
      have hm : ∀ j, ‖Q k j * e j‖ ≤ (D+C*q^n)*(K k j * f j) := by
        intro j
        rw [norm_mul, mul_left_comm (D+C*q^n)]
        exact mul_le_mul (hK k j) (ih j) (norm_nonneg _) ((norm_nonneg _).trans (hK k j))
      have h := (ht k).norm_le_of_bounded hs hm
      have hu := h.trans (mul_le_mul_of_nonneg_left (hk k) hc)
      have hl := norm_add_le (e k - d k) (d k)
      rw [sub_add_cancel] at hl
      rw [pow_succ]
      linarith [hd k,congrArg (fun x => x * f k) id]
  have hh' := ((tendsto_const_nhds (x:=D)).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq h1).const_mul C)).mul_const (f i)
  simp only [mul_zero, add_zero] at hh'
  exact ge_of_tendsto hh' (Eventually.of_forall fun n => hh n i)

/-- At a Hermite root the normalized sequence increases on a short
integer interval. Its original signs have one cut, with at most one tie.
For a downward crossing take x to be minus the gain. -/
theorem lattice_cut {x w : ℕ → ℝ} {l u : ℕ}
    (hlu : l ≤ u) (hl : x l < 0) (hu : 0 < x u)
    (hw : ∀ i ∈ Set.Icc l u, 0 < w i)
    (hd : ∀ i, l ≤ i → i < u → w i * x i < w (i+1) * x (i+1)) :
    ∃ k ∈ Set.Ioc l u, (∀ i ∈ Set.Icc l u, 0 < x i ↔ k ≤ i) ∧
      (∀ i ∈ Set.Icc l u, x i = 0 → k = i+1) := by
  classical
  have hm : StrictMonoOn (fun i => w i * x i) (Set.Icc l u) := by
    apply strictMonoOn_of_lt_add_one Set.ordConnected_Icc
    intro i _ hi hj
    exact hd i hi.1 (Nat.lt_of_succ_le hj.2)
  have ht {i j} (hi : i ∈ Set.Icc l u) (hj : j ∈ Set.Icc l u)
      (hij : i < j) (hx : 0 ≤ x i) : 0 < x j := by
    have h := (mul_nonneg (hw i hi).le hx).trans_lt (hm hi hj hij)
    exact pos_of_mul_pos_right h (hw j hj).le
  have hex : ∃ j, j ∈ Set.Icc l u ∧ 0 < x j := ⟨u,⟨hlu,le_rfl⟩,hu⟩
  let k := Nat.find hex
  have hk : k ∈ Set.Icc l u ∧ 0 < x k := Nat.find_spec hex
  have hpos : ∀ i ∈ Set.Icc l u, 0 < x i ↔ k ≤ i := by
    intro i hi
    refine ⟨fun h => Nat.find_min' hex ⟨hi,h⟩, fun h => ?_⟩
    rcases h.eq_or_lt with h|h
    · exact h ▸ hk.2
    · exact ht hk.1 hi h hk.2.le
  have hne : l ≠ k := by
    intro h
    exact (not_lt_of_ge hl.le) (h.symm ▸ hk.2)
  refine ⟨k, ⟨lt_of_le_of_ne hk.1.1 hne,hk.1.2⟩, hpos, ?_⟩
  intro i hi he
  have hlt : i < k := lt_of_not_ge (fun h => (hpos i hi |>.mpr h).ne' he)
  have hi' : i+1 ∈ Set.Icc l u := ⟨hi.1.trans (Nat.le_succ _), hlt.trans_le hk.1.2⟩
  exact le_antisymm ((hpos _ hi').mp (ht hi hi' (Nat.lt_succ_self _) he.ge)) hlt

/-- The negative contribution of the coalescing powers dominates a
remainder strictly smaller than one block of tail mass. Here d is the
positive scale, e the signed remainder and a the tilted probability law. -/
theorem meeting_sign {a : ℕ → ℝ} (ha : HasSum a 1) (hp : ∀ j, 0 ≤ a j)
    {d e : ℝ} (hd : 0 < d) (n m : ℕ)
    (he : |e| < d * ∑ j ∈ Finset.range m, a (n+1+j)) :
    d * ((∑ j ∈ Finset.range (n+1), a j) - 1) + e < 0 := by
  have h := ha.summable.sum_le_tsum (Finset.range (n+1+m))
    (fun j _ => hp j)
  rw [ha.tsum_eq, Finset.sum_range_add] at h
  linarith [le_abs_self e, mul_le_mul_of_nonneg_left h hd.le]

end Crossing

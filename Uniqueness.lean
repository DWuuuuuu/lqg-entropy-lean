module

public import Crossing

@[expose] public section

/-! Transfers used in Section 14. The estimates on the entropy profile and
the saddle expansion are analytic inputs, as described in LEAN_PROGRESS.md. -/

open MeasureTheory Real Set Filter Topology
noncomputable section
namespace Uniqueness

/-- Strict positivity on a tail of the half-line suffices. -/
theorem positive_tail {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hi : IntegrableOn f (Ioi 0)) (hn : ∀ x, 0 < x → 0 ≤ f x)
    (hp : ∀ x, a < x → 0 < f x) :
    0 < ∫ x in Ioi (0 : ℝ), f x := by
  have hh : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hn x hx
  apply (integral_pos_iff_support_of_nonneg_ae hh hi).mpr
  have sub : Ioo a (a+1) ⊆ Ioi (0 : ℝ) := fun _ hx => ha.trans hx.1
  have hs : Ioo a (a+1) ⊆ Function.support f := fun x hx => (hp x hx.1).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr sub, Real.volume_Ioo]
  apply ENNReal.ofReal_pos.mpr
  linarith

/-- A signed density of integral zero which decreases through zero exactly
once gains strictly positive integral under the next exponential tilt. -/
theorem tilt {g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hi : IntegrableOn g (Ioi 0))
    (hj : IntegrableOn (fun x => exp (-x) * g x) (Ioi 0))
    (hz : ∫ x in Ioi (0 : ℝ), g x = 0)
    (hl : ∀ x, 0 < x → x < c → 0 ≤ g x)
    (hr : ∀ x, c < x → g x < 0) :
    0 < ∫ x in Ioi (0 : ℝ), exp (-x) * g x := by
  let f := fun x => exp (-x) * g x - exp (-c) * g x
  have hfi : IntegrableOn f (Ioi 0) := hj.sub (hi.const_mul (exp (-c)))
  have ht : ∀ x, c < x → 0 < f x := by
    intro x hx
    dsimp [f]
    rw [← sub_mul]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (exp_lt_exp.mpr (neg_lt_neg hx))) (hr x hx)
  have hn : ∀ x, 0 < x → 0 ≤ f x := by
    intro x hx
    rcases lt_trichotomy x c with h|rfl|h
    · dsimp [f]
      rw [← sub_mul]
      exact mul_nonneg (sub_nonneg.mpr (exp_lt_exp.mpr (neg_lt_neg h)).le) (hl x hx h)
    · simp [f]
    · exact (ht x h).le
  have h := positive_tail hc hfi hn ht
  unfold f at h
  rw [integral_sub hj (hi.const_mul (exp (-c))), integral_const_mul, hz, mul_zero, sub_zero] at h
  exact h

/-- The profile may turn freely below the threshold to the right of a.
The factor w is the positive density of the first exponential average. -/
theorem profile_step {D w : ℝ → ℝ} {a L : ℝ} (ha : 0 < a)
    (hd : ContinuousOn D (Ioi 0)) (hm : StrictAntiOn D (Ioc 0 a))
    (ht : ∀ x, a ≤ x → D x < L) (hw : ∀ x, 0 < x → 0 < w x)
    (hi : IntegrableOn (fun x => w x * (D x - L)) (Ioi 0))
    (hj : IntegrableOn (fun x => exp (-x) * (w x * (D x - L))) (Ioi 0))
    (hz : ∫ x in Ioi (0 : ℝ), w x * (D x - L) = 0) :
    0 < ∫ x in Ioi (0 : ℝ), exp (-x) * (w x * (D x - L)) := by
  have he : ∃ x, 0 < x ∧ L < D x := by
    by_contra! h
    have hp := positive_tail ha hi.neg
      (fun x hx => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (hw x hx).le (sub_nonpos.mpr (h x hx))))
      (fun x hx => neg_pos.mpr (mul_neg_of_pos_of_neg
        (hw x (ha.trans hx)) (sub_neg.mpr (ht x hx.le))))
    simp only [Pi.neg_apply, integral_neg, hz, neg_zero, lt_self_iff_false] at hp
  obtain ⟨x,hx,hL⟩ := he
  have hxa : x < a := lt_of_not_ge (fun h => (ht x h).asymm hL)
  have hh : ContinuousOn D (Icc x a) := hd.mono (fun _ hu => hx.trans_le hu.1)
  obtain ⟨c,hc,heq⟩ := intermediate_value_Icc' hxa.le hh
    (show L ∈ Icc (D a) (D x) from ⟨(ht _ le_rfl).le,hL.le⟩)
  have hc0 := hx.trans_le hc.1
  have hc' : c ∈ Ioc 0 a := ⟨hc0,hc.2⟩
  apply tilt hc0 hi hj hz
  · intro y hy hyc
    have h := hm (show y ∈ Ioc 0 a from ⟨hy,hyc.le.trans hc.2⟩) hc' hyc
    exact mul_nonneg (hw y hy).le (sub_nonneg.mpr (heq ▸ h.le))
  · intro y hy
    apply mul_neg_of_pos_of_neg (hw y (hc0.trans hy))
    apply sub_neg.mpr
    rcases le_total a y with h|h
    · exact ht y h
    · exact (hm hc' (show y ∈ Ioc 0 a from ⟨hc0.trans hy,h⟩) hy).trans_eq heq

/-- Above the threshold a decrease is impossible. Indices start at zero
here and index j stands for half-perimeter j + 1. -/
theorem above {u : ℕ → ℝ} {T L : ℝ} (hT : T < L)
    (h : ∀ j, u (j+1) < u j → u j ≤ T) {k : ℕ} (hk : L < u k) :
    ∀ i, k ≤ i → L < u i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact hk
  | succ j _ ih =>
    exact lt_of_lt_of_le ih (le_of_not_gt fun hj => (hT.trans ih).not_ge (h j hj))

/-- At a zero, centering a decreasing sequence of logarithmic derivatives
at the first positive summand determines the derivative sign. The direct
cost is Z(s)L'(s), which is strictly positive. -/
theorem score_slope {u w r : ℕ → ℝ} {T L A cost : ℝ}
    (hT : T < L) (h : ∀ j, u (j+1) < u j → u j ≤ T)
    (hw : ∀ j, 0 ≤ w j) (hr : Antitone r) (he : ∃ j, L < u j)
    (h0 : HasSum (fun j => w j * (u j - L)) 0)
    (hs : HasSum (fun j => r j * (w j * (u j - L))) A)
    (hc : 0 < cost) : A - cost < 0 := by
  classical
  let k := Nat.find he
  have hk : L < u k := Nat.find_spec he
  have hh := hs.sub (h0.mul_left (r k))
  have ha : A - r k * 0 ≤ 0 := by
    apply hh.nonpos
    intro i
    rw [← sub_mul]
    rcases lt_or_ge i k with hi|hi
    · have hle : u i ≤ L := le_of_not_gt (fun ht => hi.not_ge (Nat.find_min' he ht))
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hr hi.le))
        (mul_nonpos_of_nonneg_of_nonpos (hw i) (sub_nonpos.mpr hle))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hr hi))
        (mul_nonneg (hw i) (sub_nonneg.mpr (above hT h hk i hi).le))
  linarith

/-- One inductive derivative step in the coefficient ratio recurrence,
with variable x = (1-2s)^2. -/
theorem ratio_step {f : ℝ → ℝ} {x d B C : ℝ} (A : ℝ)
    (hf : HasDerivAt f d x) (hp : 0 < f x)
    (hd : 0 < d) (hb : 0 ≤ B) (hc : 0 < C) :
    0 < deriv (fun y => (A + y - B / f y) / C) x := by
  have hu := ((hasDerivAt_const x A).add (hasDerivAt_id' x)).sub
    ((hasDerivAt_const x B).div hf hp.ne')
  have hx : HasDerivAt (fun y => (A + y - B / f y) / C)
      ((0 + 1 - (0 * f x - B * d) / f x ^ 2) / C) x := hu.div_const C
  rw [hx.deriv]
  have hle : (0 * f x - B * d) / f x ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by simpa using neg_nonpos.mpr (mul_nonneg hb hd.le))
      (sq_nonneg _)
  exact div_pos (by linarith) hc

/-- Uniform absorption in the normalized volume equation. The main
operator costs at most one half. The error can cost another quarter. -/
theorem absorb {s e a r : ℝ} (hs : 0 ≤ s) (ha : a ≤ 1/2) (hr : r ≤ 1/4)
    (h : s ≤ e + (a+r)*s) : s ≤ 4*e := by
  nlinarith [mul_le_mul_of_nonneg_right (add_le_add ha hr) hs]

/-- Cancellation of a small divisor in the uniform estimate. -/
theorem normalized_error {d m a t C e : ℝ}
    (hm : d ≤ m) (hd : 0 < d) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hc : 0 ≤ C) (he : |e| ≤ C * t) (hb : a ≤ d) :
    |e * a / m| ≤ C * t := by
  have hmp := hd.trans_le hm
  rw [abs_div, abs_mul, abs_of_pos hmp, abs_of_nonneg ha, div_le_iff₀ hmp]
  exact mul_le_mul he (hb.trans hm) ha (mul_nonneg hc ht)

/-- Local stability of the simple zero. Apply to the regularized
upper endpoint function or to the negative of the onset function. -/
theorem stable_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a < 0) (hb : 0 < f b)
    (hd : ∀ x ∈ Ioo a b, 0 < deriv f x) :
    ∃! x, x ∈ Ioo a b ∧ f x = 0 ∧ deriv f x ≠ 0 := by
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc a b) hf (by
    rw [interior_Icc]
    exact hd)
  obtain ⟨x,hx,h⟩ := intermediate_value_Ioo hab hf
    (show (0 : ℝ) ∈ Ioo (f a) (f b) from ⟨ha,hb⟩)
  refine ⟨x, ⟨hx,h,(hd x hx).ne'⟩, ?_⟩
  intro y hy
  exact hmono.injOn (Ioo_subset_Icc_self hy.1) (Ioo_subset_Icc_self hx) (hy.2.1.trans h.symm)

/-- A downward transition and its potential single tie. -/
theorem downward_cut {x w : ℕ → ℝ} {l u : ℕ}
    (hlu : l ≤ u) (hl : 0 < x l) (hu : x u < 0)
    (hw : ∀ i ∈ Icc l u, 0 < w i)
    (hd : ∀ i, l ≤ i → i < u → w (i+1) * x (i+1) < w i * x i) :
    ∃ k ∈ Ioc l u, (∀ i ∈ Icc l u, x i < 0 ↔ k ≤ i) ∧
      (∀ i ∈ Icc l u, x i = 0 → k = i+1) := by
  have h := Crossing.lattice_cut (x := fun i => -x i) hlu (neg_neg_of_pos hl)
    (neg_pos.mpr hu) hw (by
      intro i hi hj
      simpa only [mul_neg, neg_lt_neg_iff] using hd i hi hj)
  simpa only [neg_pos, neg_eq_zero] using h

/-- No two downward simple zeros if every intervening zero also has
negative derivative. No discreteness of the zero set is assumed. -/
theorem no_second {f : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hc : ContinuousOn f (Icc x y)) (hx : f x = 0) (hy : f y = 0)
    (hd : ∀ u ∈ Icc x y, f u = 0 → ∃ d < 0, HasDerivAt f d u) : False := by
  obtain ⟨d,hd0,hdx⟩ := hd x ⟨le_rfl,hxy.le⟩ hx
  have hright : ∀ᶠ z in 𝓝[>] x, slope f x z < 0 :=
    (hdx.tendsto_slope.eventually (eventually_lt_nhds hd0)).filter_mono
      (nhdsWithin_mono x (fun _ hu => ne_of_gt hu))
  obtain ⟨z,hz,hneg⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hxy)).and hright).exists
  rw [slope_def_field, hx, sub_zero] at hneg
  have hfz : f z < 0 := by
    simpa using (div_lt_iff₀ (sub_pos.mpr hz.1)).mp hneg
  have hc' : ContinuousOn f (Icc z y) := hc.mono (Icc_subset_Icc hz.1.le le_rfl)
  have hcompact : IsCompact (Icc z y ∩ f ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset
      (hc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨a,ha⟩ := hcompact.exists_isLeast ⟨y,⟨hz.2.le,le_rfl⟩,hy⟩
  have ha0 : f a = 0 := ha.1.2
  have hza : z < a := lt_of_le_of_ne ha.1.1.1 (by
    intro heq
    exact hfz.ne (heq.symm ▸ ha0))
  obtain ⟨e,he0,hea⟩ := hd a ⟨(hz.1.trans hza).le,ha.1.1.2⟩ ha0
  have hleft : ∀ᶠ t in 𝓝[<] a, slope f a t < 0 :=
    (hea.tendsto_slope.eventually (eventually_lt_nhds he0)).filter_mono
      (nhdsWithin_mono a (fun _ hu => ne_of_lt hu))
  obtain ⟨t,ht,hlt⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hza)).and hleft).exists
  rw [slope_def_field, ha0, sub_zero] at hlt
  have hft : 0 < f t := by
    simpa using (div_lt_iff_of_neg (sub_neg.mpr ht.2)).mp hlt
  have hty := ht.2.le.trans ha.1.1.2
  obtain ⟨u,hu,hfu⟩ := intermediate_value_Ioo ht.1.le
    (hc'.mono (Icc_subset_Icc le_rfl hty))
    (show (0 : ℝ) ∈ Ioo (f z) (f t) from ⟨hfz,hft⟩)
  exact (hu.2.trans ht.2).not_ge (ha.2 (show u ∈ Icc z y ∩ f ⁻¹' {0}
    from ⟨⟨hu.1.le,hu.2.le.trans hty⟩,hfu⟩))

/-- Bound for the limiting kernel mass in the volume comparison. -/
theorem half_mass {β M B : ℝ} (hb : β ≤ 1/2) (hp : 0 < M)
    (h : B ≤ β / (2*(1-β)) * M) : B / M ≤ 1/2 := by
  have h1 : 0 < 2 * (1 - β) := by linarith
  have h2 : β / (2 * (1 - β)) ≤ 1/2 := by rw [div_le_iff₀ h1]; linarith
  rw [div_le_iff₀ hp]
  exact h.trans (mul_le_mul_of_nonneg_right h2 hp.le)

/-- The two endpoint tests for the upper envelope also control its
interior if its derivative is convex and starts nonpositive. -/
theorem envelope {f r : ℝ → ℝ} {W : ℝ}
    (hf : ∀ a b, 0 ≤ a → a < b → b ≤ W →
      ∃ x ∈ Ioo a b, f b - f a = r x * (b-a))
    (hr : ConvexOn ℝ (Icc 0 W) r) (h0 : r 0 ≤ 0)
    (hl : f 0 < 0) (hu : f W < 0) :
    ∀ z ∈ Icc 0 W, f z < 0 := by
  intro z hz
  rcases hz.1.eq_or_lt with h|hz0
  · exact h ▸ hl
  rcases hz.2.eq_or_lt with h|hzW
  · exact h.symm ▸ hu
  by_contra! h
  obtain ⟨x,hx,he⟩ := hf 0 z le_rfl hz0 hz.2
  obtain ⟨y,hy,he'⟩ := hf z W hz0.le hzW le_rfl
  have hp : 0 < r x := pos_of_mul_pos_left
    (he ▸ sub_pos.mpr (hl.trans_le h)) (sub_nonneg.mpr hz.1)
  have hn : r y ≤ 0 := le_of_not_gt (fun heq =>
    (sub_neg.mpr (hu.trans_le h)).not_ge (he'.symm ▸
      (mul_pos heq (sub_pos.mpr hzW)).le))
  have hyp := hz0.trans hy.1
  have hx' : 0 ≤ x / y := div_nonneg hx.1.le hyp.le
  have hy' : 0 ≤ 1 - x / y := sub_nonneg.mpr ((div_le_one hyp).mpr (hx.2.trans hy.1).le)
  have hv := hr.2 (show (0 : ℝ) ∈ Icc 0 W from ⟨le_rfl,hz.1.trans hz.2⟩)
    (show y ∈ Icc 0 W from ⟨hyp.le,hy.2.le⟩) hy' hx' (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,zero_add,
    div_mul_cancel₀ _ hyp.ne'] at hv
  exact hp.not_ge (hv.trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hy' h0)
    (mul_nonpos_of_nonneg_of_nonpos hx' hn)))

/-- The continuous test implies the downward step condition at every
index. Here w j is the exponential density and c j the positive factor
relating the next integral to the increment of the averages u. -/
theorem profile_down {D : ℝ → ℝ} {w : ℕ → ℝ → ℝ} {u c : ℕ → ℝ} {a T : ℝ}
    (ha : 0 < a) (hd : ContinuousOn D (Ioi 0)) (hm : StrictAntiOn D (Ioc 0 a))
    (ht : ∀ x, a ≤ x → D x < T)
    (hw : ∀ j x, 0 < x → 0 < w j x) (hc : ∀ j, 0 < c j)
    (hi : ∀ j, IntegrableOn (fun x => w j x * (D x - u j)) (Ioi 0))
    (hj : ∀ j, IntegrableOn (fun x => exp (-x) * (w j x * (D x - u j))) (Ioi 0))
    (hz : ∀ j, ∫ x in Ioi (0 : ℝ), w j x * (D x - u j) = 0)
    (hn : ∀ j, ∫ x in Ioi (0 : ℝ), exp (-x) * (w j x * (D x - u j)) =
        c j * (u (j+1) - u j)) : ∀ j, u (j+1) < u j → u j ≤ T := by
  intro j h
  by_contra! hgt
  have hp := profile_step ha hd hm (fun x hx => (ht x hx).trans hgt)
    (hw j) (hi j) (hj j) (hz j)
  rw [hn] at hp
  exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (hc j).le (sub_nonpos.mpr h.le))

/-- The infinite weighted test in Proposition 14.12. Analytic hypotheses
are required only at zeros, apart from continuity of F. Existence of a
zero is an input, supplied in the paper by the pole signs. -/
theorem one_simple {u : ℕ → ℝ} {T a b : ℝ} {F : ℝ → ℝ}
    (down : ∀ j, u (j+1) < u j → u j ≤ T)
    (hc : ContinuousOn F (Ioo a b))
    (he : ∃ x ∈ Ioo a b, F x = 0)
    (ht : ∀ s ∈ Ioo a b, F s = 0 →
      ∃ (w r : ℕ → ℝ) (L A cost : ℝ), T < L ∧ (∀ j, 0 ≤ w j) ∧
        Antitone r ∧ (∃ j, L < u j) ∧ HasSum (fun j => w j * (u j - L)) 0 ∧
        HasSum (fun j => r j * (w j * (u j - L))) A ∧
        0 < cost ∧ HasDerivAt F (A - cost) s) :
    (∃! x, x ∈ Ioo a b ∧ F x = 0) ∧
    ∀ x ∈ Ioo a b, F x = 0 → deriv F x < 0 := by
  have slopeAt : ∀ s ∈ Ioo a b, F s = 0 → ∃ d < 0, HasDerivAt F d s := by
    intro s hs h
    obtain ⟨w,r,L,A,c,hL,hw,hr,hu,h0,hA,hc',hd⟩ := ht s hs h
    exact ⟨A-c,score_slope hL down hw hr hu h0 hA hc', hd⟩
  have sep : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x < y → F x = 0 → F y = 0 → False := by
    intro x hx y hy hxy hf hg
    have sub : Icc x y ⊆ Ioo a b := fun _ hz => ⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩
    exact no_second hxy (hc.mono sub) hf hg (fun z hz => slopeAt z (sub hz))
  constructor
  · obtain ⟨x,hx,h⟩ := he
    refine ⟨x,⟨hx,h⟩,?_⟩
    rintro y ⟨hy,hy'⟩
    exact le_antisymm (le_of_not_gt fun hxy => sep x hx y hy hxy h hy')
      (le_of_not_gt fun hyx => sep y hy x hx hyx hy' h)
  · intro x hx h
    obtain ⟨d,hd,hdx⟩ := slopeAt x hx h
    rwa [hdx.deriv]

end Uniqueness

module

public import Uniqueness
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! From the level derivative test to the exponential averages in Section 14.
The derivative is required only where the profile is at or above the threshold. -/

open MeasureTheory Real Set
noncomputable section
namespace AnalyticProfile

def avg (D : ℝ → ℝ) (p : ℝ) := p * ∫ x in Ioi (0 : ℝ), exp (-p*x) * D x

theorem center {D : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hi : IntegrableOn (fun x => exp (-p*x) * D x) (Ioi 0)) (L : ℝ) :
    p * (∫ x in Ioi (0 : ℝ), exp (-p*x) * (D x - L)) = avg D p - L := by
  have h := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) 0
  simp_rw [mul_sub]
  rw [integral_sub hi (h.mul_const L), integral_mul_const,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hp) 0, mul_zero, exp_zero, avg]
  field_simp

/-- A zero centered average and the strict tail bound force one crossing. -/
theorem crossing {D w : ℝ → ℝ} {a L : ℝ} (ha : 0 < a)
    (hd : ContinuousOn D (Ioi 0))
    (hs : ∀ x, 0 < x → D x = L → ∃ d < 0, HasDerivAt D d x)
    (ht : ∀ x, a ≤ x → D x < L) (hw : ∀ x, 0 < x → 0 < w x)
    (hi : IntegrableOn (fun x => w x * (D x - L)) (Ioi 0))
    (hz : ∫ x in Ioi (0 : ℝ), w x * (D x - L) = 0) :
    ∃ c > 0, D c = L ∧ (∀ y, 0 < y → y < c → L ≤ D y) ∧ (∀ y, c < y → D y < L) := by
  have he : ∃ x, 0 < x ∧ L < D x := by
    by_contra! h
    have hp := Uniqueness.positive_tail ha hi.neg
      (fun x hx => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (hw x hx).le (sub_nonpos.mpr (h x hx))))
      (fun x hx => neg_pos.mpr (mul_neg_of_pos_of_neg
        (hw x (ha.trans hx)) (sub_neg.mpr (ht x hx.le))))
    simp only [Pi.neg_apply, integral_neg, hz, neg_zero, lt_self_iff_false] at hp
  have cont (x y : ℝ) (hx : 0 < x) : ContinuousOn D (Icc x y) :=
    hd.mono (fun _ hu => hx.trans_le hu.1)
  have sep {x y : ℝ} (hx : 0 < x) (hxy : x < y) (h : D x = L) (k : D y = L) : False := by
    apply Uniqueness.no_second (f := fun t => D t - L) hxy
      ((cont x y hx).sub continuousOn_const) (sub_eq_zero.mpr h) (sub_eq_zero.mpr k)
    intro t ht' heq
    obtain ⟨d,hd',hD⟩ := hs t (hx.trans_le ht'.1) (sub_eq_zero.mp heq)
    exact ⟨d,hd',hD.sub_const L⟩
  obtain ⟨x,hx,hL⟩ := he
  have hxa : x < a := lt_of_not_ge (fun h => (ht x h).asymm hL)
  obtain ⟨c,hc,heq⟩ := intermediate_value_Icc' hxa.le (cont x a hx)
    (show L ∈ Icc (D a) (D x) from ⟨(ht _ le_rfl).le,hL.le⟩)
  have hxc : x < c := lt_of_le_of_ne hc.1 (by rintro rfl; exact hL.ne heq.symm)
  have hc0 := hx.trans hxc
  refine ⟨c,hc0,heq,?_,?_⟩
  · intro y hy hyc
    by_contra! h
    rcases le_total x y with hxy | hyx
    · obtain ⟨t,ht',he'⟩ := intermediate_value_Icc' hxy (cont x y hx)
        (show L ∈ Icc (D y) (D x) from ⟨h.le,hL.le⟩)
      exact sep (hx.trans_le ht'.1) (ht'.2.trans_lt hyc) he' heq
    · obtain ⟨t,ht',he'⟩ := intermediate_value_Icc hyx (cont y x hy)
        (show L ∈ Icc (D y) (D x) from ⟨h.le,hL.le⟩)
      exact sep (hy.trans_le ht'.1) (ht'.2.trans_lt hxc) he' heq
  · intro y hy
    by_contra! h
    have hya : y ≤ a := le_of_not_gt fun h' => (ht y h'.le).not_ge h
    obtain ⟨t,ht',he'⟩ := intermediate_value_Icc' hya (cont y a (hc0.trans hy))
      (show L ∈ Icc (D a) (D y) from ⟨(ht _ le_rfl).le,h⟩)
    exact sep hc0 (hy.trans_le ht'.1) heq he'

/-- The rate can be any positive real number. -/
theorem step {D : ℝ → ℝ} {p T a : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hd : ContinuousOn D (Ioi 0))
    (hs : ∀ x, 0 < x → T ≤ D x → ∃ d < 0, HasDerivAt D d x)
    (ht : ∀ x, a ≤ x → D x < T)
    (hi : IntegrableOn (fun x => exp (-p*x) * D x) (Ioi 0))
    (hj : IntegrableOn (fun x => exp (-(p+1)*x) * D x) (Ioi 0))
    (hL : T ≤ avg D p) : avg D p < avg D (p+1) := by
  let L := avg D p
  have hp' : 0 < p+1 := by linarith
  have ic (q : ℝ) (hq : 0 < q)
      (h : IntegrableOn (fun x => exp (-q*x) * D x) (Ioi 0)) :
      IntegrableOn (fun x => exp (-q*x) * (D x - L)) (Ioi 0) := by
    simp_rw [mul_sub]
    exact h.sub ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).mul_const L)
  have hz : (∫ x in Ioi (0 : ℝ), exp (-p*x) * (D x - L)) = 0 :=
    (mul_eq_zero.mp ((center hp hi L).trans (sub_self _))).resolve_left hp.ne'
  obtain ⟨c,hc,_,hl,hr⟩ := crossing ha hd
    (fun x hx h => hs x hx (hL.trans h.ge))
    (fun x hx => (ht x hx).trans_le hL) (fun x _ => exp_pos (-p*x)) (ic p hp hi) hz
  have he : (fun x => exp (-x) * (exp (-p*x) * (D x - L))) =
      (fun x => exp (-(p+1)*x) * (D x - L)) := by
    funext x
    rw [← mul_assoc, ← exp_add, show -x + -p*x = -(p+1)*x by ring]
  have pos := Uniqueness.tilt hc (ic p hp hi) (he.symm ▸ ic (p+1) hp' hj) hz
    (fun x hx h => mul_nonneg (exp_pos _).le (sub_nonneg.mpr (hl x hx h)))
    (fun x hx => mul_neg_of_pos_of_neg (exp_pos _) (sub_neg.mpr (hr x hx)))
  rw [he] at pos
  exact sub_pos.mp ((center hp' hj L) ▸ mul_pos hp' pos)

/-- Index by j+1 to avoid ever postulating an exponential law of rate zero. -/
theorem down {D : ℝ → ℝ} {T a : ℝ} (ha : 0 < a)
    (hd : ContinuousOn D (Ioi 0))
    (hs : ∀ x, 0 < x → T ≤ D x → ∃ d < 0, HasDerivAt D d x)
    (ht : ∀ x, a ≤ x → D x < T)
    (hi : ∀ j : ℕ, IntegrableOn (fun x => exp (-(j+1 : ℝ)*x) * D x) (Ioi 0)) :
    ∀ j : ℕ, avg D (↑(j+1 : ℕ)+1) < avg D (↑j+1) → avg D (↑j+1) ≤ T := by
  intro j hj
  have h := hi (j+1)
  push_cast at h hj
  by_contra! hm
  exact hj.asymm (step (by positivity) ha hd hs ht (hi j) h hm.le)

/-- Compose the derivative test with the weighted score hypotheses.
Existence of a zero, the score representation and the strict cost remain inputs. -/
theorem unique {D : ℝ → ℝ} {T a : ℝ} {l r : ℝ} {F : ℝ → ℝ} (ha : 0 < a)
    (hd : ContinuousOn D (Ioi 0))
    (hs : ∀ x, 0 < x → T ≤ D x → ∃ d < 0, HasDerivAt D d x)
    (ht : ∀ x, a ≤ x → D x < T)
    (hi : ∀ j : ℕ, IntegrableOn (fun x => exp (-(j+1 : ℝ)*x) * D x) (Ioi 0))
    (hc : ContinuousOn F (Ioo l r))
    (he : ∃ x ∈ Ioo l r, F x = 0)
    (htScore : ∀ s ∈ Ioo l r, F s = 0 →
      ∃ (w r : ℕ → ℝ) (L A cost : ℝ), T < L ∧ (∀ j, 0 ≤ w j) ∧
        Antitone r ∧ (∃ j : ℕ, L < avg D (↑j+1)) ∧ HasSum (fun j => w j * (avg D (↑j+1) - L)) 0 ∧
        HasSum (fun j => r j * (w j * (avg D (↑j+1) - L))) A ∧
        0 < cost ∧ HasDerivAt F (A - cost) s) :
    (∃! x, x ∈ Ioo l r ∧ F x = 0) ∧
    ∀ x ∈ Ioo l r, F x = 0 → deriv F x < 0 := by
  exact Uniqueness.one_simple (u := fun j => avg D (↑j+1)) (down ha hd hs ht hi) hc he htScore

end AnalyticProfile

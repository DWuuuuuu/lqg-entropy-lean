module

public import Uniqueness

@[expose] public section

open Uniqueness Real Set MeasureTheory
noncomputable section

example {D : ℝ → ℝ} {j c L : ℝ} (hc : 0 < c) (h : ContinuousOn D (Ioi 0))
    (hm : StrictAntiOn D (Ioc 0 c)) (ht : ∀ x, c ≤ x → D x < L)
    (hi : IntegrableOn (fun x => exp (-j*x) * (D x - L)) (Ioi 0))
    (hj : IntegrableOn (fun x => exp (-x) * (exp (-j*x) * (D x - L))) (Ioi 0))
    (hz : ∫ x in Ioi (0 : ℝ), exp (-j*x) * (D x - L) = 0) :
    0 < ∫ x in Ioi (0 : ℝ), exp (-x) * (exp (-j*x) * (D x - L)) :=
  profile_step hc h hm ht (fun _ _ => exp_pos _) hi hj hz

example {u : ℕ → ℝ} (h : ∀ j, u (j+1) < u j → u j ≤ 3) (hu : 4 < u 2) :
    4 < u 417 := above (by norm_num : (3:ℝ) < 4) h hu _ (by decide)

example {x d : ℝ} {f : ℝ → ℝ} (hf : HasDerivAt f d x)
    (hp : 0 < f x) (hd : 0 < d) :
    0 < deriv (fun y => (32 + y - 6 / f y) / 30) x :=
  ratio_step 32 hf hp hd (by norm_num) (by norm_num)

example {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/8 + (1/2+1/4)*x) : x ≤ 1/2 := by
  have h := absorb hx le_rfl le_rfl hx'
  norm_num at h
  exact h

example {m b : ℝ} (hm : 0 < m) (h : b ≤ (1/2)/(2*(1-1/2))*m) :
    b / m ≤ 1/2 := half_mass le_rfl hm h

example {δ e t : ℝ} (hd : 0 < δ) (ht : 0 ≤ t) (he : |e| ≤ 2*t) :
    |e * δ / (2*δ)| ≤ 2*t :=
  normalized_error (by linarith) hd hd.le ht (by norm_num) he le_rfl

example : ∃! x : ℝ, x ∈ Ioo (1:ℝ) 3 ∧ x - 2 = 0 ∧
    deriv (fun y : ℝ => y - 2) x ≠ 0 := by
  apply stable_zero (f := fun x => x-2) (by norm_num) (by fun_prop)
    (by norm_num) (by norm_num)
  intro x _
  rw [((hasDerivAt_id' x).sub_const (2:ℝ)).deriv]
  norm_num

example : ∃ k ∈ Ioc (0:ℕ) 6,
    (∀ i ∈ Icc (0:ℕ) 6, (3:ℝ) - i < 0 ↔ k ≤ i) ∧
    (∀ i ∈ Icc (0:ℕ) 6, (3:ℝ) - i = 0 → k = i+1) := by
  apply downward_cut (x := fun i => 3-i) (w := fun _ => 1) (by decide)
    (by norm_num) (by norm_num) (by intros; norm_num)
  intro i _ _
  push_cast
  linarith

example {f : ℝ → ℝ} (h : ContinuousOn f (Icc 1 3)) (h1 : f 1 = 0) (h3 : f 3 = 0)
    (hd : ∀ u ∈ Icc (1:ℝ) 3, f u = 0 → HasDerivAt f (-1) u) : False :=
  no_second (by norm_num) h h1 h3 (fun x hx he => ⟨-1,by norm_num,hd x hx he⟩)

example {f r : ℝ → ℝ} (hr : ConvexOn ℝ (Icc 0 1) r)
    (ht : ∀ a b, 0 ≤ a → a < b → b ≤ 1 →
      ∃ x ∈ Ioo a b, f b - f a = r x * (b-a))
    (h0 : r 0 ≤ 0) (hl : f 0 < 0) (hu : f 1 < 0) :
    f (1/2) < 0 := envelope ht hr h0 hl hu _ ⟨by norm_num,by norm_num⟩

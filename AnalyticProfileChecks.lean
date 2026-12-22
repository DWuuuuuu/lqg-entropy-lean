module

public import AnalyticProfile

@[expose] public section

open AnalyticProfile MeasureTheory Real Set
noncomputable section

example (p : ℝ) (hp : 0 < p) (c : ℝ) : avg (fun _ => c) p = c := by
  rw [avg, integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hp) 0]
  simp only [mul_zero, exp_zero]
  field_simp

-- On (0,3) this polynomial turns upward below zero.
example {x : ℝ} (h : (0:ℝ) ≤ (x-1)*(x-3)) (hx' : x < 3) :
    ∃ d < 0, HasDerivAt (fun y => (y-1)*(y-3)) d x := by
  have hx1 : x ≤ 1 := le_of_not_gt fun g =>
    h.not_gt (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  have h1 := (hasDerivAt_id' x).sub_const 1
  have h3 := (hasDerivAt_id' x).sub_const 3
  refine ⟨_, ?_, h1.mul h3⟩
  linarith

example {D : ℝ → ℝ} {T a : ℝ} (ha : 0 < a)
    (hd : ContinuousOn D (Ioi 0))
    (hs : ∀ x, 0 < x → T ≤ D x → ∃ d < 0, HasDerivAt D d x)
    (ht : ∀ x, a ≤ x → D x < T)
    (hi : ∀ j : ℕ, IntegrableOn (fun x => exp (-(j+1 : ℝ)*x) * D x) (Ioi 0)) (hT : T ≤ avg D 1) : avg D 1 < avg D 2 := by
  have h := step (by norm_num : (0:ℝ) < 1) ha hd hs ht
    (by simpa using hi 0) (by simpa using hi 1) hT
  norm_num at h
  exact h

example {D : ℝ → ℝ} {T a : ℝ} (ha : 0 < a)
    (hd : ContinuousOn D (Ioi 0))
    (hs : ∀ x, 0 < x → T ≤ D x → ∃ d < 0, HasDerivAt D d x)
    (ht : ∀ x, a ≤ x → D x < T)
    (hi : ∀ j : ℕ, IntegrableOn (fun x => exp (-(j+1 : ℝ)*x) * D x) (Ioi 0)) (j : ℕ) (h : T < avg D (↑j+1)) :
    avg D (↑j+1) ≤ avg D (↑(j+1 : ℕ)+1) :=
  le_of_not_gt fun g => h.not_ge (down ha hd hs ht hi j g)

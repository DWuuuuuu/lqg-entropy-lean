module

public import Beyond
public import DiskReview

@[expose] public section

open MeasureTheory Filter Topology Real
noncomputable section

example {a : ℝ} (h : cos a ≠ 0) :
    HasDerivAt (fun q : ℝ => cos a / cos (a - π * (2 * q)))
      (-(2 * π * tan a)) 1 :=
  DiskReview.radius_slope h

example : {x : ℝ | sin x = 0 ∧ cos x ≠ 0}.Countable := by
  apply (DiskReview.simple_zeros_countable sin).mono
  exact fun x hx => ⟨hx.1, cos x, hx.2, hasDerivAt_sin x⟩

example {f g : ℝ → ℝ} {x : ℝ} (hf : HasDerivAt f 1 x) (hg : HasDerivAt g 3 x) :
    HasDerivAt (fun t => g t * 3 - f t * 6) 3 x := by
  have h := DiskReview.minor_derivative (γ := 1) (b := 1) (e := 2)
    (M := f) (Z := g) (x := x) 3 6 (by norm_num; exact hf) (by norm_num; exact hg)
  norm_num at h
  exact h

example : 1 < (2 + (8 / 3 : ℝ) / 2) * (5 / 8) - 8 / 3 * (5 / 8 : ℝ) ^ 2 :=
  Beyond.free_arc_margin (by norm_num) (by norm_num) (by norm_num)

example : ¬ Summable (fun n : ℕ => (n : ℝ) ^ ((-1 / 2 : ℝ) + 0 - 1 / 2)) := by
  rw [Beyond.threshold]
  norm_num

example : ¬ Summable (fun n : ℕ => (n : ℝ) ^ ((-3 / 2 : ℝ) + 1 - 1 / 2)) := by
  rw [Beyond.threshold]
  norm_num

example : Summable (fun n : ℕ => (n : ℝ) ^ ((-1 : ℝ) + 0 - 1 / 2)) ∧
    ¬ Summable (fun n : ℕ => (n : ℝ) ^ ((-1 : ℝ) + 1 - 1 / 2)) := by
  rw [Beyond.threshold, Beyond.threshold]
  norm_num

example {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) (hu : ∀ i, p i ≤ 1)
    (hs : Summable (fun i => p i ^ (3 / 4 : ℝ))) :
    Summable (fun i => p i * (-log (p i))) := by
  apply Beyond.bead_summable hp hu (a := 1 / 4) (by norm_num)
  norm_num
  exact hs

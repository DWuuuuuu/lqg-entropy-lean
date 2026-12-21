module

public import Perimeter

@[expose] public section

open Finset Filter Real Topology

noncomputable section

example : (3:ℝ)/2 - 4/3 ≤ 1 - 2*(3/2 - 4/3) :=
  (Perimeter.threshold (κ := 3) (by norm_num)).mpr (by norm_num)

example : ¬ ((3:ℝ)/2 - 4/(18/5) ≤ 1 - 2*(3/2 - 4/(18/5))) := by
  rw [Perimeter.threshold (by norm_num)]
  norm_num

example : (3:ℝ)/2 - 4/(24/7) ≤ 1 - 2*(3/2 - 4/(24/7)) :=
  (Perimeter.threshold (κ := 24/7) (by norm_num)).mpr le_rfl

example {x : ℝ} (h : 0 < x) (h' : x < 1) :
    x ^ (1/3 : ℝ) < (2/(2+1/3)) * ((1-x^((2:ℝ)+1/3))/(1-x^2)) :=
  Perimeter.correction_positive h h' (by norm_num)

example {M : ℝ} (hl : M ≤ (9/5)*(8/5)/(1+5/6)) :
    0 < 5/3 - 4*(1/2 : ℝ)/(2+1/3) * M :=
  Perimeter.endpoint_loss (by linarith)

example {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hh : ¬ Summable w) :
    Tendsto (fun n => (∑ i ∈ range n, w i * (0 : ℝ)) / (∑ i ∈ range n, w i))
      atTop (𝓝 0) :=
  Perimeter.weighted_counts (h := fun _ => 0) hw hh (by simp)

example {h s : ℕ → ℝ} {H c : ℝ}
    (hp : ∀ᶠ n in atTop, 0 < s n) (hc : c < 0)
    (he : Tendsto (fun n => (h n-H)/s n) atTop (𝓝 c))
    (hd : Tendsto (fun n : ℕ => (n:ℝ)*(h (n+1)-h n)/(h n-H)) atTop (𝓝 (-(1/3:ℝ)))) :
    ∀ᶠ n in atTop, h n < h (n+1) ∧ h (n+1) < H :=
  (Perimeter.fixed_bracket (by norm_num) hp he hd).1 hc

example {h s : ℕ → ℝ} {H c a : ℝ} (ha : 0 < a)
    (hp : ∀ᶠ n in atTop, 0 < s n) (hc : 0 < c)
    (he : Tendsto (fun n => (h n-H)/s n) atTop (𝓝 c))
    (hd : Tendsto (fun n : ℕ => (n:ℝ)*(h (n+1)-h n)/(h n-H)) atTop (𝓝 (-a))) :
    ∀ᶠ n in atTop, H < h (n+1) ∧ h (n+1) < h n :=
  (Perimeter.fixed_bracket ha hp he hd).2 hc

example {u e : ℝ} (h : 2*u ≤ u+e) : u ≤ e := by
  have ht := Perimeter.contraction_error (M := 2) (B := 1) (u := u) (e := e)
    (by norm_num) (by linarith)
  norm_num at ht
  exact ht

example {A B : ℕ → ℝ}
    (he : Tendsto (fun n : ℕ => (n : ℝ)*(B n - A n) - 1) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, A n < B n :=
  Perimeter.window_gain (c := fun _ => 1) (δ := 1) (by norm_num)
    (Eventually.of_forall fun _ => le_rfl) he

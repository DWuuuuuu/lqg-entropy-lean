module

public import Crossing

@[expose] public section

open Crossing Real Filter Topology
noncomputable section

example : (∑ n ∈ Finset.range 0, term 2 n) = 0 := by
  rw [telescope]
  norm_num

example : (∑ n ∈ Finset.range 3, term 2 n) = 8/3 - 2/7 - 2/9 := by
  rw [telescope]
  norm_num

example : HasSum (fun n : ℕ => 8/((2*(n:ℝ)+3)^2-4)) (8/3) := by
  apply sum_two.congr_fun
  intro i
  unfold term
  norm_num

example : score (3/2) < 0 := by
  have h := score_strict (show (3/2:ℝ) ∈ Set.Ioo 1 3 by constructor <;> norm_num)
    (show (2:ℝ) ∈ Set.Ioo 1 3 by constructor <;> norm_num) (by norm_num)
  rwa [two_zero] at h

example : 0 < score (5/2) := by
  have h := score_strict (show (2:ℝ) ∈ Set.Ioo 1 3 by constructor <;> norm_num)
    (show (5/2:ℝ) ∈ Set.Ioo 1 3 by constructor <;> norm_num) (by norm_num)
  rwa [two_zero] at h

example (a : ℝ) (h : 1 < a ∧ a < 3) :
    ((∑' n : ℕ, 4*a/((2*(n:ℝ)+3)^2-a^2)) - 4*a/(a^2-1) = 0) ↔ a = 2 :=
  unique_zero h

example (x a : ℕ → ℝ) (h : Tendsto x atTop (𝓝[>] 0))
    (ha : Tendsto a atTop (𝓝 2)) :
    Tendsto (fun i => tan (x i) / tan (a i*x i)) atTop (𝓝 (1/2)) :=
  half_depth h ha

example {w : ℝ} (h : w < 1) :
    w - 1 + 1/(1/(1-w)) = 0 :=
  (onset_zero h (by have : 0 < 1-w := by linarith
                    positivity)).mpr rfl

-- A tied depth is possible even when the normalized sequence is strict.
example :
    ∃ k ∈ Set.Ioc (0:ℕ) 6, (∀ i ∈ Set.Icc (0:ℕ) 6, 0 < (i:ℝ)-3 ↔ k ≤ i) ∧
      (∀ i ∈ Set.Icc (0:ℕ) 6, (i:ℝ)-3 = 0 → k = i+1) := by
  apply lattice_cut (w:=fun _ => 1) (x:=fun i => (i:ℝ)-3) <;> norm_num


example : |(5:ℝ)/(5+4)^2 - 5/(5+5)^2| ≤ 2/4^2 :=
  (cell_error (p:=5) (j:=4) (v:=5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2

-- A genuinely complex inverse in one dimension, with nonreal data.
example : ‖(Complex.I : ℂ)‖ ≤ (1/2)/(1-1/2)*1 := by
  apply inverse_bound (ι:=Unit) (Q:=fun _ _ => 1/2) (K:=fun _ _ => 1/2)
    (d:=fun _ => Complex.I/2) (e:=fun _ => Complex.I) (f:=fun _ => 1)
    (C:=1) (q:=1/2) (B:=1/2) (i:=())
  all_goals first | exact fun _ => (hasSum_fintype _).summable | norm_num
  rw [show Complex.I - Complex.I/2 = ∑ _ : Unit, (1/2:ℂ)*Complex.I by
    simp
    ring]
  exact hasSum_fintype _

-- A reusable instantiation at positive integer half-perimeters.
example {ρ f g : ℕ → ℝ} {r : ℝ}
    (hf : ∀ i, HasSum (fun j => row (fun k : ℕ => k+1) ρ r i j * f j) (f i - 1))
    (hg : ∀ i, HasSum (fun j => row (fun k : ℕ => k+1) ρ r i j * g j) (g i - 1))
    (j : ℕ) :
    HasSum (fun i => ρ i / ((i:ℝ)+1) * (g i-f i) *
      row (fun k : ℕ => k+1) ρ r i j) (ρ j / ((j:ℝ)+1) * (g j-f j)) :=
  dual_invariant (p:=fun k : ℕ => k+1) (fun _ => by positivity) hf hg j

example {a : ℕ → ℝ} (ha : HasSum a 1) (hp : ∀ j, 0 ≤ a j) (n : ℕ)
    (h : 0 < a (n+1)) : (∑ i ∈ Finset.range (n+1), a i) - 1 < 0 := by
  simpa using meeting_sign ha hp (d:=1) (e:=0) zero_lt_one n 1 (by simpa using h)

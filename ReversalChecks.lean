module

public import Reversal

@[expose] public section

open Real Filter Topology Reversal
noncomputable section

-- A one-state resolvent with possible repeated visits.
example : |(1:ℝ)/2| ≤ (1/4)*2 := by
  exact weighted_residual (ι:=Unit) (K:=fun _ _ => 1/2) (f:=fun _ => 1)
    (e:=fun _ => 1/2) (d:=fun _ => 1/4) (w:=fun _ => 2) (q:=1/2) (C:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ => (hasSum_fintype _).summable)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by convert hasSum_fintype (fun _ : Unit => (1:ℝ)/2 * 2) using 1; norm_num)
    (fun _ => by convert hasSum_fintype (fun _ : Unit => (1:ℝ)/2 * (1/2)) using 1; norm_num)
    ()

example {a b M u : ℝ} (ha : 0 < a) (hu : 0 < u) (hf : a+b*u ≤ M*u) : b < M :=
  (strict_gap ha hu hf).2

-- The endpoint x = J = 1 is allowed in the uniform estimate.
example {b : ℝ} (h : 0 ≤ b) (hb : b ≤ 1/2) :
    (1-b*1)*(1-b)/((1-b)*(1-b*1)) - (1+b*(1-1)) ≤ 2*b^2 :=
  (uniform_cancellation (x:=1) (J:=1) h hb zero_le_one le_rfl le_rfl).2

example : 1 < Gamma (5/6) := gamma_lower (by norm_num) (by norm_num)

example : 0 < 5/3 - 4*(1/2 : ℝ)/(2+1/3) *
    (√π * (2:ℝ) ^ (2/3:ℝ) / ((1+√3/2)*Gamma (5/6)*Gamma (2/3))) :=
  Perimeter.endpoint_loss gamma_endpoint

example {h g S : ℕ → ℝ} {H M c : ℝ}
    (hc : 0 < c) (hp : ∀ᶠ n in atTop, 0 < S n) (hm : 0 < M)
    (hu : M ≤ √π * (2:ℝ) ^ (2/3:ℝ) / ((1+√3/2)*Gamma (5/6)*Gamma (2/3)))
    (he : Tendsto (fun n => (h n-H)/S n) atTop
      (𝓝 (c * (4*(1/2)/(2+1/3)*M - 5/3))))
    (ge : Tendsto (fun n => (g n-H)/S n) atTop
      (𝓝 (c * (4*(1/2)/(2+1/3)*M))))
    (hs : Tendsto (fun n : ℕ => (n:ℝ)*(h (n+1)-h n)/(h n-H)) atTop (𝓝 (-(1/3:ℝ))))
    (gs : Tendsto (fun n : ℕ => (n:ℝ)*(g (n+1)-g n)/(g n-H)) atTop (𝓝 (-(1/3:ℝ)))) :
    ∀ᶠ n in atTop, h n < h (n+1) ∧ h (n+1) < H ∧ H < g (n+1) ∧ g (n+1) < g n :=
  opposite_brackets hc hp hm hu he ge hs gs

example (a b : ℝ) :
    (a/2)*(2/((2:ℝ)+7)*b) = (b/7)*(7/((7:ℝ)+2)*a) :=
  kernel_symmetry (by norm_num) (by norm_num) a b

example {K : ℕ → ℕ → ℝ} {μ f : ℕ → ℝ} (hs : ∀ i j, μ i * K i j = μ j * K j i)
    (hh : ∀ i, HasSum (fun j => K i j * f j) (f i)) (j : ℕ) :
    ∑' i, μ i * f i * K i j = μ j * f j :=
  (invariant_weights hs hh j).tsum_eq

example {K : ℕ → ℕ → ℝ} {w f u : ℕ → ℝ} {A c r v : ℝ}
    (hn : ∀ i j, 0 ≤ w i * K i j) (hw : ∀ i, 0 ≤ w i)
    (hi : ∀ j, HasSum (fun i => w i * K i j) (w j))
    (hf : Summable fun i => w i * f i)
    (hs : Summable w) (hp : 0 < ∑' i, w i)
    (hu : Summable fun i => w i * u i)
    (he : ∀ i, f i - ∑' j, K i j * f j = u i - (A/c + v*r/(1-r))) :
    A/c = (∑' i, w i * u i)/(∑' i, w i) - v*r/(1-r) :=
  coefficient_test hn hw hi hf hs hp hu he

-- Use log half-perimeter for X in the location estimate.
example {k R : ℕ → ℝ} {C q y l : ℝ} (hq : q < l)
    (hc : ∀ᶠ i in atTop, |R i| ≤ C)
    (hk : ∀ᶠ i : ℕ in atTop, k i = 1 + q * log i + y * √(log i) + R i) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ i : ℕ in atTop, k i < (l-d)*log i := by
  have hx : Tendsto (fun i : ℕ => log i) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact below_window hq (hx.eventually (eventually_gt_atTop 0)) (first_scale hx hc hk)

example {M e f R : ℝ} (hm : 0 < M)
    (hu : M ≤ √π * (2:ℝ) ^ (2/3:ℝ) / ((1+√3/2)*Gamma (5/6)*Gamma (2/3)))
    (he : |e| ≤ R) (hf : |f| ≤ R) (t H : ℝ) :
    let l : ℝ := 4*(1/2)/(2+1/3)*M
    |l/(5/3) * (H+(l-5/3)*t+e) + (1-l/(5/3)) * (H+l*t+f) - H| ≤ R := by
  have ha := Perimeter.endpoint_loss (hu.trans_lt gamma_endpoint)
  exact mixed_bound (by positivity) (sub_pos.mp ha) he hf t H

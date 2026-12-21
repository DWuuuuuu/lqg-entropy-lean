module

public import MapSize

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset Filter Topology

noncomputable section

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
    (he : IdentDistrib X Y μ μ) (hx : Integrable (fun w => (X w)^2) μ)
    (hd : Integrable (fun w => X w * (Y w - X w)) μ) :
    (∫ w, X w * (Y w - X w) ∂μ) = -(1/2 : ℝ) * ∫ w, (Y w - X w)^2 ∂μ :=
  MapSize.tagged_square he hx hd

example {T F : ℕ → ℝ} {t f : ℝ}
    (ht : Tendsto T atTop (𝓝 t))
    (hf : ∀ δ : ℝ, 0 < δ → ∀ᶠ p in atTop, f - δ ≤ F p)
    (h : t - f < 1 / 100) :
    ∀ᶠ p in atTop, T p - F p < 1 / 100 :=
  MapSize.omitted_limit ht hf h

example {v : ℕ → ℝ} (h : ∀ j ∈ range 5, 1 ≤ v j) :
    ∑ j ∈ range 5, v j * log ((∑ t ∈ range 5, v t) / v j) ≤
      ((∑ t ∈ range 5, v t) - v 2) * (1 + log (∑ t ∈ range 5, v t)) :=
  MapSize.address_entropy _ h (by simp) rfl

example {w h : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hd : ¬ Summable w)
    (hc : Summable (fun n => w n * h n)) (hp : ∀ m, ∃ n ≥ m, 0 < h n) :
    ∀ m, ∃ n ≥ m, h (n+1) < h n :=
  MapSize.downward_steps hw hd hc hp

example {f e : ℕ → ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (hf : ∀ i < 2, |(f (i+2)-f (i+1)) - (f (i+1)-f i)| ≤ A)
    (he : ∀ i < 2, |e (i+1) - e i| ≤ B) :
    |((f 2 + e 2) - (f 0 + e 0)) / (2 : ℝ) -
      ((f 1 + e 1) - (f 0 + e 0))| ≤ 2 * A + 2 * B := by
  simpa using MapSize.adjacent_from_secant f e hA (by norm_num : 0 < (2 : ℕ)) hf he

example : 7 * log ((7 + 0) / 7) ≤ (0 : ℝ) :=
  MapSize.large_address (by norm_num) le_rfl

example : (3 : ℝ) - ((3-7 : ℕ) : ℝ) = (7 : ℝ) - ((7-3 : ℕ) : ℝ) := by
  simpa only [Nat.cast_ofNat] using MapSize.capped_count 3 7

example {a b : ℝ} {p : ℕ} (hp : 0 < p)
    (he : |(p : ℝ) * (b-a) - 1| < 1) : a < b :=
  MapSize.positive_step (by exact_mod_cast hp) he

example (F : ℕ → ℝ) : ∑ i ∈ range 0, (F (i+1)-F i) = F 0 - F 0 :=
  MapSize.potential_sum F 0

example {x b : ℕ → ℝ} {y : ℕ → ℕ → ℝ} {a : ℝ}
    (hA : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, dist (x n) (y j n) < ε)
    (hF : ∀ j, Tendsto (y j) atTop (𝓝 (b j))) (hL : Tendsto b atTop (𝓝 a)) :
    Tendsto x atTop (𝓝 a) :=
  MapSize.transfer_limit hA hF hL

example {d t : ℕ → ℝ} {w : ℕ → ℕ → ℝ}
    (h : ∀ b, Tendsto (w b) atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0))
    (hs : ∀ b M p, M < p → |d p - d M| ≤ w b M + t b) :
    ∃ c, Tendsto d atTop (𝓝 c) :=
  MapSize.terminal_limit h ht hs

example (F : ℕ → ℝ) : Tendsto (fun i => F i + (1 - F i)) atTop (𝓝 1) :=
  MapSize.complementary_gains (F := F) (by simp) (by simp)

example {K F : ℕ → ℝ} (hF : ∀ᶠ i in atTop, 1/2 ≤ F i)
    (hk : Tendsto (fun i => K i - (1 - F i)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, K i < 1 :=
  MapSize.centered_reversal (by norm_num) hF hk

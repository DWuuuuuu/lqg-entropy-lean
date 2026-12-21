module

public import TriangleRefinements

@[expose] public section

open MeasureTheory InformationTheory Real Filter Topology TriangleRefinements

-- The two shares can be supplied together, and X may be any standard Borel space.
example {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (P : Measure ((ℝ × ℝ) × X)) [IsProbabilityMeasure P]
    (Q : Measure (ℝ × ℝ)) [IsProbabilityMeasure Q] :
    klDiv P (Q.prod P.snd) =
      klDiv P.fst Q + klDiv P (P.fst.prod P.snd) := reference_chain P Q

-- For the other experiment use the larger share first and all retained data second.
example {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure (ℝ × Y)) [IsProbabilityMeasure P] (Q : Measure ℝ)
    [IsProbabilityMeasure Q] :
    klDiv P (P.fst.prod P.snd) ≤ klDiv P (Q.prod P.snd) := marginal_optimal P Q

-- The comparison is the uniform reference at e = 1.
example : 4 * (∫ x in (0:ℝ)..(1/2), x^((1:ℝ)-1) * (1-2*x)) = 1 := by
  rw [blind_integral (by norm_num)]
  norm_num

example : negMulLog 0 ≤ (0:ℝ)^((1:ℝ)/2) / (exp 1 * (1-1/2)) :=
  interval_entropy le_rfl (by norm_num) (by norm_num)

example : negMulLog (1/2) ≤ (1/2:ℝ)^((1:ℝ)/2) / (exp 1 * (1-1/2)) :=
  interval_entropy (by norm_num) (by norm_num) (by norm_num)

example : (1:ℝ)^2/2 < (1:ℝ)^2 ∧ (1:ℝ)^2/2 < 2 :=
  (limiting_charges (g := 1) (by norm_num) (by norm_num)).2.2.2

-- The pole coefficient at kappa = 2 is 8 in this pinning.
example {e b u m : ℕ → ℝ} {B M : ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 B))
    (hu : Tendsto u atTop (𝓝 0)) (hm : Tendsto m atTop (𝓝 M)) :
    Tendsto (fun n => (u n - b n) / (8 + e n * b n) - m n) atTop (𝓝 (-B / 8 - M)) :=
  finite_correction (by norm_num) he hb hu hm

-- At W=21/25 the lower restoration criterion passes while the total mass test fails.
example :
    ¬ ((1-(64/225:ℝ))/(64/225) - (2+4*(64/225)-21/25)/(4*(64/225)) <
      (21/25/2-64/225)/(64/225)) ∧
    -(21/25-2:ℝ)*(21/25+2-4*(64/225))/(4*(4*(64/225))) < 2*(1-8/15)^2 := by
  rw [lower_perimeter (by norm_num), collision_order (by norm_num)]
  norm_num

-- The two tests coincide at chi=1/4 and W=1. Strictness is needed.
example : -(1-2:ℝ)*(1+2-4*(1/4))/(4*(4*(1/4))) = 1-2*(1/4) := by
  rw [collision_order (by norm_num)]
  norm_num

example : 1/(8/15:ℝ) < min (2:ℝ) (1/(8/15)^2) :=
  (barrier_exponents (by norm_num) (by norm_num)).1

example (e : ℝ) : 1+3/4-2*(3/4)*e - (1+3/4)*(1-(1+3/4)*e+(3/4)*e^2)
    = e*(25/16-(21/16)*e) := by
  rw [upper_detuning]
  ring

example (a t r : ℝ) (ha : a^2 = 1/2) :
    -(a^2+(1/3)^2)*t + (2*a*r-(a^2-(1/3)^2)*t) = 2*a*r-t :=
  wick_exponent a (1/3) t r ha

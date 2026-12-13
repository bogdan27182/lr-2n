module

public import Mathlib.Algebra.Order.Round
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The lonely runner conjecture for speeds slightly above twice the number of runners

The three claims below are Theorems 1.1–1.3 of the paper by Bogdan Dumitru and
Mihai Nacu. We count the stationary observer among the `n` runners. The other
`n - 1` speeds are distinct positive integers. A runner at speed `v` has
position `v * t` modulo one at time `t`.

This file states the comparison targets using only Mathlib. The three
placeholders are intentional. The separate Solution imports the proofs.
-/

@[expose] public section

namespace HeightTwo

open Filter Topology MeasureTheory

/-- Distance from a real number to the nearest integer. -/
noncomputable def dnear (x : ℝ) : ℝ := |x - round x|

/-- All moving runners are at least `1 / n` away from the stationary observer. -/
def IsLonelyTime (n : ℕ) (V : Finset ℕ) (t : ℝ) : Prop :=
  ∀ v ∈ V, (1 : ℝ) / n ≤ dnear ((v : ℝ) * t)

/-- The main claim gives one positive improvement and one threshold for all races. -/
def MainStatement : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ V : Finset ℕ,
    V.card = n - 1 → (∀ v ∈ V, 0 < v ∧ (v : ℝ) ≤ (2 + ε) * n) →
    ∃ t : ℚ, IsLonelyTime n V t

/-- Theorem 1.1. For all sufficiently large `n`, speeds at most `(2 + ε) n`
admit a rational lonely time, for some absolute `ε > 0`. -/
theorem height_two : MainStatement := by sorry

/-- The first `n - 1` positive multiples of `g`. We use `g = 1` and `g = 2`. -/
def template (g n : ℕ) : Finset ℕ := (Finset.Icc 1 (n - 1)).image (g * ·)

/-- Lebesgue measure in one period of the times with all distances strictly above `1 / n`. -/
noncomputable def strictMeasure (n : ℕ) (V : Finset ℕ) : ℝ :=
  (volume {t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ v ∈ V, 1 / (n : ℝ) < dnear ((v : ℝ) * t)}).toReal

/-- For `n - 1` speeds, the fewest replacements needed to reach either template. -/
def templateDist (n : ℕ) (V : Finset ℕ) : ℕ :=
  min (V \ template 1 n).card (V \ template 2 n).card

/-- Stability is a statement about arbitrary sequences with `n` tending to infinity. -/
def StabilityStatement : Prop :=
  ∀ (ns : ℕ → ℕ) (Vs : ℕ → Finset ℕ), Tendsto ns atTop atTop →
    (∀ j, (Vs j).card = ns j - 1) → (∀ j, ∀ v ∈ Vs j, 0 < v) →
    Tendsto (fun j => (((Vs j).filter (fun v => 2 * ns j < v)).card : ℝ) / ns j) atTop (𝓝 0) →
    Tendsto (fun j => strictMeasure (ns j) (Vs j)) atTop (𝓝 0) →
    Tendsto (fun j => (templateDist (ns j) (Vs j) : ℝ) / ns j) atTop (𝓝 0)

/-- Theorem 1.2. If only `o(n)` speeds exceed `2n` and the measure of strictly
lonely times tends to zero, then `o(n)` replacements suffice to reach one of
the two templates. The nearer template may vary with the race. -/
theorem height_two_stability : StabilityStatement := by sorry

/-- The same positive replacement fraction and size threshold work for both templates. -/
def ReplacementStatement : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ g : ℕ, (g = 1 ∨ g = 2) →
    ∀ V : Finset ℕ, V.card = n - 1 → (∀ v ∈ V, 0 < v ∧ 3 * v ≤ 7 * n) →
    ((V \ template g n).card : ℝ) ≤ α * n →
    ∃ t : ℝ, IsLonelyTime n V t

/-- Theorem 1.3. For large `n`, replacing at most `α n` elements of either
template preserves a lonely time if every resulting speed is at most `7n / 3`. -/
theorem replacement : ReplacementStatement := by sorry

end HeightTwo

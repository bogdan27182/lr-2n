module

public import Mathlib

/-!
# Lonely runners with speeds slightly above twice their number

Definitions and the statements of the main results of the paper
*The lonely runner conjecture for speeds slightly above twice the number of
runners*.

Convention (as in the paper): `n` is the number of runners including a
stationary observer, so a speed set `V` has `n - 1` elements and the
loneliness threshold is `1 / n`.
-/

@[expose] public section

namespace HeightTwo

/-- Distance from a real number to the nearest integer. -/
noncomputable def dnear (x : ℝ) : ℝ := |x - round x|

/-- `t` is a lonely time for the speed set `V` with `n` runners. -/
def IsLonelyTime (n : ℕ) (V : Finset ℕ) (t : ℝ) : Prop :=
  ∀ v ∈ V, (1 : ℝ) / n ≤ dnear ((v : ℝ) * t)

/-- The template `g * {1, ..., n - 1}`. -/
def template (g n : ℕ) : Finset ℕ := (Finset.Icc 1 (n - 1)).image (g * ·)

/-- **Main theorem** (Theorem 1.1 of the paper). There are absolute
constants `ε > 0` and `n₀` such that every set of `n - 1` distinct positive
integers, all at most `(2 + ε) n`, has a rational lonely time, provided
`n ≥ n₀`. -/
def MainStatement : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ V : Finset ℕ,
    V.card = n - 1 → (∀ v ∈ V, 0 < v ∧ (v : ℝ) ≤ (2 + ε) * n) →
    ∃ t : ℚ, IsLonelyTime n V t

/-- **Replacement theorem** (Theorem 1.3 of the paper). A set of `n - 1`
positive integers, all at most `7n/3`, that differs from the template
`g * {1, ..., n - 1}` (`g = 1` or `g = 2`) in at most `α n` elements has a
lonely time, for `n ≥ N`. -/
def ReplacementStatement : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ g : ℕ, (g = 1 ∨ g = 2) →
    ∀ V : Finset ℕ, V.card = n - 1 → (∀ v ∈ V, 0 < v ∧ 3 * v ≤ 7 * n) →
    ((V \ template g n).card : ℝ) ≤ α * n →
    ∃ t : ℝ, IsLonelyTime n V t

/-! ## Basic facts about `dnear` -/

lemma dnear_nonneg (x : ℝ) : 0 ≤ dnear x := abs_nonneg _

lemma dnear_le_half (x : ℝ) : dnear x ≤ 1 / 2 := by
  unfold dnear
  have := abs_sub_round x
  linarith

lemma dnear_le (x : ℝ) (z : ℤ) : dnear x ≤ |x - z| := round_le x z

lemma dnear_add_int (x : ℝ) (k : ℤ) : dnear (x + k) = dnear x := by
  unfold dnear
  rw [round_add_intCast]
  push_cast
  congr 1
  ring

lemma dnear_neg (x : ℝ) : dnear (-x) = dnear x := by
  apply le_antisymm
  · calc dnear (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := dnear_le _ _
      _ = dnear x := by
        unfold dnear
        push_cast
        rw [← abs_neg]
        congr 1
        ring
  · calc dnear x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := dnear_le _ _
      _ = dnear (-x) := by
        unfold dnear
        push_cast
        rw [← abs_neg]
        congr 1
        ring

/-- If `m` is at distance at least `k` from every multiple of `q`, then
`m / q` is at distance at least `k / q` from every integer. -/
lemma dnear_div_ge (m : ℝ) {q : ℝ} (hq : 0 < q) (k : ℝ)
    (h : ∀ j : ℤ, k ≤ |m - j * q|) : k / q ≤ dnear (m / q) := by
  unfold dnear
  have h1 := h (round (m / q))
  rw [div_le_iff₀ hq]
  calc k ≤ |m - (round (m / q) : ℝ) * q| := h1
    _ = |m / q - round (m / q)| * q := by
      rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq]
      congr 1
      field_simp

/-- Conversely, if `m / q` is closer than `k / q` to an integer, then `m` is
closer than `k` to a multiple of `q`. -/
lemma exists_near_of_dnear_lt (m : ℝ) {q : ℝ} (hq : 0 < q) (k : ℝ)
    (h : dnear (m / q) < k / q) : ∃ j : ℤ, |m - j * q| < k := by
  by_contra hc
  push Not at hc
  exact absurd (dnear_div_ge m hq k hc) (not_le.2 h)

/-- An integer not divisible by `n` is at distance at least `1` from every
multiple of `n`. -/
lemma one_le_abs_sub_of_not_dvd {w : ℤ} {n : ℕ} (h : ¬ (n : ℤ) ∣ w) (j : ℤ) :
    (1 : ℝ) ≤ |(w : ℝ) - j * n| := by
  have hne : w - j * n ≠ 0 := by
    intro h0
    exact h ⟨j, by linarith⟩
  have : (1 : ℤ) ≤ |w - j * n| := Int.one_le_abs hne
  exact_mod_cast this


end HeightTwo

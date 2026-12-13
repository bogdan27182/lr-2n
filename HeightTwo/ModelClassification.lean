module

public import HeightTwo.DoubleLemma

/-!
# Section 7 assembled: classification of the limit profile from the model sets

The combinatorial classification `profile_classification` needs the hypotheses
`h0`, `hstep` and `hdouble`. Here they are derived from the single analytic input
`ModelZero m U` (the model sets `{v ≤ 2n : v < U(v mod m) n}` have vanishing strict
measure) by the three grid lemmas `model_U0`, `model_step` and `model_double`.
-/

@[expose] public section

namespace HeightTwo

open Finset

/-- The symmetry `U r + U (b - r) = 2` forces total mass `m`. -/
lemma mass_of_sym {m : ℕ} [NeZero m] (U : ZMod m → ℝ) (b : ZMod m)
    (hsym : ∀ r, U r + U (b - r) = 2) : ∑ r, U r = m := by
  have h1 : ∑ r, U (b - r) = ∑ r, U r := Equiv.sum_comp (Equiv.subLeft b) U
  have h2 : ∑ r, (U r + U (b - r)) = 2 * m := by
    simp only [hsym, sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring
  rw [sum_add_distrib, h1] at h2
  linarith

/-- **Proposition 7.5 (classification), model form.** A profile `U : ZMod m → [0,2]`
with the reflection symmetry `U r + U (b - r) = 2` and vanishing strict measure of
its model sets is the profile of `[1, n-1]` or of `2 [1, n-1]`. -/
theorem model_classification {m : ℕ} [NeZero m] (U : ZMod m → ℝ) (b : ZMod m) (hb : IsUnit b)
    (hU : ∀ r, 0 ≤ U r ∧ U r ≤ 2) (hsym : ∀ r, U r + U (b - r) = 2)
    (hzero : ModelZero m U) :
    (∀ r, U r = 1) ∨
      ∃ h2 : 2 ∣ m, ∀ r, U r = if ZMod.castHom h2 (ZMod 2) r = 0 then 2 else 0 := by
  set bn := b.val with hbn
  have hbm : bn < m := ZMod.val_lt b
  have hbZ : (bn : ZMod m) = b := ZMod.natCast_zmod_val b
  have hcop : Nat.Coprime bn m := by
    have := ZMod.val_coe_unit_coprime hb.unit
    rwa [IsUnit.unit_spec] at this
  have h0 : 1 ≤ U 0 := model_U0 U hzero
  have hUb : U (bn : ZMod m) ≤ 1 := by
    have := hsym 0; rw [sub_zero] at this; rw [hbZ]; linarith
  refine profile_classification U b hb hU hsym (mass_of_sym U b hsym) h0 ?_ ?_
  · intro r
    by_contra hc
    push Not at hc
    obtain ⟨hr, hr2⟩ := hc
    have hlt : U (r + b) < 2 := lt_of_le_of_ne (hU _).2 hr2
    have hrZ : ((r.val : ℕ) : ZMod m) = r := ZMod.natCast_zmod_val r
    exact model_step U hzero hcop hbm hUb (ZMod.val_lt r) (by rw [hrZ]; exact hr)
      (by rw [hrZ, hbZ]; exact hlt)
  · intro p hp
    by_contra hc
    have hlt : U ((2 * p + 2) * b) < 2 := lt_of_le_of_ne (hU _).2 hc
    exact model_double U hzero hcop hbm hUb p (by rw [hbZ]; exact hp) (by rw [hbZ]; exact hlt)

end HeightTwo

module

public import HeightTwo.Reflection

/-!
# The combinatorial core of the classification (Section 7 of the paper)

The three grid-point arguments of Section 7 produce, for the cutoff profile
`U : ZMod m → ℝ` of the limit, the hypotheses `h0`, `hstep` and `hdouble` below.
Together with the symmetry `U r + U (b - r) = 2` (formula (6.1)) and the mass
condition, they force `U` to be the profile of `{1, …, n-1}` or of
`{2, 4, …, 2n-2}`.
-/

@[expose] public section

namespace HeightTwo

open Finset

lemma min_add_max (x : ℝ) : min x 1 + max (x - 1) 0 = x := by
  rcases le_total x 1 with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

/-- **Classification of the profiles.** -/
theorem profile_classification {m : ℕ} [NeZero m] (U : ZMod m → ℝ) (b : ZMod m) (hb : IsUnit b)
    (hU : ∀ r, 0 ≤ U r ∧ U r ≤ 2) (hsym : ∀ r, U r + U (b - r) = 2)
    (hmass : ∑ r, U r = m) (h0 : 1 ≤ U 0) (hstep : ∀ r, 1 ≤ U r ∨ U (r + b) = 2)
    (hdouble : ∀ p : ZMod m, U ((p + 1) * b) = 0 → U ((2 * p + 2) * b) = 2) :
    (∀ r, U r = 1) ∨
      ∃ h2 : 2 ∣ m, ∀ r, U r = if ZMod.castHom h2 (ZMod 2) r = 0 then 2 else 0 := by
  -- Step a: each `g r = min (U r) 1 + max (U (r+b) - 1) 0` equals `1`
  set g : ZMod m → ℝ := fun r => min (U r) 1 + max (U (r + b) - 1) 0 with hg
  have hg1 : ∀ r, 1 ≤ g r := by
    intro r
    rcases hstep r with h | h
    · simp only [hg, min_eq_right h]; have := le_max_right (U (r + b) - 1) 0; linarith
    · simp only [hg, h]; norm_num; exact (hU r).1
  have hgsum : ∑ r, g r = m := by
    simp only [hg, sum_add_distrib]
    have : ∑ r, max (U (r + b) - 1) 0 = ∑ r, max (U r - 1) 0 :=
      Fintype.sum_equiv (Equiv.addRight b) _ _ (fun r => rfl)
    rw [this, ← sum_add_distrib]
    simp only [min_add_max]; exact hmass
  have hgeq : ∀ r, g r = 1 := by
    have hz : ∑ r, (g r - 1) = 0 := by
      rw [sum_sub_distrib, hgsum]; simp
    have := (sum_eq_zero_iff_of_nonneg (fun r _ => sub_nonneg.2 (hg1 r))).1 hz
    intro r; have := this r (mem_univ r); linarith
  have hstepa : ∀ r, (1 ≤ U r ∧ U (r + b) ≤ 1) ∨ (U r = 0 ∧ U (r + b) = 2) := by
    intro r
    have hgr := hgeq r
    simp only [hg] at hgr
    rcases hstep r with h | h
    · left; refine ⟨h, ?_⟩
      rw [min_eq_right h] at hgr
      have := le_max_left (U (r + b) - 1) 0
      linarith
    · right; refine ⟨?_, h⟩
      rw [h] at hgr
      norm_num at hgr
      have := (hU r).1
      rcases le_total (U r) 1 with h1 | h1
      · rw [min_eq_left h1] at hgr; linarith
      · rw [min_eq_right h1] at hgr; linarith
  -- Step b: three values
  have hvals : ∀ r, U r = 0 ∨ U r = 1 ∨ U r = 2 := by
    intro r
    have h1 := hstepa r
    have h2 := hstepa (r - b)
    simp only [sub_add_cancel] at h2
    rcases h1 with ⟨h1a, -⟩ | ⟨h1a, -⟩
    · rcases h2 with ⟨-, h2b⟩ | ⟨-, h2b⟩
      · right; left; linarith
      · right; right; exact h2b
    · left; exact h1a
  have hzero : ∀ r, U r = 0 ↔ U (r + b) = 2 := by
    intro r
    constructor
    · intro h
      rcases hstepa r with ⟨h1, -⟩ | ⟨-, h2⟩
      · linarith
      · exact h2
    · intro h
      rcases hstepa r with ⟨-, h1⟩ | ⟨h2, -⟩
      · linarith
      · exact h2
  -- Step c: the index set of zeros
  set Z : ZMod m → Prop := fun i => U (i * b) = 0 with hZ
  have htwo : ∀ i, U (i * b) = 2 ↔ Z (i - 1) := by
    intro i
    have := hzero ((i - 1) * b)
    rw [show (i - 1) * b + b = i * b by ring] at this
    exact this.symm
  have hsym2 : ∀ i, U (i * b) = 2 ↔ U ((1 - i) * b) = 0 := by
    intro i
    have h := hsym (i * b)
    rw [show b - i * b = (1 - i) * b by ring] at h
    constructor
    · intro h2; linarith
    · intro h2; linarith
  have hZneg : ∀ j, Z j ↔ Z (-j) := by
    intro j
    have h1 := htwo (j + 1)
    have h2 := hsym2 (j + 1)
    simp only [add_sub_cancel_right] at h1
    rw [show (1 - (j + 1)) = -j by ring] at h2
    exact h1.symm.trans h2
  have hZ0 : ¬ Z 0 := by simp only [hZ, zero_mul]; linarith
  have hZadj : ∀ i, Z i → ¬ Z (i + 1) := by
    intro i hi hi1
    have := (htwo (i + 1)).2 (by simpa using hi)
    simp only [hZ] at hi1
    linarith
  -- if there are no zeros, all values are `1`
  by_cases hZe : ∀ i, ¬ Z i
  · left
    intro r
    obtain ⟨u, rfl⟩ := hb
    have hr : r = (r * ↑u⁻¹) * ↑u := by rw [mul_assoc, Units.inv_mul, mul_one]
    rw [hr]
    rcases hvals ((r * ↑u⁻¹) * ↑u) with h | h | h
    · exact absurd h (hZe _)
    · exact h
    · exact absurd ((htwo _).1 h) (hZe _)
  push Not at hZe
  obtain ⟨i₀, hi₀⟩ := hZe
  -- the shifted set `T = Z - 1` is closed under `p ↦ 2p` and `p ↦ 2p + 2`
  set T : ZMod m → Prop := fun p => Z (p + 1) with hT
  have hTd : ∀ p, T p → T (2 * p) := by
    intro p hp
    have := hdouble p hp
    have := (htwo (2 * p + 2)).1 this
    simp only [hT]; convert this using 2; ring
  have hTneg : ∀ p, T p ↔ T (-p - 2) := by
    intro p
    simp only [hT]
    rw [hZneg (p + 1)]
    constructor <;> intro h <;> convert h using 2 <;> ring
  have hTd2 : ∀ p, T p → T (2 * p + 2) := by
    intro p hp
    have h1 := hTd _ ((hTneg p).1 hp)
    have h2 := (hTneg _).1 h1
    convert h2 using 2; ring
  have hiter : ∀ l : ℕ, ∀ p, T p → ∀ j : ℕ, j < 2 ^ l → T (2 ^ l * p + 2 * j) := by
    intro l
    induction l with
    | zero => intro p hp j hj; simp at hj; subst hj; simpa using hp
    | succ l ih =>
      intro p hp j hj
      rcases Nat.even_or_odd j with ⟨j', hj'⟩ | ⟨j', hj'⟩
      · have := hTd _ (ih p hp j' (by rw [pow_succ] at hj; omega))
        have e : (2 : ZMod m) ^ (l + 1) * p + 2 * (j : ZMod m) = 2 * (2 ^ l * p + 2 * (j' : ZMod m)) := by
          rw [hj']; push_cast; ring
        rw [e]; exact this
      · have := hTd2 _ (ih p hp j' (by rw [pow_succ] at hj; omega))
        have e : (2 : ZMod m) ^ (l + 1) * p + 2 * (j : ZMod m) =
            2 * (2 ^ l * p + 2 * (j' : ZMod m)) + 2 := by
          rw [hj']; push_cast; ring
        rw [e]; exact this
  have hp₀ : T (i₀ - 1) := by simp only [hT, sub_add_cancel]; exact hi₀
  have hall : ∀ c : ZMod m, T (2 ^ m * (i₀ - 1) + 2 * c) := by
    intro c
    have h := hiter m (i₀ - 1) hp₀ c.val (lt_of_lt_of_le (ZMod.val_lt c) (Nat.lt_two_pow_self).le)
    rwa [ZMod.natCast_zmod_val] at h
  by_cases h2 : 2 ∣ m
  · right
    refine ⟨h2, ?_⟩
    set φ := ZMod.castHom h2 (ZMod 2)
    have hpow : (2 : ZMod m) ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ']; congr 1; have := NeZero.pos m; omega
    -- every even residue lies in `T`
    have heven : ∀ x : ZMod m, φ x = 0 → T x := by
      intro x hx
      have hxv : x = ((x.val : ℕ) : ZMod m) := (ZMod.natCast_zmod_val x).symm
      have hval2 : 2 ∣ x.val := by
        have : φ ((x.val : ℕ) : ZMod m) = 0 := by rw [← hxv]; exact hx
        rw [map_natCast, ZMod.natCast_eq_zero_iff] at this
        exact this
      obtain ⟨y, hy⟩ := hval2
      have hx2 : x = 2 * (y : ZMod m) := by rw [hxv, hy]; push_cast; ring
      have h := hall ((y : ZMod m) - 2 ^ (m - 1) * (i₀ - 1))
      have e : (2 : ZMod m) ^ m * (i₀ - 1) + 2 * ((y : ZMod m) - 2 ^ (m - 1) * (i₀ - 1)) =
          2 * (y : ZMod m) := by rw [hpow]; ring
      rw [e] at h
      rw [hx2]; exact h
    have hTadj : ∀ p, T p → ¬ T (p + 1) := fun p hp hp1 => hZadj (p + 1) hp (by
      simp only [hT] at hp1; convert hp1 using 2)
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have hsub1 : ∀ z : ZMod 2, z - 1 = 0 ↔ z = 1 := by decide
    have hTiff : ∀ x : ZMod m, T x ↔ φ x = 0 := by
      intro x
      constructor
      · intro hx
        by_contra hne
        have hφx : φ x = 1 := (h01 (φ x)).resolve_left hne
        have hφ : φ (x - 1) = 0 := by rw [map_sub, map_one, hφx]; decide
        exact hTadj (x - 1) (heven _ hφ) (by simpa using hx)
      · exact heven x
    have hZiff : ∀ i, Z i ↔ φ i = 1 := by
      intro i
      have h := hTiff (i - 1)
      simp only [hT, sub_add_cancel] at h
      rw [h, map_sub, map_one, hsub1]
    have h2iff : ∀ i, U (i * b) = 2 ↔ φ i = 0 := by
      intro i
      rw [htwo i, hZiff, map_sub, map_one]
      rcases h01 (φ i) with h | h <;> rw [h] <;> decide
    have hφb : φ b = 1 := by
      obtain ⟨u, rfl⟩ := hb
      have hu : IsUnit (φ u) := (u.map φ.toMonoidHom).isUnit
      rcases h01 (φ u) with h | h
      · rw [h] at hu; exact absurd hu (by decide)
      · exact h
    intro r
    obtain ⟨u, hu⟩ := hb
    set i := r * ↑u⁻¹ with hi
    have hr : r = i * b := by rw [hi, ← hu, mul_assoc, Units.inv_mul, mul_one]
    have hφr : φ r = φ i := by rw [hr, map_mul, hφb, mul_one]
    rcases hvals r with h | h | h
    · have hZi : Z i := by simp only [hZ]; rw [← hr]; exact h
      have : φ r ≠ 0 := by rw [hφr, (hZiff i).1 hZi]; decide
      rw [ite_eq_right this, h]
    · exfalso
      rcases h01 (φ i) with hz | hz
      · have := (h2iff i).2 hz
        rw [← hr] at this; linarith
      · have := (hZiff i).2 hz
        simp only [hZ] at this; rw [← hr] at this; linarith
    · have : φ r = 0 := by rw [hφr]; exact (h2iff i).1 (by rw [← hr]; exact h)
      rw [ite_eq_left this, h]
  · -- `m` odd: then `T` is everything, so `0 ∈ Z`, a contradiction
    exfalso
    have h2u : IsUnit (2 : ZMod m) := by
      have : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2
      exact (ZMod.unitOfCoprime 2 this).isUnit
    obtain ⟨w, hw⟩ := h2u
    have := hall (↑w⁻¹ * (-1 - 2 ^ m * (i₀ - 1)))
    rw [show 2 ^ m * (i₀ - 1) + 2 * (↑w⁻¹ * (-1 - 2 ^ m * (i₀ - 1))) = -1 by
      rw [← hw, ← mul_assoc, Units.mul_inv, one_mul]; ring] at this
    simp only [hT, neg_add_cancel] at this
    exact hZ0 this

/-- The model set of a cutoff profile: `v ≤ 2n` with `v/n < U (v mod m)`. -/
noncomputable def model (m : ℕ) (U : ZMod m → ℝ) (n : ℕ) : Finset ℕ :=
  (Icc 1 (2 * n)).filter (fun v => (v : ℝ) < U (v : ZMod m) * n)

/-- Vanishing strict measure of the models along a subsequence (formula (6.2) of
the paper): the strict measure of the model set is arbitrarily small for
arbitrarily large `n`. This is the `liminf` form, which is all a subsequence gives. -/
def ModelZero (m : ℕ) (U : ZMod m → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ strictMeasure n (model m U n) < κ

set_option maxHeartbeats 2000000 in
/-- **First grid lemma of Section 7:** `U 0 ≥ 1`. -/
theorem model_U0 {m : ℕ} [NeZero m] (U : ZMod m → ℝ) (hzero : ModelZero m U) : 1 ≤ U 0 := by
  by_contra hlt
  push Not at hlt
  set u := max (U 0) 0 with hu
  have hu1 : u < 1 := max_lt hlt (by norm_num)
  have hu0 : 0 ≤ u := le_max_right _ _
  set a : ℝ := (2 * u + 1) / 3 with ha
  set b : ℝ := (u + 2) / 3 with hb
  have ha0 : 0 < a := by positivity
  have hab : a < b := by rw [ha, hb]; linarith
  have hb1 : b < 1 := by rw [hb]; linarith
  have hua : u < a := by rw [ha]; linarith
  have hm0 : 0 < m := NeZero.pos m
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  set β : ℝ := (b - a) / (2 * m) with hβ
  have hβ0 : 0 < β := by rw [hβ]; apply div_pos (by linarith) (by positivity)
  obtain ⟨κ, hκ, N₁, hwrap⟩ := measure_of_dense_denominators (C := 2) (a := a) (b := b) (B := 0)
    (γ := 1 / b - 1) (β := β) (by norm_num) ha0 hab.le (le_refl 0)
    (by rw [sub_pos, lt_div_iff₀ (by linarith)]; linarith) hβ0
  set Rn : ℝ := (4 * (m : ℝ) + 4) / (b - a) with hRn
  obtain ⟨n, hnN, hmeasn⟩ := hzero κ hκ (max N₁ (⌈Rn⌉₊ + 1))
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hnN
  have hnbig : Rn < n := by
    have h1 := Nat.le_ceil Rn
    have h2 : ⌈Rn⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hnN
    have : ((⌈Rn⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
    push_cast at this; linarith
  have hnba : 4 * m + 4 < (b - a) * n := by
    rw [hRn, div_lt_iff₀ (by linarith)] at hnbig; linarith
  have hn0 : (0 : ℝ) < n := by
    have : (0 : ℝ) < (b - a) * n := by linarith
    by_contra hc; push Not at hc; nlinarith
  -- denominators: multiples of `m` in `(a n, b n]`
  set A₀ := ⌈a * n⌉₊
  set B₀ := ⌊b * n⌋₊
  set Qs := (Ioc A₀ B₀).filter (fun x => x ≡ 0 [MOD m]) with hQs
  have hA₀ : (A₀ : ℝ) ≤ a * n + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ a * (n : ℝ) by positivity); linarith
  have hB₀ : b * n - 1 ≤ (B₀ : ℝ) := by have := Nat.sub_one_lt_floor (b * (n : ℝ)); linarith
  have hAB : A₀ ≤ B₀ := by
    have : (A₀ : ℝ) ≤ B₀ := by nlinarith
    exact_mod_cast this
  have hQmem : ∀ q ∈ Qs, a * n ≤ q ∧ (q : ℝ) ≤ b * n ∧ m ∣ q := by
    intro q hq
    obtain ⟨hqI, hq0⟩ := mem_filter.1 hq
    obtain ⟨h1, h2⟩ := mem_Ioc.1 hqI
    refine ⟨?_, ?_, (Nat.modEq_zero_iff_dvd).1 hq0⟩
    · have := Nat.le_ceil (a * (n : ℝ))
      have : (A₀ : ℝ) < q := by exact_mod_cast h1
      linarith
    · have := Nat.floor_le (show 0 ≤ b * (n : ℝ) by positivity)
      have : (q : ℝ) ≤ B₀ := by exact_mod_cast h2
      linarith
  have hQcard : β * n ≤ (Qs.card : ℝ) := by
    have h := card_Ioc_modEq_approx A₀ B₀ 0 m hAB hm0
    rw [abs_le] at h
    have h1 : ((b - a) * n - 2) / m ≤ ((B₀ : ℝ) - A₀) / m := by
      apply div_le_div_of_nonneg_right _ hmr.le; linarith
    have h2 : β * n ≤ ((b - a) * n - 2) / m - 1 := by
      rw [hβ, le_sub_iff_add_le, le_div_iff₀ hmr]
      have e : ((b - a) / (2 * m) * n + 1) * m = (b - a) * n / 2 + m := by field_simp
      rw [e]; nlinarith
    have : ((Qs.card : ℕ) : ℝ) = (((Ioc A₀ B₀).filter (fun x => x ≡ 0 [MOD m])).card : ℝ) := rfl
    linarith [h.1]
  have hmeas := hwrap n hnN₁ (model m U n)
    (fun v hv => by
      have := (mem_Icc.1 (mem_filter.1 hv).1).2
      exact_mod_cast (show v ≤ 2 * n from this))
    Qs (fun q hq => ⟨(hQmem q hq).1, (hQmem q hq).2.1⟩) hQcard
    (fun q hq ℓ hℓ1 hℓq hco => by
      refine ⟨0, by simp, fun v hv => ?_⟩
      obtain ⟨hqa, hqb, hmq⟩ := hQmem q hq
      have hqr : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hqa
      obtain ⟨hvI, hvU⟩ := mem_filter.1 hv
      have hndvd : ¬ q ∣ v := by
        rintro ⟨j, rfl⟩
        have hj1 : 1 ≤ j := by
          rcases Nat.eq_zero_or_pos j with h0 | h0
          · rw [h0, mul_zero] at hvI; simp at hvI
          · exact h0
        have hres : ((q * j : ℕ) : ZMod m) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]; exact dvd_mul_of_dvd_left hmq j
        rw [hres] at hvU
        have hU0 : U 0 ≤ u := le_max_left _ _
        have : (q : ℝ) ≤ ((q * j : ℕ) : ℝ) := by
          push_cast; nlinarith [(show (1 : ℝ) ≤ j by exact_mod_cast hj1)]
        nlinarith
      have hndvd' : ¬ (q : ℤ) ∣ ((v * ℓ : ℕ) : ℤ) := by
        intro h
        have h' : q ∣ v * ℓ := by exact_mod_cast h
        exact hndvd ((Nat.Coprime.symm hco).dvd_of_dvd_mul_right h')
      have hfar := dnear_div_ge ((v * ℓ : ℕ) : ℝ) hqr 1
        (fun k => by have := one_le_abs_sub_of_not_dvd hndvd' k; exact_mod_cast this)
      have hval : (v : ℝ) * ((ℓ : ℝ) / q + 0) = ((v * ℓ : ℕ) : ℝ) / q := by push_cast; ring
      rw [hval]
      have : (1 + (1 / b - 1)) / (n : ℝ) ≤ 1 / q := by
        rw [show 1 + (1 / b - 1) = 1 / b by ring, div_div,
          div_le_div_iff₀ (by positivity) hqr]
        linarith
      linarith)
  have := hmeasn
  linarith

end HeightTwo

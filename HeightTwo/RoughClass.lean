module

public import HeightTwo.Divergent

/-!
# Rough numbers in a residue class
-/

@[expose] public section

namespace HeightTwo

open Finset

/-- If every prime factor of `k` is at most `P`, the rough numbers (coprime to the
primorial of `P`) in `(A, B]` lying in one residue class modulo `k` number at most
`ρ_P (B - A) / φ(k) + W k`, where `W = primorial P`. -/
theorem card_rough_class_le (P k u A B : ℕ) (hk : 0 < k)
    (hkP : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ P) (hAB : A ≤ B) :
    (((Ioc A B).filter (fun t => Nat.Coprime t (primorial P) ∧ t % k = u)).card : ℝ) ≤
      rho P * ((B : ℝ) - A) / Nat.totient k + (primorial P : ℕ) * k := by
  have hW : 0 < primorial P := primorial_pos P
  set N := primorial P * k with hNdef
  have hN : 0 < N := Nat.mul_pos hW hk
  have hkN : k ∣ N := dvd_mul_left k _
  have hWN : primorial P ∣ N := dvd_mul_right _ k
  -- a number coprime to the primorial is coprime to `k`, hence to `N`
  have hcopN : ∀ x, Nat.Coprime x (primorial P) → Nat.Coprime x N := by
    intro x hx
    refine Nat.Coprime.mul_right hx (Nat.coprime_of_dvd fun p hp hpx hpk => ?_)
    have hpW : p ∣ primorial P := hp.dvd_primorial_iff.2 (hkP p hp hpk)
    have h1 : p ∣ Nat.gcd x (primorial P) := Nat.dvd_gcd hpx hpW
    rw [hx.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  set R := (range N).filter (fun x => Nat.Coprime x (primorial P) ∧ x % k = u) with hR
  have hset : (Ioc A B).filter (fun t => Nat.Coprime t (primorial P) ∧ t % k = u) =
      (Ioc A B).filter (fun t => t % N ∈ R) := by
    apply filter_congr
    intro t _
    rw [hR, mem_filter, mem_range, Nat.mod_mod_of_dvd _ hkN]
    have hc : Nat.Coprime (t % N) (primorial P) ↔ Nat.Coprime t (primorial P) := by
      rw [coprime_primorial_iff, coprime_primorial_iff]
      apply forall₂_congr
      intro p hp
      rw [Nat.mod_mod_of_dvd _ (dvd_trans (dvd_prod_of_mem _ hp) hWN)]
    rw [hc]
    exact ⟨fun h => ⟨Nat.mod_lt _ hN, h⟩, fun h => h.2⟩
  have happrox := card_residue_set_approx A B N hAB hN R (filter_subset _ _)
  rw [← hset] at happrox
  have hcount := (abs_le.1 happrox).2
  have hRN : R.card ≤ N := by
    calc R.card ≤ (range N).card := card_filter_le _ _
      _ = N := card_range N
  -- the residues in `R` form one fibre of `(ZMod N)ˣ → (ZMod k)ˣ`
  have hRphi : R.card * Nat.totient k ≤ Nat.totient N := by
    rcases R.eq_empty_or_nonempty with hRe | ⟨x0, hx0⟩
    · rw [hRe, card_empty, zero_mul]; exact Nat.zero_le _
    obtain ⟨hx0N, hx0W, hx0u⟩ := by simpa only [hR, mem_filter, mem_range] using hx0
    have : NeZero N := ⟨hN.ne'⟩
    have : NeZero k := ⟨hk.ne'⟩
    have hfval : ∀ g : (ZMod N)ˣ, ((ZMod.unitsMap hkN g : (ZMod k)ˣ) : ZMod k) =
        (((g : ZMod N).val : ℕ) : ZMod k) := by
      intro g
      rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
    have hunit : ∀ x, x < N → (hx : Nat.Coprime x N) →
        ((ZMod.unitOfCoprime x hx : (ZMod N)ˣ) : ZMod N).val = x := by
      intro x hxN hx
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hxN]
    set g0 := ZMod.unitOfCoprime x0 (hcopN x0 hx0W) with hg0
    have hg0v : (g0 : ZMod N).val = x0 := hunit x0 hx0N _
    have hfib : R = (univ.filter (fun g => ZMod.unitsMap hkN g = ZMod.unitsMap hkN g0)).image
        (fun g : (ZMod N)ˣ => (g : ZMod N).val) := by
      ext x
      simp only [hR, mem_filter, mem_range, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨hxN, hxW, hxu⟩
        refine ⟨ZMod.unitOfCoprime x (hcopN x hxW), ?_, hunit x hxN _⟩
        apply Units.ext
        rw [hfval, hfval, hunit x hxN, hg0v, ZMod.natCast_eq_natCast_iff', hxu, hx0u]
      · rintro ⟨g, hg, rfl⟩
        refine ⟨ZMod.val_lt _,
          Nat.Coprime.coprime_dvd_right hWN (ZMod.val_coe_unit_coprime g), ?_⟩
        have h1 := congrArg (fun v : (ZMod k)ˣ => (v : ZMod k)) hg
        simp only [hfval, hg0v] at h1
        rw [ZMod.natCast_eq_natCast_iff', hx0u] at h1
        exact h1
    have hinj : Function.Injective (fun g : (ZMod N)ˣ => (g : ZMod N).val) :=
      fun a b h => Units.ext (ZMod.val_injective N h)
    have hcardR : R.card =
        (univ.filter (fun g => ZMod.unitsMap hkN g = ZMod.unitsMap hkN g0)).card := by
      rw [hfib, card_image_of_injective _ hinj]
    have hsum := card_eq_sum_card_fiberwise (s := (univ : Finset (ZMod N)ˣ))
      (t := (univ : Finset (ZMod k)ˣ)) (f := ZMod.unitsMap hkN) (fun _ _ => mem_univ _)
    have hconst : ∀ y ∈ (univ : Finset (ZMod k)ˣ),
        (univ.filter (fun g => ZMod.unitsMap hkN g = y)).card =
          (univ.filter (fun g => ZMod.unitsMap hkN g = ZMod.unitsMap hkN g0)).card :=
      fun y _ => MonoidHom.card_fiber_eq_of_mem_range _ (ZMod.unitsMap_surjective hkN y)
        ⟨g0, rfl⟩
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul, card_univ, card_univ,
      ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, ← hcardR] at hsum
    rw [hsum, mul_comm]
  -- `φ(N) = N ρ_P`, since the primes dividing `N` are exactly the primes up to `P`
  have hpf : N.primeFactors = primesUpTo P := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero hN.ne', primesUpTo, mem_filter, mem_range]
    constructor
    · rintro ⟨hp, hpN⟩
      refine ⟨Nat.lt_succ_of_le ?_, hp⟩
      rcases (Nat.Prime.dvd_mul hp).1 hpN with h | h
      · exact hp.dvd_primorial_iff.1 h
      · exact hkP p hp h
    · rintro ⟨hpP, hp⟩
      exact ⟨hp, dvd_trans (hp.dvd_primorial_iff.2 (Nat.le_of_lt_succ hpP)) hWN⟩
  have hphiN : (Nat.totient N : ℝ) = N * rho P := by
    have h := Nat.totient_eq_mul_prod_factors N
    rw [hpf] at h
    have h' := congrArg (fun q : ℚ => (q : ℝ)) h
    push_cast at h'
    rw [h', rho]
    congr 1
    apply prod_congr rfl
    intro p _
    rw [one_div]
  have hphik : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.2 hk
  have hRphi' : (R.card : ℝ) * Nat.totient k ≤ N * rho P := by
    rw [← hphiN]; exact_mod_cast hRphi
  have hRN' : (R.card : ℝ) ≤ ((primorial P : ℕ) : ℝ) * k := by
    have : (R.card : ℝ) ≤ N := by exact_mod_cast hRN
    rw [hNdef, Nat.cast_mul] at this
    exact this
  have hBA : (0 : ℝ) ≤ (B : ℝ) - A := by
    have : (A : ℝ) ≤ B := by exact_mod_cast hAB
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hmain : (R.card : ℝ) * (((B : ℝ) - A) / N) ≤ rho P * ((B : ℝ) - A) / Nat.totient k := by
    rw [mul_div_assoc', div_le_div_iff₀ hNpos hphik]
    have := mul_le_mul_of_nonneg_right hRphi' hBA
    nlinarith [this]
  linarith

end HeightTwo

module

public import HeightTwo.Analytic

/-!
# Rough numbers: interval counts and local densities
-/

@[expose] public section

namespace HeightTwo

open Finset

/-- Integers in `(A, B]` whose residue modulo `W` lies in a set `R ⊆ [0, W)`. -/
lemma card_residue_set_approx (A B W : ℕ) (hAB : A ≤ B) (hW : 0 < W) (R : Finset ℕ)
    (hR : R ⊆ range W) :
    |(((Ioc A B).filter (fun x => x % W ∈ R)).card : ℝ) - R.card * (((B : ℝ) - A) / W)| ≤ R.card := by
  have hfib : ((Ioc A B).filter (fun x => x % W ∈ R)).card =
      ∑ u ∈ R, ((Ioc A B).filter (fun x => x ≡ u [MOD W])).card := by
    have hcf := card_eq_sum_card_fiberwise (s := (Ioc A B).filter (fun x => x % W ∈ R))
      (t := R) (f := fun x => x % W) (fun x hx => (mem_filter.1 hx).2)
    rw [hcf]
    apply sum_congr rfl
    intro u hu
    congr 1
    ext x
    have hu' : u % W = u := Nat.mod_eq_of_lt (mem_range.1 (hR hu))
    rw [mem_filter, mem_filter, mem_filter]
    unfold Nat.ModEq
    rw [hu']
    constructor
    · rintro ⟨⟨hx, -⟩, h⟩; exact ⟨hx, h⟩
    · rintro ⟨hx, h⟩; exact ⟨⟨hx, h ▸ hu⟩, h⟩
  have hR' : (((Ioc A B).filter (fun x => x % W ∈ R)).card : ℝ) =
      ∑ u ∈ R, (((Ioc A B).filter (fun x => x ≡ u [MOD W])).card : ℝ) := by
    exact_mod_cast hfib
  rw [hR']
  have : (R.card : ℝ) * (((B : ℝ) - A) / W) = ∑ _u ∈ R, ((B : ℝ) - A) / W := by
    rw [sum_const, nsmul_eq_mul]
  rw [this, ← sum_sub_distrib]
  calc |∑ u ∈ R, ((((Ioc A B).filter (fun x => x ≡ u [MOD W])).card : ℝ) - ((B : ℝ) - A) / W)|
      ≤ ∑ u ∈ R, |((((Ioc A B).filter (fun x => x ≡ u [MOD W])).card : ℝ) - ((B : ℝ) - A) / W)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ R, (1 : ℝ) := sum_le_sum (fun u _ => card_Ioc_modEq_approx A B u W hAB hW)
    _ = R.card := by simp

/-- Chinese remainder theorem for local conditions at a finite set of primes. -/
lemma card_local_conditions (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (cond : ℕ → ℕ → Prop) [∀ p r, Decidable (cond p r)] :
    ((range (∏ p ∈ S, p)).filter (fun x => ∀ p ∈ S, cond p (x % p))).card =
      ∏ p ∈ S, ((range p).filter (fun r => cond p r)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hSp : ∀ p ∈ S, Nat.Prime p := fun p hp => hS p (mem_insert_of_mem hp)
    have hap : Nat.Prime a := hS a (mem_insert_self a S)
    rw [prod_insert ha, prod_insert ha, ← ih hSp]
    set M := ∏ p ∈ S, p with hM
    have hM0 : 0 < M := prod_pos (fun p hp => (hSp p hp).pos)
    have hco : Nat.Coprime a M := Nat.Coprime.prod_right (fun p hp =>
      (Nat.coprime_primes hap (hSp p hp)).2 (fun h => ha (h ▸ hp)))
    -- residues modulo `a M` correspond to pairs of residues modulo `a` and `M`
    rw [← card_product]
    apply card_bij (fun x _ => (x % a, x % M))
    · intro x hx
      obtain ⟨hxr, hxc⟩ := mem_filter.1 hx
      simp only [mem_product, mem_filter, mem_range]
      refine ⟨⟨Nat.mod_lt _ hap.pos, ?_⟩, ⟨Nat.mod_lt _ hM0, fun p hp => ?_⟩⟩
      · exact hxc a (mem_insert_self a S)
      · have hpM : p ∣ M := dvd_prod_of_mem _ hp
        rw [Nat.mod_mod_of_dvd _ hpM]
        exact hxc p (mem_insert_of_mem hp)
    · intro x hx y hy hxy
      simp only [Prod.mk.injEq] at hxy
      have hx' := mem_range.1 (mem_filter.1 hx).1
      have hy' := mem_range.1 (mem_filter.1 hy).1
      have h1 : x ≡ y [MOD a] := hxy.1
      have h2 : x ≡ y [MOD M] := hxy.2
      have h3 : x ≡ y [MOD a * M] := (Nat.modEq_and_modEq_iff_modEq_mul hco).1 ⟨h1, h2⟩
      unfold Nat.ModEq at h3
      rwa [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at h3
    · rintro ⟨r, s⟩ hrs
      simp only [mem_product, mem_filter, mem_range] at hrs
      obtain ⟨⟨hr, hrc⟩, ⟨hs, hsc⟩⟩ := hrs
      obtain ⟨z, hz1, hz2⟩ := Nat.chineseRemainder hco r s
      refine ⟨z % (a * M), ?_, ?_⟩
      · simp only [mem_filter, mem_range]
        refine ⟨Nat.mod_lt _ (Nat.mul_pos hap.pos hM0), fun p hp => ?_⟩
        rcases mem_insert.1 hp with rfl | hp
        · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right p M)]
          have : z % p = r := by rw [hz1]; exact Nat.mod_eq_of_lt hr
          rw [this]; exact hrc
        · have hpM : p ∣ M := dvd_prod_of_mem _ hp
          rw [Nat.mod_mod_of_dvd _ (dvd_trans hpM (dvd_mul_left M a))]
          have : z % M = s := by rw [hz2]; exact Nat.mod_eq_of_lt hs
          have h' := hsc p hp
          rwa [← this, Nat.mod_mod_of_dvd _ hpM] at h'
      · simp only [Prod.mk.injEq]
        constructor
        · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right a M), hz1]; exact Nat.mod_eq_of_lt hr
        · rw [Nat.mod_mod_of_dvd _ (dvd_mul_left M a), hz2]; exact Nat.mod_eq_of_lt hs

/-- The primes up to `P`. -/
def primesUpTo (P : ℕ) : Finset ℕ := (range (P + 1)).filter Nat.Prime

lemma primorial_eq (P : ℕ) : primorial P = ∏ p ∈ primesUpTo P, p := rfl

/-- `x` is coprime to the primorial iff no prime `p ≤ P` divides it. -/
lemma coprime_primorial_iff (P x : ℕ) :
    Nat.Coprime x (primorial P) ↔ ∀ p ∈ primesUpTo P, x % p ≠ 0 := by
  rw [primorial_eq, Nat.coprime_prod_right_iff]
  apply forall₂_congr
  intro p hp
  have hpp : Nat.Prime p := (mem_filter.1 hp).2
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpp, Nat.dvd_iff_mod_eq_zero]

/-- The density of rough numbers. -/
noncomputable def rho (P : ℕ) : ℝ := ∏ p ∈ primesUpTo P, (1 - 1 / (p : ℝ))

lemma rho_pos (P : ℕ) : 0 < rho P := by
  apply prod_pos
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
  rw [sub_pos, div_lt_one (by linarith)]; linarith

/-- Residues modulo the primorial satisfying local conditions, as a density. -/
lemma local_density (P : ℕ) (cond : ℕ → ℕ → Prop) [∀ p r, Decidable (cond p r)] :
    ((((range (primorial P)).filter (fun x => ∀ p ∈ primesUpTo P, cond p (x % p))).card : ℝ) /
      primorial P) =
      ∏ p ∈ primesUpTo P, ((((range p).filter (fun r => cond p r)).card : ℝ) / p) := by
  have h := card_local_conditions (primesUpTo P) (fun p hp => (mem_filter.1 hp).2) cond
  rw [primorial_eq, h, prod_div_distrib]
  push_cast; rfl

/-- **Rough numbers in an interval.** -/
lemma card_rough_approx (P A B : ℕ) (hAB : A ≤ B) :
    |(((Ioc A B).filter (fun x => Nat.Coprime x (primorial P))).card : ℝ) - rho P * ((B : ℝ) - A)| ≤
      primorial P := by
  set W := primorial P
  have hW : 0 < W := primorial_pos P
  set R := (range W).filter (fun x => ∀ p ∈ primesUpTo P, x % p ≠ 0) with hR
  have hset : (Ioc A B).filter (fun x => Nat.Coprime x W) = (Ioc A B).filter (fun x => x % W ∈ R) := by
    apply filter_congr
    intro x _
    rw [coprime_primorial_iff, hR, mem_filter, mem_range]
    have hpW : ∀ p ∈ primesUpTo P, (x % W) % p = x % p := fun p hp =>
      Nat.mod_mod_of_dvd _ (dvd_prod_of_mem _ hp)
    constructor
    · intro h; exact ⟨Nat.mod_lt _ hW, fun p hp => by rw [hpW p hp]; exact h p hp⟩
    · rintro ⟨-, h⟩ p hp; rw [← hpW p hp]; exact h p hp
  have hdens : (R.card : ℝ) / W = rho P := by
    rw [hR, local_density P (fun p r => r ≠ 0)]
    unfold rho
    apply prod_congr rfl
    intro p hp
    have hpp := (mem_filter.1 hp).2
    have hc : ((range p).filter (fun r => r ≠ 0)).card = p - 1 := by
      rw [filter_ne' (range p) 0, card_erase_of_mem (mem_range.2 hpp.pos), card_range]
    rw [hc, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
    have : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
    field_simp
  have hRle : R.card ≤ W := by
    calc R.card ≤ (range W).card := card_filter_le _ _
      _ = W := card_range W
  rw [hset]
  have := card_residue_set_approx A B W hAB hW R (filter_subset _ _)
  have heq : (R.card : ℝ) * (((B : ℝ) - A) / W) = rho P * ((B : ℝ) - A) := by
    rw [← hdens]; ring
  rw [heq] at this
  calc _ ≤ (R.card : ℝ) := this
    _ ≤ W := by exact_mod_cast hRle

/-! ## A lower bound for `ρ_P` -/

lemma prime_mod_six {p : ℕ} (hp : Nat.Prime p) (h7 : 7 ≤ p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 2 h); omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 h); omega
  omega

lemma sum_inv_sub_one_primes (P : ℕ) :
    ∑ p ∈ primesUpTo P, 1 / ((p : ℝ) - 1) ≤ 7 / 4 + (harmonic P : ℝ) / 3 := by
  set S := primesUpTo P
  have hS : ∀ p ∈ S, Nat.Prime p := fun p hp => (mem_filter.1 hp).2
  have hSP : ∀ p ∈ S, p ≤ P := fun p hp => Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hp).1)
  set Ssmall := S.filter (fun p => p < 7)
  set S1 := S.filter (fun p => 7 ≤ p ∧ p % 6 = 1)
  set S5 := S.filter (fun p => 7 ≤ p ∧ p % 6 = 5)
  have hsplit : ∑ p ∈ S, 1 / ((p : ℝ) - 1) =
      ∑ p ∈ Ssmall, 1 / ((p : ℝ) - 1) + ∑ p ∈ S1, 1 / ((p : ℝ) - 1) + ∑ p ∈ S5, 1 / ((p : ℝ) - 1) := by
    have hdisj1 : Disjoint Ssmall (S1 ∪ S5) := by
      rw [disjoint_left]; intro p hp hp'
      have := (mem_filter.1 hp).2
      rcases mem_union.1 hp' with h | h <;> have := (mem_filter.1 h).2.1 <;> omega
    have hdisj2 : Disjoint S1 S5 := by
      rw [disjoint_left]; intro p hp hp'
      have := (mem_filter.1 hp).2.2; have := (mem_filter.1 hp').2.2; omega
    have hunion : S = Ssmall ∪ (S1 ∪ S5) := by
      ext p
      simp only [Ssmall, S1, S5, mem_union, mem_filter]
      constructor
      · intro hp
        by_cases h7 : p < 7
        · left; exact ⟨hp, h7⟩
        · right; rcases prime_mod_six (hS p hp) (by omega) with h | h
          · left; exact ⟨hp, by omega, h⟩
          · right; exact ⟨hp, by omega, h⟩
      · rintro (⟨hp, -⟩ | ⟨hp, -⟩ | ⟨hp, -⟩) <;> exact hp
    conv_lhs => rw [hunion]
    rw [sum_union hdisj1, sum_union hdisj2, add_assoc]
  have hsmall : ∑ p ∈ Ssmall, 1 / ((p : ℝ) - 1) ≤ 7 / 4 := by
    calc ∑ p ∈ Ssmall, 1 / ((p : ℝ) - 1) ≤ ∑ p ∈ ({2, 3, 5} : Finset ℕ), 1 / ((p : ℝ) - 1) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨hpS, hp7⟩ := mem_filter.1 hp
            have hpp := hS p hpS
            have h2 := hpp.two_le
            simp only [mem_insert, mem_singleton]
            interval_cases p <;> first | exact absurd hpp (by decide) | simp
          · intro p hp _
            simp only [mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl | rfl <;> norm_num
      _ = 7 / 4 := by norm_num
  have hharm : (harmonic P : ℝ) = ∑ k ∈ Icc 1 P, 1 / (k : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp
  have h1 : ∑ p ∈ S1, 1 / ((p : ℝ) - 1) ≤ ∑ k ∈ Icc 1 P, 1 / (6 * (k : ℝ)) := by
    have hinj : Set.InjOn (fun p : ℕ => (p - 1) / 6) S1 := by
      intro p hp p' hp' h
      have := (mem_filter.1 hp).2; have := (mem_filter.1 hp').2
      simp only at h; omega
    calc ∑ p ∈ S1, 1 / ((p : ℝ) - 1) = ∑ p ∈ S1, 1 / (6 * (((p - 1) / 6 : ℕ) : ℝ)) := by
          apply sum_congr rfl; intro p hp
          obtain ⟨-, h7, h1⟩ := mem_filter.1 hp
          have : ((p - 1) / 6 : ℕ) * 6 = p - 1 := by omega
          have h' : (6 * (((p - 1) / 6 : ℕ) : ℝ)) = (p : ℝ) - 1 := by
            have := congrArg (fun z : ℕ => (z : ℝ)) this
            push_cast [Nat.cast_sub (show 1 ≤ p by omega)] at this
            linarith
          rw [h']
      _ = ∑ k ∈ S1.image (fun p : ℕ => (p - 1) / 6), 1 / (6 * ((k : ℕ) : ℝ)) := (sum_image (f := fun k : ℕ => 1 / (6 * (k : ℝ))) hinj).symm
      _ ≤ ∑ k ∈ Icc 1 P, 1 / (6 * (k : ℝ)) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro k hk
            obtain ⟨p, hp, rfl⟩ := mem_image.1 hk
            obtain ⟨hpS, h7, -⟩ := mem_filter.1 hp
            have := hSP p hpS
            exact mem_Icc.2 ⟨by omega, by omega⟩
          · intro k _ _; positivity
  have h5 : ∑ p ∈ S5, 1 / ((p : ℝ) - 1) ≤ ∑ k ∈ Icc 1 P, 1 / (6 * (k : ℝ)) := by
    have hinj : Set.InjOn (fun p : ℕ => (p - 5) / 6) S5 := by
      intro p hp p' hp' h
      have := (mem_filter.1 hp).2; have := (mem_filter.1 hp').2
      simp only at h; omega
    calc ∑ p ∈ S5, 1 / ((p : ℝ) - 1) ≤ ∑ p ∈ S5, 1 / (6 * (((p - 5) / 6 : ℕ) : ℝ)) := by
          apply sum_le_sum; intro p hp
          obtain ⟨-, h7, h5⟩ := mem_filter.1 hp
          have hk : 1 ≤ (p - 5) / 6 := by omega
          have : ((p - 5) / 6 : ℕ) * 6 + 5 = p := by omega
          have h' : (6 * (((p - 5) / 6 : ℕ) : ℝ)) + 4 = (p : ℝ) - 1 := by
            have := congrArg (fun z : ℕ => (z : ℝ)) this
            push_cast at this
            linarith
          have hkr : (1 : ℝ) ≤ (((p - 5) / 6 : ℕ) : ℝ) := by exact_mod_cast hk
          rw [← h']
          apply one_div_le_one_div_of_le (by positivity); linarith
      _ = ∑ k ∈ S5.image (fun p : ℕ => (p - 5) / 6), 1 / (6 * ((k : ℕ) : ℝ)) := (sum_image (f := fun k : ℕ => 1 / (6 * (k : ℝ))) hinj).symm
      _ ≤ ∑ k ∈ Icc 1 P, 1 / (6 * (k : ℝ)) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro k hk
            obtain ⟨p, hp, rfl⟩ := mem_image.1 hk
            obtain ⟨hpS, h7, h5⟩ := mem_filter.1 hp
            have := hSP p hpS
            exact mem_Icc.2 ⟨by omega, by omega⟩
          · intro k _ _; positivity
  have h6 : ∑ k ∈ Icc 1 P, 1 / (6 * (k : ℝ)) = (harmonic P : ℝ) / 6 := by
    rw [hharm, sum_div]; apply sum_congr rfl; intro k _; field_simp
  rw [hsplit]
  linarith

/-- `ρ_P³ · e^{25/4} · P ≥ 1`, so `P ρ_P²` tends to infinity. -/
lemma rho_cube_lower (P : ℕ) (hP : 1 ≤ P) : 1 ≤ rho P ^ 3 * (Real.exp (25 / 4) * P) := by
  have hρ := rho_pos P
  have hinv : 1 / rho P ≤ Real.exp (∑ p ∈ primesUpTo P, 1 / ((p : ℝ) - 1)) := by
    rw [rho, one_div, ← prod_inv_distrib, Real.exp_sum]
    apply prod_le_prod₀
    · intro p hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
      have : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
      positivity
    · intro p hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
      have : (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [this]
      linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1))]
  have hsum := sum_inv_sub_one_primes P
  have hlog : (harmonic P : ℝ) ≤ 1 + Real.log P := harmonic_le_one_add_log P
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hinv3 : (1 / rho P) ^ 3 ≤ Real.exp (25 / 4) * P := by
    calc (1 / rho P) ^ 3 ≤ (Real.exp (7 / 4 + (1 + Real.log P) / 3)) ^ 3 := by
          gcongr
          calc 1 / rho P ≤ Real.exp (∑ p ∈ primesUpTo P, 1 / ((p : ℝ) - 1)) := hinv
            _ ≤ Real.exp (7 / 4 + (1 + Real.log P) / 3) := by
                apply Real.exp_le_exp.2; linarith
      _ = Real.exp (25 / 4) * Real.exp (Real.log P) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ = Real.exp (25 / 4) * P := by rw [Real.exp_log (by linarith)]
  rw [one_div, inv_pow] at hinv3
  rw [inv_le_iff_one_le_mul₀ (by positivity)] at hinv3
  linarith

/-! ## Density of rough three-term progressions -/

lemma exp_neg_two_mul_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-2 * x) ≤ 1 - x := by
  have h := Real.add_one_le_exp (2 * x)
  have hpos : 0 < 1 + 2 * x := by linarith
  have : Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [this, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  calc (1 - x)⁻¹ ≤ 1 + 2 * x := by
        rw [inv_le_comm₀ (by linarith) hpos, le_sub_comm]
        rw [show 1 - (1 + 2 * x)⁻¹ = 2 * x / (1 + 2 * x) by field_simp; ring]
        rw [le_div_iff₀ hpos]; nlinarith
    _ ≤ _ := by linarith

lemma cube_mul_le {p : ℝ} (h5 : 5 ≤ p) : (1 - 1 / p) ^ 3 * (1 - 6 / p ^ 2) ≤ 1 - 3 / p := by
  have hp : 0 < p := by linarith
  have key : (p - 1) ^ 3 * (p ^ 2 - 6) ≤ p ^ 4 * (p - 3) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h5) (sq_nonneg p), sq_nonneg (p - 5),
      mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h5)]
  have e1 : (1 - 1 / p) ^ 3 * (1 - 6 / p ^ 2) = (p - 1) ^ 3 * (p ^ 2 - 6) / p ^ 5 := by
    field_simp
  have e2 : 1 - 3 / p = p ^ 4 * (p - 3) / p ^ 5 := by field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right key (by positivity)

/-- Density of `x` modulo the primorial with `x`, `x - h`, `x - 2h` all rough,
for `6 ∣ h`. -/
lemma triple_density (P : ℕ) (hP : 3 ≤ P) (h : ℕ) (h6 : 6 ∣ h) :
    Real.exp (-3) * rho P ^ 3 ≤
      ((((range (primorial P)).filter (fun x => ∀ p ∈ primesUpTo P,
        x % p ≠ 0 ∧ x % p ≠ h % p ∧ x % p ≠ (2 * h) % p)).card : ℝ) / primorial P) := by
  rw [local_density P (fun p r => r ≠ 0 ∧ r ≠ h % p ∧ r ≠ (2 * h) % p)]
  set x : ℕ → ℝ := fun p => if p ≤ 3 then 0 else 1 / (p : ℝ) ^ 2 with hx
  have hper : ∀ p ∈ primesUpTo P, (1 - 1 / (p : ℝ)) ^ 3 * Real.exp (-12 * x p) ≤
      (((range p).filter (fun r => r ≠ 0 ∧ r ≠ h % p ∧ r ≠ (2 * h) % p)).card : ℝ) / p := by
    intro p hp
    have hpp := (mem_filter.1 hp).2
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hpr : (0 : ℝ) < p := by linarith
    have hq : 0 ≤ 1 - 1 / (p : ℝ) := by rw [sub_nonneg, div_le_one hpr]; linarith
    have hq1 : 1 - 1 / (p : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / (p : ℝ) := by positivity
      linarith
    by_cases hp3 : p ≤ 3
    · -- `p = 2` or `p = 3`, where all three excluded residues are `0`
      have hdvd : p ∣ 6 := by
        have := hpp.two_le
        interval_cases p <;> norm_num
      have hh : h % p = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_trans hdvd h6)
      have h2h : (2 * h) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_trans hdvd h6) (dvd_mul_left h 2))
      have hc : ((range p).filter (fun r => r ≠ 0 ∧ r ≠ h % p ∧ r ≠ (2 * h) % p)).card = p - 1 := by
        rw [hh, h2h]
        have : (range p).filter (fun r => r ≠ 0 ∧ r ≠ 0 ∧ r ≠ 0) = (range p).erase 0 := by
          ext r; simp only [mem_filter, mem_erase, mem_range]; tauto
        rw [this, card_erase_of_mem (mem_range.2 hpp.pos), card_range]
      rw [hc, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
      simp only [hx, ite_eq_left hp3, mul_zero, Real.exp_zero, mul_one]
      have : ((p : ℝ) - 1) / p = 1 - 1 / p := by field_simp
      rw [this]
      calc (1 - 1 / (p : ℝ)) ^ 3 ≤ (1 - 1 / (p : ℝ)) ^ 1 :=
            pow_le_pow_of_le_one hq hq1 (by norm_num)
        _ = 1 - 1 / p := pow_one _
    · have h5 : (5 : ℝ) ≤ p := by
        have : 5 ≤ p := by
          by_contra hc; push Not at hc
          interval_cases p; exact absurd hpp (by decide)
        exact_mod_cast this
      simp only [hx, ite_eq_right hp3]
      have hc : p - 3 ≤ ((range p).filter (fun r => r ≠ 0 ∧ r ≠ h % p ∧ r ≠ (2 * h) % p)).card := by
        have hsub : (range p) \ {0, h % p, (2 * h) % p} ⊆
            (range p).filter (fun r => r ≠ 0 ∧ r ≠ h % p ∧ r ≠ (2 * h) % p) := by
          intro r hr
          simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hr
          exact mem_filter.2 ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩
        have h1 := card_le_card hsub
        have h2 := le_card_sdiff ({0, h % p, (2 * h) % p} : Finset ℕ) (range p)
        have h3 : ({0, h % p, (2 * h) % p} : Finset ℕ).card ≤ 3 := card_le_three
        rw [card_range] at h2
        omega
      have hcR : (p : ℝ) - 3 ≤ (((range p).filter (fun r => r ≠ 0 ∧ r ≠ h % p ∧ r ≠ (2 * h) % p)).card : ℝ) := by
        have : ((p - 3 : ℕ) : ℝ) = (p : ℝ) - 3 := by
          rw [Nat.cast_sub (by exact_mod_cast (show (3 : ℝ) ≤ p by linarith))]; norm_num
        rw [← this]; exact_mod_cast hc
      have hexp : Real.exp (-12 * (1 / (p : ℝ) ^ 2)) ≤ 1 - 6 / (p : ℝ) ^ 2 := by
        have := exp_neg_two_mul_le (x := 6 / (p : ℝ) ^ 2) (by positivity) (by
          rw [div_le_iff₀ (by positivity)]; nlinarith)
        calc Real.exp (-12 * (1 / (p : ℝ) ^ 2)) = Real.exp (-2 * (6 / (p : ℝ) ^ 2)) := by
              congr 1; ring
          _ ≤ _ := this
      calc (1 - 1 / (p : ℝ)) ^ 3 * Real.exp (-12 * (1 / (p : ℝ) ^ 2))
          ≤ (1 - 1 / (p : ℝ)) ^ 3 * (1 - 6 / (p : ℝ) ^ 2) := by gcongr
        _ ≤ 1 - 3 / (p : ℝ) := cube_mul_le h5
        _ = ((p : ℝ) - 3) / p := by field_simp
        _ ≤ _ := by gcongr
  have hsumx : ∑ p ∈ primesUpTo P, x p ≤ 1 / 4 := by
    calc ∑ p ∈ primesUpTo P, x p ≤ ∑ i ∈ Ioc 4 (max P 4), ((i : ℝ) ^ 2)⁻¹ := by
          rw [← sum_filter_add_sum_filter_not (primesUpTo P) (fun p => p ≤ 3)]
          have h0 : ∑ p ∈ (primesUpTo P).filter (fun p => p ≤ 3), x p = 0 := by
            apply sum_eq_zero; intro p hp; simp [hx, (mem_filter.1 hp).2]
          rw [h0, zero_add]
          calc ∑ p ∈ (primesUpTo P).filter (fun p => ¬ p ≤ 3), x p
              = ∑ p ∈ (primesUpTo P).filter (fun p => ¬ p ≤ 3), ((p : ℝ) ^ 2)⁻¹ := by
                apply sum_congr rfl; intro p hp; simp [hx, (mem_filter.1 hp).2]
            _ ≤ _ := by
                apply sum_le_sum_of_subset_of_nonneg
                · intro p hp
                  obtain ⟨hpS, hp3⟩ := mem_filter.1 hp
                  have hpp := (mem_filter.1 hpS).2
                  have hpP := Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hpS).1)
                  have h5 : 5 ≤ p := by
                    by_contra hc; push Not at hc
                    interval_cases p; exact absurd hpp (by decide)
                  exact mem_Ioc.2 ⟨by omega, le_max_of_le_left hpP⟩
                · intro i _ _; positivity
      _ ≤ ((4 : ℕ) : ℝ)⁻¹ - ((max P 4 : ℕ) : ℝ)⁻¹ :=
          sum_Ioc_inv_sq_le_sub (by norm_num) (le_max_right _ _)
      _ ≤ 1 / 4 := by
          have : (0 : ℝ) ≤ ((max P 4 : ℕ) : ℝ)⁻¹ := by positivity
          norm_num
  calc Real.exp (-3) * rho P ^ 3
      ≤ Real.exp (-12 * ∑ p ∈ primesUpTo P, x p) * rho P ^ 3 := by
        apply mul_le_mul_of_nonneg_right _ (pow_pos (rho_pos P) 3).le
        exact Real.exp_le_exp.2 (by linarith)
    _ = ∏ p ∈ primesUpTo P, ((1 - 1 / (p : ℝ)) ^ 3 * Real.exp (-12 * x p)) := by
        rw [prod_mul_distrib, ← Real.exp_sum, rho, ← prod_pow, mul_comm, mul_sum]
    _ ≤ _ := by
        apply prod_le_prod₀
        · intro p hp
          have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
          have : 0 ≤ 1 - 1 / (p : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
          positivity
        · exact hper

end HeightTwo

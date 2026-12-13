module

public import HeightTwo.Rare

/-!
# Proposition 3.1, Step 3: the sieve over three-term progressions
-/

@[expose] public section

namespace HeightTwo

open Finset

/-- Two excluded residues at every odd prime and one at `2` give density at most
`2 ρ_P²`. -/
lemma two_excluded_density (P : ℕ) (hP : 2 ≤ P) (e : ℕ → ℕ)
    (he : ∀ p ∈ primesUpTo P, p ≠ 2 → e p % p ≠ 0) :
    ((((range (primorial P)).filter (fun x => ∀ p ∈ primesUpTo P,
        x % p ≠ 0 ∧ (p = 2 ∨ x % p ≠ e p % p))).card : ℝ) / primorial P) ≤ 2 * rho P ^ 2 := by
  rw [local_density P (fun p r => r ≠ 0 ∧ (p = 2 ∨ r ≠ e p % p))]
  have h2mem : 2 ∈ primesUpTo P := mem_filter.2 ⟨mem_range.2 (by omega), Nat.prime_two⟩
  have hper : ∀ p ∈ primesUpTo P, (((range p).filter (fun r => r ≠ 0 ∧ (p = 2 ∨ r ≠ e p % p))).card : ℝ) / p ≤
      (if p = 2 then (1 : ℝ) / 2 else (1 - 1 / (p : ℝ)) ^ 2) := by
    intro p hp
    have hpp := (mem_filter.1 hp).2
    have hpr : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    by_cases h2 : p = 2
    · subst h2
      rw [ite_eq_left rfl]
      have : ((range 2).filter (fun r => r ≠ 0 ∧ (2 = 2 ∨ r ≠ e 2 % 2))) = {1} := by
        ext r; simp only [mem_filter, mem_range, mem_singleton, true_or, and_true]; omega
      rw [this]; norm_num
    · rw [ite_eq_right h2]
      have hc : ((range p).filter (fun r => r ≠ 0 ∧ (p = 2 ∨ r ≠ e p % p))).card ≤ p - 2 := by
        have hsub : (range p).filter (fun r => r ≠ 0 ∧ (p = 2 ∨ r ≠ e p % p)) ⊆
            ((range p).erase 0).erase (e p % p) := by
          intro r hr
          obtain ⟨hrp, hr0, hr2⟩ := mem_filter.1 hr
          rcases hr2 with h | h
          · exact absurd h h2
          · exact mem_erase.2 ⟨h, mem_erase.2 ⟨hr0, hrp⟩⟩
        calc _ ≤ (((range p).erase 0).erase (e p % p)).card := card_le_card hsub
          _ = p - 2 := by
              rw [card_erase_of_mem (mem_erase.2 ⟨he p hp h2, mem_range.2 (Nat.mod_lt _ hpp.pos)⟩),
                card_erase_of_mem (mem_range.2 hpp.pos), card_range]; omega
      have h3 : 3 ≤ p := by have := hpp.two_le; omega
      have hcR : (((range p).filter (fun r => r ≠ 0 ∧ (p = 2 ∨ r ≠ e p % p))).card : ℝ) ≤ (p : ℝ) - 2 := by
        have : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [← this]; exact_mod_cast hc
      calc _ ≤ ((p : ℝ) - 2) / p := by gcongr
        _ ≤ (1 - 1 / (p : ℝ)) ^ 2 := by
            rw [div_le_iff₀ hpr]
            have : (1 - 1 / (p : ℝ)) ^ 2 * p = p - 2 + 1 / p := by field_simp; ring
            rw [this]; have : (0 : ℝ) ≤ 1 / p := by positivity
            linarith
  calc ∏ p ∈ primesUpTo P, (((range p).filter (fun r => r ≠ 0 ∧ (p = 2 ∨ r ≠ e p % p))).card : ℝ) / p
      ≤ ∏ p ∈ primesUpTo P, (if p = 2 then (1 : ℝ) / 2 else (1 - 1 / (p : ℝ)) ^ 2) := by
        apply prod_le_prod₀
        · intro p _; positivity
        · exact hper
    _ = 2 * rho P ^ 2 := by
        rw [← mul_prod_erase _ _ h2mem, ite_eq_left rfl, rho, ← mul_prod_erase _ _ h2mem]
        have : ∏ p ∈ (primesUpTo P).erase 2, (if p = 2 then (1 : ℝ) / 2 else (1 - 1 / (p : ℝ)) ^ 2) =
            ∏ p ∈ (primesUpTo P).erase 2, (1 - 1 / (p : ℝ)) ^ 2 := by
          apply prod_congr rfl; intro p hp; rw [ite_eq_right (ne_of_mem_erase hp)]
        rw [this, mul_pow, prod_pow]; norm_num; ring

lemma mod_mod_primorial {P x p : ℕ} (hp : p ∈ primesUpTo P) : (x % primorial P) % p = x % p :=
  Nat.mod_mod_of_dvd _ (dvd_prod_of_mem _ hp)

/-- Upper count from a residue set. -/
lemma card_residue_upper (A B W : ℕ) (hAB : A ≤ B) (hW : 0 < W) (R : Finset ℕ) (hR : R ⊆ range W)
    {d : ℝ} (hd : (R.card : ℝ) / W ≤ d) :
    (((Ioc A B).filter (fun x => x % W ∈ R)).card : ℝ) ≤ d * ((B : ℝ) - A) + W := by
  have h := card_residue_set_approx A B W hAB hW R hR
  rw [abs_le] at h
  have hRW : (R.card : ℝ) ≤ W := by
    have : R.card ≤ W := by calc R.card ≤ (range W).card := card_le_card hR
                              _ = W := card_range W
    exact_mod_cast this
  have hBA : (0 : ℝ) ≤ (B : ℝ) - A := by have : (A : ℝ) ≤ B := by exact_mod_cast hAB
                                         linarith
  have : (R.card : ℝ) * (((B : ℝ) - A) / W) ≤ d * ((B : ℝ) - A) := by
    calc (R.card : ℝ) * (((B : ℝ) - A) / W) = ((R.card : ℝ) / W) * ((B : ℝ) - A) := by ring
      _ ≤ d * ((B : ℝ) - A) := mul_le_mul_of_nonneg_right hd hBA
  linarith [h.2]

/-- Class 2: `q` and `2z - q` both rough. -/
lemma card_class2 (P : ℕ) (hP : 2 ≤ P) (A B z : ℕ) (hAB : A ≤ B) (hz : Nat.Coprime z (primorial P))
    (_hBz : B ≤ 2 * z) :
    (((Ioc A B).filter (fun q => Nat.Coprime q (primorial P) ∧
      Nat.Coprime (2 * z - q) (primorial P))).card : ℝ) ≤ 2 * rho P ^ 2 * ((B : ℝ) - A) + primorial P := by
  set W := primorial P
  set R := (range W).filter (fun x => ∀ p ∈ primesUpTo P, x % p ≠ 0 ∧ (p = 2 ∨ x % p ≠ (2 * z) % p % p))
  have hsub : (Ioc A B).filter (fun q => Nat.Coprime q W ∧ Nat.Coprime (2 * z - q) W) ⊆
      (Ioc A B).filter (fun q => q % W ∈ R) := by
    intro q hq
    obtain ⟨hqI, hq1, hq2⟩ := mem_filter.1 hq
    have hqB := (mem_Ioc.1 hqI).2
    refine mem_filter.2 ⟨hqI, mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ (primorial_pos P)), fun p hp => ?_⟩⟩
    rw [mod_mod_primorial hp]
    have h1 := (coprime_primorial_iff P q).1 hq1 p hp
    have h2 := (coprime_primorial_iff P (2 * z - q)).1 hq2 p hp
    refine ⟨h1, Or.inr ?_⟩
    rw [Nat.mod_mod]
    intro heq
    apply h2
    have : q ≡ 2 * z [MOD p] := heq
    exact Nat.sub_mod_eq_zero_of_mod_eq this.symm
  have hd := two_excluded_density P hP (fun p => (2 * z) % p) (by
    intro p hp hp2
    have hpp := (mem_filter.1 hp).2
    have hz' := (coprime_primorial_iff P z).1 hz p hp
    rw [Nat.mod_mod]
    intro h0
    have hdvd : p ∣ 2 * z := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.Prime.dvd_mul hpp).1 hdvd with h | h
    · have := Nat.le_of_dvd (by norm_num) h
      have := hpp.two_le
      omega
    · exact hz' (Nat.mod_eq_zero_of_dvd h))
  calc _ ≤ (((Ioc A B).filter (fun q => q % W ∈ R)).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ _ := card_residue_upper A B W hAB (primorial_pos P) R (filter_subset _ _) hd

/-- Class 3: `q` and `(q + z)/2` both rough, with `q ≡ z (mod 2)`. -/
lemma card_class3 (P : ℕ) (hP : 2 ≤ P) (A B z : ℕ) (hAB : A ≤ B) (hz : Nat.Coprime z (primorial P)) :
    (((Ioc A B).filter (fun q => Nat.Coprime q (primorial P) ∧ q % 2 = z % 2 ∧
      Nat.Coprime ((q + z) / 2) (primorial P))).card : ℝ) ≤ 2 * rho P ^ 2 * ((B : ℝ) - A) + primorial P := by
  set W := primorial P
  set R := (range W).filter (fun x => ∀ p ∈ primesUpTo P,
    x % p ≠ 0 ∧ (p = 2 ∨ x % p ≠ (p - z % p) % p % p))
  have hsub : (Ioc A B).filter (fun q => Nat.Coprime q W ∧ q % 2 = z % 2 ∧ Nat.Coprime ((q + z) / 2) W) ⊆
      (Ioc A B).filter (fun q => q % W ∈ R) := by
    intro q hq
    obtain ⟨hqI, hq1, hpar, hq2⟩ := mem_filter.1 hq
    refine mem_filter.2 ⟨hqI, mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ (primorial_pos P)), fun p hp => ?_⟩⟩
    rw [mod_mod_primorial hp]
    have hpp := (mem_filter.1 hp).2
    have h1 := (coprime_primorial_iff P q).1 hq1 p hp
    have h2 := (coprime_primorial_iff P ((q + z) / 2)).1 hq2 p hp
    refine ⟨h1, ?_⟩
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · refine Or.inr ?_
      rw [Nat.mod_mod]
      intro heq
      apply h2
      have hzp : z % p < p := Nat.mod_lt _ hpp.pos
      have hz0 : z % p ≠ 0 := (coprime_primorial_iff P z).1 hz p hp
      -- `p ∣ q + z`
      have hqz : (q + z) % p = 0 := by
        rw [Nat.add_mod, heq, Nat.mod_eq_of_lt (show p - z % p < p by omega),
          show p - z % p + z % p = p by omega, Nat.mod_self]
      have hdvd : p ∣ q + z := Nat.dvd_of_mod_eq_zero hqz
      have heven : 2 ∣ q + z := by omega
      obtain ⟨m, hm⟩ := heven
      rw [hm, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [hm] at hdvd
      have hco2 : Nat.Coprime p 2 := (Nat.coprime_primes hpp Nat.prime_two).2 hp2
      exact Nat.mod_eq_zero_of_dvd (hco2.dvd_of_dvd_mul_left hdvd)
  have hd := two_excluded_density P hP (fun p => (p - z % p) % p) (by
    intro p hp hp2
    have hpp := (mem_filter.1 hp).2
    have hz0 : z % p ≠ 0 := (coprime_primorial_iff P z).1 hz p hp
    have hzp : z % p < p := Nat.mod_lt _ hpp.pos
    rw [Nat.mod_mod, Nat.mod_eq_of_lt (show p - z % p < p by omega)]
    omega)
  calc _ ≤ (((Ioc A B).filter (fun q => q % W ∈ R)).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ _ := card_residue_upper A B W hAB (primorial_pos P) R (filter_subset _ _) hd

/-- The band `n K_τ` just below `2n`. -/
noncomputable def Kset (τ : ℝ) (n : ℕ) : Finset ℕ :=
  (range (2 * n)).filter (fun t => (2 - 3 * τ) * n < t ∧ (t : ℝ) < (2 - τ / 16) * n)

/-- Missing rough labels in the band. -/
noncomputable def Miss (τ : ℝ) (P n : ℕ) (V : Finset ℕ) : Finset ℕ :=
  (Kset τ n).filter (fun t => Nat.Coprime t (primorial P) ∧ t ∉ V)

/-- Residues giving rough three-term progressions `q, q - h, q - 2h`. -/
noncomputable def Rtrip (P h : ℕ) : Finset ℕ :=
  (range (primorial P)).filter (fun x => ∀ p ∈ primesUpTo P,
    x % p ≠ 0 ∧ x % p ≠ h % p ∧ x % p ≠ (2 * h) % p)

lemma coprime_sub_of_mod_ne {P q h : ℕ} (hhq : h ≤ q)
    (hne : ∀ p ∈ primesUpTo P, q % p ≠ h % p) : Nat.Coprime (q - h) (primorial P) := by
  rw [coprime_primorial_iff]
  intro p hp h0
  apply hne p hp
  have : h ≡ q [MOD p] := (Nat.modEq_iff_dvd' hhq).2 (Nat.dvd_of_mod_eq_zero h0)
  exact this.symm

/-- Facts about a pair `(h, q)` counted in Step 3. -/
lemma tq_facts {τ δ : ℝ} (_hτ0 : 0 < τ) (hτ : τ ≤ 1 / 100) (hδ0 : 0 < δ) (hδτ : δ ≤ τ / 32)
    {P n : ℕ} (hP : 2 ≤ P) (hn : 1 ≤ n) {V : Finset ℕ} {h q : ℕ} (hh : h ∈ lowH τ n V)
    (hqI : q ∈ Ioc ⌊(2 + δ) * n⌋₊ (⌈(2 + 2 * δ) * n⌉₊ - 1)) (hqR : q % primorial P ∈ Rtrip P h) :
    Nat.Coprime q (primorial P) ∧ Nat.Coprime (q - h) (primorial P) ∧
      Nat.Coprime (q - 2 * h) (primorial P) ∧ q ∈ Qplus δ P n ∧
      q - h ∈ Kset τ n ∧ q - 2 * h ∈ Kset τ n ∧ 2 * h < q := by
  obtain ⟨-, hres⟩ := mem_filter.1 hqR
  have hres' : ∀ p ∈ primesUpTo P, q % p ≠ 0 ∧ q % p ≠ h % p ∧ q % p ≠ (2 * h) % p := by
    intro p hp; have := hres p hp; rwa [mod_mod_primorial hp] at this
  have hcq : Nat.Coprime q (primorial P) :=
    (coprime_primorial_iff P q).2 (fun p hp => (hres' p hp).1)
  have hqQ : q ∈ Qplus δ P n := mem_filter.2 ⟨hqI, hcq⟩
  obtain ⟨hq1, hq2, -, -, -, -⟩ := mem_Qplus hδ0 hP hqQ
  obtain ⟨hhI, -, hh1, hh2, h2hV⟩ := mem_filter.1 hh
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hhr : (h : ℝ) ≤ τ * n / 2 := hh2
  have h2q : 2 * h < q := by
    have : (2 * h : ℝ) < q := by nlinarith
    exact_mod_cast this
  refine ⟨hcq, coprime_sub_of_mod_ne (by omega) (fun p hp => (hres' p hp).2.1),
    coprime_sub_of_mod_ne (by omega) (fun p hp => (hres' p hp).2.2), hqQ, ?_, ?_, h2q⟩
  · have hqh : ((q - h : ℕ) : ℝ) = q - h := by rw [Nat.cast_sub (by omega)]
    refine mem_filter.2 ⟨mem_range.2 ?_, ?_, ?_⟩
    · have : ((q - h : ℕ) : ℝ) < 2 * n := by rw [hqh]; nlinarith
      exact_mod_cast this
    · rw [hqh]; nlinarith
    · rw [hqh]; nlinarith
  · have hqh : ((q - 2 * h : ℕ) : ℝ) = q - 2 * h := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    refine mem_filter.2 ⟨mem_range.2 ?_, ?_, ?_⟩
    · have : ((q - 2 * h : ℕ) : ℝ) < 2 * n := by rw [hqh]; nlinarith
      exact_mod_cast this
    · rw [hqh]; nlinarith
    · rw [hqh]; nlinarith

/-- The `q` attached to `h` in Step 3. -/
noncomputable def Tq (δ : ℝ) (P n h : ℕ) : Finset ℕ :=
  (Ioc ⌊(2 + δ) * n⌋₊ (⌈(2 + 2 * δ) * n⌉₊ - 1)).filter (fun q => q % primorial P ∈ Rtrip P h)

section sums

variable {τ δ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 100) (hδ0 : 0 < δ) (hδτ : δ ≤ τ / 32)
  {P n : ℕ} (hP : 2 ≤ P) (hn : 1 ≤ n) {V : Finset ℕ}
include hτ0 hτ hδ0 hδτ hP hn

lemma sum_T1_le :
    (∑ h ∈ lowH τ n V, ((Tq δ P n h).filter (fun q => q - h ∈ V ∧ q - 2 * h ∈ V)).card : ℝ) ≤
      ∑ q ∈ Qplus δ P n, (viol V q : ℝ) := by
  have hswap : ∑ h ∈ lowH τ n V, ∑ _q ∈ (Tq δ P n h).filter (fun q => q - h ∈ V ∧ q - 2 * h ∈ V), (1 : ℝ) =
      ∑ q ∈ Qplus δ P n, ∑ _h ∈ (lowH τ n V).filter
        (fun h => q ∈ (Tq δ P n h).filter (fun q => q - h ∈ V ∧ q - 2 * h ∈ V)), (1 : ℝ) := by
    apply sum_comm'
    intro h q
    constructor
    · rintro ⟨hh, hq⟩
      obtain ⟨hqT, -⟩ := mem_filter.1 hq
      obtain ⟨hqI, hqR⟩ := mem_filter.1 hqT
      have := tq_facts hτ0 hτ hδ0 hδτ hP hn hh hqI hqR
      exact ⟨mem_filter.2 ⟨hh, hq⟩, this.2.2.2.1⟩
    · rintro ⟨hh, -⟩
      exact ⟨(mem_filter.1 hh).1, (mem_filter.1 hh).2⟩
  simp only [sum_const, nsmul_eq_mul, mul_one] at hswap
  rw [hswap]
  apply sum_le_sum
  intro q hq
  unfold viol
  have hsub : (lowH τ n V).filter
      (fun h => q ∈ (Tq δ P n h).filter (fun q => q - h ∈ V ∧ q - 2 * h ∈ V)) ⊆
      (range q).filter (fun h => 1 ≤ Ncount V q h ∧ Ncount V q ((2 * h) % q) = 2) := by
    intro h hh
    obtain ⟨hhH, hqT1⟩ := mem_filter.1 hh
    obtain ⟨hqT, hV1, hV2⟩ := mem_filter.1 hqT1
    obtain ⟨hqI, hqR⟩ := mem_filter.1 hqT
    obtain ⟨-, -, -, -, -, -, h2q⟩ := tq_facts hτ0 hτ hδ0 hδτ hP hn hhH hqI hqR
    have h2hV : 2 * h ∈ V := (mem_filter.1 hhH).2.2.2.2
    refine mem_filter.2 ⟨mem_range.2 (by omega), ?_, ?_⟩
    · unfold Ncount; rw [ite_eq_left hV1]; omega
    · rw [Nat.mod_eq_of_lt h2q]; unfold Ncount; rw [ite_eq_left h2hV, ite_eq_left hV2]
  exact_mod_cast card_le_card hsub

lemma sum_T2_le :
    (∑ h ∈ lowH τ n V, ((Tq δ P n h).filter (fun q => q - h ∉ V)).card : ℝ) ≤
      ∑ z ∈ Miss τ P n V, (((Ioc ⌊(2 + δ) * n⌋₊ (⌈(2 + 2 * δ) * n⌉₊ - 1)).filter
        (fun q => Nat.Coprime q (primorial P) ∧ Nat.Coprime (2 * z - q) (primorial P))).card : ℝ) := by
  set C2 := fun z => (Ioc ⌊(2 + δ) * n⌋₊ (⌈(2 + 2 * δ) * n⌉₊ - 1)).filter
    (fun q => Nat.Coprime q (primorial P) ∧ Nat.Coprime (2 * z - q) (primorial P))
  have hc : ((lowH τ n V).sigma (fun h => (Tq δ P n h).filter (fun q => q - h ∉ V))).card ≤
      ((Miss τ P n V).sigma C2).card := by
    apply card_le_card_of_injOn (fun x => ⟨x.2 - x.1, x.2⟩)
    · rintro ⟨h, q⟩ hx
      obtain ⟨hhH, hq⟩ := mem_sigma.1 hx
      dsimp only at hhH hq
      obtain ⟨hqT, hqV⟩ := mem_filter.1 hq
      obtain ⟨hqI, hqR⟩ := mem_filter.1 hqT
      obtain ⟨hcq, hcqh, hcq2h, -, hK1, -, h2q⟩ := tq_facts hτ0 hτ hδ0 hδτ hP hn hhH hqI hqR
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe]
      refine ⟨mem_filter.2 ⟨hK1, hcqh, hqV⟩, mem_filter.2 ⟨hqI, hcq, ?_⟩⟩
      rwa [show 2 * (q - h) - q = q - 2 * h by omega]
    · rintro ⟨h, q⟩ hx ⟨h', q'⟩ hx' heq
      simp only [Sigma.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      have hq' : q = q' := by simpa using h2
      subst hq'
      obtain ⟨hhH, hq⟩ := mem_sigma.1 hx
      dsimp only at hhH hq
      obtain ⟨hhH', hq''⟩ := mem_sigma.1 hx'
      dsimp only at hhH' hq''
      obtain ⟨hqT, -⟩ := mem_filter.1 hq
      obtain ⟨hqT', -⟩ := mem_filter.1 hq''
      obtain ⟨-, -, -, -, -, -, h2q⟩ := tq_facts hτ0 hτ hδ0 hδτ hP hn hhH (mem_filter.1 hqT).1 (mem_filter.1 hqT).2
      obtain ⟨-, -, -, -, -, -, h2q'⟩ := tq_facts hτ0 hτ hδ0 hδτ hP hn hhH' (mem_filter.1 hqT').1 (mem_filter.1 hqT').2
      have h1' : q - h = q - h' := h1
      have : h = h' := by omega
      subst this; rfl
  rw [card_sigma, card_sigma] at hc
  exact_mod_cast hc

lemma sum_T3_le :
    (∑ h ∈ lowH τ n V, ((Tq δ P n h).filter (fun q => q - 2 * h ∉ V)).card : ℝ) ≤
      ∑ z ∈ Miss τ P n V, (((Ioc ⌊(2 + δ) * n⌋₊ (⌈(2 + 2 * δ) * n⌉₊ - 1)).filter
        (fun q => Nat.Coprime q (primorial P) ∧ q % 2 = z % 2 ∧
          Nat.Coprime ((q + z) / 2) (primorial P))).card : ℝ) := by
  set C3 := fun z => (Ioc ⌊(2 + δ) * n⌋₊ (⌈(2 + 2 * δ) * n⌉₊ - 1)).filter
    (fun q => Nat.Coprime q (primorial P) ∧ q % 2 = z % 2 ∧ Nat.Coprime ((q + z) / 2) (primorial P))
  have hc : ((lowH τ n V).sigma (fun h => (Tq δ P n h).filter (fun q => q - 2 * h ∉ V))).card ≤
      ((Miss τ P n V).sigma C3).card := by
    apply card_le_card_of_injOn (fun x => ⟨x.2 - 2 * x.1, x.2⟩)
    · rintro ⟨h, q⟩ hx
      obtain ⟨hhH, hq⟩ := mem_sigma.1 hx
      dsimp only at hhH hq
      obtain ⟨hqT, hqV⟩ := mem_filter.1 hq
      obtain ⟨hqI, hqR⟩ := mem_filter.1 hqT
      obtain ⟨hcq, hcqh, hcq2h, -, -, hK2, h2q⟩ := tq_facts hτ0 hτ hδ0 hδτ hP hn hhH hqI hqR
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe]
      have hpar : q % 2 = (q - 2 * h) % 2 := by omega
      have hhalf : (q + (q - 2 * h)) / 2 = q - h := by omega
      refine ⟨mem_filter.2 ⟨hK2, hcq2h, hqV⟩, mem_filter.2 ⟨hqI, hcq, hpar, ?_⟩⟩
      rw [hhalf]; exact hcqh
    · rintro ⟨h, q⟩ hx ⟨h', q'⟩ hx' heq
      simp only [Sigma.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      have hq' : q = q' := by simpa using h2
      subst hq'
      obtain ⟨hhH, hq⟩ := mem_sigma.1 hx
      dsimp only at hhH hq
      obtain ⟨hhH', hq''⟩ := mem_sigma.1 hx'
      dsimp only at hhH' hq''
      obtain ⟨hqT, -⟩ := mem_filter.1 hq
      obtain ⟨hqT', -⟩ := mem_filter.1 hq''
      obtain ⟨-, -, -, -, -, -, h2q⟩ := tq_facts hτ0 hτ hδ0 hδτ hP hn hhH (mem_filter.1 hqT).1 (mem_filter.1 hqT).2
      obtain ⟨-, -, -, -, -, -, h2q'⟩ := tq_facts hτ0 hτ hδ0 hδτ hP hn hhH' (mem_filter.1 hqT').1 (mem_filter.1 hqT').2
      have h1' : q - 2 * h = q - 2 * h' := h1
      have : h = h' := by omega
      subst this; rfl
  rw [card_sigma, card_sigma] at hc
  exact_mod_cast hc

end sums

/-- Choice of `P`: `6 / P ≤ c τ ρ_P²` for `P ≥ 216 e^{25/2} / (c τ)³`. -/
lemma six_div_le {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) {P : ℕ} (hP1 : 1 ≤ P)
    (hP : 216 * Real.exp (25 / 4) ^ 2 / (c * τ) ^ 3 ≤ P) : 6 / (P : ℝ) ≤ c * τ * rho P ^ 2 := by
  have hρ := rho_pos P
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have hcube := rho_cube_lower P hP1
  set E := Real.exp (25 / 4)
  have hE : 0 < E := Real.exp_pos _
  by_contra hcon
  push Not at hcon
  have h1 : c * τ * rho P ^ 2 * P < 6 := by
    rw [lt_div_iff₀ (by linarith)] at hcon; linarith
  have h2 : (c * τ * rho P ^ 2 * P) ^ 3 < 6 ^ 3 := by
    apply pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  have h3 : 1 ≤ (rho P ^ 3 * (E * P)) ^ 2 := by nlinarith
  have h4 : (c * τ) ^ 3 * P ≤ (c * τ) ^ 3 * P * (rho P ^ 3 * (E * P)) ^ 2 := by
    have : 0 ≤ (c * τ) ^ 3 * P := by positivity
    nlinarith
  have h5 : (c * τ) ^ 3 * P * (rho P ^ 3 * (E * P)) ^ 2 = E ^ 2 * (c * τ * rho P ^ 2 * P) ^ 3 := by ring
  have h6 : (c * τ) ^ 3 * P < 216 * E ^ 2 := by
    have : E ^ 2 * (c * τ * rho P ^ 2 * P) ^ 3 < E ^ 2 * 6 ^ 3 :=
      mul_lt_mul_of_pos_left h2 (by positivity)
    nlinarith
  rw [div_le_iff₀ (by positivity)] at hP
  nlinarith

set_option maxHeartbeats 8000000 in
/-- **Proposition 3.1** (finitary form). There are absolute `η > 0` and
`τ₀ = 1/100` such that for every `0 < τ ≤ τ₀` and every sufficiently large `P`,
if the strict measure is small and `n` is large, then the band
`n K_τ = ((2 - 3τ) n, (2 - τ/16) n)` contains at least `η ρ_P |K_τ| n` rough
integers that are not speeds (hence free denominators). -/
theorem prop31 : ∃ η : ℝ, 0 < η ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 100 →
    ∃ P₀ : ℕ, ∀ P : ℕ, P₀ ≤ P → ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ V : Finset ℕ, (∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * n) → V.card = n - 1 →
      strictMeasure n V < κ →
      η * rho P * (47 * τ / 16) * n ≤ ((Miss τ P n V).card : ℝ) := by
  set c : ℝ := Real.exp (-3) / 1600 with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 / 1600 := by
    rw [hc, div_le_div_iff_of_pos_right (by norm_num)]
    calc Real.exp (-3) ≤ Real.exp 0 := Real.exp_le_exp.2 (by norm_num)
      _ = 1 := Real.exp_zero
  refine ⟨64 * c / 235, by positivity, fun τ hτ0 hτ => ?_⟩
  refine ⟨max 3 ⌈216 * Real.exp (25 / 4) ^ 2 / (c * τ) ^ 3⌉₊, fun P hP => ?_⟩
  have hP3 : 3 ≤ P := le_trans (le_max_left _ _) hP
  have hPbig : 216 * Real.exp (25 / 4) ^ 2 / (c * τ) ^ 3 ≤ P :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hP)
  set ρ := rho P with hρdef
  have hρ0 : 0 < ρ := rho_pos P
  have hρ1 : ρ ≤ 1 := by
    apply prod_le_one₀
    · intro p hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · intro p _; have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith
  have hsixP : 6 / (P : ℝ) ≤ c * τ * ρ ^ 2 := six_div_le hc0 hτ0 (by omega) hPbig
  -- the parameter `δ`
  set δ : ℝ := (c * τ * ρ ^ 2 / 2) ^ 2 with hδdef
  have hδ0 : 0 < δ := by positivity
  have hsqδ : Real.sqrt δ = c * τ * ρ ^ 2 / 2 := Real.sqrt_sq (by positivity)
  have hcτ : c * τ * ρ ^ 2 / 2 ≤ τ / 3200 := by
    have : ρ ^ 2 ≤ 1 := by nlinarith
    have : c * τ * ρ ^ 2 ≤ c * τ := by nlinarith [mul_pos hc0 hτ0]
    have : c * τ ≤ τ / 1600 := by nlinarith
    linarith
  have hδτ : δ ≤ τ / 32 := by
    have h0 : 0 ≤ c * τ * ρ ^ 2 / 2 := by positivity
    have : δ ≤ (τ / 3200) ^ 2 := by rw [hδdef]; exact pow_le_pow_left₀ h0 hcτ 2
    nlinarith
  have hδ1000 : δ ≤ 1 / 1000 := by nlinarith
  set β' : ℝ := c * τ * ρ ^ 3 * δ with hβ'
  have hβ'0 : 0 < β' := by positivity
  obtain ⟨κ₁, hκ₁, N₁, hlow⟩ := low_doubles hτ0 (by linarith)
  obtain ⟨κ₂, hκ₂, N₂, hrare⟩ := rare hδ0 hδ1000 hP3 hβ'0
  set W : ℝ := ((primorial P : ℕ) : ℝ) with hW
  have hW0 : 0 ≤ W := Nat.cast_nonneg _
  set a : ℝ := Real.exp (-3) * ρ ^ 3 with ha
  have ha0 : 0 < a := by positivity
  have hac : a = 1600 * c * ρ ^ 3 := by rw [ha, hc]; ring
  set Nbig : ℝ := (W / a + 1) / δ + (1600 * c * ρ ^ 3 + W) / (200 * c * ρ ^ 3 * δ) +
    (4 * ρ ^ 2 + 2 * W) / (ρ ^ 2 * δ) + 2 / δ with hNbig
  have hT1 : 0 ≤ (W / a + 1) / δ := by positivity
  have hT2 : 0 ≤ (1600 * c * ρ ^ 3 + W) / (200 * c * ρ ^ 3 * δ) := by positivity
  have hT3 : 0 ≤ (4 * ρ ^ 2 + 2 * W) / (ρ ^ 2 * δ) := by positivity
  have hT4 : 0 ≤ 2 / δ := by positivity
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, max (max N₁ N₂) (max 3 ⌈Nbig⌉₊),
    fun n hn V hV hcard hmeas => ?_⟩
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnbig : Nbig ≤ n := le_trans (Nat.le_ceil _)
    (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn0 : (0 : ℝ) < n := by linarith
  -- the three thresholds
  have hn1 : (W / a + 1) / δ ≤ n := by linarith
  have hn2 : (1600 * c * ρ ^ 3 + W) / (200 * c * ρ ^ 3 * δ) ≤ n := by linarith
  have hn3' : (4 * ρ ^ 2 + 2 * W) / (ρ ^ 2 * δ) ≤ n := by linarith
  have hn4 : 2 / δ ≤ n := by linarith
  have hδn1 : W / a + 1 ≤ δ * n := by rw [div_le_iff₀ hδ0] at hn1; linarith
  have hδn2 : 1600 * c * ρ ^ 3 + W ≤ 200 * c * ρ ^ 3 * δ * n := by
    rw [div_le_iff₀ (by positivity)] at hn2; linarith
  have hδn3 : 4 * ρ ^ 2 + 2 * W ≤ ρ ^ 2 * δ * n := by
    rw [div_le_iff₀ (by positivity)] at hn3'; linarith
  -- the low doubles
  have hH := hlow n hnN₁ V hV (lt_of_lt_of_le hmeas (min_le_left _ _))
  set H := lowH τ n V
  -- the interval of `q`
  set A := ⌊(2 + δ) * (n : ℝ)⌋₊ with hA
  set B := ⌈(2 + 2 * δ) * (n : ℝ)⌉₊ - 1 with hB
  have hAr : (2 + δ) * (n : ℝ) - 1 ≤ A := by
    have := Nat.lt_floor_add_one ((2 + δ) * (n : ℝ)); linarith
  have hAr' : (A : ℝ) ≤ (2 + δ) * n := Nat.floor_le (by positivity)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (2 + 2 * δ) * (n : ℝ) by positivity)
  have hceil' := Nat.le_ceil ((2 + 2 * δ) * (n : ℝ))
  have hceil1 : 1 ≤ ⌈(2 + 2 * δ) * (n : ℝ)⌉₊ := by
    have : (1 : ℝ) ≤ ⌈(2 + 2 * δ) * (n : ℝ)⌉₊ := by nlinarith only [hδ0, hnr, hceil']
    exact_mod_cast this
  have hBr : (B : ℝ) ≤ (2 + 2 * δ) * n := by rw [hB, Nat.cast_sub hceil1]; push_cast; linarith
  have hBr' : (2 + 2 * δ) * (n : ℝ) - 1 ≤ B := by rw [hB, Nat.cast_sub hceil1]; push_cast; linarith
  have hδn : 2 ≤ δ * n := by rw [div_le_iff₀ hδ0] at hn4; linarith
  have hAB : A ≤ B := by
    have : (A : ℝ) ≤ B := by linarith only [hAr', hBr', hδn]
    exact_mod_cast this
  set X : ℝ := (B : ℝ) - A with hX
  have hXlo : δ * n - 1 ≤ X := by rw [hX]; linarith
  have hXhi : X ≤ δ * n + 1 := by rw [hX]; linarith
  have hX0 : 0 ≤ X := by linarith
  -- lower bound for each `Tq`
  have hTq : ∀ h ∈ H, a * X - W ≤ ((Tq δ P n h).card : ℝ) := by
    intro h hh
    have h6 : 6 ∣ h := (mem_filter.1 hh).2.1
    have hdens := triple_density P hP3 h h6
    have happ := card_residue_set_approx A B (primorial P) hAB (primorial_pos P) (Rtrip P h)
      (filter_subset _ _)
    rw [abs_le] at happ
    have hRW : ((Rtrip P h).card : ℝ) ≤ W := by
      have : (Rtrip P h).card ≤ primorial P := by
        calc (Rtrip P h).card ≤ (range (primorial P)).card := card_filter_le _ _
          _ = primorial P := card_range _
      rw [hW]; exact_mod_cast this
    have hWpos : (0 : ℝ) < W := by rw [hW]; exact_mod_cast primorial_pos P
    have e1 : ((Rtrip P h).card : ℝ) * (((B : ℝ) - A) / W) = ((Rtrip P h).card : ℝ) / W * X := by
      rw [hX]; ring
    have e2 : a * X ≤ ((Rtrip P h).card : ℝ) / W * X := by
      apply mul_le_mul_of_nonneg_right _ hX0
      rw [ha]; exact hdens
    have : ((Tq δ P n h).card : ℝ) = (((Ioc A B).filter (fun x => x % primorial P ∈ Rtrip P h)).card : ℝ) := rfl
    rw [this]
    linarith [happ.1]
  -- splitting `Tq`
  have hsplit : ∀ h ∈ H, ((Tq δ P n h).card : ℝ) ≤
      (((Tq δ P n h).filter (fun q => q - h ∈ V ∧ q - 2 * h ∈ V)).card : ℝ) +
      (((Tq δ P n h).filter (fun q => q - h ∉ V)).card : ℝ) +
      (((Tq δ P n h).filter (fun q => q - 2 * h ∉ V)).card : ℝ) := by
    intro h _
    have hsub : Tq δ P n h ⊆ ((Tq δ P n h).filter (fun q => q - h ∈ V ∧ q - 2 * h ∈ V) ∪
        (Tq δ P n h).filter (fun q => q - h ∉ V)) ∪ (Tq δ P n h).filter (fun q => q - 2 * h ∉ V) := by
      intro q hq
      by_cases h1 : q - h ∈ V
      · by_cases h2 : q - 2 * h ∈ V
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hq, h1, h2⟩))
        · exact mem_union_right _ (mem_filter.2 ⟨hq, h2⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hq, h1⟩))
    have := card_le_card hsub
    have h3 := card_union_le (((Tq δ P n h).filter (fun q => q - h ∈ V ∧ q - 2 * h ∈ V) ∪
        (Tq δ P n h).filter (fun q => q - h ∉ V))) ((Tq δ P n h).filter (fun q => q - 2 * h ∉ V))
    have h4 := card_union_le ((Tq δ P n h).filter (fun q => q - h ∈ V ∧ q - 2 * h ∈ V))
      ((Tq δ P n h).filter (fun q => q - h ∉ V))
    have : (Tq δ P n h).card ≤ ((Tq δ P n h).filter (fun q => q - h ∈ V ∧ q - 2 * h ∈ V)).card +
        ((Tq δ P n h).filter (fun q => q - h ∉ V)).card +
        ((Tq δ P n h).filter (fun q => q - 2 * h ∉ V)).card := by omega
    exact_mod_cast this
  have hn1' : 1 ≤ n := by omega
  have hS1 := sum_T1_le hτ0 hτ hδ0 hδτ (by omega : 2 ≤ P) hn1' (V := V)
  have hS2 := sum_T2_le hτ0 hτ hδ0 hδτ (by omega : 2 ≤ P) hn1' (V := V)
  have hS3 := sum_T3_le hτ0 hτ hδ0 hδτ (by omega : 2 ≤ P) hn1' (V := V)
  have hviol := hrare n hnN₂ V hV hcard (lt_of_lt_of_le hmeas (min_le_right _ _))
  -- the class counts
  set M : ℝ := ((Miss τ P n V).card : ℝ) with hM
  have hC2 : ∑ z ∈ Miss τ P n V, (((Ioc A B).filter
      (fun q => Nat.Coprime q (primorial P) ∧ Nat.Coprime (2 * z - q) (primorial P))).card : ℝ) ≤
      M * (2 * ρ ^ 2 * X + W) := by
    calc _ ≤ ∑ _z ∈ Miss τ P n V, (2 * ρ ^ 2 * X + W) := by
          apply sum_le_sum
          intro z hz
          obtain ⟨hzK, hzc, -⟩ := mem_filter.1 hz
          obtain ⟨-, hz1, -⟩ := mem_filter.1 hzK
          have hBz : B ≤ 2 * z := by
            have : (B : ℝ) ≤ 2 * z := by nlinarith only [hBr, hz1, hτ, hδ1000, hn0]
            exact_mod_cast this
          exact card_class2 P (by omega) A B z hAB hzc hBz
      _ = M * (2 * ρ ^ 2 * X + W) := by rw [sum_const, nsmul_eq_mul]
  have hC3 : ∑ z ∈ Miss τ P n V, (((Ioc A B).filter
      (fun q => Nat.Coprime q (primorial P) ∧ q % 2 = z % 2 ∧
        Nat.Coprime ((q + z) / 2) (primorial P))).card : ℝ) ≤ M * (2 * ρ ^ 2 * X + W) := by
    calc _ ≤ ∑ _z ∈ Miss τ P n V, (2 * ρ ^ 2 * X + W) := by
          apply sum_le_sum
          intro z hz
          exact card_class3 P (by omega) A B z hAB (mem_filter.1 hz).2.1
      _ = M * (2 * ρ ^ 2 * X + W) := by rw [sum_const, nsmul_eq_mul]
  -- the main inequality
  have haX : 0 ≤ a * X - W := by
    have : W ≤ a * (δ * n - 1) := by
      have := mul_le_mul_of_nonneg_left hδn1 ha0.le
      rw [mul_add, mul_div_cancel₀ _ ha0.ne'] at this; linarith only [this]
    exact sub_nonneg.mpr (this.trans (mul_le_mul_of_nonneg_left hXlo ha0.le))
  have hmain : τ * n / 200 * (a * X - W) ≤
      (6 / P + 2 * Real.sqrt δ) * ρ * δ * (n : ℝ) ^ 2 + β' * (n : ℝ) ^ 2 + 2 * (M * (2 * ρ ^ 2 * X + W)) := by
    calc τ * n / 200 * (a * X - W) ≤ (H.card : ℝ) * (a * X - W) :=
          mul_le_mul_of_nonneg_right hH haX
      _ = ∑ _h ∈ H, (a * X - W) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ H, ((Tq δ P n h).card : ℝ) := sum_le_sum hTq
      _ ≤ ∑ h ∈ H, ((((Tq δ P n h).filter (fun q => q - h ∈ V ∧ q - 2 * h ∈ V)).card : ℝ) +
          (((Tq δ P n h).filter (fun q => q - h ∉ V)).card : ℝ) +
          (((Tq δ P n h).filter (fun q => q - 2 * h ∉ V)).card : ℝ)) := sum_le_sum hsplit
      _ = _ := by rw [sum_add_distrib, sum_add_distrib]
      _ ≤ _ := by linarith
  -- algebra
  have hsix : (6 / P + 2 * Real.sqrt δ) * ρ * δ * (n : ℝ) ^ 2 ≤ 2 * (c * τ * ρ ^ 3 * δ) * (n : ℝ) ^ 2 := by
    rw [hsqδ]
    have h1 : 6 / (P : ℝ) + 2 * (c * τ * ρ ^ 2 / 2) ≤ 2 * (c * τ * ρ ^ 2) := by linarith
    have h2 : 0 ≤ ρ * δ * (n : ℝ) ^ 2 := by positivity
    calc (6 / P + 2 * (c * τ * ρ ^ 2 / 2)) * ρ * δ * (n : ℝ) ^ 2
        = (6 / P + 2 * (c * τ * ρ ^ 2 / 2)) * (ρ * δ * (n : ℝ) ^ 2) := by ring
      _ ≤ (2 * (c * τ * ρ ^ 2)) * (ρ * δ * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by ring
  have hlhs : 8 * (c * τ * ρ ^ 3 * δ) * (n : ℝ) ^ 2 - (c * τ * ρ ^ 3 * δ) * (n : ℝ) ^ 2 ≤
      τ * n / 200 * (a * X - W) := by
    have h1 : τ * n / 200 * (a * (δ * n - 1) - W) ≤ τ * n / 200 * (a * X - W) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := mul_le_mul_of_nonneg_left hXlo ha0.le
      linarith
    have h2 : τ * n / 200 * (a * (δ * n - 1) - W) =
        8 * (c * τ * ρ ^ 3 * δ) * (n : ℝ) ^ 2 - τ * n / 200 * (1600 * c * ρ ^ 3 + W) := by
      rw [hac]; ring
    have h3 : τ * n / 200 * (1600 * c * ρ ^ 3 + W) ≤ (c * τ * ρ ^ 3 * δ) * (n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hδn2 (show 0 ≤ τ * n / 200 by positivity)
      linarith only [this]
    linarith
  have hclass : 2 * (2 * ρ ^ 2 * X + W) ≤ 5 * ρ ^ 2 * δ * n := by
    have := mul_le_mul_of_nonneg_left hXhi (show 0 ≤ 4 * ρ ^ 2 by positivity)
    linarith only [this, hδn3]
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hkey : 4 * (c * τ * ρ ^ 3 * δ) * (n : ℝ) ^ 2 ≤ M * (5 * ρ ^ 2 * δ * n) := by
    have := mul_le_mul_of_nonneg_left hclass hM0
    linarith only [this, hlhs, hsix, hmain]
  -- conclude
  have hgoal : 64 * c / 235 * ρ * (47 * τ / 16) * n = (4 * c / 5) * τ * ρ * n := by ring
  rw [hgoal]
  have hpos : 0 < 5 * ρ ^ 2 * δ * n := by positivity
  have e : 4 * (c * τ * ρ ^ 3 * δ) * (n : ℝ) ^ 2 = ((4 * c / 5) * τ * ρ * n) * (5 * ρ ^ 2 * δ * n) := by
    ring
  rw [e] at hkey
  exact le_of_mul_le_mul_right hkey hpos

end HeightTwo

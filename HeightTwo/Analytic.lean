module

public import HeightTwo.Replacement

/-!
# The two analytic estimates of Section 8

* `sum_fphi_sq_le`: `∑_{d ≤ X} (d/φ(d))² ≤ e⁶ X` (Lemma 2.2 of the paper), hence
  `card_fphi_ge_le`.
* `card_xset_ge`: the number of admissible `x` for a hole `d` with
  `100 (n - d) ≥ n` is at least `c n / f(d)` for large `n`.
-/

@[expose] public section

namespace HeightTwo

open Finset

lemma fphi_eq_prod {d : ℕ} (hd : d ≠ 0) :
    fphi d = ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have h := Nat.totient_mul_prod_primeFactors d
  have hcast : ((Nat.totient d : ℝ) * ∏ p ∈ d.primeFactors, (p : ℝ)) =
      (d : ℝ) * ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    have h' := congrArg (fun z : ℕ => (z : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_prod] at h'
    rw [h']
    congr 1
    apply prod_congr rfl
    intro p hp
    have : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [Nat.cast_sub this, Nat.cast_one]
  have hphi : (Nat.totient d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero hd)).ne'
  have hprod : ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) ≠ 0 := by
    rw [prod_ne_zero_iff]; intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  unfold fphi
  rw [prod_div_distrib, div_eq_div_iff hphi hprod]
  linarith [hcast]

lemma fphi_sq_le {d : ℕ} (hd : d ≠ 0) :
    fphi d ^ 2 ≤ ∏ p ∈ d.primeFactors, (1 + 6 / (p : ℝ)) := by
  rw [fphi_eq_prod hd, ← prod_pow]
  apply prod_le_prod₀
  · intro p _; positivity
  · intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [div_pow, div_le_iff₀ (by positivity)]
    have : (1 + 6 / (p : ℝ)) * ((p : ℝ) - 1) ^ 2 = ((p : ℝ) + 6) * ((p : ℝ) - 1) ^ 2 / p := by
      field_simp
    rw [this, le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * p - 3) (by linarith : (0 : ℝ) ≤ p - 2)]

lemma card_multiples_le (X m : ℕ) (hm : 0 < m) :
    (((Icc 1 X).filter (fun d => m ∣ d)).card : ℝ) ≤ X / m := by
  have h : ((Icc 1 X).filter (fun d => m ∣ d)).card ≤ X / m := by
    calc _ ≤ (Icc 1 (X / m)).card := by
          apply card_le_card_of_injOn (fun d => d / m)
          · intro d hd
            obtain ⟨hd1, k, rfl⟩ := mem_filter.1 hd
            rw [mem_Icc] at hd1
            simp only [Finset.coe_Icc, Set.mem_Icc, Nat.mul_div_cancel_left _ hm]
            refine ⟨?_, ?_⟩
            · rcases Nat.eq_zero_or_pos k with rfl | hk
              · simp at hd1
              · exact hk
            · exact (Nat.le_div_iff_mul_le hm).2 (by linarith [mul_comm m k])
          · intro d hd d' hd' heq
            obtain ⟨-, k, rfl⟩ := mem_filter.1 hd
            obtain ⟨-, k', rfl⟩ := mem_filter.1 hd'
            simp only [Nat.mul_div_cancel_left _ hm] at heq
            rw [heq]
      _ = X / m := by simp
  calc (((Icc 1 X).filter (fun d => m ∣ d)).card : ℝ) ≤ ((X / m : ℕ) : ℝ) := by
        exact_mod_cast h
    _ ≤ X / m := Nat.cast_div_le

lemma sum_inv_sq_primes_le (X : ℕ) :
    ∑ p ∈ (Icc 1 X).filter Nat.Prime, ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp
  calc ∑ p ∈ (Icc 1 X).filter Nat.Prime, ((p : ℝ) ^ 2)⁻¹
      ≤ ∑ i ∈ Ioc 1 X, ((i : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨hp1, hpp⟩ := mem_filter.1 hp
          rw [mem_Icc] at hp1
          rw [mem_Ioc]; exact ⟨hpp.one_lt, hp1.2⟩
        · intro i _ _; positivity
    _ ≤ ((1 : ℕ) : ℝ)⁻¹ - (X : ℝ)⁻¹ := sum_Ioc_inv_sq_le_sub (by norm_num) hX
    _ ≤ 1 := by
        have : (0 : ℝ) ≤ (X : ℝ)⁻¹ := by positivity
        simp only [Nat.cast_one, inv_one]; linarith

/-- Second moment of `d / φ(d)` (Lemma 2.2 of the paper). -/
lemma sum_fphi_sq_le (X : ℕ) : ∑ d ∈ Icc 1 X, fphi d ^ 2 ≤ Real.exp 6 * X := by
  set P := (Icc 1 X).filter Nat.Prime with hP
  have hpf : ∀ d ∈ Icc 1 X, d.primeFactors ⊆ P := by
    intro d hd p hp
    rw [mem_Icc] at hd
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    exact mem_filter.2 ⟨mem_Icc.2 ⟨hpp.one_lt.le, (Nat.le_of_dvd (by omega) hpd).trans hd.2⟩, hpp⟩
  calc ∑ d ∈ Icc 1 X, fphi d ^ 2
      ≤ ∑ d ∈ Icc 1 X, ∑ t ∈ d.primeFactors.powerset, ∏ p ∈ t, (6 / (p : ℝ)) := by
        apply sum_le_sum
        intro d hd
        rw [← prod_one_add]
        exact fphi_sq_le (by rw [mem_Icc] at hd; omega)
    _ = ∑ t ∈ P.powerset, ∑ d ∈ (Icc 1 X).filter (fun d => t ⊆ d.primeFactors),
          ∏ p ∈ t, (6 / (p : ℝ)) := by
        apply sum_comm'
        intro d t
        simp only [mem_powerset, mem_filter]
        constructor
        · rintro ⟨hd, ht⟩; exact ⟨⟨hd, ht⟩, ht.trans (hpf d hd)⟩
        · rintro ⟨⟨hd, ht⟩, -⟩; exact ⟨hd, ht⟩
    _ ≤ ∑ t ∈ P.powerset, (X / ∏ p ∈ t, (p : ℝ)) * ∏ p ∈ t, (6 / (p : ℝ)) := by
        apply sum_le_sum
        intro t ht
        rw [sum_const, nsmul_eq_mul]
        have hprime : ∀ p ∈ t, Nat.Prime p := fun p hp =>
          (mem_filter.1 (mem_powerset.1 ht hp)).2
        have hm : 0 < ∏ p ∈ t, p := prod_pos (fun p hp => (hprime p hp).pos)
        have hsub : (Icc 1 X).filter (fun d => t ⊆ d.primeFactors) ⊆
            (Icc 1 X).filter (fun d => (∏ p ∈ t, p) ∣ d) := by
          intro d hd
          obtain ⟨hd, htd⟩ := mem_filter.1 hd
          refine mem_filter.2 ⟨hd, ?_⟩
          exact Finset.prod_primes_dvd d (fun p hp => (hprime p hp).prime)
            (fun p hp => Nat.dvd_of_mem_primeFactors (htd hp))
        have hcard := card_multiples_le X (∏ p ∈ t, p) hm
        push_cast at hcard
        have h6 : (0 : ℝ) ≤ ∏ p ∈ t, (6 / (p : ℝ)) := by
          apply prod_nonneg; intro p _; positivity
        gcongr
        calc (((Icc 1 X).filter (fun d => t ⊆ d.primeFactors)).card : ℝ)
            ≤ (((Icc 1 X).filter (fun d => (∏ p ∈ t, p) ∣ d)).card : ℝ) := by
              exact_mod_cast card_le_card hsub
          _ ≤ _ := hcard
    _ = X * ∏ p ∈ P, (1 + 6 / (p : ℝ) ^ 2) := by
        rw [prod_one_add, mul_sum]
        apply sum_congr rfl
        intro t ht
        have hpos : ∀ p ∈ t, (p : ℝ) ≠ 0 := fun p hp => by
          have := (mem_filter.1 (mem_powerset.1 ht hp)).2.pos
          exact_mod_cast this.ne'
        rw [div_mul_eq_mul_div, mul_div_assoc, ← prod_div_distrib]
        congr 1
        apply prod_congr rfl
        intro p hp
        field_simp
    _ ≤ X * Real.exp 6 := by
        gcongr
        calc ∏ p ∈ P, (1 + 6 / (p : ℝ) ^ 2)
            ≤ ∏ p ∈ P, Real.exp (6 / (p : ℝ) ^ 2) := by
              apply prod_le_prod₀
              · intro p _; positivity
              · intro p _; linarith [Real.add_one_le_exp (6 / (p : ℝ) ^ 2)]
          _ = Real.exp (∑ p ∈ P, 6 / (p : ℝ) ^ 2) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp 6 := by
              apply Real.exp_le_exp.2
              have := sum_inv_sq_primes_le X
              calc ∑ p ∈ P, 6 / (p : ℝ) ^ 2 = 6 * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := by
                    rw [mul_sum]; apply sum_congr rfl; intro p _; ring
                _ ≤ 6 * 1 := by gcongr
                _ = 6 := by ring
    _ = Real.exp 6 * X := mul_comm _ _

/-- Level-set form of the second moment. -/
lemma card_fphi_ge_le : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ X : ℕ, ∀ L : ℝ, 0 < L →
    (((Icc 1 X).filter (fun d => L ≤ fphi d)).card : ℝ) * L ^ 2 ≤ C₁ * X := by
  refine ⟨Real.exp 6, Real.exp_pos 6, fun X L hL => ?_⟩
  calc (((Icc 1 X).filter (fun d => L ≤ fphi d)).card : ℝ) * L ^ 2
      = ∑ _d ∈ (Icc 1 X).filter (fun d => L ≤ fphi d), L ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ (Icc 1 X).filter (fun d => L ≤ fphi d), fphi d ^ 2 := by
        apply sum_le_sum
        intro d hd
        have := (mem_filter.1 hd).2
        gcongr
    _ ≤ ∑ d ∈ Icc 1 X, fphi d ^ 2 := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro d _ _; positivity
    _ ≤ Real.exp 6 * X := sum_fphi_sq_le X

/-! ## Inclusion and exclusion -/

/-- Inclusion–exclusion for the elements of `J` avoiding all divisors in `s`. -/
lemma card_avoid (s : Finset ℕ) : ∀ J : Finset ℕ,
    ((J.filter (fun x => ∀ p ∈ s, ¬ p ∣ x)).card : ℤ) =
      ∑ t ∈ s.powerset, (-1) ^ t.card * ((J.filter (fun x => ∀ p ∈ t, p ∣ x)).card : ℤ) := by
  induction s using Finset.induction_on with
  | empty => intro J; simp
  | insert a s ha ih =>
    intro J
    have hsplit := card_filter_add_card_filter_not
      (s := J.filter (fun x => ∀ p ∈ s, ¬ p ∣ x)) (p := fun x => a ∣ x)
    have h1 : (J.filter (fun x => ∀ p ∈ s, ¬ p ∣ x)).filter (fun x => ¬ a ∣ x) =
        J.filter (fun x => ∀ p ∈ insert a s, ¬ p ∣ x) := by
      ext x; simp only [mem_filter, mem_insert, forall_eq_or_imp]; tauto
    have h2 : (J.filter (fun x => ∀ p ∈ s, ¬ p ∣ x)).filter (fun x => a ∣ x) =
        (J.filter (fun x => a ∣ x)).filter (fun x => ∀ p ∈ s, ¬ p ∣ x) := by
      ext x; simp only [mem_filter]; tauto
    rw [h1, h2] at hsplit
    have hJ := ih J
    have hJa := ih (J.filter (fun x => a ∣ x))
    rw [sum_powerset_insert ha]
    have h3 : ∀ t ∈ s.powerset, (-1 : ℤ) ^ (insert a t).card *
        ((J.filter (fun x => ∀ p ∈ insert a t, p ∣ x)).card : ℤ) =
        -((-1) ^ t.card * (((J.filter (fun x => a ∣ x)).filter
          (fun x => ∀ p ∈ t, p ∣ x)).card : ℤ)) := by
      intro t ht
      have hat : a ∉ t := fun h => ha (mem_powerset.1 ht h)
      rw [card_insert_of_notMem hat, pow_succ]
      have : J.filter (fun x => ∀ p ∈ insert a t, p ∣ x) =
          (J.filter (fun x => a ∣ x)).filter (fun x => ∀ p ∈ t, p ∣ x) := by
        ext x; simp only [mem_filter, mem_insert, forall_eq_or_imp]; tauto
      rw [this]; ring
    rw [sum_congr rfl h3, sum_neg_distrib, ← hJ, ← hJa]
    omega

/-- Lower bound from inclusion–exclusion when every count is within `1` of
`M / ∏ t`. -/
lemma card_avoid_ge (s J : Finset ℕ) (M : ℝ) (_hs : ∀ p ∈ s, 0 < p)
    (happrox : ∀ t ∈ s.powerset,
      |((J.filter (fun x => ∀ p ∈ t, p ∣ x)).card : ℝ) - M / ∏ p ∈ t, (p : ℝ)| ≤ 1) :
    M * ∏ p ∈ s, (1 - 1 / (p : ℝ)) - 2 ^ s.card ≤
      ((J.filter (fun x => ∀ p ∈ s, ¬ p ∣ x)).card : ℝ) := by
  have hid := card_avoid s J
  have hidR : ((J.filter (fun x => ∀ p ∈ s, ¬ p ∣ x)).card : ℝ) =
      ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card *
        ((J.filter (fun x => ∀ p ∈ t, p ∣ x)).card : ℝ) := by
    exact_mod_cast hid
  have hmain : M * ∏ p ∈ s, (1 - 1 / (p : ℝ)) =
      ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * (M / ∏ p ∈ t, (p : ℝ)) := by
    have : ∏ p ∈ s, (1 - 1 / (p : ℝ)) = ∑ t ∈ s.powerset, ∏ p ∈ t, (-(1 / (p : ℝ))) := by
      rw [← prod_one_add]; apply prod_congr rfl; intro p _; ring
    rw [this, mul_sum]
    apply sum_congr rfl
    intro t _
    rw [prod_neg, prod_div_distrib, prod_const_one]
    ring
  rw [hidR, hmain]
  have hterm : ∀ t ∈ s.powerset,
      (-1 : ℝ) ^ t.card * (M / ∏ p ∈ t, (p : ℝ)) - 1 ≤
        (-1 : ℝ) ^ t.card * ((J.filter (fun x => ∀ p ∈ t, p ∣ x)).card : ℝ) := by
    intro t ht
    have h := happrox t ht
    rcases neg_one_pow_eq_or ℝ t.card with h1 | h1 <;> rw [h1] <;>
      rw [abs_le] at h <;> linarith [h.1, h.2]
  calc ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * (M / ∏ p ∈ t, (p : ℝ)) - 2 ^ s.card
      = ∑ t ∈ s.powerset, ((-1 : ℝ) ^ t.card * (M / ∏ p ∈ t, (p : ℝ)) - 1) := by
        rw [sum_sub_distrib, sum_const, card_powerset]; simp
    _ ≤ _ := sum_le_sum hterm

/-! ## Counting in a residue class -/

lemma card_Ioc_modEq_approx (A B v M : ℕ) (hAB : A ≤ B) (hM : 0 < M) :
    |(((Ioc A B).filter (fun x => x ≡ v [MOD M])).card : ℝ) - ((B : ℝ) - A) / M| ≤ 1 := by
  have hc := Nat.Ioc_filter_modEq_card A B hM v
  set y : ℚ := ((B : ℚ) - v) / M
  set z : ℚ := ((A : ℚ) - v) / M
  have hyz : z ≤ y := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (A : ℚ) ≤ B := by exact_mod_cast hAB
    linarith
  have hfl : ⌊z⌋ ≤ ⌊y⌋ := Int.floor_mono hyz
  have hmax : max (⌊y⌋ - ⌊z⌋) 0 = ⌊y⌋ - ⌊z⌋ := max_eq_left (by omega)
  rw [hmax] at hc
  have hcQ : (((Ioc A B).filter (fun x => x ≡ v [MOD M])).card : ℚ) = (⌊y⌋ - ⌊z⌋ : ℤ) := by
    exact_mod_cast hc
  have hdiff : y - z = ((B : ℚ) - A) / M := by
    simp only [y, z]; field_simp; ring
  have h1 := Int.floor_le y
  have h2 := Int.lt_floor_add_one y
  have h3 := Int.floor_le z
  have h4 := Int.lt_floor_add_one z
  have hQ : |(((Ioc A B).filter (fun x => x ≡ v [MOD M])).card : ℚ) - ((B : ℚ) - A) / M| ≤ 1 := by
    rw [hcQ, ← hdiff, abs_le]; push_cast
    constructor <;> linarith
  have hR : (((((Ioc A B).filter (fun x => x ≡ v [MOD M])).card : ℚ) -
      ((B : ℚ) - A) / M : ℚ) : ℝ) =
      (((Ioc A B).filter (fun x => x ≡ v [MOD M])).card : ℝ) - ((B : ℝ) - A) / M := by
    push_cast; ring
  rw [← hR]
  exact_mod_cast hQ

lemma coprime_twelve_of_ge_five {p : ℕ} (hp : Nat.Prime p) (h5 : 5 ≤ p) :
    Nat.Coprime 12 p := by
  apply Nat.Coprime.symm
  apply (Nat.Prime.coprime_iff_not_dvd hp).2
  intro h
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases p <;> revert h hp <;> decide

/-- The counts appearing in inclusion–exclusion for admissible `x`. -/
lemma card_class_dvd_approx (A B r₀ : ℕ) (hAB : A ≤ B) (hr₀ : r₀ < 12)
    (t : Finset ℕ) (ht : ∀ p ∈ t, Nat.Prime p ∧ 5 ≤ p) :
    |((((Ioc A B).filter (fun x => x % 12 = r₀)).filter
        (fun x => ∀ p ∈ t, p ∣ x)).card : ℝ) -
      (((B : ℝ) - A) / 12) / ∏ p ∈ t, (p : ℝ)| ≤ 1 := by
  set m := ∏ p ∈ t, p with hm
  have hm0 : 0 < m := prod_pos (fun p hp => (ht p hp).1.pos)
  have hco : Nat.Coprime 12 m :=
    Nat.Coprime.prod_right (fun p hp => coprime_twelve_of_ge_five (ht p hp).1 (ht p hp).2)
  obtain ⟨v, hv1, hv2⟩ := Nat.chineseRemainder hco r₀ 0
  have hset : ((Ioc A B).filter (fun x => x % 12 = r₀)).filter (fun x => ∀ p ∈ t, p ∣ x) =
      (Ioc A B).filter (fun x => x ≡ v [MOD 12 * m]) := by
    ext x
    simp only [mem_filter]
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hco]
    have e1 : x % 12 = r₀ ↔ x ≡ v [MOD 12] := by
      constructor
      · intro h; exact (show x ≡ r₀ [MOD 12] by
          unfold Nat.ModEq; rw [h, Nat.mod_eq_of_lt hr₀]).trans hv1.symm
      · intro h
        have := h.trans hv1
        unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hr₀]
    have e2 : (∀ p ∈ t, p ∣ x) ↔ x ≡ v [MOD m] := by
      constructor
      · intro h
        have hdvd : m ∣ x := Finset.prod_primes_dvd x (fun p hp => (ht p hp).1.prime) h
        exact ((Nat.modEq_zero_iff_dvd).2 hdvd).trans hv2.symm
      · intro h p hp
        have hdvd : m ∣ x := (Nat.modEq_zero_iff_dvd).1 (h.trans hv2)
        exact dvd_trans (dvd_prod_of_mem _ hp) hdvd
    rw [e1, e2]; tauto
  rw [hset]
  have := card_Ioc_modEq_approx A B v (12 * m) hAB (by positivity)
  have hcast : ((12 * m : ℕ) : ℝ) = 12 * ∏ p ∈ t, (p : ℝ) := by rw [hm]; push_cast; ring
  rw [hcast] at this
  rwa [div_div]

/-! ## Size of `2^ω(d)` and `d/φ(d)` -/

lemma sixteen_pow_le {d : ℕ} (hd : d ≠ 0) : 16 ^ d.primeFactors.card ≤ 16 ^ 6 * d := by
  set S := d.primeFactors with hS
  have hsplit := card_filter_add_card_filter_not (s := S) (p := fun p => p < 16)
  have hsmall : (S.filter (fun p => p < 16)).card ≤ 6 := by
    calc _ ≤ ((range 16).filter Nat.Prime).card := by
          apply card_le_card
          intro p hp
          obtain ⟨hpS, hp16⟩ := mem_filter.1 hp
          exact mem_filter.2 ⟨mem_range.2 hp16, Nat.prime_of_mem_primeFactors hpS⟩
      _ = 6 := by decide
  have hlarge : 16 ^ (S.filter (fun p => ¬ p < 16)).card ≤ ∏ p ∈ S, p := by
    calc 16 ^ (S.filter (fun p => ¬ p < 16)).card
        = ∏ _p ∈ S.filter (fun p => ¬ p < 16), 16 := by rw [prod_const]
      _ ≤ ∏ p ∈ S.filter (fun p => ¬ p < 16), p := by
          apply prod_le_prod
          intro p hp; have := (mem_filter.1 hp).2; omega
      _ ≤ ∏ p ∈ S, p := by
          apply prod_le_prod_of_subset_of_one_le (filter_subset _ _)
          intro p hp _; exact (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hprod : ∏ p ∈ S, p ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.prod_primeFactors_dvd d)
  calc 16 ^ S.card = 16 ^ (S.filter (fun p => p < 16)).card *
        16 ^ (S.filter (fun p => ¬ p < 16)).card := by rw [← pow_add, hsplit]
    _ ≤ 16 ^ 6 * d := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hsmall)
        (hlarge.trans hprod)

lemma four_pow_le_sqrt {d : ℕ} (hd : d ≠ 0) :
    (4 : ℝ) ^ d.primeFactors.card ≤ 4096 * Real.sqrt d := by
  have h16 : ((16 : ℝ) ^ d.primeFactors.card) ≤ 16 ^ 6 * d := by
    exact_mod_cast sixteen_pow_le hd
  have hsq : Real.sqrt ((16 : ℝ) ^ 6 * d) = 4096 * Real.sqrt d := by
    rw [Real.sqrt_mul (by positivity)]
    congr 1
    rw [show (16 : ℝ) ^ 6 = 4096 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← hsq, Real.le_sqrt (by positivity) (by positivity)]
  calc ((4 : ℝ) ^ d.primeFactors.card) ^ 2 = 16 ^ d.primeFactors.card := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ _ := h16

lemma fphi_pos {d : ℕ} (hd : d ≠ 0) : 0 < fphi d := by
  unfold fphi
  have : 0 < Nat.totient d := Nat.totient_pos.2 (Nat.pos_of_ne_zero hd)
  have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  positivity

lemma fphi_le_two_pow {d : ℕ} (hd : d ≠ 0) : fphi d ≤ 2 ^ d.primeFactors.card := by
  rw [fphi_eq_prod hd, ← prod_const]
  apply prod_le_prod₀
  · intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (0 : ℝ) < p - 1 := by linarith
    positivity
  · intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [div_le_iff₀ (by linarith)]; linarith

lemma inv_fphi_le_prod {d : ℕ} (hd : d ≠ 0) {s : Finset ℕ} (hs : s ⊆ d.primeFactors) :
    1 / fphi d ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) := by
  have hinv : 1 / fphi d = ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [fphi_eq_prod hd, one_div, ← prod_inv_distrib]
    apply prod_congr rfl
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    have : (p : ℝ) ≠ 0 := by linarith
    field_simp
  have hfac : ∀ p ∈ d.primeFactors, 0 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    constructor
    · rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · have : 0 ≤ 1 / (p : ℝ) := by positivity
      linarith
  rw [hinv, ← prod_sdiff hs]
  have h1 : ∏ p ∈ d.primeFactors \ s, (1 - 1 / (p : ℝ)) ≤ 1 :=
    prod_le_one₀ (fun p hp => (hfac p (mem_sdiff.1 hp).1).1)
      (fun p hp => (hfac p (mem_sdiff.1 hp).1).2)
  have h2 : 0 ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) := prod_nonneg (fun p hp => (hfac p (hs hp)).1)
  nlinarith

/-! ## Many admissible `x` -/

/-- The explicit subset of admissible `x` that is counted. -/
lemma avoid_subset_xset {n d : ℕ} (hd : d ≠ 0) :
    let D := n - d
    let A := (20 * n + D) / 20
    let B := (10 * n + D - 1) / 10
    let r₀ := if d % 4 = 1 then 7 else 1
    let s := d.primeFactors.filter (fun p => 5 ≤ p)
    (((Ioc A B).filter (fun x => x % 12 = r₀)).filter (fun x => ∀ p ∈ s, ¬ p ∣ x)) ⊆
      xset n d := by
  intro D A B r₀ s x hx
  simp only [mem_filter, mem_Ioc] at hx
  obtain ⟨⟨⟨hAx, hxB⟩, hr⟩, havoid⟩ := hx
  have hr' : x % 12 = 1 ∨ x % 12 = 7 := by
    simp only [r₀] at hr; split_ifs at hr <;> omega
  have hcop6 : Nat.Coprime x 6 := by
    have h2 : Nat.Coprime x 2 := Nat.coprime_two_right.2 (Nat.odd_iff.2 (by omega))
    have h3 : Nat.Coprime x 3 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega))
    exact Nat.Coprime.mul_right h2 h3
  have hcopd : Nat.Coprime x d := by
    apply Nat.coprime_of_dvd
    intro p hp hpx hpd
    have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p := by have := hp.two_le; omega
    rcases hcases with rfl | rfl | rfl | h5
    · omega
    · omega
    · exact absurd hp (by decide)
    · exact havoid p (mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, hpd, hd⟩, h5⟩) hpx
  simp only [xset, mem_filter, mem_range]
  refine ⟨by omega, by omega, by omega, Nat.Coprime.mul_right hcop6 hcopd, ?_⟩
  intro hdodd
  simp only [r₀] at hr
  split_ifs at hr with h4 <;> omega

/-- Many admissible `x` (the count in Section 8 of the paper). -/
theorem card_xset_ge : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ,
    1 ≤ d → 100 * (n - d) ≥ n → c * n ≤ ((xset n d).card : ℝ) * fphi d := by
  refine ⟨1 / 48000, by norm_num, 10 ^ 18, fun n hn d hd1 hD => ?_⟩
  have hd : d ≠ 0 := by omega
  set D := n - d with hDdef
  set A := (20 * n + D) / 20 with hA
  set B := (10 * n + D - 1) / 10 with hB
  set r₀ := if d % 4 = 1 then 7 else 1 with hr₀
  set s := d.primeFactors.filter (fun p => 5 ≤ p) with hs
  set J := (Ioc A B).filter (fun x => x % 12 = r₀) with hJ
  have hAB : A ≤ B := by omega
  have hr₀12 : r₀ < 12 := by rw [hr₀]; split_ifs <;> norm_num
  have hsP : ∀ p ∈ s, Nat.Prime p ∧ 5 ≤ p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩
  -- inclusion–exclusion lower bound
  have hlow := card_avoid_ge s J (((B : ℝ) - A) / 12) (fun p hp => (hsP p hp).1.pos)
    (fun t ht => card_class_dvd_approx A B r₀ hAB hr₀12 t
      (fun p hp => hsP p (mem_powerset.1 ht hp)))
  have hsub : J.filter (fun x => ∀ p ∈ s, ¬ p ∣ x) ⊆ xset n d := avoid_subset_xset hd
  have hcard : ((J.filter (fun x => ∀ p ∈ s, ¬ p ∣ x)).card : ℝ) ≤ (xset n d).card := by
    exact_mod_cast card_le_card hsub
  -- auxiliary bounds
  have hf := fphi_pos hd
  have hinv := inv_fphi_le_prod hd (filter_subset (fun p => 5 ≤ p) d.primeFactors)
  have hscard : s.card ≤ d.primeFactors.card := card_le_card (filter_subset _ _)
  have h2s : (2 : ℝ) ^ s.card * fphi d ≤ 4 ^ d.primeFactors.card := by
    calc (2 : ℝ) ^ s.card * fphi d ≤ 2 ^ d.primeFactors.card * 2 ^ d.primeFactors.card := by
          gcongr
          · norm_num
          · exact fphi_le_two_pow hd
      _ = 4 ^ d.primeFactors.card := by rw [← mul_pow]; norm_num
  have h4 := four_pow_le_sqrt hd
  have hsqd : Real.sqrt d ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : d ≤ n))
  have hBA : (20 : ℝ) * A + D ≤ 20 * B + 20 := by
    have : 20 * A + D ≤ 20 * B + 20 := by omega
    exact_mod_cast this
  have hDn : (n : ℝ) ≤ 100 * D := by exact_mod_cast hD
  have hprod_ge : ((B : ℝ) - A) / 12 ≤ ((B : ℝ) - A) / 12 * (∏ p ∈ s, (1 - 1 / (p : ℝ))) * fphi d := by
    have hBA0 : (0 : ℝ) ≤ ((B : ℝ) - A) / 12 := by
      have : (A : ℝ) ≤ B := by exact_mod_cast hAB
      linarith
    have h1 : 1 ≤ (∏ p ∈ s, (1 - 1 / (p : ℝ))) * fphi d := by
      rw [div_le_iff₀ hf] at hinv; linarith
    calc ((B : ℝ) - A) / 12 = ((B : ℝ) - A) / 12 * 1 := by ring
      _ ≤ ((B : ℝ) - A) / 12 * ((∏ p ∈ s, (1 - 1 / (p : ℝ))) * fphi d) :=
          mul_le_mul_of_nonneg_left h1 hBA0
      _ = _ := by ring
  -- the large-`n` inequality
  have hnN : (10 : ℝ) ^ 18 ≤ n := by exact_mod_cast hn
  have hsqn : (10 : ℝ) ^ 9 ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    calc ((10 : ℝ) ^ 9) ^ 2 = (10 : ℝ) ^ 18 := by norm_num
      _ ≤ (n : ℝ) := hnN
  have hsqsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
  calc 1 / 48000 * (n : ℝ)
      ≤ ((B : ℝ) - A) / 12 - 4096 * Real.sqrt n := by nlinarith
    _ ≤ ((B : ℝ) - A) / 12 * (∏ p ∈ s, (1 - 1 / (p : ℝ))) * fphi d - 2 ^ s.card * fphi d := by
        linarith
    _ = (((B : ℝ) - A) / 12 * (∏ p ∈ s, (1 - 1 / (p : ℝ))) - 2 ^ s.card) * fphi d := by ring
    _ ≤ ((J.filter (fun x => ∀ p ∈ s, ¬ p ∣ x)).card : ℝ) * fphi d := by gcongr
    _ ≤ ((xset n d).card : ℝ) * fphi d := by gcongr

end HeightTwo

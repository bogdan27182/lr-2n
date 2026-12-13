module

public import HeightTwo.Classification

/-!
# Counting coprime pairs in boxes with congruence conditions
-/

@[expose] public section

namespace HeightTwo

open Finset

/-- Counts in a residue class modulo `m` and divisible by a product of primes
coprime to `m`. -/
lemma card_class_dvd_approx_m (A B m r₀ : ℕ) (hm : 0 < m) (hAB : A ≤ B) (hr₀ : r₀ < m)
    (t : Finset ℕ) (ht : ∀ p ∈ t, Nat.Prime p ∧ Nat.Coprime m p) :
    |((((Ioc A B).filter (fun x => x % m = r₀)).filter
        (fun x => ∀ p ∈ t, p ∣ x)).card : ℝ) -
      (((B : ℝ) - A) / m) / ∏ p ∈ t, (p : ℝ)| ≤ 1 := by
  set M := ∏ p ∈ t, p with hM
  have hM0 : 0 < M := prod_pos (fun p hp => (ht p hp).1.pos)
  have hco : Nat.Coprime m M := Nat.Coprime.prod_right (fun p hp => (ht p hp).2)
  obtain ⟨v, hv1, hv2⟩ := Nat.chineseRemainder hco r₀ 0
  have hset : ((Ioc A B).filter (fun x => x % m = r₀)).filter (fun x => ∀ p ∈ t, p ∣ x) =
      (Ioc A B).filter (fun x => x ≡ v [MOD m * M]) := by
    ext x
    simp only [mem_filter]
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hco]
    have e1 : x % m = r₀ ↔ x ≡ v [MOD m] := by
      constructor
      · intro h; exact (show x ≡ r₀ [MOD m] by
          unfold Nat.ModEq; rw [h, Nat.mod_eq_of_lt hr₀]).trans hv1.symm
      · intro h
        have := h.trans hv1
        unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hr₀]
    have e2 : (∀ p ∈ t, p ∣ x) ↔ x ≡ v [MOD M] := by
      constructor
      · intro h
        have hdvd : M ∣ x := Finset.prod_primes_dvd x (fun p hp => (ht p hp).1.prime) h
        exact ((Nat.modEq_zero_iff_dvd).2 hdvd).trans hv2.symm
      · intro h p hp
        have hdvd : M ∣ x := (Nat.modEq_zero_iff_dvd).1 (h.trans hv2)
        exact dvd_trans (dvd_prod_of_mem _ hp) hdvd
    rw [e1, e2]; tauto
  rw [hset]
  have := card_Ioc_modEq_approx A B v (m * M) hAB (by positivity)
  have hcast : ((m * M : ℕ) : ℝ) = m * ∏ p ∈ t, (p : ℝ) := by rw [hM]; push_cast; ring
  rw [hcast] at this
  rwa [div_div]

lemma inv_fphi_eq_prod {q : ℕ} (hq : q ≠ 0) :
    1 / fphi q = ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
  rw [fphi_eq_prod hq, one_div, ← prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  have : (p : ℝ) ≠ 0 := by linarith
  field_simp

/-- Integers in an interval and a residue class modulo `m` that are coprime to `q`. -/
lemma card_coprime_class_ge (A B m c q : ℕ) (hm : 0 < m) (hAB : A ≤ B) (hc : c < m)
    (hq : q ≠ 0) (hqm : Nat.Coprime q m) :
    ((B : ℝ) - A) / m / fphi q - 2 ^ q.primeFactors.card ≤
      ((((Ioc A B).filter (fun x => x % m = c)).filter (fun x => Nat.Coprime x q)).card : ℝ) := by
  have hprime : ∀ p ∈ q.primeFactors, Nat.Prime p ∧ Nat.Coprime m p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpp, ?_⟩
    have hpq := Nat.dvd_of_mem_primeFactors hp
    exact Nat.Coprime.symm (Nat.Coprime.coprime_dvd_left hpq hqm)
  have hlow := card_avoid_ge q.primeFactors ((Ioc A B).filter (fun x => x % m = c))
    (((B : ℝ) - A) / m) (fun p hp => (hprime p hp).1.pos)
    (fun t ht => card_class_dvd_approx_m A B m c hm hAB hc t
      (fun p hp => hprime p (mem_powerset.1 ht hp)))
  have hset : ((Ioc A B).filter (fun x => x % m = c)).filter (fun x => ∀ p ∈ q.primeFactors, ¬ p ∣ x) =
      ((Ioc A B).filter (fun x => x % m = c)).filter (fun x => Nat.Coprime x q) := by
    apply filter_congr
    intro x _
    constructor
    · intro h
      by_contra hnc
      obtain ⟨p, hp, hpx, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.1 hnc
      exact h p (Nat.mem_primeFactors.2 ⟨hp, hpq, hq⟩) hpx
    · intro h p hp hpx
      have hpq := Nat.dvd_of_mem_primeFactors hp
      have hg : p ∣ Nat.gcd x q := Nat.dvd_gcd hpx hpq
      rw [Nat.Coprime.gcd_eq_one h] at hg
      exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.dvd_one.1 hg)
  rw [hset] at hlow
  rw [← inv_fphi_eq_prod hq] at hlow
  calc ((B : ℝ) - A) / m / fphi q - 2 ^ q.primeFactors.card
      = ((B : ℝ) - A) / m * (1 / fphi q) - 2 ^ q.primeFactors.card := by ring
    _ ≤ _ := hlow

/-- Integers in `(⌊a n⌋, ⌊b n⌋]` in a fixed class modulo `m`. -/
lemma card_box_class_ge {m : ℕ} (hm : 0 < m) {c : ℕ} (hc : c < m) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (n : ℕ) :
    ((b - a) * n - 1) / m - 1 ≤ (((Ioc ⌊a * n⌋₊ ⌊b * n⌋₊).filter (fun x => x % m = c)).card : ℝ) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hAB : ⌊a * (n : ℝ)⌋₊ ≤ ⌊b * (n : ℝ)⌋₊ := Nat.floor_le_floor (by nlinarith)
  have h := card_Ioc_modEq_approx ⌊a * (n : ℝ)⌋₊ ⌊b * (n : ℝ)⌋₊ c m hAB hm
  rw [abs_le] at h
  have hset : (Ioc ⌊a * (n : ℝ)⌋₊ ⌊b * (n : ℝ)⌋₊).filter (fun x => x % m = c) =
      (Ioc ⌊a * (n : ℝ)⌋₊ ⌊b * (n : ℝ)⌋₊).filter (fun x => x ≡ c [MOD m]) := by
    apply filter_congr; intro x _
    unfold Nat.ModEq; rw [Nat.mod_eq_of_lt hc]
  rw [hset]
  have h1 : (⌊a * (n : ℝ)⌋₊ : ℝ) ≤ a * n := Nat.floor_le (by positivity)
  have h2 : b * n - 1 ≤ (⌊b * (n : ℝ)⌋₊ : ℝ) := by have := Nat.sub_one_lt_floor (b * (n : ℝ)); linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h3 : ((b - a) * n - 1) / m ≤ ((⌊b * (n : ℝ)⌋₊ : ℝ) - ⌊a * (n : ℝ)⌋₊) / m := by
    apply div_le_div_of_nonneg_right _ hmr.le; linarith
  linarith [h.1]

lemma coprime_of_mod {q m bq : ℕ} (h : q % m = bq) (hbm : Nat.Coprime bq m) : Nat.Coprime q m := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm, Nat.gcd_rec, h]; exact hbm

set_option maxHeartbeats 8000000 in
/-- **Many coprime pairs in a box with congruence conditions.** -/
theorem pair_count {m : ℕ} (hm : 0 < m) {bq c : ℕ} (hbq : bq < m) (hbm : Nat.Coprime bq m)
    (hc : c < m) {y₁ y₂ z₁ z₂ : ℝ} (hy₁ : 0 < y₁) (hy : y₁ < y₂) (hz₁ : 0 ≤ z₁) (hz : z₁ < z₂) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      c₀ * (n : ℝ) ^ 2 ≤ ∑ q ∈ (Ioc ⌊y₁ * n⌋₊ ⌊y₂ * n⌋₊).filter (fun x => x % m = bq),
        ((((Ioc ⌊z₁ * n⌋₊ ⌊z₂ * n⌋₊).filter (fun x => x % m = c)).filter
          (fun x => Nat.Coprime x q)).card : ℝ) := by
  obtain ⟨C₁, hC₁, hfp⟩ := card_fphi_ge_le
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hyd : 0 < y₂ - y₁ := by linarith
  have hzd : 0 < z₂ - z₁ := by linarith
  have hy2 : 0 < y₂ := by linarith
  set T : ℝ := Real.sqrt (4 * C₁ * (y₂ + 1) * m / (y₂ - y₁)) + 1 with hT
  have hT1 : 1 ≤ T := by have := Real.sqrt_nonneg (4 * C₁ * (y₂ + 1) * m / (y₂ - y₁)); linarith
  have hT0 : 0 < T := by linarith
  have hT2 : 4 * C₁ * (y₂ + 1) * m / (y₂ - y₁) ≤ T ^ 2 := by
    have h := Real.sq_sqrt (show 0 ≤ 4 * C₁ * (y₂ + 1) * m / (y₂ - y₁) by
      apply div_nonneg (by have : 0 < y₂ + 1 := by linarith
                           positivity) (by linarith))
    nlinarith [Real.sqrt_nonneg (4 * C₁ * (y₂ + 1) * m / (y₂ - y₁))]
  have hCT : C₁ * (y₂ + 1) / T ^ 2 ≤ (y₂ - y₁) / (4 * m) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (by linarith)] at hT2
    nlinarith
  set c₀ : ℝ := (y₂ - y₁) * (z₂ - z₁) / (16 * m ^ 2 * T) with hc₀
  have hc₀0 : 0 < c₀ := by rw [hc₀]; apply div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  set K : ℝ := 8192 * (y₂ + 1) with hK
  have hK0 : 0 < K := by rw [hK]; linarith
  -- lower-order terms
  obtain ⟨N₁, hN₁⟩ := lower_order_absorb (a := (y₂ - y₁) / (m ^ 2 * T) + 2 * (z₂ - z₁) / (m * T))
    (b := K * (y₂ - y₁) / m) (β := 11 * c₀)
    (by have h1 : 0 ≤ (y₂ - y₁) / (m ^ 2 * T) := div_nonneg hyd.le (by positivity)
        have h2 : 0 ≤ 2 * (z₂ - z₁) / (m * T) := div_nonneg (by linarith) (by positivity)
        linarith)
    (div_nonneg (mul_nonneg hK0.le hyd.le) hmr.le) (by linarith)
  obtain ⟨N₂, hN₂⟩ := lower_order_absorb (a := 1) (b := K * m * T) (by norm_num)
    (mul_nonneg (mul_nonneg hK0.le hmr.le) hT0.le)
    (show 0 < z₂ - z₁ by linarith)
  refine ⟨c₀, hc₀0, max (max N₁ N₂) 1, fun n hn => ?_⟩
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set Qb := (Ioc ⌊y₁ * n⌋₊ ⌊y₂ * n⌋₊).filter (fun x => x % m = bq) with hQb
  set Hb := (Ioc ⌊z₁ * n⌋₊ ⌊z₂ * n⌋₊).filter (fun x => x % m = c) with hHb
  set D : ℝ := ((z₂ - z₁) * n - 1) / (m * T) - K * Real.sqrt n with hD
  -- `D ≥ 0`
  have hD0 : 0 ≤ D := by
    have h := hN₂ n hnN₂
    have hsq := Real.sqrt_nonneg (n : ℝ)
    have h1 : 1 + K * m * T * Real.sqrt n ≤ (z₂ - z₁) * n := by
      have : (1 + K * m * T * Real.sqrt n) * n ≤ ((z₂ - z₁) * n) * n := by nlinarith
      exact le_of_mul_le_mul_right this hn0
    rw [hD, sub_nonneg, le_div_iff₀ (by positivity)]
    nlinarith
  -- each good denominator has at least `D` partners
  have hper : ∀ q ∈ Qb, fphi q < T → D ≤ ((Hb.filter (fun x => Nat.Coprime x q)).card : ℝ) := by
    intro q hq hqT
    obtain ⟨hqI, hqm⟩ := mem_filter.1 hq
    have hq0 : q ≠ 0 := by have := (mem_Ioc.1 hqI).1; omega
    have hqle : (q : ℝ) ≤ y₂ * n := by
      have := (mem_Ioc.1 hqI).2
      have h1 := Nat.floor_le (show 0 ≤ y₂ * (n : ℝ) from mul_nonneg hy2.le hn0.le)
      have : (q : ℝ) ≤ ⌊y₂ * (n : ℝ)⌋₊ := by exact_mod_cast this
      linarith
    have hAB : ⌊z₁ * (n : ℝ)⌋₊ ≤ ⌊z₂ * (n : ℝ)⌋₊ := Nat.floor_le_floor (by nlinarith)
    have hcnt := card_coprime_class_ge ⌊z₁ * (n : ℝ)⌋₊ ⌊z₂ * (n : ℝ)⌋₊ m c q hm hAB hc hq0
      (coprime_of_mod hqm hbm)
    have hlen : (z₂ - z₁) * n - 1 ≤ ((⌊z₂ * (n : ℝ)⌋₊ : ℝ) - ⌊z₁ * (n : ℝ)⌋₊) := by
      have h1 : (⌊z₁ * (n : ℝ)⌋₊ : ℝ) ≤ z₁ * n := Nat.floor_le (by positivity)
      have h2 := Nat.sub_one_lt_floor (z₂ * (n : ℝ))
      linarith
    have hfpos := fphi_pos hq0
    have hω : (2 : ℝ) ^ q.primeFactors.card ≤ K * Real.sqrt n := by
      have h4 := four_pow_le_sqrt hq0
      have h2 : (2 : ℝ) ^ q.primeFactors.card ≤ 4 ^ q.primeFactors.card :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have hsq : Real.sqrt q ≤ Real.sqrt (y₂ * n) := Real.sqrt_le_sqrt hqle
      have hsq2 : Real.sqrt (y₂ * (n : ℝ)) ≤ (y₂ + 1) * Real.sqrt n := by
        rw [Real.sqrt_mul (by linarith)]
        have : Real.sqrt y₂ ≤ y₂ + 1 := by
          rw [Real.sqrt_le_left (by linarith)]; nlinarith
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      rw [hK]; nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have hnum : 0 ≤ (z₂ - z₁) * n - 1 := by
      have h := hD0; rw [hD] at h
      have h1 : 0 ≤ ((z₂ - z₁) * n - 1) / (m * T) := by
        have := mul_nonneg hK0.le (Real.sqrt_nonneg (n : ℝ)); linarith
      by_contra hneg; push Not at hneg
      have : ((z₂ - z₁) * n - 1) / (m * T) < 0 := div_neg_of_neg_of_pos hneg (by positivity)
      linarith
    calc D ≤ ((z₂ - z₁) * n - 1) / m / fphi q - 2 ^ q.primeFactors.card := by
          rw [hD]
          have : ((z₂ - z₁) * n - 1) / (m * T) ≤ ((z₂ - z₁) * n - 1) / m / fphi q := by
            rw [div_div]
            apply div_le_div_of_nonneg_left hnum (by positivity)
            exact mul_le_mul_of_nonneg_left hqT.le hmr.le
          linarith
      _ ≤ ((⌊z₂ * (n : ℝ)⌋₊ : ℝ) - ⌊z₁ * (n : ℝ)⌋₊) / m / fphi q - 2 ^ q.primeFactors.card := by
          gcongr
      _ ≤ _ := hcnt
  -- many good denominators
  set Good := Qb.filter (fun q => fphi q < T) with hGood
  have hGood : (3 / 4 * (y₂ - y₁) * n / m - 1 / m - 1 : ℝ) ≤ (Good.card : ℝ) := by
    have hQ := card_box_class_ge hm hbq (le_of_lt hy₁) hy n
    have hbadsub : Qb.filter (fun q => ¬ fphi q < T) ⊆
        (Icc 1 ⌊y₂ * (n : ℝ)⌋₊).filter (fun q => T ≤ fphi q) := by
      intro q hq
      obtain ⟨hqQ, hqT⟩ := mem_filter.1 hq
      obtain ⟨hqI, -⟩ := mem_filter.1 hqQ
      push Not at hqT
      exact mem_filter.2 ⟨mem_Icc.2 ⟨by have := (mem_Ioc.1 hqI).1; omega, (mem_Ioc.1 hqI).2⟩, hqT⟩
    have hbad : ((Qb.filter (fun q => ¬ fphi q < T)).card : ℝ) ≤ (y₂ - y₁) * n / (4 * m) := by
      have h1 := hfp ⌊y₂ * (n : ℝ)⌋₊ T hT0
      have h2 : ((Qb.filter (fun q => ¬ fphi q < T)).card : ℝ) * T ^ 2 ≤ C₁ * ⌊y₂ * (n : ℝ)⌋₊ :=
        le_trans (by gcongr) h1
      have h3 : (⌊y₂ * (n : ℝ)⌋₊ : ℝ) ≤ (y₂ + 1) * n := by
        have := Nat.floor_le (show 0 ≤ y₂ * (n : ℝ) from mul_nonneg hy2.le hn0.le); nlinarith
      have h4 : ((Qb.filter (fun q => ¬ fphi q < T)).card : ℝ) ≤ C₁ * (y₂ + 1) * n / T ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      calc _ ≤ C₁ * (y₂ + 1) * n / T ^ 2 := h4
        _ = C₁ * (y₂ + 1) / T ^ 2 * n := by ring
        _ ≤ (y₂ - y₁) / (4 * m) * n := by gcongr
        _ = (y₂ - y₁) * n / (4 * m) := by ring
    have hsplit := card_filter_add_card_filter_not (s := Qb) (p := fun q => fphi q < T)
    have : (Qb.card : ℝ) = Good.card + (Qb.filter (fun q => ¬ fphi q < T)).card := by
      exact_mod_cast hsplit.symm
    have e : ((y₂ - y₁) * n - 1) / m - 1 - (y₂ - y₁) * n / (4 * m) =
        3 / 4 * (y₂ - y₁) * n / m - 1 / m - 1 := by field_simp; ring
    linarith
  -- assemble
  have hsum : (Good.card : ℝ) * D ≤ ∑ q ∈ Qb, ((Hb.filter (fun x => Nat.Coprime x q)).card : ℝ) := by
    calc (Good.card : ℝ) * D = ∑ _q ∈ Good, D := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ Good, ((Hb.filter (fun x => Nat.Coprime x q)).card : ℝ) :=
          sum_le_sum (fun q hq => hper q (mem_filter.1 hq).1 (mem_filter.1 hq).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have hG0D : (3 / 4 * (y₂ - y₁) * n / m - 1 / m - 1) * D ≤ (Good.card : ℝ) * D :=
    mul_le_mul_of_nonneg_right hGood hD0
  have habs := hN₁ n hnN₁
  have hexpand : (3 / 4 * (y₂ - y₁) * n / m - 1 / m - 1) * D ≥
      12 * c₀ * (n : ℝ) ^ 2 - (((y₂ - y₁) / (m ^ 2 * T) + 2 * (z₂ - z₁) / (m * T)) * n +
        K * (y₂ - y₁) / m * n * Real.sqrt n) := by
    rw [hD, hc₀]
    have hsq := Real.sqrt_nonneg (n : ℝ)
    have e1 : (3 / 4 * (y₂ - y₁) * n / m - 1 / m - 1) * (((z₂ - z₁) * n - 1) / (m * T) - K * Real.sqrt n) =
        12 * ((y₂ - y₁) * (z₂ - z₁) / (16 * m ^ 2 * T)) * (n : ℝ) ^ 2
        - 3 / 4 * (y₂ - y₁) * n / (m ^ 2 * T)
        - 3 / 4 * (y₂ - y₁) / m * K * n * Real.sqrt n
        - (1 / m + 1) * ((z₂ - z₁) * n - 1) / (m * T)
        + (1 / m + 1) * K * Real.sqrt n := by
      field_simp; ring
    rw [e1]
    have t1 : 3 / 4 * (y₂ - y₁) * n / (m ^ 2 * T) ≤ (y₂ - y₁) / (m ^ 2 * T) * n := by
      have hpos : 0 ≤ (y₂ - y₁) / (m ^ 2 * T) * n :=
        mul_nonneg (div_nonneg hyd.le (by positivity)) hn0.le
      have e : 3 / 4 * (y₂ - y₁) * n / (m ^ 2 * T) = 3 / 4 * ((y₂ - y₁) / (m ^ 2 * T) * n) := by ring
      rw [e]; linarith
    have t2 : (1 / m + 1) * ((z₂ - z₁) * n - 1) / (m * T) ≤ 2 * (z₂ - z₁) / (m * T) * n := by
      have hX : 0 ≤ (z₂ - z₁) * n := mul_nonneg hzd.le hn0.le
      have h1m : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hmr]; exact hm1
      have h1m0 : 0 ≤ 1 / (m : ℝ) := by positivity
      have key : (1 / m + 1) * ((z₂ - z₁) * n - 1) ≤ 2 * ((z₂ - z₁) * n) := by
        by_cases hX1 : 1 ≤ (z₂ - z₁) * n
        · have := mul_le_mul_of_nonneg_right (show 1 / (m : ℝ) + 1 ≤ 2 by linarith)
            (show 0 ≤ (z₂ - z₁) * n - 1 by linarith)
          linarith
        · push Not at hX1
          have : (1 / m + 1) * ((z₂ - z₁) * n - 1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          linarith
      have e1 : (1 / m + 1) * ((z₂ - z₁) * n - 1) / (m * T) = ((1 / m + 1) * ((z₂ - z₁) * n - 1)) / (m * T) := rfl
      have e2 : 2 * (z₂ - z₁) / (m * T) * n = (2 * ((z₂ - z₁) * n)) / (m * T) := by ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right key (by positivity)
    have t3 : 3 / 4 * (y₂ - y₁) / m * K * n * Real.sqrt n ≤ K * (y₂ - y₁) / m * n * Real.sqrt n := by
      have : 0 ≤ K * (y₂ - y₁) / m * n * Real.sqrt n :=
        mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hK0.le hyd.le) hmr.le) hn0.le)
          (Real.sqrt_nonneg _)
      have e : 3 / 4 * (y₂ - y₁) / m * K * n * Real.sqrt n = 3 / 4 * (K * (y₂ - y₁) / m * n * Real.sqrt n) := by
        ring
      linarith
    have t4 : 0 ≤ (1 / m + 1) * K * Real.sqrt n :=
      mul_nonneg (mul_nonneg (by positivity) hK0.le) (Real.sqrt_nonneg _)
    linarith
  calc c₀ * (n : ℝ) ^ 2 ≤ 12 * c₀ * (n : ℝ) ^ 2 - (((y₂ - y₁) / (m ^ 2 * T) + 2 * (z₂ - z₁) / (m * T)) * n +
        K * (y₂ - y₁) / m * n * Real.sqrt n) := by linarith [habs]
    _ ≤ (3 / 4 * (y₂ - y₁) * n / m - 1 / m - 1) * D := hexpand
    _ ≤ (Good.card : ℝ) * D := hG0D
    _ ≤ _ := hsum

end HeightTwo

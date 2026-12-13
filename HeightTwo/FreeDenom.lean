module

public import HeightTwo.Centres

/-!
# Proposition 3.1: free denominators just below twice the population

Step 2: occupied low doubles.
-/

@[expose] public section

namespace HeightTwo

open Finset

lemma dnear_ge_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : x ≤ dnear x := by
  unfold dnear
  rcases le_or_gt (round x) 0 with hk | hk
  · have : ((round x : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hk
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (1 : ℝ) ≤ ((round x : ℤ) : ℝ) := by exact_mod_cast hk
    rw [abs_of_nonpos (by linarith)]; linarith

/-- The multiples of `12` between `τn/4` and `τn/2`. -/
noncomputable def lowQ (τ : ℝ) (n : ℕ) : Finset ℕ :=
  (Ioc ⌈τ * n / 4⌉₊ ⌊τ * n / 2⌋₊).filter (fun x => x ≡ 0 [MOD 12])

/-- The occupied low doubles. -/
noncomputable def lowH (τ : ℝ) (n : ℕ) (V : Finset ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun h => 6 ∣ h ∧ τ * n / 8 ≤ h ∧ (h : ℝ) ≤ τ * n / 2 ∧ 2 * h ∈ V)

lemma mem_lowQ {τ : ℝ} {n x : ℕ} (hx : x ∈ lowQ τ n) (hτ : 0 ≤ τ) :
    τ * n / 4 ≤ x ∧ (x : ℝ) ≤ τ * n / 2 ∧ 12 ∣ x := by
  simp only [lowQ, mem_filter, mem_Ioc] at hx
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  refine ⟨?_, ?_, (Nat.modEq_zero_iff_dvd).1 h3⟩
  · have := Nat.le_ceil (τ * n / 4)
    have : ((⌈τ * n / 4⌉₊ : ℕ) : ℝ) < x := by exact_mod_cast h1
    linarith
  · have := Nat.floor_le (show 0 ≤ τ * n / 2 by positivity)
    have : (x : ℝ) ≤ ((⌊τ * n / 2⌋₊ : ℕ) : ℝ) := by exact_mod_cast h2
    linarith

/-- At a low multiple of `12` with neither it nor its double occupied, every
reduced numerator gives a good grid point. -/
lemma good_low_grid {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 5) {n : ℕ}
    (hn : 32 / (5 * τ) ≤ n) {V : Finset ℕ} (hV : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * n)
    {q : ℕ} (hq : q ∈ lowQ τ n) (hqV : q ∉ V) (h2qV : 2 * q ∉ V)
    {ℓ : ℕ} (hco : Nat.Coprime ℓ q) :
    ∀ v ∈ V, (1 + 1 / 5) / n ≤ dnear ((v : ℝ) * ((ℓ : ℝ) / q + (2 / 5) / (n * q))) := by
  obtain ⟨hq1, hq2, hq12⟩ := mem_lowQ hq hτ0.le
  have hnr : (0 : ℝ) < n := by
    have : (0 : ℝ) < 32 / (5 * τ) := by positivity
    linarith
  have hqr : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq1
  have hq0 : 0 < q := by exact_mod_cast hqr
  intro v hv
  obtain ⟨hv1, hv2⟩ := hV v hv
  have hvr : (v : ℝ) ≤ 2 * n := by exact_mod_cast hv2
  by_cases hdvd : q ∣ v
  · obtain ⟨j, rfl⟩ := hdvd
    have hj3 : 3 ≤ j := by
      rcases j with _ | _ | _ | j
      · simp at hv1
      · exact absurd (by simpa using hv) hqV
      · exact absurd (by simpa [mul_comm] using hv) h2qV
      · omega
    have hjr : (3 : ℝ) ≤ j := by exact_mod_cast hj3
    have hjle : (j : ℝ) * (τ * n / 4) ≤ 2 * n := by
      have : (q : ℝ) * j ≤ 2 * n := by exact_mod_cast hv2
      nlinarith
    have hval : ((q * j : ℕ) : ℝ) * ((ℓ : ℝ) / q + (2 / 5) / (n * q)) =
        ((ℓ * j : ℕ) : ℤ) + 2 * j / (5 * n) := by
      push_cast; field_simp
    rw [hval, add_comm ((((ℓ * j : ℕ) : ℤ)) : ℝ), dnear_add_int]
    have hsmall : 2 * (j : ℝ) / (5 * n) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hj8 : (j : ℝ) ≤ 8 / τ := by
        rw [le_div_iff₀ hτ0]; nlinarith
      have h32 : 32 / τ ≤ 5 * (n : ℝ) := by
        have : 32 / τ = 32 / (5 * τ) * 5 := by field_simp
        rw [this]; linarith
      have : 4 * (j : ℝ) ≤ 32 / τ := by
        have : 4 * (8 / τ) = 32 / τ := by ring
        linarith
      linarith
    have := dnear_ge_self (show 0 ≤ 2 * (j : ℝ) / (5 * n) by positivity) hsmall
    calc (1 + 1 / 5) / (n : ℝ) = 2 * 3 / (5 * n) := by field_simp; ring
      _ ≤ 2 * (j : ℝ) / (5 * n) := by gcongr
      _ ≤ _ := this
  · -- `v ℓ` is not a multiple of `q`
    have hndvd : ¬ (q : ℤ) ∣ ((v * ℓ : ℕ) : ℤ) := by
      intro h
      have h' : q ∣ v * ℓ := by exact_mod_cast h
      exact hdvd ((Nat.Coprime.symm hco).dvd_of_dvd_mul_right h')
    have hfar := dnear_div_ge ((v * ℓ : ℕ) : ℝ) hqr 1
      (fun k => by have := one_le_abs_sub_of_not_dvd hndvd k; exact_mod_cast this)
    have hshift : |(v : ℝ) * ((ℓ : ℝ) / q + (2 / 5) / (n * q)) - ((v * ℓ : ℕ) : ℝ) / q| ≤
        (4 / 5) / q := by
      have : (v : ℝ) * ((ℓ : ℝ) / q + (2 / 5) / (n * q)) - ((v * ℓ : ℕ) : ℝ) / q =
          (v : ℝ) * (2 / 5) / (n * q) := by push_cast; field_simp; ring
      rw [this, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hqr]
      nlinarith
    have hlip := dnear_le_add (((v * ℓ : ℕ) : ℝ) / q)
      ((v : ℝ) * ((ℓ : ℝ) / q + (2 / 5) / (n * q)))
    rw [abs_sub_comm] at hlip
    have hq5 : (1 + 1 / 5) / (n : ℝ) ≤ 1 / q - (4 / 5) / q := by
      have : 1 / (q : ℝ) - (4 / 5) / q = 1 / (5 * q) := by field_simp; ring
      rw [this, div_le_div_iff₀ hnr (by positivity)]
      nlinarith
    linarith

/-- **Step 2 of Proposition 3.1.** If the strict measure is small, many low
multiples of `6` have their double in `V`. -/
theorem low_doubles {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 5) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ V : Finset ℕ,
      (∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * n) → strictMeasure n V < κ →
      τ * n / 200 ≤ ((lowH τ n V).card : ℝ) := by
  obtain ⟨κ, hκ, N₁, hwrap⟩ := measure_of_dense_denominators (C := 2) (a := τ / 4) (b := τ / 2)
    (B := 8 / (5 * τ)) (γ := 1 / 5) (β := τ / 1000) (by norm_num) (by positivity)
    (by linarith) (by positivity) (by norm_num) (by positivity)
  refine ⟨κ, hκ, max N₁ ⌈200 / τ⌉₊, fun n hn V hV hmeas => ?_⟩
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn200 : 200 / τ ≤ n := by
    have := Nat.le_ceil (200 / τ)
    have : ((⌈200 / τ⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    linarith
  have hnτ : 200 ≤ τ * n := by rw [div_le_iff₀ hτ0] at hn200; linarith
  have hnr : (0 : ℝ) < n := by nlinarith
  have hn32 : 32 / (5 * τ) ≤ n := by
    have : 32 / (5 * τ) ≤ 200 / τ := by
      rw [div_le_div_iff₀ (by positivity) hτ0]; nlinarith
    linarith
  -- few low multiples have both labels absent
  set Bad := (lowQ τ n).filter (fun q => q ∉ V ∧ 2 * q ∉ V) with hBad
  have hBadcard : (Bad.card : ℝ) < τ / 1000 * n := by
    by_contra hc
    push Not at hc
    have := hwrap n hnN₁ V (fun v hv => by
        have := (hV v hv).2; exact_mod_cast this)
      Bad (fun q hq => by
        obtain ⟨h1, h2, -⟩ := mem_lowQ (mem_filter.1 hq).1 hτ0.le
        exact ⟨by linarith, by linarith⟩)
      hc
      (fun q hq ℓ hℓ1 hℓq hco => by
        obtain ⟨hqQ, hqV, h2qV⟩ := mem_filter.1 hq
        obtain ⟨h1, h2, -⟩ := mem_lowQ hqQ hτ0.le
        have hqr : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) h1
        refine ⟨(2 / 5) / (n * q), ?_, good_low_grid hτ0 hτ hn32 hV hqQ hqV h2qV hco⟩
        rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        have hk : 8 / (5 * τ) * (τ * n / 4) = 2 / 5 * n := by field_simp; ring
        have hk2 : 8 / (5 * τ) * (τ * n / 4) ≤ 8 / (5 * τ) * q := by gcongr
        calc 2 / 5 * (n : ℝ) ^ 2 = (2 / 5 * n) * n := by ring
          _ ≤ (8 / (5 * τ) * q) * n :=
              mul_le_mul_of_nonneg_right (by linarith) hnr.le
          _ = 8 / (5 * τ) * (n * q) := by ring)
    linarith
  -- many low multiples in total
  set A₀ := ⌈τ * n / 4⌉₊
  set B₀ := ⌊τ * n / 2⌋₊
  have hA₀ : (A₀ : ℝ) ≤ τ * n / 4 + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ τ * n / 4 by positivity); linarith
  have hB₀ : τ * n / 2 - 1 ≤ (B₀ : ℝ) := by
    have := Nat.sub_one_lt_floor (τ * n / 2); linarith
  have hAB : A₀ ≤ B₀ := by
    have : (A₀ : ℝ) ≤ B₀ := by linarith
    exact_mod_cast this
  have hQcard : τ * n / 48 - 7 / 6 ≤ ((lowQ τ n).card : ℝ) := by
    have := card_Ioc_modEq_approx A₀ B₀ 0 12 hAB (by norm_num)
    rw [abs_le] at this
    have hc : ((lowQ τ n).card : ℝ) =
        (((Ioc A₀ B₀).filter (fun x => x ≡ 0 [MOD 12])).card : ℝ) := rfl
    push_cast at this
    linarith [this.1]
  -- the good low multiples inject into two copies of `lowH`
  set Good := (lowQ τ n).filter (fun q => ¬ (q ∉ V ∧ 2 * q ∉ V)) with hGood
  have hsplit := card_filter_add_card_filter_not (s := lowQ τ n) (p := fun q => q ∉ V ∧ 2 * q ∉ V)
  have hGoodsub : Good ⊆ lowH τ n V ∪ (lowH τ n V).image (fun h => 2 * h) := by
    intro q hq
    obtain ⟨hqQ, hqV⟩ := mem_filter.1 hq
    obtain ⟨h1, h2, h12⟩ := mem_lowQ hqQ hτ0.le
    have hqr : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) h1
    have hqn : (q : ℝ) ≤ n := by nlinarith
    have hq1 : 1 ≤ q := by exact_mod_cast (show (1 : ℝ) ≤ q by
      have : (1 : ℝ) ≤ τ * n / 4 := by linarith
      linarith)
    have hqn' : q ≤ n := by exact_mod_cast hqn
    by_cases h2q : 2 * q ∈ V
    · refine mem_union_left _ (mem_filter.2 ⟨mem_Icc.2 ⟨hq1, hqn'⟩, ?_, ?_, h2, h2q⟩)
      · exact dvd_trans ⟨2, rfl⟩ h12
      · linarith
    · have hqV' : q ∈ V := by
        by_contra hc; exact hqV ⟨hc, h2q⟩
      obtain ⟨k, rfl⟩ := h12
      refine mem_union_right _ (mem_image.2 ⟨6 * k, mem_filter.2 ⟨mem_Icc.2 ⟨?_, ?_⟩,
        dvd_mul_right _ _, ?_, ?_, by rw [show 2 * (6 * k) = 12 * k by ring]; exact hqV'⟩, by ring⟩)
      · have : 1 ≤ 12 * k := hq1; omega
      · omega
      · push_cast at h1 ⊢; linarith
      · push_cast at h2 ⊢; linarith
  have hGoodcard : (Good.card : ℝ) ≤ 2 * (lowH τ n V).card := by
    have := card_le_card hGoodsub
    have h2 := card_union_le (lowH τ n V) ((lowH τ n V).image (fun h => 2 * h))
    have h3 : ((lowH τ n V).image (fun h => 2 * h)).card ≤ (lowH τ n V).card := card_image_le
    have : Good.card ≤ 2 * (lowH τ n V).card := by omega
    exact_mod_cast this
  have hcardR : ((lowQ τ n).card : ℝ) = Bad.card + Good.card := by exact_mod_cast hsplit.symm
  nlinarith

end HeightTwo

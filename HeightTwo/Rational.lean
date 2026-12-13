module

public import HeightTwo.RoughClass

/-!
# The vanishing lemma at rational frequencies with large totient (absolute modulus)

If `θ = a/k + φ` with `gcd(a, k) = 1`, `φ(k) > 1/η` (`η` the constant of Proposition 3.1)
and `|φ| ≤ X/n`, then `|Σ_{v ∈ V} e(vθ)| ≤ ε n` for sets of small strict measure.
-/

@[expose] public section

namespace HeightTwo

open Finset

/-- The constant of Proposition 3.1, capped at `1`. -/
noncomputable def etaFree : ℝ := min (Classical.choose prop31) 1

lemma etaFree_pos : 0 < etaFree := lt_min (Classical.choose_spec prop31).1 one_pos

lemma etaFree_le_one : etaFree ≤ 1 := min_le_right _ _

lemma etaFree_spec : ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 100 →
    ∃ P₀ : ℕ, ∀ P : ℕ, P₀ ≤ P → ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ V : Finset ℕ, (∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * n) → V.card = n - 1 →
      strictMeasure n V < κ →
      etaFree * rho P * (47 * τ / 16) * n ≤ ((Miss τ P n V).card : ℝ) := by
  intro τ hτ0 hτ
  obtain ⟨P₀, hP₀⟩ := (Classical.choose_spec prop31).2 τ hτ0 hτ
  refine ⟨P₀, fun P hP => ?_⟩
  obtain ⟨κ, hκ, N, hN⟩ := hP₀ P hP
  refine ⟨κ, hκ, N, fun n hn V hV hc hm => le_trans ?_ (hN n hn V hV hc hm)⟩
  have h := min_le_left (Classical.choose prop31) 1
  have : 0 ≤ rho P * (47 * τ / 16) * n := by
    have := (rho_pos P).le; positivity
  unfold etaFree; nlinarith

lemma dnear_sub_le (x y : ℝ) : dnear (x - y) ≤ dnear x + dnear y := by
  have h := dnear_le (x - y) (round x - round y)
  unfold dnear at *
  push_cast at h
  calc |x - y - (round (x - y) : ℝ)| ≤ |x - y - ((round x : ℝ) - round y)| := h
    _ = |(x - round x) - (y - round y)| := by ring_nf
    _ ≤ |x - round x| + |y - round y| := abs_sub _ _

lemma norm_eC_sub_le (x y : ℝ) : ‖eC x - eC y‖ ≤ 2 * Real.pi * |x - y| := by
  have e : eC x - eC y = eC y * (eC (x - y) - 1) := by
    rw [mul_sub, ← eC_add, mul_one]; congr 1; ring_nf
  rw [e, norm_mul, norm_eC, one_mul]
  unfold eC
  refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

lemma dnear_frac_ge {k : ℕ} (hk : 0 < k) {w : ℤ} (hw : ¬ (k : ℤ) ∣ w) :
    1 / (k : ℝ) ≤ dnear ((w : ℝ) / k) :=
  dnear_div_ge (w : ℝ) (by exact_mod_cast hk) 1 (fun j => one_le_abs_sub_of_not_dvd hw j)

/-- **At most one bad class.** The points `q a / k` (mod `1`) for `q` in different classes
modulo `k` are `1/k` apart, so at most one class comes within `1/(2k)` of `y₀`. -/
lemma one_bad_class {k a : ℕ} (hk : 0 < k) (ha : Nat.Coprime a k) (y₀ : ℝ) :
    ∃ u₀ : ℕ, ∀ q : ℕ, q % k ≠ u₀ → 1 / (2 * k) ≤ dnear ((q : ℝ) * a / k - y₀) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hred : ∀ q : ℕ, dnear ((q : ℝ) * a / k - y₀) = dnear (((q % k : ℕ) : ℝ) * a / k - y₀) := by
    intro q
    have hq := Nat.mod_add_div q k
    have e : (q : ℝ) * a / k - y₀ = (((q % k : ℕ) : ℝ) * a / k - y₀) + (((q / k) * a : ℕ) : ℤ) := by
      have : (q : ℝ) = ((q % k : ℕ) : ℝ) + k * ((q / k : ℕ) : ℝ) := by exact_mod_cast hq.symm
      rw [Int.cast_natCast, Nat.cast_mul, this]; field_simp; ring
    rw [e, dnear_add_int]
  by_cases h : ∃ u, u < k ∧ dnear ((u : ℝ) * a / k - y₀) < 1 / (2 * k)
  · obtain ⟨u₀, hu₀k, hu₀⟩ := h
    refine ⟨u₀, fun q hq => ?_⟩
    by_contra hc
    push Not at hc
    rw [hred] at hc
    have huk : q % k < k := Nat.mod_lt _ hk
    generalize hu : q % k = u at hc huk hq
    have hsum := dnear_sub_le ((u : ℝ) * a / k - y₀) ((u₀ : ℝ) * a / k - y₀)
    have he : ((u : ℝ) * a / k - y₀) - ((u₀ : ℝ) * a / k - y₀) =
        ((((u : ℕ) : ℤ) - u₀) * a : ℤ) / k := by push_cast; ring
    have hndvd : ¬ (k : ℤ) ∣ (((u : ℕ) : ℤ) - u₀) * a := by
      intro hd
      have hcop : IsCoprime (k : ℤ) (a : ℤ) := Nat.isCoprime_iff_coprime.mpr ha.symm
      obtain ⟨c, hc'⟩ := hcop.dvd_of_dvd_mul_right hd
      have h1 : (((u : ℕ) : ℤ) - u₀) < k := by omega
      have h2 : -(k : ℤ) < (((u : ℕ) : ℤ) - u₀) := by omega
      have hc0 : c = 0 := by
        rcases lt_trichotomy c 0 with h3 | h3 | h3
        · have : (k : ℤ) * c ≤ -k := by nlinarith
          omega
        · exact h3
        · have : (k : ℤ) ≤ k * c := by nlinarith
          omega
      rw [hc0, mul_zero] at hc'
      exact hq (by omega)
    have hge := dnear_frac_ge hk hndvd
    rw [← he] at hge
    have : 1 / (2 * (k : ℝ)) + 1 / (2 * k) = 1 / k := by field_simp; ring
    linarith
  · push Not at h
    exact ⟨k, fun q _ => by rw [hred]; exact h _ (Nat.mod_lt _ hk)⟩

set_option maxHeartbeats 8000000 in
/-- **The vanishing lemma (absolute modulus).** For every `ε > 0`, threshold `X > 0` and
denominator bound `K`, there are `κ > 0` and `N` such that for `n ≥ N` and every set `V` of
`n - 1` speeds in `[1, 2n]` with strict measure `< κ`: if `θ = a/k + φ` with `k ≤ K`,
`gcd(a, k) = 1`, `φ(k) > 1/η` and `|φ| ≤ X/n`, then `|Σ_{v ∈ V} e(vθ)| ≤ ε n`. -/
theorem rational_small : ∀ ε : ℝ, 0 < ε → ∀ X : ℝ, 0 < X → ∀ K : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ V : Finset ℕ, (∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * n) → V.card = n - 1 →
      strictMeasure n V < κ → ∀ θ : ℝ, ∀ k a : ℕ, k ≤ K → 1 / etaFree < Nat.totient k →
        Nat.Coprime a k → |θ - a / k| ≤ X / n → ‖∑ v ∈ V, eC ((v : ℝ) * θ)‖ ≤ ε * n := by
  intro ε hε X hX K
  have hη0 := etaFree_pos
  have hη1 := etaFree_le_one
  set g : ℝ := etaFree - 1 / ((⌊1 / etaFree⌋₊ : ℝ) + 1) with hgdef
  have hg : 0 < g := by
    have h1 := Nat.lt_floor_add_one (1 / etaFree)
    have h2 : 1 / ((⌊1 / etaFree⌋₊ : ℝ) + 1) < etaFree := by
      rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hη0] at h1; nlinarith
    linarith
  set K₁ : ℕ := max K 1 with hK₁def
  have hK₁ : 1 ≤ K₁ := le_max_right _ _
  have hK₁r : (1 : ℝ) ≤ K₁ := by exact_mod_cast hK₁
  set c₀ : ℝ := ε * g / (32 * K₁) with hc₀def
  have hc₀ : 0 < c₀ := by positivity
  set τ : ℝ := min (min (min (c₀ / 15) (1 / 100)) (ε / 36)) (1 / (48 * X * K₁)) with hτdef
  have hτ0 : 0 < τ := lt_min (lt_min (lt_min (by positivity) (by norm_num)) (by positivity))
    (by positivity)
  have hτ1 : τ ≤ 1 / 100 :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hτc : 15 * τ ≤ c₀ := by
    have h : τ ≤ c₀ / 15 :=
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    linarith
  have hτε : 9 * τ ≤ ε / 4 := by
    have h : τ ≤ ε / 36 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hτX : 48 * τ * X * K₁ ≤ 1 := by
    have h : τ ≤ 1 / (48 * X * K₁) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h; linarith
  obtain ⟨P₀, hP₀⟩ := etaFree_spec τ hτ0 hτ1
  set P : ℕ := max (max (max P₀ 3) ⌈8 / c₀⌉₊) K₁ with hPdef
  have hPP₀ : P₀ ≤ P := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hP3 : 3 ≤ P := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hPK : K₁ ≤ P := le_max_right _ _
  have hP0 : (0 : ℝ) < P := by have : (3 : ℝ) ≤ P := by exact_mod_cast hP3
                               linarith
  have hPc : 8 / (P : ℝ) ≤ c₀ := by
    have h1 : (⌈8 / c₀⌉₊ : ℝ) ≤ P := by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 := Nat.le_ceil (8 / c₀)
    rw [div_le_iff₀ hP0]; rw [div_le_iff₀ hc₀] at h2; nlinarith
  have hW1 : (1 : ℝ) ≤ (primorial P : ℕ) := by exact_mod_cast primorial_pos P
  have hρ : 0 < rho P := rho_pos P
  have hρ1 : rho P ≤ 1 := by
    apply prod_le_one₀
    · intro p hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · intro p _; have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith
  have hk₀ : 0 < 47 * τ / 16 := by positivity
  have hρk : 0 < rho P * (47 * τ / 16) := mul_pos hρ hk₀
  set β : ℝ := c₀ * (rho P * (47 * τ / 16)) / 3 with hβdef
  have hβ : 0 < β := by positivity
  obtain ⟨κ₁, hκ₁, N₁, hmiss⟩ := hP₀ P hPP₀
  obtain ⟨κ₂, hκ₂, N₂, hrefl⟩ := reflection_L1 hτ0 hτ1 hP3 hβ
  set Z : ℝ := 2 * (1 + ((primorial P : ℕ) : ℝ)) / (rho P * (47 * τ / 16)) +
    2 * (1 + ((primorial P : ℕ) : ℝ) * K₁) / (g * (rho P * (47 * τ / 16))) +
    2 * K₁ * X + 2 * K₁ / c₀ + 8 / ε with hZdef
  have hZ1 : 0 ≤ 2 * (1 + ((primorial P : ℕ) : ℝ)) / (rho P * (47 * τ / 16)) := by positivity
  have hZ2 : 0 ≤ 2 * (1 + ((primorial P : ℕ) : ℝ) * K₁) / (g * (rho P * (47 * τ / 16))) := by
    positivity
  have hZ3 : 0 ≤ 2 * K₁ * X := by positivity
  have hZ4 : 0 ≤ 2 * K₁ / c₀ := by positivity
  have hZ5 : 0 ≤ 8 / ε := by positivity
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, max (max N₁ N₂) (⌈Z⌉₊ + 2), ?_⟩
  intro n hn V hV hcard hmeas θ k a hkK hφk hak hθ
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnZ : Z ≤ n := by
    have h1 := Nat.le_ceil Z
    have h2 : ((⌈Z⌉₊ + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    push_cast at h2; linarith
  have hn2 : 2 ≤ n := by
    have : ((⌈Z⌉₊ + 2 : ℕ)) ≤ n := le_trans (le_max_right _ _) hn
    omega
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hnW : 2 * (1 + ((primorial P : ℕ) : ℝ)) ≤ rho P * (47 * τ / 16) * n := by
    have h : 2 * (1 + ((primorial P : ℕ) : ℝ)) / (rho P * (47 * τ / 16)) ≤ n := by linarith
    rw [div_le_iff₀ hρk] at h; linarith
  have hnWK : 2 * (1 + ((primorial P : ℕ) : ℝ) * K₁) ≤ g * (rho P * (47 * τ / 16)) * n := by
    have h : 2 * (1 + ((primorial P : ℕ) : ℝ) * K₁) / (g * (rho P * (47 * τ / 16))) ≤ n := by
      linarith
    rw [div_le_iff₀ (by positivity)] at h; linarith
  have hnX : 2 * K₁ * X ≤ n := by linarith
  have hnc : 2 * K₁ ≤ c₀ * n := by
    have h : 2 * K₁ / c₀ ≤ n := by linarith
    rw [div_le_iff₀ hc₀] at h; linarith
  have hnε : 2 ≤ ε / 4 * n := by
    have h : 8 / ε ≤ n := by linarith
    rw [div_le_iff₀ hε] at h; linarith
  -- the denominator `k`
  have hφk1 : (1 : ℝ) < Nat.totient k := by
    have : (1 : ℝ) ≤ 1 / etaFree := by rw [le_div_iff₀ hη0]; linarith
    linarith
  have hk3 : 3 ≤ k := by
    by_contra hc; push Not at hc
    interval_cases k <;> norm_num [Nat.totient_zero, Nat.totient_one, Nat.totient_two] at hφk1
  have hk0 : 0 < k := by omega
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkK₁ : k ≤ K₁ := le_trans hkK (le_max_left _ _)
  have hkK₁r : (k : ℝ) ≤ K₁ := by exact_mod_cast hkK₁
  have hkP : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ P := fun p _ hp =>
    le_trans (Nat.le_of_dvd hk0 hp) (le_trans hkK₁ hPK)
  have hφinv : 1 / (Nat.totient k : ℝ) ≤ etaFree - g := by
    have h1 : ⌊1 / etaFree⌋₊ < Nat.totient k := (Nat.floor_lt (by positivity)).2 hφk
    have h2 : (⌊1 / etaFree⌋₊ : ℝ) + 1 ≤ Nat.totient k := by exact_mod_cast h1
    rw [hgdef, sub_sub_cancel]
    exact one_div_le_one_div_of_le (by positivity) h2
  -- the frequency
  set φ' : ℝ := θ - a / k with hφ'def
  have hφ' : |φ'| ≤ X / n := hθ
  have hXn : X / n ≤ 1 / (2 * K₁) := by
    rw [div_le_div_iff₀ hn0 (by positivity)]; linarith
  have hdθ : 1 / (2 * K₁) ≤ dnear θ := by
    have hndvd : ¬ (k : ℤ) ∣ (a : ℤ) := by
      intro hd
      have : k ∣ a := by exact_mod_cast hd
      have := Nat.Coprime.eq_one_of_dvd hak.symm this
      omega
    have h1 := dnear_frac_ge hk0 hndvd
    have h2 := dnear_le_add ((((a : ℤ) : ℝ)) / k) θ
    have h3 : |(((a : ℤ) : ℝ)) / k - θ| ≤ X / n := by
      rw [abs_sub_comm]; push_cast; exact hφ'
    have h4 : 1 / (K₁ : ℝ) ≤ 1 / k := one_div_le_one_div_of_le hkr hkK₁r
    have h5 : 1 / (2 * (K₁ : ℝ)) + 1 / (2 * K₁) = 1 / K₁ := by field_simp; ring
    linarith
  have hdθpos : 0 < dnear θ := lt_of_lt_of_le (by positivity) hdθ
  -- the sets
  set Q := FreeQ τ P n V with hQdef
  set R := (Ioc ⌊(2 - 3 * τ) * n⌋₊ ⌊(2 - τ / 16) * n⌋₊).filter
    (fun t => Nat.Coprime t (primorial P)) with hRdef
  have hQR : Q ⊆ R := freeQ_subset_rough hτ1 P n V
  have hRc : (R.card : ℝ) ≤ rho P * (47 * τ / 16) * n + 1 + (primorial P : ℕ) :=
    card_rough_band hτ0 hτ1 P n
  have hQRc : (Q.card : ℝ) ≤ R.card := by exact_mod_cast card_le_card hQR
  have hQc : etaFree * (rho P * (47 * τ / 16)) * n ≤ Q.card := by
    have h1 := hmiss n hnN₁ V hV hcard (lt_of_lt_of_le hmeas (min_le_left _ _))
    have h2 : ((Miss τ P n V).card : ℝ) ≤ Q.card := by
      exact_mod_cast card_le_card (miss_subset_freeQ hτ1 (by omega) hV)
    linarith only [h1, h2]
  have hL1sum := hrefl n hnN₂ V hV hcard (lt_of_lt_of_le hmeas (min_le_right _ _))
  -- the band length
  have hAB : ⌊(2 - 3 * τ) * (n : ℝ)⌋₊ ≤ ⌊(2 - τ / 16) * (n : ℝ)⌋₊ :=
    Nat.floor_mono (by nlinarith only [hτ0, hn0])
  have hBA : ((⌊(2 - τ / 16) * (n : ℝ)⌋₊ : ℕ) : ℝ) - (⌊(2 - 3 * τ) * (n : ℝ)⌋₊ : ℕ) ≤
      47 * τ / 16 * n + 1 := by
    have hB : ((⌊(2 - τ / 16) * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ (2 - τ / 16) * n :=
      Nat.floor_le (by nlinarith only [hτ1, hn0])
    have hA := Nat.sub_one_lt_floor ((2 - 3 * τ) * (n : ℝ))
    linarith
  -- the window
  set wa : ℕ := ⌊3 * τ * n⌋₊ + 1 with hwadef
  set wb : ℕ := ⌊(2 - 6 * τ) * n⌋₊ with hwbdef
  have ha_le : (wa : ℝ) ≤ 3 * τ * n + 1 := by
    rw [hwadef]; push_cast; have := Nat.floor_le (show 0 ≤ 3 * τ * (n : ℝ) by positivity); linarith
  have hb_ge : (2 - 6 * τ) * n - 1 ≤ (wb : ℝ) := by
    have := Nat.sub_one_lt_floor ((2 - 6 * τ) * (n : ℝ)); linarith
  have hb_le : (wb : ℝ) ≤ (2 - 6 * τ) * n := Nat.floor_le (by nlinarith only [hτ1, hn0])
  have hb2n : wb ≤ 2 * n := by
    have : (wb : ℝ) ≤ 2 * n := by nlinarith only [hb_le, hτ0, hn0]
    exact_mod_cast this
  have hab : wa ≤ wb := by
    rw [hwadef]; apply Nat.le_floor
    have := Nat.floor_le (show 0 ≤ 3 * τ * (n : ℝ) by positivity)
    push_cast; nlinarith only [this, hτ1, hnr]
  have hqfacts : ∀ q ∈ Q, q ≤ 2 * n ∧ 2 * n - q < wa ∧ wb + (2 * n - q) < q ∧
      ((2 * n - q : ℕ) : ℝ) ≤ 3 * τ * n ∧ |(q : ℝ) - 2 * n| ≤ 3 * τ * n := by
    intro q hq
    obtain ⟨hqK, -, -⟩ := mem_filter.1 hq
    obtain ⟨hqr, h1, -⟩ := mem_filter.1 hqK
    have hq2 : q ≤ 2 * n := (mem_range.1 hqr).le
    have hq2r : (q : ℝ) ≤ 2 * n := by exact_mod_cast hq2
    have hcast : ((2 * n - q : ℕ) : ℝ) = 2 * n - q := by
      rw [Nat.cast_sub hq2]; push_cast; ring
    have hs : ((2 * n - q : ℕ) : ℝ) ≤ 3 * τ * n := by rw [hcast]; linarith
    refine ⟨hq2, ?_, ?_, hs, ?_⟩
    · have : 2 * n - q ≤ ⌊3 * τ * (n : ℝ)⌋₊ := Nat.le_floor hs
      omega
    · have : ((wb + (2 * n - q) : ℕ) : ℝ) < q := by
        push_cast; rw [hcast]; linarith
      exact_mod_cast this
    · rw [abs_le]; constructor <;> linarith
  set T : ℂ := ∑ v ∈ V.filter (fun v => v ∈ Ioc wa wb), eC (-((v : ℝ) * θ)) with hTdef
  set T' : ℂ := ∑ v ∈ V.filter (fun v => v ∈ Ico (2 * n - wb) (2 * n - wa)), eC ((v : ℝ) * θ)
    with hT'def
  set m : ℝ := max ‖T‖ ‖T'‖ with hmdef
  have hm0 : 0 ≤ m := le_trans (norm_nonneg _) (le_max_left _ _)
  have hT'm : ‖T'‖ ≤ m := le_max_right _ _
  set C₀ : ℂ := eC (-(2 * (n : ℝ) * φ')) * T' with hC₀def
  have hC₀n : ‖C₀‖ = ‖T'‖ := by rw [hC₀def, norm_mul, norm_eC, one_mul]
  obtain ⟨y₀, hy₀⟩ := bad_point T C₀
  obtain ⟨u₀, hu₀⟩ := one_bad_class hk0 hak y₀
  -- upper bound per denominator
  have hG : ‖∑ h ∈ Ioc wa wb, eC (-((h : ℝ) * θ))‖ ≤ K₁ := by
    refine le_trans (norm_sum_Ioc_eC_le hdθpos wa wb) ?_
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hdθ (show (0 : ℝ) ≤ 2 * K₁ by positivity)
    have e : 2 * (K₁ : ℝ) * (1 / (2 * K₁)) = 1 := by field_simp
    linarith only [this, e]
  have hper : ∀ q ∈ Q, ‖T + eC (-((q : ℝ) * θ)) * T'‖ ≤
      (∑ h ∈ range q, |(Nfree V q h : ℝ) - 1|) + (6 * τ * n + K₁) := by
    intro q hq
    obtain ⟨hq2, ha, hb, hs, -⟩ := hqfacts q hq
    have := twisted_reflection θ hV hq2 ha hb hab
    linarith
  have hsumQ : ∑ q ∈ Q, ‖T + eC (-((q : ℝ) * θ)) * T'‖ ≤
      (∑ q ∈ Q, ∑ h ∈ range q, |(Nfree V q h : ℝ) - 1|) + Q.card * (6 * τ * n + K₁) := by
    calc ∑ q ∈ Q, ‖T + eC (-((q : ℝ) * θ)) * T'‖
        ≤ ∑ q ∈ Q, ((∑ h ∈ range q, |(Nfree V q h : ℝ) - 1|) + (6 * τ * n + K₁)) := sum_le_sum hper
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  -- lower bound per denominator outside the bad class
  have hlow : ∀ q ∈ Q, q % k ≠ u₀ → m / (2 * K₁) ≤ ‖T + eC (-((q : ℝ) * θ)) * T'‖ := by
    intro q hq hqu
    obtain ⟨-, -, -, -, hq2n⟩ := hqfacts q hq
    have hsplit : eC (-((q : ℝ) * θ)) = eC (-((q : ℝ) * a / k)) * eC (-((q : ℝ) * φ')) := by
      rw [← eC_add]; congr 1; rw [hφ'def]; ring
    have hbp : 2 * dnear ((q : ℝ) * a / k - y₀) * m ≤ ‖T + C₀ * eC (-((q : ℝ) * a / k))‖ := by
      have := hy₀ ((q : ℝ) * a / k); rwa [hC₀n] at this
    have hbad := hu₀ q hqu
    have h1 : 2 * (1 / (2 * k)) * m ≤ ‖T + C₀ * eC (-((q : ℝ) * a / k))‖ := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbad (by norm_num : (0 : ℝ) ≤ 2)) hm0
      exact le_trans this hbp
    have h2 : ‖(T + eC (-((q : ℝ) * θ)) * T') - (T + C₀ * eC (-((q : ℝ) * a / k)))‖ ≤ m / (2 * K₁) := by
      have e : (T + eC (-((q : ℝ) * θ)) * T') - (T + C₀ * eC (-((q : ℝ) * a / k))) =
          eC (-((q : ℝ) * a / k)) * ((eC (-((q : ℝ) * φ')) - eC (-(2 * (n : ℝ) * φ'))) * T') := by
        rw [hsplit, hC₀def]; ring
      rw [e, norm_mul, norm_eC, one_mul, norm_mul]
      have h3 := norm_eC_sub_le (-((q : ℝ) * φ')) (-(2 * (n : ℝ) * φ'))
      have h4 : |-((q : ℝ) * φ') - -(2 * (n : ℝ) * φ')| ≤ 3 * τ * n * (X / n) := by
        rw [show -((q : ℝ) * φ') - -(2 * (n : ℝ) * φ') = -(((q : ℝ) - 2 * n) * φ') by ring, abs_neg,
          abs_mul]
        exact mul_le_mul hq2n hφ' (abs_nonneg _) (by positivity)
      have h5 : 3 * τ * n * (X / n) = 3 * τ * X := by field_simp
      have h6 : 2 * Real.pi * (3 * τ * X) ≤ 1 / (2 * K₁) := by
        rw [le_div_iff₀ (by positivity)]
        have h' : Real.pi * (τ * X * K₁) ≤ 4 * (τ * X * K₁) :=
          mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity)
        linarith only [h', hτX]
      have h7 : ‖eC (-((q : ℝ) * φ')) - eC (-(2 * (n : ℝ) * φ'))‖ ≤ 1 / (2 * K₁) := by
        have := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
        rw [h5] at this
        linarith [h3, this, h6]
      calc ‖eC (-((q : ℝ) * φ')) - eC (-(2 * (n : ℝ) * φ'))‖ * ‖T'‖ ≤ 1 / (2 * K₁) * m :=
            mul_le_mul h7 hT'm (norm_nonneg _) (by positivity)
        _ = m / (2 * K₁) := by ring
    have h8 : 2 * (1 / (2 * (k : ℝ))) * m ≥ m / K₁ := by
      have : 1 / (K₁ : ℝ) ≤ 1 / k := one_div_le_one_div_of_le hkr hkK₁r
      have e : 2 * (1 / (2 * (k : ℝ))) * m = 1 / k * m := by field_simp
      rw [e, ge_iff_le, div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right this hm0
    have h9 := norm_sub_norm_le (T + C₀ * eC (-((q : ℝ) * a / k))) ((T + C₀ * eC (-((q : ℝ) * a / k))) -
      (T + eC (-((q : ℝ) * θ)) * T'))
    rw [sub_sub_cancel, norm_sub_rev] at h9
    have e2 : m / K₁ = m / (2 * K₁) + m / (2 * K₁) := by field_simp; ring
    linarith
  -- summing over the good denominators
  set Qg := Q.filter (fun q => q % k ≠ u₀) with hQgdef
  have hsumlow : m / (2 * K₁) * (Qg.card : ℝ) ≤ ∑ q ∈ Q, ‖T + eC (-((q : ℝ) * θ)) * T'‖ := by
    have e : ∑ _q ∈ Qg, m / (2 * K₁) = m / (2 * K₁) * Qg.card := by
      rw [sum_const, nsmul_eq_mul]; ring
    rw [← e]
    calc ∑ _q ∈ Qg, m / (2 * K₁) ≤ ∑ q ∈ Qg, ‖T + eC (-((q : ℝ) * θ)) * T'‖ := by
          apply sum_le_sum; intro q hq
          obtain ⟨hqQ, hqu⟩ := mem_filter.1 hq
          exact hlow q hqQ hqu
      _ ≤ ∑ q ∈ Q, ‖T + eC (-((q : ℝ) * θ)) * T'‖ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)
  have hRbad : (((R.filter (fun t => t % k = u₀))).card : ℝ) ≤
      rho P * (((⌊(2 - τ / 16) * (n : ℝ)⌋₊ : ℕ) : ℝ) - (⌊(2 - 3 * τ) * (n : ℝ)⌋₊ : ℕ)) /
        Nat.totient k + (primorial P : ℕ) * k := by
    rw [hRdef, filter_filter]
    exact card_rough_class_le P k u₀ _ _ hk0 hkP hAB
  have hQg : (Q.card : ℝ) - ((R.filter (fun t => t % k = u₀)).card : ℝ) ≤ Qg.card := by
    have h1 : (Q.card : ℝ) = Qg.card + (Q.filter (fun q => ¬ q % k ≠ u₀)).card := by
      exact_mod_cast (card_filter_add_card_filter_not (s := Q) (fun q => q % k ≠ u₀)).symm
    have h2 : ((Q.filter (fun q => ¬ q % k ≠ u₀)).card : ℝ) ≤ (R.filter (fun t => t % k = u₀)).card := by
      apply Nat.cast_le.2; apply card_le_card
      intro q hq
      obtain ⟨hqQ, hqu⟩ := mem_filter.1 hq
      push Not at hqu
      exact mem_filter.2 ⟨hQR hqQ, hqu⟩
    linarith
  have hBA0 : (0 : ℝ) ≤ ((⌊(2 - τ / 16) * (n : ℝ)⌋₊ : ℕ) : ℝ) - (⌊(2 - 3 * τ) * (n : ℝ)⌋₊ : ℕ) := by
    have : ((⌊(2 - 3 * τ) * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ (⌊(2 - τ / 16) * (n : ℝ)⌋₊ : ℕ) := by
      exact_mod_cast hAB
    linarith
  have hηg : 0 ≤ etaFree - g := by
    rw [hgdef, sub_sub_cancel]; positivity
  have hRbad' : rho P * (((⌊(2 - τ / 16) * (n : ℝ)⌋₊ : ℕ) : ℝ) - (⌊(2 - 3 * τ) * (n : ℝ)⌋₊ : ℕ)) /
      Nat.totient k ≤ (etaFree - g) * (rho P * (47 * τ / 16) * n) + 1 := by
    rw [div_eq_mul_one_div]
    have h1 : rho P * (((⌊(2 - τ / 16) * (n : ℝ)⌋₊ : ℕ) : ℝ) - (⌊(2 - 3 * τ) * (n : ℝ)⌋₊ : ℕ)) ≤
        rho P * (47 * τ / 16 * n + 1) := mul_le_mul_of_nonneg_left hBA hρ.le
    have h2 := mul_le_mul h1 hφinv (by positivity) (by positivity)
    have h3 : rho P * (47 * τ / 16 * n + 1) * (etaFree - g) ≤
        (etaFree - g) * (rho P * (47 * τ / 16) * n) + 1 := by
      have : rho P * (etaFree - g) ≤ 1 := by
        have : etaFree - g ≤ 1 := by linarith
        exact (mul_le_of_le_one_left hηg hρ1).trans this
      linarith only [this]
    linarith
  have hQglow : g / 2 * (rho P * (47 * τ / 16)) * n ≤ Qg.card := by
    have hk' : ((primorial P : ℕ) : ℝ) * k ≤ ((primorial P : ℕ) : ℝ) * K₁ :=
      mul_le_mul_of_nonneg_left hkK₁r (by positivity)
    have e : etaFree * (rho P * (47 * τ / 16)) * n - (etaFree - g) * (rho P * (47 * τ / 16) * n) =
        g * (rho P * (47 * τ / 16)) * n := by ring
    linarith only [hQc, hRbad, hRbad', hQg, hnWK, hk', e]
  have hRHS : (∑ q ∈ Q, ∑ h ∈ range q, |(Nfree V q h : ℝ) - 1|) + Q.card * (6 * τ * n + K₁) ≤
      4 * c₀ * (rho P * (47 * τ / 16)) * n ^ 2 := by
    have hRc2 : (R.card : ℝ) ≤ 2 * (rho P * (47 * τ / 16)) * n := by linarith
    have h1 : (Q.card : ℝ) * (6 * τ * n + K₁) ≤ 2 * (rho P * (47 * τ / 16)) * n * (6 * τ * n + K₁) :=
      mul_le_mul_of_nonneg_right (le_trans hQRc hRc2) (by positivity)
    have h2 : 2 * (rho P * (47 * τ / 16)) * n * (6 * τ * n + K₁) ≤
        (rho P * (47 * τ / 16)) * n ^ 2 * (12 * τ + c₀) := by
      have : 2 * (rho P * (47 * τ / 16)) * n * K₁ ≤ (rho P * (47 * τ / 16)) * n * (c₀ * n) := by
        have := mul_le_mul_of_nonneg_left hnc (show (0 : ℝ) ≤ rho P * (47 * τ / 16) * n by positivity)
        linarith
      linarith only [this]
    have h3 : (∑ q ∈ Q, ∑ h ∈ range q, |(Nfree V q h : ℝ) - 1|) ≤
        (rho P * (47 * τ / 16)) * n ^ 2 * (3 * τ + 8 / P) + 3 * β * n ^ 2 := by
      linarith only [hL1sum]
    have h4 : 3 * β * n ^ 2 = (rho P * (47 * τ / 16)) * n ^ 2 * c₀ := by rw [hβdef]; ring
    have h6 : (rho P * (47 * τ / 16)) * n ^ 2 * (15 * τ + 8 / P + 2 * c₀) ≤
        (rho P * (47 * τ / 16)) * n ^ 2 * (4 * c₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith only [h1, h2, h3, h4, h6]
  have hmain : m / (2 * K₁) * (g / 2 * (rho P * (47 * τ / 16)) * n) ≤
      4 * c₀ * (rho P * (47 * τ / 16)) * n ^ 2 := by
    have h1 : m / (2 * K₁) * (g / 2 * (rho P * (47 * τ / 16)) * n) ≤ m / (2 * K₁) * Qg.card :=
      mul_le_mul_of_nonneg_left hQglow (by positivity)
    linarith
  have hm : m ≤ ε / 2 * n := by
    have e : 4 * c₀ * (rho P * (47 * τ / 16)) * n ^ 2 =
        (1 / (2 * K₁) * (g / 2 * (rho P * (47 * τ / 16)) * n)) * (ε / 2 * n) := by
      rw [hc₀def]; field_simp; ring
    rw [e, div_eq_mul_one_div m] at hmain
    have hpos : 0 < 1 / (2 * (K₁ : ℝ)) * (g / 2 * (rho P * (47 * τ / 16)) * n) := by positivity
    have : (1 / (2 * (K₁ : ℝ)) * (g / 2 * (rho P * (47 * τ / 16)) * n)) * m ≤
        (1 / (2 * K₁) * (g / 2 * (rho P * (47 * τ / 16)) * n)) * (ε / 2 * n) := by linarith
    exact le_of_mul_le_mul_left this hpos
  -- conclusion
  have hout : ‖∑ v ∈ V, eC ((v : ℝ) * θ)‖ ≤ ‖T‖ + ((wa + (2 * n - wb) : ℕ) : ℝ) :=
    norm_sum_outside_le hV θ
  have hcnt : ((wa + (2 * n - wb) : ℕ) : ℝ) ≤ 9 * τ * n + 2 := by
    push_cast; rw [Nat.cast_sub hb2n]; push_cast; linarith
  have hT : ‖T‖ ≤ m := le_max_left _ _
  have hτn : 9 * τ * n ≤ ε / 4 * n := mul_le_mul_of_nonneg_right hτε hn0.le
  linarith

end HeightTwo

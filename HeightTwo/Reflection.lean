module

public import HeightTwo.Step3

/-!
# Lemma 4.1: the reflection count at free denominators below `2n`
-/

@[expose] public section

namespace HeightTwo

open Finset

/-- `N_q(h)`: the number of signed speeds `±v` congruent to `h` modulo `q`. -/
noncomputable def Nfree (V : Finset ℕ) (q h : ℕ) : ℕ :=
  (V.filter (fun v => v % q = h)).card + (V.filter (fun v => (q - v % q) % q = h)).card

lemma sum_Nfree {V : Finset ℕ} {q : ℕ} (hq : 0 < q) :
    ∑ h ∈ range q, Nfree V q h = 2 * V.card := by
  unfold Nfree
  rw [sum_add_distrib]
  have h1 := card_eq_sum_card_fiberwise (s := V) (t := range q) (f := fun v => v % q)
    (fun v _ => mem_range.2 (Nat.mod_lt _ hq))
  have h2 := card_eq_sum_card_fiberwise (s := V) (t := range q) (f := fun v => (q - v % q) % q)
    (fun v _ => mem_range.2 (Nat.mod_lt _ hq))
  rw [← h1, ← h2]; ring

/-- Residues within distance `1` of a multiple of `q` near the grid point `ℓ/q`. -/
lemma residue_tiny {q h ℓ v : ℕ} (hq : 0 < q) (hhl : h * ℓ % q = 1)
    (hlt : dnear (((v * ℓ : ℕ) : ℝ) / q) < 2 / q) :
    ∃ r : ℤ, -1 ≤ r ∧ r ≤ 1 ∧ (q : ℤ) ∣ (v : ℤ) - r * h := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨j, hj⟩ := exists_near_of_dnear_lt (((v * ℓ : ℕ) : ℝ)) hqr 2 hlt
  set r : ℤ := ((v * ℓ : ℕ) : ℤ) - j * q with hr
  have hrabs : |r| < 2 := by
    have : |((r : ℤ) : ℝ)| < 2 := by rw [hr]; push_cast at hj ⊢; exact hj
    exact_mod_cast this
  rw [abs_lt] at hrabs
  refine ⟨r, by omega, by omega, ?_⟩
  have hdiv := Nat.div_add_mod (h * ℓ) q
  rw [hhl] at hdiv
  set t := h * ℓ / q
  refine ⟨j * h - v * t, ?_⟩
  have e1 : (h : ℤ) * ℓ = q * t + 1 := by exact_mod_cast hdiv.symm
  push_cast at hr
  linear_combination (-(v : ℤ)) * e1 - (h : ℤ) * hr

/-- At a free `q` and a primitive empty residue `h`, the grid point `h⁻¹/q` keeps
every speed at distance at least `2/q`. -/
lemma empty_site_far {V : Finset ℕ} {q h : ℕ} (hq : 1 < q) (hfree : ∀ v ∈ V, ¬ q ∣ v)
    (hco : Nat.Coprime h q) (hhq : h < q) (hN : Nfree V q h = 0) :
    ∀ v ∈ V, 2 / (q : ℝ) ≤ dnear ((v : ℝ) * ((invMod q h : ℕ) / q)) := by
  obtain ⟨hinv, hinvq⟩ := invMod_spec hco hq
  set ℓ := invMod q h
  intro v hv
  have hval : (v : ℝ) * ((ℓ : ℕ) / q) = ((v * ℓ : ℕ) : ℝ) / q := by push_cast; ring
  rw [hval]
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr1, hr2, hdvd⟩ := residue_tiny (by omega) hinv hlt
  unfold Nfree at hN
  have hN1 : (V.filter (fun v => v % q = h)).card = 0 := by omega
  have hN2 : (V.filter (fun v => (q - v % q) % q = h)).card = 0 := by omega
  rw [card_eq_zero, filter_eq_empty_iff] at hN1 hN2
  have hvq := Nat.mod_lt v (show 0 < q by omega)
  have hdm : (q : ℤ) ∣ (v : ℤ) - ((v % q : ℕ) : ℤ) := by
    have := Nat.div_add_mod v q
    exact ⟨(v / q : ℕ), by have := congrArg (fun z : ℕ => (z : ℤ)) this; push_cast at this ⊢; linarith⟩
  interval_cases r
  · -- `v ≡ -h`
    apply hN2 hv
    have hd : (q : ℤ) ∣ ((v % q : ℕ) : ℤ) + h := by
      rw [show ((v % q : ℕ) : ℤ) + h = ((v : ℤ) - (-1) * h) - ((v : ℤ) - ((v % q : ℕ) : ℤ)) by ring]
      exact dvd_sub hdvd hdm
    have hcase : v % q = 0 ∨ v % q + h = q := by
      obtain ⟨k, hk⟩ := hd
      have : k = 0 ∨ k = 1 := by
        have h1 : (0 : ℤ) ≤ ((v % q : ℕ) : ℤ) + h := by positivity
        have h2 : ((v % q : ℕ) : ℤ) + h < 2 * q := by push_cast; omega
        rcases le_or_gt k 0 with hk0 | hk0
        · left; nlinarith
        · right; nlinarith
      rcases this with rfl | rfl
      · left; omega
      · right; omega
    rcases hcase with h0 | h0
    · exfalso; apply hfree v hv; exact Nat.dvd_of_mod_eq_zero h0
    · rw [show q - v % q = h by omega, Nat.mod_eq_of_lt hhq]
  · exfalso; apply hfree v hv
    have : (q : ℤ) ∣ (v : ℤ) := by simpa using hdvd
    exact_mod_cast this
  · -- `v ≡ h`
    apply hN1 hv
    have hd : (q : ℤ) ∣ ((v % q : ℕ) : ℤ) - h := by
      rw [show ((v % q : ℕ) : ℤ) - h = ((v : ℤ) - 1 * h) - ((v : ℤ) - ((v % q : ℕ) : ℤ)) by ring]
      exact dvd_sub hdvd hdm
    exact eq_of_dvd_sub_lt hvq hhq hd

/-- Free rough denominators in the band. -/
noncomputable def FreeQ (τ : ℝ) (P n : ℕ) (V : Finset ℕ) : Finset ℕ :=
  (Kset τ n).filter (fun q => Nat.Coprime q (primorial P) ∧ ∀ v ∈ V, ¬ q ∣ v)

set_option maxHeartbeats 4000000 in
/-- **Lemma 4.1, bound (4.2).** Few empty residues at free rough denominators. -/
theorem empty_sites {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 100) {P : ℕ} (hP : 3 ≤ P)
    {β : ℝ} (hβ : 0 < β) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ V : Finset ℕ,
      (∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * n) → strictMeasure n V < κ →
      (∑ q ∈ FreeQ τ P n V, (((range q).filter (fun h => Nfree V q h = 0)).card : ℝ)) ≤
        4 / P * rho P * (47 * τ / 16) * (n : ℝ) ^ 2 + β * (n : ℝ) ^ 2 := by
  set γ : ℝ := τ / 32 with hγ
  set K : ℝ := 2 * 2 ^ 2 * (0 + γ / (2 * 2)) + 1 with hK
  have hK0 : 0 < K := by positivity
  set W : ℝ := ((primorial P : ℕ) : ℝ) with hW
  have hW0 : 0 ≤ W := Nat.cast_nonneg _
  obtain ⟨N₁, hN₁⟩ := lower_order_absorb (a := 8 + 4 * (2 + W) + 1) (b := 16 * (2 + W))
    (by positivity) (by positivity) (show 0 < β / 2 by positivity)
  refine ⟨β / 2 * (γ / 2) / K, by positivity, max N₁ 3, fun n hn V hV hmeas => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn0 : (0 : ℝ) < n := by linarith
  have hρ0 := (rho_pos P).le
  have hρ1 : rho P ≤ 1 := by
    apply prod_le_one₀
    · intro p hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · intro p _; have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith
  set Q := FreeQ τ P n V with hQ
  have hQmem : ∀ q ∈ Q, (2 - 3 * τ) * n < q ∧ (q : ℝ) < (2 - τ / 16) * n ∧
      Nat.Coprime q (primorial P) ∧ (∀ v ∈ V, ¬ q ∣ v) := by
    intro q hq
    obtain ⟨hqK, hc, hf⟩ := mem_filter.1 hq
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hqK
    exact ⟨h1, h2, hc, hf⟩
  have hq1 : ∀ q ∈ Q, 1 < q := by
    intro q hq
    have := (hQmem q hq).1
    have : (1 : ℝ) < q := by nlinarith
    exact_mod_cast this
  -- split empty sites into nonprimitive and primitive ones
  set G := Q.sigma (fun q => (range q).filter (fun h => Nat.Coprime h q ∧ Nfree V q h = 0)) with hG
  have hsplit : (∑ q ∈ Q, (((range q).filter (fun h => Nfree V q h = 0)).card : ℝ)) ≤
      (∑ q ∈ Q, (((range q).filter (fun h => ¬ Nat.Coprime h q)).card : ℝ)) + (G.card : ℝ) := by
    rw [hG, card_sigma]; push_cast
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro q _
    have hsub : (range q).filter (fun h => Nfree V q h = 0) ⊆
        (range q).filter (fun h => ¬ Nat.Coprime h q) ∪
          (range q).filter (fun h => Nat.Coprime h q ∧ Nfree V q h = 0) := by
      intro h hh
      obtain ⟨hhq, hN⟩ := mem_filter.1 hh
      by_cases hc : Nat.Coprime h q
      · exact mem_union_right _ (mem_filter.2 ⟨hhq, hc, hN⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hhq, hc⟩)
    have := card_le_card hsub
    have h2 := card_union_le ((range q).filter (fun h => ¬ Nat.Coprime h q))
      ((range q).filter (fun h => Nat.Coprime h q ∧ Nfree V q h = 0))
    exact_mod_cast le_trans this h2
  -- primitive empty sites are few
  have hGcard : (G.card : ℝ) ≤ β / 2 * (n : ℝ) ^ 2 := by
    by_contra hcon
    push Not at hcon
    set Ctr := G.image (fun x => (invMod x.1 x.2, x.1)) with hCtr
    have hinj : Set.InjOn (fun x : (_ : ℕ) × ℕ => (invMod x.1 x.2, x.1)) G := by
      rintro ⟨q, h⟩ hx ⟨q', h'⟩ hx' heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨heq1, rfl⟩ := heq
      have hx1 := mem_sigma.1 hx
      have hx2 := mem_sigma.1 hx'
      dsimp only at hx1 hx2
      obtain ⟨hhq, hco, -⟩ := mem_filter.1 hx1.2
      obtain ⟨hhq', hco', -⟩ := mem_filter.1 hx2.2
      have := invMod_inj (hq1 _ hx1.1) hco hco' (mem_range.1 hhq) (mem_range.1 hhq') heq1
      subst this; rfl
    have hCtrcard : (Ctr.card : ℝ) = G.card := by rw [hCtr, card_image_of_injOn hinj]
    have hmeas' := strictMeasure_ge_of_centres (n := n) (V := V) (C := 2) (b := 2) (B := 0) (γ := γ)
      (by norm_num) (by norm_num) (le_refl 0) (by positivity) (by omega)
      (fun v hv => by have := (hV v hv).2; exact_mod_cast (show v ≤ 2 * n from this))
      Ctr (fun _ => 0)
      (fun k hk => by
        obtain ⟨⟨q, h⟩, hx, rfl⟩ := mem_image.1 hk
        obtain ⟨hqQ, hhG⟩ := mem_sigma.1 hx
        dsimp only at hqQ hhG ⊢
        obtain ⟨hhq, hco, -⟩ := mem_filter.1 hhG
        have hq1q : 1 < q := hq1 q hqQ
        obtain ⟨hsp, -⟩ := invMod_spec hco hq1q
        refine ⟨by omega, Nat.coprime_of_mul_modEq_one h (by
          unfold Nat.ModEq; rw [mul_comm, hsp, Nat.mod_eq_of_lt hq1q]), ?_⟩
        have := (hQmem q hqQ).2.1
        nlinarith)
      (fun k _ => by simp)
      (fun k hk => by
        obtain ⟨⟨q, h⟩, hx, rfl⟩ := mem_image.1 hk
        obtain ⟨hqQ, hhG⟩ := mem_sigma.1 hx
        dsimp only at hqQ hhG ⊢
        obtain ⟨hhq, hco, -⟩ := mem_filter.1 hhG
        have hq1q : 1 < q := hq1 q hqQ
        obtain ⟨hinv1, hinvq⟩ := invMod_spec hco hq1q
        set ℓ := invMod q h
        have hℓ1 : 1 ≤ ℓ := by
          rcases Nat.eq_zero_or_pos ℓ with h0 | h0
          · rw [h0, mul_zero, Nat.zero_mod] at hinv1; omega
          · exact h0
        have hqr : (0 : ℝ) < q := by have : (1 : ℝ) < q := by exact_mod_cast hq1q
                                     linarith
        have hq2 := (hQmem q hqQ).2.1
        have hl1 : (1 : ℝ) / q ≤ ℓ / q := div_le_div_of_nonneg_right (by exact_mod_cast hℓ1) hqr.le
        have hlq : (ℓ : ℝ) / q + 1 / q ≤ 1 := by
          rw [← add_div, div_le_one hqr]; have : (ℓ : ℝ) + 1 ≤ q := by exact_mod_cast hinvq
          linarith
        have hsmall : γ / (2 * 2 * (n : ℝ) ^ 2) ≤ 1 / q := by
          rw [div_le_div_iff₀ (by positivity) hqr, hγ]
          nlinarith
        constructor <;> linarith)
      (fun k hk v hv => by
        obtain ⟨⟨q, h⟩, hx, rfl⟩ := mem_image.1 hk
        obtain ⟨hqQ, hhG⟩ := mem_sigma.1 hx
        dsimp only at hqQ hhG ⊢
        obtain ⟨hhq, hco, hN⟩ := mem_filter.1 hhG
        obtain ⟨-, hq2, -, hfree⟩ := hQmem q hqQ
        have hfar := empty_site_far (hq1 q hqQ) hfree hco (mem_range.1 hhq) hN v hv
        have hqr : (0 : ℝ) < q := by have := hq1 q hqQ; have : (1 : ℝ) < q := by exact_mod_cast this
                                     linarith
        rw [add_zero]
        have : (1 + γ) / n ≤ 2 / (q : ℝ) := by
          rw [div_le_div_iff₀ hn0 hqr, hγ]
          have := mul_lt_mul_of_pos_left hq2 (show (0 : ℝ) < 1 + τ / 32 by positivity)
          nlinarith [mul_nonneg (sq_nonneg τ) hn0.le]
        linarith)
    have h1 : β / 2 * (n : ℝ) ^ 2 * (γ / (2 * (n : ℝ) ^ 2)) < (Ctr.card : ℝ) * (γ / (2 * (n : ℝ) ^ 2)) := by
      rw [hCtrcard]; exact mul_lt_mul_of_pos_right hcon (by positivity)
    have e : β / 2 * (n : ℝ) ^ 2 * (γ / (2 * (n : ℝ) ^ 2)) = β / 2 * (γ / 2) := by field_simp
    rw [e] at h1
    have h2 : β / 2 * (γ / 2) < K * strictMeasure n V := lt_of_lt_of_le h1 hmeas'
    have h3 : K * strictMeasure n V < K * (β / 2 * (γ / 2) / K) := mul_lt_mul_of_pos_left hmeas hK0
    rw [mul_div_cancel₀ _ hK0.ne'] at h3
    linarith
  -- nonprimitive pairs
  set A := ⌊(2 - 3 * τ) * (n : ℝ)⌋₊ with hA
  set B := ⌊(2 - τ / 16) * (n : ℝ)⌋₊ with hB
  have hAr : (2 - 3 * τ) * (n : ℝ) - 1 ≤ A := by
    have := Nat.lt_floor_add_one ((2 - 3 * τ) * (n : ℝ)); linarith
  have hBr : (B : ℝ) ≤ (2 - τ / 16) * n := Nat.floor_le (by nlinarith)
  have hAB : A ≤ B := Nat.floor_le_floor (by nlinarith)
  have hQAB : ∀ q ∈ Q, A < q ∧ q ≤ B ∧ Nat.Coprime q (primorial P) := by
    intro q hq
    obtain ⟨h1, h2, hc, -⟩ := hQmem q hq
    refine ⟨?_, Nat.le_floor h2.le, hc⟩
    have := Nat.floor_le (show 0 ≤ (2 - 3 * τ) * (n : ℝ) by nlinarith)
    have : (A : ℝ) < q := by linarith
    exact_mod_cast this
  have hnp := sum_nonprim_le P A B (by omega) hAB Q hQAB
  have hBA : (B : ℝ) - A ≤ 47 * τ / 16 * n + 1 := by linarith
  have hBA0 : (0 : ℝ) ≤ (B : ℝ) - A := by have : (A : ℝ) ≤ B := by exact_mod_cast hAB
                                          linarith
  have hB2 : (B : ℝ) ≤ 2 * n := by nlinarith
  have hm1 : 2 * B * rho P * ((B : ℝ) - A) / P ≤ 4 / P * rho P * (47 * τ / 16) * (n : ℝ) ^ 2 + 4 * n := by
    have hPr : (3 : ℝ) ≤ P := by exact_mod_cast hP
    rw [div_le_iff₀ (by linarith)]
    have h1 : 2 * (B : ℝ) * rho P * ((B : ℝ) - A) ≤ 2 * (2 * n) * rho P * (47 * τ / 16 * n + 1) := by
      gcongr
    have h2 : 2 * (2 * (n : ℝ)) * rho P * (47 * τ / 16 * n + 1) ≤
        4 * rho P * (47 * τ / 16) * (n : ℝ) ^ 2 + 4 * n := by nlinarith
    have e : (4 / P * rho P * (47 * τ / 16) * (n : ℝ) ^ 2 + 4 * n) * P =
        4 * rho P * (47 * τ / 16) * (n : ℝ) ^ 2 + 4 * n * P := by field_simp
    rw [e]; nlinarith
  have hlogB : 2 * B * (2 + W) * (1 + Real.log B) ≤ 4 * n * (2 + W) * (1 + 4 * Real.sqrt n) := by
    have hlog : 1 + Real.log B ≤ 1 + 4 * Real.sqrt n := by
      rcases Nat.eq_zero_or_pos B with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]; have := Real.sqrt_nonneg (n : ℝ); linarith
      · have hBpos : (0 : ℝ) < B := by exact_mod_cast h0
        have := log_le_two_sqrt hBpos
        have : Real.sqrt B ≤ Real.sqrt (2 * n) := Real.sqrt_le_sqrt hB2
        have : Real.sqrt (2 * (n : ℝ)) ≤ 2 * Real.sqrt n := by
          rw [Real.sqrt_mul (by norm_num)]
          have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg (n : ℝ)]
        linarith
    have hpos : 0 ≤ 1 + Real.log B := by
      rcases Nat.eq_zero_or_pos B with h0 | h0
      · rw [h0]; simp
      · have : (1 : ℝ) ≤ B := by exact_mod_cast h0
        linarith [Real.log_nonneg this]
    calc 2 * (B : ℝ) * (2 + W) * (1 + Real.log B) ≤ 2 * (2 * n) * (2 + W) * (1 + 4 * Real.sqrt n) := by
          gcongr
      _ = _ := by ring
  have habs := hN₁ n (le_trans (le_max_left _ _) hn)
  have hlow : 4 * (n : ℝ) + 4 * n * (2 + W) * (1 + 4 * Real.sqrt n) ≤
      (8 + 4 * (2 + W) + 1) * n + 16 * (2 + W) * n * Real.sqrt n := by
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  linarith

lemma abs_sub_one_nat (N : ℕ) : |(N : ℝ) - 1| = ((N : ℝ) - 1) + 2 * (if N = 0 then 1 else 0) := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp; norm_num
  · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast h
    rw [ite_eq_right (by omega), abs_of_nonneg (by linarith)]
    ring

set_option maxHeartbeats 4000000 in
/-- **Lemma 4.1, bound (4.3).** The reflection identity holds in `L¹` on average. -/
theorem reflection_L1 {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 100) {P : ℕ} (hP : 3 ≤ P)
    {β : ℝ} (hβ : 0 < β) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ V : Finset ℕ,
      (∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * n) → V.card = n - 1 → strictMeasure n V < κ →
      (∑ q ∈ FreeQ τ P n V, ∑ h ∈ range q, |(Nfree V q h : ℝ) - 1|) ≤
        (3 * τ + 8 / P) * rho P * (47 * τ / 16) * (n : ℝ) ^ 2 + 3 * β * (n : ℝ) ^ 2 := by
  obtain ⟨κ, hκ, N₁, hemp⟩ := empty_sites hτ0 hτ hP hβ
  set W : ℝ := ((primorial P : ℕ) : ℝ) with hW
  have hW0 : 0 ≤ W := Nat.cast_nonneg _
  obtain ⟨N₂, hN₂⟩ := lower_order_absorb (a := 3 * τ * (1 + W)) (b := 0)
    (by positivity) (le_refl 0) hβ
  refine ⟨κ, hκ, max (max N₁ N₂) 3, fun n hn V hV hcard hmeas => ?_⟩
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hρ0 := (rho_pos P).le
  have he := hemp n hnN₁ V hV hmeas
  set Q := FreeQ τ P n V with hQ
  -- per denominator
  have hper : ∀ q ∈ Q, ∑ h ∈ range q, |(Nfree V q h : ℝ) - 1| ≤
      3 * τ * n + 2 * (((range q).filter (fun h => Nfree V q h = 0)).card : ℝ) := by
    intro q hq
    obtain ⟨hqK, -, -⟩ := mem_filter.1 hq
    obtain ⟨-, hq1, -⟩ := mem_filter.1 hqK
    have hq0 : 0 < q := by
      have : (0 : ℝ) < q := by nlinarith
      exact_mod_cast this
    rw [sum_congr rfl (fun h _ => abs_sub_one_nat (Nfree V q h)), sum_add_distrib, sum_sub_distrib,
      ← mul_sum, sum_boole]
    have hs : (∑ h ∈ range q, (Nfree V q h : ℝ)) = 2 * V.card := by
      have := sum_Nfree (V := V) hq0; exact_mod_cast this
    rw [hs, sum_const, card_range, hcard]
    have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hn1]
    simp only [nsmul_eq_mul, mul_one]
    nlinarith
  -- the number of free rough denominators
  set A := ⌊(2 - 3 * τ) * (n : ℝ)⌋₊ with hA
  set B := ⌊(2 - τ / 16) * (n : ℝ)⌋₊ with hB
  have hAr : (2 - 3 * τ) * (n : ℝ) - 1 ≤ A := by
    have := Nat.lt_floor_add_one ((2 - 3 * τ) * (n : ℝ)); linarith
  have hBr : (B : ℝ) ≤ (2 - τ / 16) * n := Nat.floor_le (by nlinarith)
  have hAB : A ≤ B := Nat.floor_le_floor (by nlinarith)
  have hQsub : Q ⊆ (Ioc A B).filter (fun x => Nat.Coprime x (primorial P)) := by
    intro q hq
    obtain ⟨hqK, hc, -⟩ := mem_filter.1 hq
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hqK
    refine mem_filter.2 ⟨mem_Ioc.2 ⟨?_, Nat.le_floor h2.le⟩, hc⟩
    have := Nat.floor_le (show 0 ≤ (2 - 3 * τ) * (n : ℝ) by nlinarith)
    have : (A : ℝ) < q := by linarith
    exact_mod_cast this
  have hQcard : (Q.card : ℝ) ≤ rho P * (47 * τ / 16 * n + 1) + W := by
    have h1 : (Q.card : ℝ) ≤ (((Ioc A B).filter (fun x => Nat.Coprime x (primorial P))).card : ℝ) := by
      exact_mod_cast card_le_card hQsub
    have h2 := card_rough_approx P A B hAB
    rw [abs_le] at h2
    have hBA : (B : ℝ) - A ≤ 47 * τ / 16 * n + 1 := by linarith
    have := mul_le_mul_of_nonneg_left hBA hρ0
    linarith [h2.2]
  have hρ1 : rho P ≤ 1 := by
    apply prod_le_one₀
    · intro p hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · intro p _; have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith
  have habs := hN₂ n hnN₂
  calc (∑ q ∈ Q, ∑ h ∈ range q, |(Nfree V q h : ℝ) - 1|)
      ≤ ∑ q ∈ Q, (3 * τ * n + 2 * (((range q).filter (fun h => Nfree V q h = 0)).card : ℝ)) :=
        sum_le_sum hper
    _ = (Q.card : ℝ) * (3 * τ * n) +
          2 * ∑ q ∈ Q, (((range q).filter (fun h => Nfree V q h = 0)).card : ℝ) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
    _ ≤ (rho P * (47 * τ / 16 * n + 1) + W) * (3 * τ * n) +
          2 * (4 / P * rho P * (47 * τ / 16) * (n : ℝ) ^ 2 + β * (n : ℝ) ^ 2) := by
        gcongr
    _ ≤ _ := by
        have e : (rho P * (47 * τ / 16 * n + 1) + W) * (3 * τ * n) =
            3 * τ * rho P * (47 * τ / 16) * (n : ℝ) ^ 2 + 3 * τ * (rho P + W) * n := by ring
        have h1 : 3 * τ * (rho P + W) * n ≤ 3 * τ * (1 + W) * n := by gcongr
        have h2 : 3 * τ * (1 + W) * n ≤ β * (n : ℝ) ^ 2 := by simpa using habs
        rw [e]
        have e2 : (3 * τ + 8 / P) * rho P * (47 * τ / 16) * (n : ℝ) ^ 2 =
            3 * τ * rho P * (47 * τ / 16) * (n : ℝ) ^ 2 + 2 * (4 / P * rho P * (47 * τ / 16) * (n : ℝ) ^ 2) := by
          ring
        rw [e2]; linarith

end HeightTwo

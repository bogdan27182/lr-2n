module

public import HeightTwo.PairCount

/-!
# The second grid lemma of Section 7: `U r ≥ 1` or `U (r + b) = 2`
-/

@[expose] public section

namespace HeightTwo

open Finset

lemma mem_model {m : ℕ} {U : ZMod m → ℝ} {n v : ℕ} (hv : v ∈ model m U n) :
    1 ≤ v ∧ v ≤ 2 * n ∧ (v : ℝ) < U (v : ZMod m) * n := by
  obtain ⟨hI, hU⟩ := mem_filter.1 hv
  exact ⟨(mem_Icc.1 hI).1, (mem_Icc.1 hI).2, hU⟩

set_option maxHeartbeats 4000000 in
/-- The good grid of the second grid lemma. -/
lemma step_good {m : ℕ} {U : ZMod m → ℝ} {n q h : ℕ} {bm rm : ZMod m} {x₁ X₀ ε γ : ℝ}
    (hn : 3 ≤ n) (hq1 : n < q) (hq2 : (q : ℝ) ≤ (1 + ε) * n) (hh1 : x₁ * n < h) (hhq : h < q)
    (hX₀ : (X₀ : ℝ) * n ≤ q - h) (hX₀1 : X₀ ≤ 1) (_hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hεγ : (1 + γ) * (1 + ε) ≤ 1 + X₀ / 10)
    (hqb : (q : ZMod m) = bm) (hhr : (h : ZMod m) = rm)
    (hUb : U bm ≤ 1) (hUr : U rm ≤ x₁) (hUrb : U (rm + bm) ≤ x₁ + 1)
    (hco : Nat.Coprime h q) :
    ∀ v ∈ model m U n, (1 + γ) / n ≤
      dnear ((v : ℝ) * ((invMod q (q - h) : ℕ) / q + 1 / (10 * n * q))) := by
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hqr : (n : ℝ) < q := by exact_mod_cast hq1
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1' : 1 < q := by omega
  have hco' : Nat.Coprime (q - h) q := (Nat.coprime_self_sub_left hhq.le).2 hco
  obtain ⟨hinv, -⟩ := invMod_spec hco' hq1'
  set ℓ := invMod q (q - h) with hℓ
  have h11 : (1 + γ) * (1 + ε) ≤ 11 / 10 := by linarith
  have hqn : (1 + γ) * q ≤ (1 + X₀ / 10) * n := by
    calc (1 + γ) * q ≤ (1 + γ) * ((1 + ε) * n) := mul_le_mul_of_nonneg_left hq2 (by linarith)
      _ = ((1 + γ) * (1 + ε)) * n := by ring
      _ ≤ (1 + X₀ / 10) * n := mul_le_mul_of_nonneg_right hεγ hn0.le
  intro v hv
  obtain ⟨hv1, hv2, hvU⟩ := mem_model hv
  have hvr : (v : ℝ) ≤ 2 * n := by exact_mod_cast hv2
  have hval : (v : ℝ) * ((ℓ : ℕ) / q + 1 / (10 * n * q)) = ((v * ℓ : ℕ) : ℝ) / q + v / (10 * n * q) := by
    push_cast; field_simp
  rw [hval]
  have hsh0 : 0 ≤ (v : ℝ) / (10 * n * q) := by positivity
  have hsh : (v : ℝ) / (10 * n * q) ≤ 1 / (5 * q) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  by_cases hfar : 2 / (q : ℝ) ≤ dnear (((v * ℓ : ℕ) : ℝ) / q)
  · have hlip := dnear_le_add (((v * ℓ : ℕ) : ℝ) / q) (((v * ℓ : ℕ) : ℝ) / q + v / (10 * n * q))
    rw [show ((v * ℓ : ℕ) : ℝ) / q - (((v * ℓ : ℕ) : ℝ) / q + v / (10 * n * q)) = -(v / (10 * n * q)) by ring,
      abs_neg, abs_of_nonneg hsh0] at hlip
    have : (1 + γ) / n ≤ 2 / q - 1 / (5 * q) := by
      rw [show (2 : ℝ) / q - 1 / (5 * q) = 9 / (5 * q) by field_simp; ring,
        div_le_div_iff₀ hn0 (by positivity)]
      nlinarith
    linarith
  · push Not at hfar
    obtain ⟨r, hr1, hr2, hdvd⟩ := residue_tiny (by omega) hinv hfar
    have hqhZ : ((q - h : ℕ) : ℤ) = q - h := by push_cast [hhq.le]; ring
    rw [hqhZ] at hdvd
    interval_cases r
    · -- `v ≡ h`
      exfalso
      have hd : (q : ℤ) ∣ (v : ℤ) - h := by
        have := dvd_sub hdvd (dvd_refl (q : ℤ))
        rwa [show (v : ℤ) - -1 * (q - h) - q = v - h by ring] at this
      obtain ⟨k, hk⟩ := hd
      have hk01 : k = 0 ∨ k = 1 := by
        have h1 : (v : ℤ) - h < 2 * q := by
          have : v < 2 * q := by omega
          have : h ≥ 0 := Nat.zero_le h
          omega
        have h2 : -(q : ℤ) < (v : ℤ) - h := by omega
        rcases le_or_gt k 0 with hk0 | hk0
        · left
          have : (q : ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hk0
          have : -(q : ℤ) < q * k := by linarith
          have : -1 < k := by
            by_contra hc; push Not at hc
            have : (q : ℤ) * k ≤ -q := by nlinarith
            linarith
          omega
        · right
          have : k < 2 := by
            by_contra hc; push Not at hc
            have : 2 * (q : ℤ) ≤ q * k := by nlinarith
            linarith
          omega
      rcases hk01 with rfl | rfl
      · have hvh : v = h := by omega
        rw [hvh, hhr] at hvU
        have : (h : ℝ) < x₁ * n := by nlinarith
        linarith
      · have hvh : v = h + q := by omega
        subst hvh
        have hc : ((h + q : ℕ) : ZMod m) = rm + bm := by push_cast; rw [hhr, hqb]
        rw [hc] at hvU
        push_cast at hvU
        have : (h : ℝ) + q < (x₁ + 1) * n := by nlinarith
        nlinarith
    · -- `q ∣ v`: then `v = q`
      exfalso
      have hd : (q : ℤ) ∣ (v : ℤ) := by simpa using hdvd
      have hd' : q ∣ v := by exact_mod_cast hd
      obtain ⟨k, rfl⟩ := hd'
      have hk : k = 1 := by
        rcases k with _ | _ | k
        · simp at hv1
        · rfl
        · exfalso
          have : q * (k + 1 + 1) ≥ 2 * q := by nlinarith
          omega
      subst hk
      rw [mul_one] at hvU hvr
      rw [hqb] at hvU
      have : (q : ℝ) < n := by nlinarith
      linarith
    · -- `v ≡ q - h`: the speed sits at residue `+1`
      have hd : (q : ℤ) ∣ (v : ℤ) - (q - h) := by simpa using hdvd
      obtain ⟨j, hj⟩ := hd
      have hj0 : 0 ≤ j := by
        by_contra hc; push Not at hc
        have : (q : ℤ) * j ≤ -q := by nlinarith
        have : (v : ℤ) ≥ 1 := by exact_mod_cast hv1
        linarith
      have hvge : (q : ℝ) - h ≤ v := by
        have : ((q : ℤ) - h) ≤ v := by nlinarith
        exact_mod_cast this
      -- `v ℓ = 1 + q k`
      have hdivl := Nat.div_add_mod ((q - h) * ℓ) q
      rw [hinv] at hdivl
      set t := (q - h) * ℓ / q
      have htZ : ((q : ℤ) - h) * ℓ = q * t + 1 := by
        have := congrArg (fun z : ℕ => (z : ℤ)) hdivl
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hhq.le, Nat.cast_one] at this
        linarith
      have hvl : ((v * ℓ : ℕ) : ℤ) = 1 + q * (j * ℓ + t) := by
        rw [Nat.cast_mul]
        have : (v : ℤ) = q * j + (q - h) := by linarith
        rw [this]; linear_combination htZ
      have hvlR : ((v * ℓ : ℕ) : ℝ) = 1 + q * ((j * ℓ + t : ℤ) : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hvl; push_cast at this ⊢; linarith
      have e : ((v * ℓ : ℕ) : ℝ) / q + v / (10 * n * q) =
          (1 / q + v / (10 * n * q)) + ((j * ℓ + t : ℤ) : ℝ) := by
        rw [hvlR]; field_simp; ring
      rw [e, dnear_add_int]
      have hpos : 0 ≤ 1 / (q : ℝ) + v / (10 * n * q) := by positivity
      have hhalf : 1 / (q : ℝ) + v / (10 * n * q) ≤ 1 / 2 := by
        have : 1 / (q : ℝ) + 1 / (5 * q) ≤ 1 / 2 := by
          rw [show 1 / (q : ℝ) + 1 / (5 * q) = 6 / (5 * q) by field_simp; ring,
            div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      have hge : (1 + γ) / n ≤ 1 / (q : ℝ) + v / (10 * n * q) := by
        have h1 : (1 + X₀ / 10) / q ≤ 1 / (q : ℝ) + v / (10 * n * q) := by
          rw [show 1 / (q : ℝ) + v / (10 * n * q) = (1 + v / (10 * n)) / q by field_simp]
          apply div_le_div_of_nonneg_right _ hq0.le
          have : X₀ * n ≤ v := by linarith
          have : X₀ / 10 ≤ v / (10 * n) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          linarith
        have h2 : (1 + γ) / n ≤ (1 + X₀ / 10) / q := by
          rw [div_le_div_iff₀ hn0 hq0]; linarith
        linarith
      exact le_trans hge (dnear_ge_self hpos hhalf)

set_option maxHeartbeats 8000000 in
/-- **Second grid lemma of Section 7.** If the model sets have vanishing strict
measure and `U b ≤ 1`, then `U r ≥ 1` or `U (r + b) = 2` (for `U ≤ 2`). -/
theorem model_step {m : ℕ} [NeZero m] (U : ZMod m → ℝ) (hzero : ModelZero m U) {bn : ℕ}
    (hbn : Nat.Coprime bn m) (hbm : bn < m) (hUb : U (bn : ZMod m) ≤ 1) {rn : ℕ} (hrm : rn < m)
    (hr : U (rn : ZMod m) < 1) (hrb : U ((rn : ZMod m) + (bn : ZMod m)) < 2) : False := by
  have hm0 : 0 < m := NeZero.pos m
  set M := max (max (U (rn : ZMod m)) (U ((rn : ZMod m) + (bn : ZMod m)) - 1)) 0 with hM
  have hM1 : M < 1 := max_lt (max_lt hr (by linarith)) (by norm_num)
  have hM0 : 0 ≤ M := le_max_right _ _
  set z₁ : ℝ := (2 * M + 1) / 3 with hz₁
  set z₂ : ℝ := (M + 2) / 3 with hz₂
  have hz₁0 : 0 ≤ z₁ := by positivity
  have hz : z₁ < z₂ := by rw [hz₁, hz₂]; linarith
  have hz₂1 : z₂ < 1 := by rw [hz₂]; linarith
  have hMz : M < z₁ := by rw [hz₁]; linarith
  set X₀ : ℝ := 1 - z₂ with hX₀
  have hX₀0 : 0 < X₀ := by linarith
  have hX₀1 : X₀ ≤ 1 := by linarith
  set ε : ℝ := X₀ / 40 with hε
  set γ : ℝ := X₀ / 40 with hγ
  have hε0 : 0 < ε := by positivity
  have hγ0 : 0 < γ := by positivity
  have hεγ : (1 + γ) * (1 + ε) ≤ 1 + X₀ / 10 := by rw [hε, hγ]; nlinarith
  obtain ⟨c₀, hc₀, N₁, hpc⟩ := pair_count hm0 hbm hbn hrm (y₁ := 1) (y₂ := 1 + ε) (z₁ := z₁) (z₂ := z₂)
    (by norm_num) (by linarith) hz₁0 hz
  set K : ℝ := 2 * (1 + ε) ^ 2 * (1 / 10 + γ / (2 * 2)) + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨n, hnN, hmeas⟩ := hzero (c₀ * (γ / 2) / K) (by positivity) (max N₁ 3)
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hnN
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hnN
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn0 : (0 : ℝ) < n := by linarith
  have hcount := hpc n hnN₁
  set Qb := (Ioc ⌊(1 : ℝ) * n⌋₊ ⌊(1 + ε) * n⌋₊).filter (fun x => x % m = bn) with hQb
  set Hb := (Ioc ⌊z₁ * n⌋₊ ⌊z₂ * n⌋₊).filter (fun x => x % m = rn) with hHb
  set G := Qb.sigma (fun q => Hb.filter (fun x => Nat.Coprime x q)) with hG
  have hGcard : c₀ * (n : ℝ) ^ 2 ≤ (G.card : ℝ) := by
    rw [hG, card_sigma]; push_cast; exact hcount
  have hfloor1 : ⌊(1 : ℝ) * n⌋₊ = n := by rw [one_mul]; exact Nat.floor_natCast n
  -- facts about a pair
  have hpair : ∀ x ∈ G, n < x.1 ∧ (x.1 : ℝ) ≤ (1 + ε) * n ∧ z₁ * n < x.2 ∧ (x.2 : ℝ) ≤ z₂ * n ∧
      x.2 < x.1 ∧ (x.1 : ZMod m) = (bn : ZMod m) ∧ (x.2 : ZMod m) = (rn : ZMod m) ∧
      Nat.Coprime x.2 x.1 := by
    rintro ⟨q, h⟩ hx
    obtain ⟨hqQ, hhH⟩ := mem_sigma.1 hx
    dsimp only at hqQ hhH ⊢
    obtain ⟨hqI, hqm⟩ := mem_filter.1 hqQ
    obtain ⟨hhH', hco⟩ := mem_filter.1 hhH
    obtain ⟨hhI, hhm⟩ := mem_filter.1 hhH'
    rw [hfloor1] at hqI
    obtain ⟨hq1, hq2⟩ := mem_Ioc.1 hqI
    obtain ⟨hh1, hh2⟩ := mem_Ioc.1 hhI
    have hq2' : (q : ℝ) ≤ (1 + ε) * n := by
      have := Nat.floor_le (show 0 ≤ (1 + ε) * (n : ℝ) by positivity)
      have : (q : ℝ) ≤ ⌊(1 + ε) * (n : ℝ)⌋₊ := by exact_mod_cast hq2
      linarith
    have hh1' : z₁ * n < h := by
      have := Nat.lt_floor_add_one (z₁ * (n : ℝ))
      have : ((⌊z₁ * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ h := by exact_mod_cast hh1
      push_cast at this; linarith
    have hh2' : (h : ℝ) ≤ z₂ * n := by
      have := Nat.floor_le (show 0 ≤ z₂ * (n : ℝ) by nlinarith)
      have : (h : ℝ) ≤ ⌊z₂ * (n : ℝ)⌋₊ := by exact_mod_cast hh2
      linarith
    have hhq : h < q := by
      have : (h : ℝ) < q := by
        have : (n : ℝ) < q := by exact_mod_cast hq1
        nlinarith
      exact_mod_cast this
    refine ⟨hq1, hq2', hh1', hh2', hhq, ?_, ?_, hco⟩
    · rw [← hqm, ZMod.natCast_mod]
    · rw [← hhm, ZMod.natCast_mod]
  -- the centres
  set Ctr := G.image (fun x => (invMod x.1 (x.1 - x.2), x.1)) with hCtr
  have hinj : Set.InjOn (fun x : (_ : ℕ) × ℕ => (invMod x.1 (x.1 - x.2), x.1)) G := by
    rintro ⟨q, h⟩ hx ⟨q', h'⟩ hx' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨heq1, rfl⟩ := heq
    obtain ⟨hq1, -, hh1, -, hhq, -, -, hco⟩ := hpair _ hx
    obtain ⟨-, -, hh1', -, hhq', -, -, hco'⟩ := hpair _ hx'
    dsimp only at hq1 hhq hco hhq' hco' hh1 hh1'
    have hq1' : 1 < q := by omega
    have hhpos : 1 ≤ h := by
      have : (0 : ℝ) < h := lt_of_le_of_lt (by positivity) hh1
      exact_mod_cast this
    have hhpos' : 1 ≤ h' := by
      have : (0 : ℝ) < h' := lt_of_le_of_lt (by positivity) hh1'
      exact_mod_cast this
    have := invMod_inj hq1' ((Nat.coprime_self_sub_left hhq.le).2 hco)
      ((Nat.coprime_self_sub_left hhq'.le).2 hco') (by omega) (by omega) heq1
    have : h = h' := by omega
    subst this; rfl
  have hCtrcard : (Ctr.card : ℝ) = G.card := by rw [hCtr, card_image_of_injOn hinj]
  have hmeas' := strictMeasure_ge_of_centres (n := n) (V := model m U n) (C := 2) (b := 1 + ε)
    (B := 1 / 10) (γ := γ) (by norm_num) (by positivity) (by norm_num) hγ0 (by omega)
    (fun v hv => by have := (mem_model hv).2.1; exact_mod_cast (show v ≤ 2 * n from this))
    Ctr (fun k => 1 / (10 * n * k.2))
    (fun k hk => by
      obtain ⟨⟨q, h⟩, hx, rfl⟩ := mem_image.1 hk
      obtain ⟨hq1, hq2, -, -, hhq, -, -, hco⟩ := hpair _ hx
      dsimp only at hq1 hq2 hhq hco ⊢
      have hq1' : 1 < q := by omega
      have hsp := invMod_spec ((Nat.coprime_self_sub_left hhq.le).2 hco) hq1'
      refine ⟨by omega, Nat.coprime_of_mul_modEq_one (q - h) (by
        unfold Nat.ModEq; rw [mul_comm, hsp.1, Nat.mod_eq_of_lt hq1']), hq2⟩)
    (fun k hk => by
      obtain ⟨⟨q, h⟩, hx, rfl⟩ := mem_image.1 hk
      obtain ⟨hq1, -, -, -, -, -, -, -⟩ := hpair _ hx
      dsimp only at hq1 ⊢
      have hqr : (n : ℝ) < q := by exact_mod_cast hq1
      have hq0 : (0 : ℝ) < q := by linarith
      rw [abs_of_nonneg (div_nonneg zero_le_one (by positivity)),
        div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hn0) hq0) (pow_pos hn0 2)]
      nlinarith)
    (fun k hk => by
      obtain ⟨⟨q, h⟩, hx, rfl⟩ := mem_image.1 hk
      obtain ⟨hq1, hq2, -, -, hhq, -, -, hco⟩ := hpair _ hx
      dsimp only at hq1 hq2 hhq hco ⊢
      have hq1' : 1 < q := by omega
      obtain ⟨hinv1, hinvq⟩ := invMod_spec ((Nat.coprime_self_sub_left hhq.le).2 hco) hq1'
      set ℓ := invMod q (q - h)
      have hℓ1 : 1 ≤ ℓ := by
        rcases Nat.eq_zero_or_pos ℓ with h0 | h0
        · rw [h0, mul_zero, Nat.zero_mod] at hinv1; omega
        · exact h0
      have hqr : (n : ℝ) < q := by exact_mod_cast hq1
      have hq0 : (0 : ℝ) < q := by linarith
      have hl1 : (1 : ℝ) / q ≤ ℓ / q := div_le_div_of_nonneg_right (by exact_mod_cast hℓ1) hq0.le
      have hlq : (ℓ : ℝ) / q + 1 / q ≤ 1 := by
        rw [← add_div, div_le_one hq0]; have : (ℓ : ℝ) + 1 ≤ q := by exact_mod_cast hinvq
        linarith
      have hy0 : 0 ≤ 1 / (10 * (n : ℝ) * q) := by positivity
      have hsmall : 1 / (10 * (n : ℝ) * q) + γ / (2 * 2 * (n : ℝ) ^ 2) ≤ 1 / q := by
        have h1 : 1 / (10 * (n : ℝ) * q) ≤ 1 / (2 * q) := by
          apply one_div_le_one_div_of_le (by positivity); nlinarith
        have h2 : γ / (2 * 2 * (n : ℝ) ^ 2) ≤ 1 / (2 * q) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : γ ≤ 1 := by rw [hγ]; linarith
          nlinarith
        have : 1 / (2 * (q : ℝ)) + 1 / (2 * q) = 1 / q := by field_simp; ring
        linarith
      constructor <;> nlinarith)
    (fun k hk v hv => by
      obtain ⟨⟨q, h⟩, hx, rfl⟩ := mem_image.1 hk
      obtain ⟨hq1, hq2, hh1, hh2, hhq, hqb, hhr, hco⟩ := hpair _ hx
      dsimp only at hq1 hq2 hh1 hh2 hhq hqb hhr hco ⊢
      have hX : X₀ * n ≤ (q : ℝ) - h := by
        have : (n : ℝ) < q := by exact_mod_cast hq1
        rw [hX₀]; nlinarith
      exact step_good hn3 hq1 hq2 hh1 hhq hX hX₀1 hε0.le hγ0.le hεγ hqb hhr hUb
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hMz.le)
        (by have : U ((rn : ZMod m) + (bn : ZMod m)) - 1 ≤ M :=
              le_trans (le_max_right _ _) (le_max_left _ _)
            linarith) hco v hv)
  have h1 : c₀ * (n : ℝ) ^ 2 * (γ / (2 * (n : ℝ) ^ 2)) ≤ (Ctr.card : ℝ) * (γ / (2 * (n : ℝ) ^ 2)) := by
    rw [hCtrcard]; exact mul_le_mul_of_nonneg_right hGcard (by positivity)
  have e : c₀ * (n : ℝ) ^ 2 * (γ / (2 * (n : ℝ) ^ 2)) = c₀ * (γ / 2) := by field_simp
  rw [e] at h1
  have h2 : c₀ * (γ / 2) ≤ K * strictMeasure n (model m U n) := le_trans h1 hmeas'
  have h3 : K * strictMeasure n (model m U n) < K * (c₀ * (γ / 2) / K) := mul_lt_mul_of_pos_left hmeas hK0
  rw [mul_div_cancel₀ _ hK0.ne'] at h3
  linarith

end HeightTwo

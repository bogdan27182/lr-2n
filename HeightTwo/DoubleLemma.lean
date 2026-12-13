module

public import HeightTwo.StepLemma

/-!
# The third grid lemma of Section 7: the doubling step
-/

@[expose] public section

namespace HeightTwo

open Finset

set_option maxHeartbeats 8000000 in
/-- The good grid of the doubling lemma. -/
lemma double_good {m : ℕ} {U : ZMod m → ℝ} {n q h : ℕ} {bm pm : ZMod m} {δ η γ : ℝ}
    (hn : 7 ≤ n) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 10) (hη : η = δ / 40) (hγ : γ = δ / 40)
    (hq1 : (1 + δ - η) * n < q) (hq2 : (q : ℝ) < (1 + δ) * n)
    (hh1 : (3 / 2 * δ - η) * n < h) (hh2 : (h : ℝ) < 3 / 2 * δ * n)
    (hqb : (q : ZMod m) = bm) (hhp : (h : ZMod m) = -pm * bm)
    (hUb : U bm ≤ 1) (hUp : U ((pm + 1) * bm) = 0) (hU2 : U ((2 * pm + 2) * bm) ≤ 2 - 2 * δ)
    (hco : Nat.Coprime h q) :
    ∀ v ∈ model m U n, (1 + γ) / n ≤
      dnear ((v : ℝ) * ((invMod q h : ℕ) / q + (3 / 4) / (n * q))) := by
  have hnr : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hη0 : 0 < η := by rw [hη]; positivity
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hqn : (n : ℝ) < q := by nlinarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1' : 1 < q := by
    have : (1 : ℝ) < q := by linarith
    exact_mod_cast this
  have hq7 : (7 : ℝ) ≤ q := by linarith
  have hhq : h < q := by
    have : (h : ℝ) < q := by nlinarith
    exact_mod_cast this
  obtain ⟨hinv, -⟩ := invMod_spec hco hq1'
  set ℓ := invMod q h with hℓ
  -- the threshold `q/n < 1 + δ` with margin
  have hthr : (1 + γ) * q ≤ (1 + γ) * (1 + δ) * n := by
    have := mul_le_mul_of_nonneg_left hq2.le (show (0 : ℝ) ≤ 1 + γ by linarith)
    linarith
  intro v hv
  obtain ⟨hv1, hv2, hvU⟩ := mem_model hv
  have hvr : (v : ℝ) ≤ 2 * n := by exact_mod_cast hv2
  have hval : (v : ℝ) * ((ℓ : ℕ) / q + (3 / 4) / (n * q)) = ((v * ℓ : ℕ) : ℝ) / q + 3 * v / (4 * n * q) := by
    push_cast; field_simp
  rw [hval]
  have hsh0 : 0 ≤ 3 * (v : ℝ) / (4 * n * q) := by positivity
  have hsh : 3 * (v : ℝ) / (4 * n * q) ≤ (3 / 2) / q := by
    rw [div_le_div_iff₀ (by positivity) hq0]; nlinarith
  -- a target in grid units: distance `≥ D / q` with `D ≥ (1+γ)(1+δ)` suffices
  have htarget : ∀ D : ℝ, (1 + γ) * (1 + δ) ≤ D → (1 + γ) / n ≤ D / q := by
    intro D hD
    rw [div_le_div_iff₀ hn0 hq0]; nlinarith
  have hγδ : (1 + γ) * (1 + δ) ≤ 1 + δ + δ / 20 := by rw [hγ]; nlinarith
  by_cases hfar : 3 / (q : ℝ) ≤ dnear (((v * ℓ : ℕ) : ℝ) / q)
  · have hlip := dnear_le_add (((v * ℓ : ℕ) : ℝ) / q) (((v * ℓ : ℕ) : ℝ) / q + 3 * v / (4 * n * q))
    rw [show ((v * ℓ : ℕ) : ℝ) / q - (((v * ℓ : ℕ) : ℝ) / q + 3 * v / (4 * n * q)) = -(3 * v / (4 * n * q)) by ring,
      abs_neg, abs_of_nonneg hsh0] at hlip
    have h1 := htarget (3 / 2) (by linarith)
    have : (3 : ℝ) / q - (3 / 2) / q = (3 / 2) / q := by ring
    linarith
  · push Not at hfar
    obtain ⟨r, hr1, hr2, hdvd⟩ := residue_small (by omega) hinv hfar
    obtain ⟨j, hj⟩ := hdvd
    -- `v = r h + j q`
    have hvZ : (v : ℤ) = r * h + q * j := by linarith
    -- `v ℓ = r + q k`
    have hdivl := Nat.div_add_mod (h * ℓ) q
    rw [hinv] at hdivl
    set t := h * ℓ / q
    have htZ : (h : ℤ) * ℓ = q * t + 1 := by
      have := congrArg (fun z : ℕ => (z : ℤ)) hdivl
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at this
      linarith
    have hvl : ((v * ℓ : ℕ) : ℤ) = r + q * (r * t + j * ℓ) := by
      rw [Nat.cast_mul, hvZ]; linear_combination r * htZ
    have hvlR : ((v * ℓ : ℕ) : ℝ) = r + q * ((r * t + j * ℓ : ℤ) : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hvl; push_cast at this ⊢; linarith
    have hpos : ((v * ℓ : ℕ) : ℝ) / q + 3 * v / (4 * n * q) =
        ((r : ℝ) / q + 3 * v / (4 * n * q)) + ((r * t + j * ℓ : ℤ) : ℝ) := by
      rw [hvlR]; field_simp; ring
    rw [hpos, dnear_add_int]
    have hvRZ : (v : ℝ) = r * h + q * j := by exact_mod_cast hvZ
    interval_cases r
    · -- residue `-2`: `v = j q - 2 h`
      have hj1 : 1 ≤ j := by
        by_contra hc; push Not at hc
        have : (v : ℝ) ≤ -2 * h := by
          have : (j : ℝ) ≤ 0 := by exact_mod_cast (by omega : j ≤ 0)
          nlinarith
        have : (1 : ℝ) ≤ v := by exact_mod_cast hv1
        nlinarith
      rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | hj3
      · -- `X ≈ 1 - 2δ`: distance `≈ 5/4`
        have hX : (v : ℝ) ≤ (1 - 2 * δ + 2 * η) * n := by
          push_cast at hvRZ; nlinarith
        have hdist : dnear (((-2 : ℤ) : ℝ) / q + 3 * v / (4 * n * q)) ≥ (5 / 4 + δ) / q := by
          have e : ((-2 : ℤ) : ℝ) / q + 3 * v / (4 * n * q) = -((2 - 3 * v / (4 * n)) / q) := by
            push_cast; field_simp; ring
          rw [e, dnear_neg]
          have hlo : (5 / 4 + δ) / q ≤ (2 - 3 * v / (4 * n)) / q := by
            apply div_le_div_of_nonneg_right _ hq0.le
            have : 3 * (v : ℝ) / (4 * n) ≤ 3 / 4 * (1 - 2 * δ + 2 * η) := by
              rw [div_le_iff₀ (by positivity)]; nlinarith
            rw [hη] at this; nlinarith
          have hnn : (0 : ℝ) ≤ (2 - 3 * (v : ℝ) / (4 * n)) / q := by
            apply div_nonneg _ hq0.le
            have : 3 * (v : ℝ) / (4 * n) ≤ 3 / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
            linarith
          have hhalf : (2 - 3 * (v : ℝ) / (4 * n)) / q ≤ 1 / 2 := by
            rw [div_le_iff₀ hq0]
            have : 0 ≤ 3 * (v : ℝ) / (4 * n) := by positivity
            nlinarith
          exact le_trans hlo (dnear_ge_self hnn hhalf)
        have := htarget (5 / 4 + δ) (by linarith)
        linarith
      · -- `v = 2q - 2h` has class `(2p+2) b` and height `≥ 2 - 2δ`: absent
        exfalso
        have hcls : (v : ZMod m) = (2 * pm + 2) * bm := by
          have : (v : ℤ) = 2 * q - 2 * h := by rw [hvZ]; ring
          have hv' : v = 2 * q - 2 * h := by omega
          rw [hv']
          rw [Nat.cast_sub (by omega)]; push_cast; rw [hqb, hhp]; ring
        rw [hcls] at hvU
        have hX : (2 - 2 * δ) * n ≤ (v : ℝ) := by
          push_cast at hvRZ; rw [hη] at hq1 hh1; nlinarith
        nlinarith
      · exfalso
        have : (3 : ℝ) ≤ j := by exact_mod_cast hj3
        push_cast at hvRZ
        nlinarith
    · -- residue `-1`: `v = j q - h`
      have hj1 : 1 ≤ j := by
        by_contra hc; push Not at hc
        have : (j : ℝ) ≤ 0 := by exact_mod_cast (by omega : j ≤ 0)
        have : (1 : ℝ) ≤ v := by exact_mod_cast hv1
        push_cast at hvRZ; nlinarith
      rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | hj2
      · -- `v = q - h` has class `(p+1) b` with `U = 0`: absent
        exfalso
        have hv' : v = q - h := by omega
        have hcls : (v : ZMod m) = (pm + 1) * bm := by
          rw [hv', Nat.cast_sub hhq.le, hqb, hhp]; ring
        rw [hcls, hUp, zero_mul] at hvU
        have : (0 : ℝ) < v := by exact_mod_cast hv1
        linarith
      · exfalso
        have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
        push_cast at hvRZ
        rw [hη] at hq1
        nlinarith
    · -- residue `0`: `q ∣ v`, so `v = q`, absent since `U b ≤ 1`
      exfalso
      have hv' : (v : ℤ) = q * j := by linarith
      have hj1 : j = 1 := by
        have h1 : (1 : ℤ) ≤ v := by exact_mod_cast hv1
        have h2 : (v : ℤ) < 2 * q := by
          have : (v : ℝ) < 2 * q := by nlinarith
          exact_mod_cast this
        rcases (show j ≤ 0 ∨ j = 1 ∨ 2 ≤ j by omega) with hj | hj | hj
        · nlinarith
        · exact hj
        · nlinarith
      subst hj1
      have hvq : v = q := by omega
      rw [hvq, hqb] at hvU
      nlinarith
    · -- residue `+1`: `v = h + j q` with `j ≥ 0`
      have hj0 : 0 ≤ j := by
        by_contra hc; push Not at hc
        have : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
        have : (1 : ℝ) ≤ v := by exact_mod_cast hv1
        push_cast at hvRZ; nlinarith
      have hX : (3 / 2 * δ - η) * n ≤ (v : ℝ) := by
        have : (0 : ℝ) ≤ j := by exact_mod_cast hj0
        push_cast at hvRZ; nlinarith
      have e : ((1 : ℤ) : ℝ) / q + 3 * v / (4 * n * q) = (1 + 3 * v / (4 * n)) / q := by
        push_cast; field_simp
      rw [e]
      have hnn : (0 : ℝ) ≤ (1 + 3 * (v : ℝ) / (4 * n)) / q := by positivity
      have hhalf : (1 + 3 * (v : ℝ) / (4 * n)) / q ≤ 1 / 2 := by
        rw [div_le_iff₀ hq0]
        have : 3 * (v : ℝ) / (4 * n) ≤ 3 / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
        nlinarith
      have hlo : (1 + γ) * (1 + δ) ≤ 1 + 3 * v / (4 * n) := by
        have : 3 / 4 * (3 / 2 * δ - η) ≤ 3 * (v : ℝ) / (4 * n) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        rw [hη] at this; rw [hγ]; nlinarith
      exact le_trans (htarget _ hlo) (dnear_ge_self hnn hhalf)
    · -- residue `+2`: distance at least `2`
      have hj0 : 0 ≤ j := by
        by_contra hc; push Not at hc
        have : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
        have : (1 : ℝ) ≤ v := by exact_mod_cast hv1
        push_cast at hvRZ; nlinarith
      have e : ((2 : ℤ) : ℝ) / q + 3 * v / (4 * n * q) = (2 + 3 * v / (4 * n)) / q := by
        push_cast; field_simp
      rw [e]
      have hnn : (0 : ℝ) ≤ (2 + 3 * (v : ℝ) / (4 * n)) / q := by positivity
      have hhalf : (2 + 3 * (v : ℝ) / (4 * n)) / q ≤ 1 / 2 := by
        rw [div_le_iff₀ hq0]
        have : 3 * (v : ℝ) / (4 * n) ≤ 3 / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
        nlinarith
      have hlo : (1 + γ) * (1 + δ) ≤ 2 + 3 * v / (4 * n) := by
        have : 0 ≤ 3 * (v : ℝ) / (4 * n) := by positivity
        linarith
      exact le_trans (htarget _ hlo) (dnear_ge_self hnn hhalf)

set_option maxHeartbeats 8000000 in
/-- **Third grid lemma of Section 7 (doubling).** If the model sets have vanishing
strict measure, `U b ≤ 1` and `U ((p+1) b) = 0`, then `U ((2p+2) b) = 2`
(stated as: `U ((2p+2) b) < 2` is impossible). -/
theorem model_double {m : ℕ} [NeZero m] (U : ZMod m → ℝ) (hzero : ModelZero m U) {bn : ℕ}
    (hbn : Nat.Coprime bn m) (hbm : bn < m) (hUb : U (bn : ZMod m) ≤ 1) (p : ZMod m)
    (hp : U ((p + 1) * (bn : ZMod m)) = 0) (hp2 : U ((2 * p + 2) * (bn : ZMod m)) < 2) : False := by
  have hm0 : 0 < m := NeZero.pos m
  set rn := (-p * (bn : ZMod m)).val with hrn
  have hrm : rn < m := ZMod.val_lt _
  have hrZ : (rn : ZMod m) = -p * (bn : ZMod m) := ZMod.natCast_zmod_val _
  set δ : ℝ := min (1 / 10) ((2 - U ((2 * p + 2) * (bn : ZMod m))) / 2) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 10 := min_le_left _ _
  have hU2 : U ((2 * p + 2) * (bn : ZMod m)) ≤ 2 - 2 * δ := by
    have := min_le_right (1 / 10 : ℝ) ((2 - U ((2 * p + 2) * (bn : ZMod m))) / 2); linarith
  set η : ℝ := δ / 40 with hη
  set γ : ℝ := δ / 40 with hγ
  have hη0 : 0 < η := by positivity
  have hγ0 : 0 < γ := by positivity
  obtain ⟨c₀, hc₀, N₁, hpc⟩ := pair_count hm0 hbm hbn hrm (y₁ := 1 + δ - η) (y₂ := 1 + δ - η / 2)
    (z₁ := 3 / 2 * δ - η) (z₂ := 3 / 2 * δ - η / 2) (by linarith) (by linarith) (by linarith)
    (by linarith)
  set K : ℝ := 2 * (1 + δ) ^ 2 * (3 / 4 + γ / (2 * 2)) + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨n, hnN, hmeas⟩ := hzero (c₀ * (γ / 2) / K) (by positivity) (max N₁ 7)
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hnN
  have hn7 : 7 ≤ n := le_trans (le_max_right _ _) hnN
  have hnr : (7 : ℝ) ≤ n := by exact_mod_cast hn7
  have hn0 : (0 : ℝ) < n := by linarith
  have hcount := hpc n hnN₁
  set Qb := (Ioc ⌊(1 + δ - η) * n⌋₊ ⌊(1 + δ - η / 2) * n⌋₊).filter (fun x => x % m = bn) with hQb
  set Hb := (Ioc ⌊(3 / 2 * δ - η) * n⌋₊ ⌊(3 / 2 * δ - η / 2) * n⌋₊).filter
    (fun x => x % m = rn) with hHb
  set G := Qb.sigma (fun q => Hb.filter (fun x => Nat.Coprime x q)) with hG
  have hGcard : c₀ * (n : ℝ) ^ 2 ≤ (G.card : ℝ) := by
    rw [hG, card_sigma]; push_cast; exact hcount
  have hpair : ∀ x ∈ G, (1 + δ - η) * n < x.1 ∧ (x.1 : ℝ) < (1 + δ) * n ∧
      (3 / 2 * δ - η) * n < x.2 ∧ (x.2 : ℝ) < 3 / 2 * δ * n ∧ x.2 < x.1 ∧ n < x.1 ∧
      (x.1 : ZMod m) = (bn : ZMod m) ∧ (x.2 : ZMod m) = -p * (bn : ZMod m) ∧
      Nat.Coprime x.2 x.1 := by
    rintro ⟨q, h⟩ hx
    obtain ⟨hqQ, hhH⟩ := mem_sigma.1 hx
    dsimp only at hqQ hhH ⊢
    obtain ⟨hqI, hqm⟩ := mem_filter.1 hqQ
    obtain ⟨hhH', hco⟩ := mem_filter.1 hhH
    obtain ⟨hhI, hhm⟩ := mem_filter.1 hhH'
    obtain ⟨hq1, hq2⟩ := mem_Ioc.1 hqI
    obtain ⟨hh1, hh2⟩ := mem_Ioc.1 hhI
    have hq1' : (1 + δ - η) * n < q := by
      have := Nat.lt_floor_add_one ((1 + δ - η) * (n : ℝ))
      have : ((⌊(1 + δ - η) * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hq1
      push_cast at this; linarith
    have hq2' : (q : ℝ) < (1 + δ) * n := by
      have := Nat.floor_le (show 0 ≤ (1 + δ - η / 2) * (n : ℝ) from
        mul_nonneg (by linarith) hn0.le)
      have : (q : ℝ) ≤ ⌊(1 + δ - η / 2) * (n : ℝ)⌋₊ := by exact_mod_cast hq2
      nlinarith
    have hh1' : (3 / 2 * δ - η) * n < h := by
      have := Nat.lt_floor_add_one ((3 / 2 * δ - η) * (n : ℝ))
      have : ((⌊(3 / 2 * δ - η) * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ h := by exact_mod_cast hh1
      push_cast at this; linarith
    have hh2' : (h : ℝ) < 3 / 2 * δ * n := by
      have := Nat.floor_le (show 0 ≤ (3 / 2 * δ - η / 2) * (n : ℝ) from
        mul_nonneg (by linarith) hn0.le)
      have : (h : ℝ) ≤ ⌊(3 / 2 * δ - η / 2) * (n : ℝ)⌋₊ := by exact_mod_cast hh2
      nlinarith
    have hnq : n < q := by
      have : (n : ℝ) < q := by nlinarith
      exact_mod_cast this
    have hhq : h < q := by
      have : (h : ℝ) < q := by nlinarith
      exact_mod_cast this
    refine ⟨hq1', hq2', hh1', hh2', hhq, hnq, ?_, ?_, hco⟩
    · rw [← hqm, ZMod.natCast_mod]
    · rw [← hrZ, ← hhm, ZMod.natCast_mod]
  -- the centres
  set Ctr := G.image (fun x => (invMod x.1 x.2, x.1)) with hCtr
  have hinj : Set.InjOn (fun x : (_ : ℕ) × ℕ => (invMod x.1 x.2, x.1)) G := by
    rintro ⟨q, h⟩ hx ⟨q', h'⟩ hx' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨heq1, rfl⟩ := heq
    obtain ⟨-, -, -, -, hhq, hnq, -, -, hco⟩ := hpair _ hx
    obtain ⟨-, -, -, -, hhq', -, -, -, hco'⟩ := hpair _ hx'
    dsimp only at hhq hnq hco hhq' hco'
    have hq1' : 1 < q := by omega
    have := invMod_inj hq1' hco hco' hhq hhq' heq1
    subst this; rfl
  have hCtrcard : (Ctr.card : ℝ) = G.card := by rw [hCtr, card_image_of_injOn hinj]
  have hmeas' := strictMeasure_ge_of_centres (n := n) (V := model m U n) (C := 2) (b := 1 + δ)
    (B := 3 / 4) (γ := γ) (by norm_num) (by positivity) (by norm_num) hγ0 (by omega)
    (fun v hv => by have := (mem_model hv).2.1; exact_mod_cast (show v ≤ 2 * n from this))
    Ctr (fun k => (3 / 4) / (n * k.2))
    (fun k hk => by
      obtain ⟨⟨q, h⟩, hx, rfl⟩ := mem_image.1 hk
      obtain ⟨-, hq2, -, -, hhq, hnq, -, -, hco⟩ := hpair _ hx
      dsimp only at hq2 hhq hnq hco ⊢
      have hq1' : 1 < q := by omega
      have hsp := invMod_spec hco hq1'
      refine ⟨by omega, Nat.coprime_of_mul_modEq_one h (by
        unfold Nat.ModEq; rw [mul_comm, hsp.1, Nat.mod_eq_of_lt hq1']), hq2.le⟩)
    (fun k hk => by
      obtain ⟨⟨q, h⟩, hx, rfl⟩ := mem_image.1 hk
      obtain ⟨-, -, -, -, -, hnq, -, -, -⟩ := hpair _ hx
      dsimp only at hnq ⊢
      have hqr : (n : ℝ) < q := by exact_mod_cast hnq
      have hq0 : (0 : ℝ) < q := by linarith
      rw [abs_of_nonneg (div_nonneg (by norm_num) (by positivity)),
        div_le_div_iff₀ (mul_pos hn0 hq0) (pow_pos hn0 2)]
      nlinarith)
    (fun k hk => by
      obtain ⟨⟨q, h⟩, hx, rfl⟩ := mem_image.1 hk
      obtain ⟨-, hq2, -, -, hhq, hnq, -, -, hco⟩ := hpair _ hx
      dsimp only at hq2 hhq hnq hco ⊢
      have hq1' : 1 < q := by omega
      obtain ⟨hinv1, hinvq⟩ := invMod_spec hco hq1'
      set ℓ := invMod q h
      have hℓ1 : 1 ≤ ℓ := by
        rcases Nat.eq_zero_or_pos ℓ with h0 | h0
        · rw [h0, mul_zero, Nat.zero_mod] at hinv1; omega
        · exact h0
      have hqr : (n : ℝ) < q := by exact_mod_cast hnq
      have hq0 : (0 : ℝ) < q := by linarith
      have hl1 : (1 : ℝ) / q ≤ ℓ / q := div_le_div_of_nonneg_right (by exact_mod_cast hℓ1) hq0.le
      have hlq : (ℓ : ℝ) / q + 1 / q ≤ 1 := by
        rw [← add_div, div_le_one hq0]; have : (ℓ : ℝ) + 1 ≤ q := by exact_mod_cast hinvq
        linarith
      have hy0 : 0 ≤ (3 / 4) / ((n : ℝ) * q) := by positivity
      have hsmall : (3 / 4) / ((n : ℝ) * q) + γ / (2 * 2 * (n : ℝ) ^ 2) ≤ 1 / q := by
        have h1 : (3 / 4) / ((n : ℝ) * q) ≤ 1 / (2 * q) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have h2 : γ / (2 * 2 * (n : ℝ) ^ 2) ≤ 1 / (2 * q) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : γ ≤ 1 / 400 := by rw [hγ]; linarith
          have : (q : ℝ) ≤ 2 * n := by nlinarith
          nlinarith
        have : 1 / (2 * (q : ℝ)) + 1 / (2 * q) = 1 / q := by field_simp; ring
        linarith
      constructor <;> nlinarith)
    (fun k hk v hv => by
      obtain ⟨⟨q, h⟩, hx, rfl⟩ := mem_image.1 hk
      obtain ⟨hq1, hq2, hh1, hh2, -, -, hqb, hhp, hco⟩ := hpair _ hx
      dsimp only at hq1 hq2 hh1 hh2 hqb hhp hco ⊢
      exact double_good hn7 hδ0 hδ1 hη hγ hq1 hq2 hh1 hh2 hqb hhp hUb hp hU2 hco v hv)
  have h1 : c₀ * (n : ℝ) ^ 2 * (γ / (2 * (n : ℝ) ^ 2)) ≤ (Ctr.card : ℝ) * (γ / (2 * (n : ℝ) ^ 2)) := by
    rw [hCtrcard]; exact mul_le_mul_of_nonneg_right hGcard (by positivity)
  have e : c₀ * (n : ℝ) ^ 2 * (γ / (2 * (n : ℝ) ^ 2)) = c₀ * (γ / 2) := by field_simp
  rw [e] at h1
  have h2 : c₀ * (γ / 2) ≤ K * strictMeasure n (model m U n) := le_trans h1 hmeas'
  have h3 : K * strictMeasure n (model m U n) < K * (c₀ * (γ / 2) / K) := mul_lt_mul_of_pos_left hmeas hK0
  rw [mul_div_cancel₀ _ hK0.ne'] at h3
  linarith

end HeightTwo

module

public import HeightTwo.Rough
public import HeightTwo.FreeDenom

/-!
# Proposition 3.1, Step 1: a rare pattern above `2n`
-/

@[expose] public section

namespace HeightTwo

open Finset

/-- The signed count `N_q(h) = A(h) + A(q - h)` for `0 ≤ h < q`. -/
def Ncount (S : Finset ℕ) (q h : ℕ) : ℕ :=
  (if h ∈ S then 1 else 0) + (if q - h ∈ S then 1 else 0)

lemma Ncount_le_two (S : Finset ℕ) (q h : ℕ) : Ncount S q h ≤ 2 := by
  unfold Ncount; split_ifs <;> omega

/-- Doubling is a bijection of `[0, q)` for odd `q`. -/
lemma double_injOn {q : ℕ} (hq : q % 2 = 1) :
    Set.InjOn (fun h => (2 * h) % q) (range q : Set ℕ) := by
  intro h hh h' hh' heq
  simp only [coe_range, Set.mem_Iio] at hh hh'
  simp only at heq
  have h1 : 2 * h ≡ 2 * h' [MOD q] := heq
  have hco : Nat.Coprime 2 q := Nat.coprime_two_left.2 (Nat.odd_iff.2 hq)
  have h2 : h ≡ h' [MOD q] := Nat.ModEq.cancel_left_of_coprime (by
    rw [Nat.gcd_comm]; exact hco) h1
  unfold Nat.ModEq at h2
  rwa [Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hh'] at h2

lemma double_image {q : ℕ} (hq : q % 2 = 1) :
    (range q).image (fun h => (2 * h) % q) = range q := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨h, -, rfl⟩ := mem_image.1 hx
    exact mem_range.2 (Nat.mod_lt _ (by omega))
  · rw [card_image_of_injOn (double_injOn hq)]

/-- Sum of the counts over all residues. -/
lemma sum_Ncount {S : Finset ℕ} {q : ℕ} (hS : ∀ v ∈ S, 1 ≤ v ∧ v < q) :
    ∑ h ∈ range q, Ncount S q h = 2 * S.card := by
  unfold Ncount
  rw [sum_add_distrib, sum_boole, sum_boole]
  have h1 : (range q).filter (fun h => h ∈ S) = S := by
    ext v; simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨-, hv⟩; exact hv
    · intro hv; exact ⟨(hS v hv).2, hv⟩
  have h2 : ((range q).filter (fun h => q - h ∈ S)).card = S.card := by
    apply card_bij (fun h _ => q - h)
    · intro h hh; exact (mem_filter.1 hh).2
    · intro h hh h' hh' heq
      have := mem_range.1 (mem_filter.1 hh).1
      have := mem_range.1 (mem_filter.1 hh').1
      have := hS _ (mem_filter.1 hh).2
      omega
    · intro v hv
      refine ⟨q - v, mem_filter.2 ⟨mem_range.2 (by have := hS v hv; omega), ?_⟩, ?_⟩
      · have := hS v hv
        rw [show q - (q - v) = v by omega]; exact hv
      · have := hS v hv; omega
  rw [h1, h2]; push_cast; ring

/-- **The counting identity at one denominator.** -/
lemma viol_le_empty {S : Finset ℕ} {q : ℕ} (hq : q % 2 = 1) (hS : ∀ v ∈ S, 1 ≤ v ∧ v < q)
    (hcard : 2 * S.card ≤ q) :
    ((range q).filter (fun h => 1 ≤ Ncount S q h ∧ Ncount S q ((2 * h) % q) = 2)).card ≤
      ((range q).filter (fun h => Ncount S q h = 0 ∧ Ncount S q ((2 * h) % q) ≤ 1)).card := by
  set N := Ncount S q
  -- `#{N = 2} ≤ #{N = 0}`
  have hsum := sum_Ncount hS
  have h20 : ((range q).filter (fun h => N h = 2)).card ≤ ((range q).filter (fun h => N h = 0)).card := by
    have hz : ∑ h ∈ range q, ((N h : ℤ) - 1) =
        ((range q).filter (fun h => N h = 2)).card - ((range q).filter (fun h => N h = 0)).card := by
      have : ∀ h ∈ range q, ((N h : ℤ) - 1) =
          (if N h = 2 then 1 else 0) - (if N h = 0 then 1 else 0) := by
        intro h _
        have hN : N h ≤ 2 := Ncount_le_two S q h
        rcases (show N h = 0 ∨ N h = 1 ∨ N h = 2 by omega) with e | e | e <;> rw [e] <;> norm_num
      rw [sum_congr rfl this, sum_sub_distrib, sum_boole, sum_boole]
    have hz2 : ∑ h ∈ range q, ((N h : ℤ) - 1) = 2 * S.card - q := by
      rw [sum_sub_distrib]
      have : (∑ h ∈ range q, (N h : ℤ)) = 2 * S.card := by exact_mod_cast hsum
      rw [this]; simp
    omega
  -- doubling preserves the number of `h` with `N = 2`
  have hD : ((range q).filter (fun h => N ((2 * h) % q) = 2)).card =
      ((range q).filter (fun h => N h = 2)).card := by
    apply card_bij (fun h _ => (2 * h) % q)
    · intro h hh
      obtain ⟨-, hN⟩ := mem_filter.1 hh
      exact mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ (by omega)), hN⟩
    · intro h hh h' hh' heq
      exact double_injOn hq (mem_coe.2 (mem_filter.1 hh).1) (mem_coe.2 (mem_filter.1 hh').1) heq
    · intro x hx
      obtain ⟨hxr, hN⟩ := mem_filter.1 hx
      have : x ∈ (range q).image (fun h => (2 * h) % q) := by rw [double_image hq]; exact hxr
      obtain ⟨h, hh, rfl⟩ := mem_image.1 this
      exact ⟨h, mem_filter.2 ⟨hh, hN⟩, rfl⟩
  have hA := card_filter_add_card_filter_not
    (s := (range q).filter (fun h => N ((2 * h) % q) = 2)) (p := fun h => 1 ≤ N h)
  have hB := card_filter_add_card_filter_not
    (s := (range q).filter (fun h => N h = 0)) (p := fun h => N ((2 * h) % q) = 2)
  have e1 : ((range q).filter (fun h => N ((2 * h) % q) = 2)).filter (fun h => 1 ≤ N h) =
      (range q).filter (fun h => 1 ≤ N h ∧ N ((2 * h) % q) = 2) := by
    ext h; simp only [mem_filter]; tauto
  have e2 : ((range q).filter (fun h => N ((2 * h) % q) = 2)).filter (fun h => ¬ 1 ≤ N h) =
      ((range q).filter (fun h => N h = 0)).filter (fun h => N ((2 * h) % q) = 2) := by
    ext h; simp only [mem_filter]; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, by omega⟩
  have e3 : ((range q).filter (fun h => N h = 0)).filter (fun h => ¬ N ((2 * h) % q) = 2) =
      (range q).filter (fun h => N h = 0 ∧ N ((2 * h) % q) ≤ 1) := by
    ext h; simp only [mem_filter]
    have : N ((2 * h) % q) ≤ 2 := Ncount_le_two S q _
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by omega⟩
  rw [e1, e2] at hA
  rw [e3] at hB
  omega

/-- A speed near the grid point `ℓ/q` (with `h ℓ ≡ 1`) is congruent to a small
multiple of `h`. -/
lemma residue_small {q h ℓ v : ℕ} (hq : 0 < q) (hhl : h * ℓ % q = 1)
    (hlt : dnear (((v * ℓ : ℕ) : ℝ) / q) < 3 / q) :
    ∃ r : ℤ, -2 ≤ r ∧ r ≤ 2 ∧ (q : ℤ) ∣ (v : ℤ) - r * h := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨j, hj⟩ := exists_near_of_dnear_lt (((v * ℓ : ℕ) : ℝ)) hqr 3 hlt
  set r : ℤ := ((v * ℓ : ℕ) : ℤ) - j * q with hr
  have hrabs : |r| < 3 := by
    have : |((r : ℤ) : ℝ)| < 3 := by rw [hr]; push_cast at hj ⊢; exact hj
    exact_mod_cast this
  rw [abs_lt] at hrabs
  refine ⟨r, by omega, by omega, ?_⟩
  -- `h ℓ = 1 + t q`
  have hdiv := Nat.div_add_mod (h * ℓ) q
  rw [hhl] at hdiv
  set t := h * ℓ / q
  refine ⟨j * h - v * t, ?_⟩
  have e1 : ((h * ℓ : ℕ) : ℤ) = q * t + 1 := by exact_mod_cast hdiv.symm
  push_cast at e1 hr
  linear_combination (-(v : ℤ)) * e1 - (h : ℤ) * hr

lemma eq_of_dvd_sub_lt {q a b : ℕ} (ha : a < q) (hb : b < q) (h : (q : ℤ) ∣ (a : ℤ) - b) :
    a = b := by
  have : (a : ℤ) - b = 0 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
  omega

set_option maxHeartbeats 2000000 in
/-- **The good grid of Step 1.** -/
lemma step1_good_grid {n q h : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 1000) (hn3 : 3 ≤ n)
    {V : Finset ℕ} (hV : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * n)
    (hq1 : (2 + δ) * n < q) (hq2 : (q : ℝ) < (2 + 2 * δ) * n) (hqodd : q % 2 = 1)
    (hh1 : 1 ≤ h) (hhq : h < q) (_hco : Nat.Coprime h q)
    (hN0 : Ncount V q h = 0) (hN2 : Ncount V q ((2 * h) % q) ≤ 1)
    (hm1 : Real.sqrt δ * n ≤ ((2 * h) % q : ℕ)) (hm2 : Real.sqrt δ * n ≤ ((q - (2 * h) % q : ℕ) : ℝ))
    {ℓ : ℕ} (hhl : h * ℓ % q = 1) :
    ∃ y : ℝ, |y| ≤ 4 * Real.sqrt δ / (n * q) ∧
      ∀ v ∈ V, (1 + δ / 2) / n ≤ dnear ((v : ℝ) * ((ℓ : ℝ) / q + y)) := by
  have hnr : (0 : ℝ) < n := by
    have h1 : (0 : ℝ) < (2 + 2 * δ) * n := lt_of_le_of_lt (Nat.cast_nonneg q) hq2
    by_contra hc; push Not at hc; nlinarith
  have hqr : (0 : ℝ) < q := by nlinarith
  have hq0 : 0 < q := by exact_mod_cast hqr
  have hsq : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
  have hsq2 : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ0.le
  have hsqs : Real.sqrt δ ≤ 1 / 30 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  -- the two candidates at residue `±2`
  set c₂ := (2 * h) % q with hc₂
  have hc₂q : c₂ < q := Nat.mod_lt _ hq0
  have hqc : (2 * n : ℝ) < q := by nlinarith
  have hqc' : 2 * n < q := by exact_mod_cast hqc
  -- choose the sign of the shift
  set s : ℝ := if c₂ ∈ V then 1 else -1 with hs
  refine ⟨s * (4 * Real.sqrt δ / (n * q)), ?_, ?_⟩
  · rw [abs_mul]
    have : |s| = 1 := by rw [hs]; split_ifs <;> simp
    rw [this, one_mul, abs_of_nonneg (by positivity)]
  intro v hv
  obtain ⟨hv1, hv2⟩ := hV v hv
  have hvq : v < q := by omega
  have hvr : (v : ℝ) ≤ 2 * n := by exact_mod_cast hv2
  have hval : (v : ℝ) * ((ℓ : ℝ) / q + s * (4 * Real.sqrt δ / (n * q))) =
      ((v * ℓ : ℕ) : ℝ) / q + s * (4 * Real.sqrt δ * v / (n * q)) := by
    push_cast; field_simp
  rw [hval]
  have hshift : |s * (4 * Real.sqrt δ * v / (n * q))| ≤ 8 * Real.sqrt δ / q := by
    rw [abs_mul]
    have : |s| = 1 := by rw [hs]; split_ifs <;> simp
    rw [this, one_mul, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hqr]
    have := mul_le_mul_of_nonneg_left hvr (show 0 ≤ 4 * Real.sqrt δ * q by positivity)
    nlinarith
  have htarget : (1 + δ / 2) / n ≤ (2 + 4 * δ) / q := by
    rw [div_le_div_iff₀ hnr hqr]
    have := mul_lt_mul_of_pos_left hq2 (show (0 : ℝ) < 1 + δ / 2 by positivity)
    nlinarith
  by_cases hfar : 3 / (q : ℝ) ≤ dnear (((v * ℓ : ℕ) : ℝ) / q)
  · -- residue of absolute value at least three
    have hlip := dnear_le_add (((v * ℓ : ℕ) : ℝ) / q)
      (((v * ℓ : ℕ) : ℝ) / q + s * (4 * Real.sqrt δ * v / (n * q)))
    have : |((v * ℓ : ℕ) : ℝ) / q - (((v * ℓ : ℕ) : ℝ) / q + s * (4 * Real.sqrt δ * v / (n * q)))| =
        |s * (4 * Real.sqrt δ * v / (n * q))| := by rw [← abs_neg]; ring_nf
    rw [this] at hlip
    have h3 : (2 + 4 * δ) / q ≤ 3 / q - 8 * Real.sqrt δ / q := by
      rw [← sub_div]; apply div_le_div_of_nonneg_right _ hqr.le; nlinarith
    linarith
  · push Not at hfar
    obtain ⟨r, hr1, hr2, hdvd⟩ := residue_small hq0 hhl hfar
    -- `v` is one of the five candidates; only `c₂` or `q - c₂` is possible
    have hNh : h ∉ V ∧ q - h ∉ V := by
      unfold Ncount at hN0; split_ifs at hN0 with h1 h2 <;> simp_all
    have hc₂0 : c₂ ≠ 0 := by
      intro h0
      have : q ∣ 2 * h := Nat.dvd_of_mod_eq_zero h0
      have hco2 : Nat.Coprime q 2 := Nat.coprime_two_right.2 (Nat.odd_iff.2 hqodd)
      have : q ∣ h := hco2.dvd_of_dvd_mul_left this
      have := Nat.le_of_dvd (by omega) this; omega
    have hdiv2 := Nat.div_add_mod (2 * h) q
    set k := 2 * h / q with hk
    have hdiv2Z : (2 : ℤ) * h = q * (k : ℤ) + c₂ := by
      rw [hc₂]; exact_mod_cast hdiv2.symm
    have key : ∀ c : ℕ, c < q → (q : ℤ) ∣ (c : ℤ) - r * h → v = c := fun c hc h2 =>
      eq_of_dvd_sub_lt hvq hc (by
        have := dvd_sub hdvd h2
        rwa [show (v : ℤ) - r * h - (c - r * h) = v - c by ring] at this)
    have hcases : v = c₂ ∨ v = q - c₂ := by
      interval_cases r
      · right
        apply key (q - c₂) (by omega)
        refine ⟨1 + (k : ℤ), ?_⟩
        push_cast [hc₂q.le]
        linarith
      · exfalso; apply hNh.2
        rw [← key (q - h) (by omega) ⟨1, by push_cast [hhq.le]; ring⟩]; exact hv
      · exfalso
        have h0 := key 0 hq0 ⟨0, by simp⟩
        omega
      · exfalso; apply hNh.1
        rw [← key h hhq ⟨0, by ring⟩]; exact hv
      · left
        apply key c₂ hc₂q
        refine ⟨-(k : ℤ), ?_⟩
        linarith
    -- `h ℓ = 1 + t q` and `2h = k q + c₂`
    have hdivl := Nat.div_add_mod (h * ℓ) q
    rw [hhl] at hdivl
    set t := h * ℓ / q with ht
    have hhlZ : (h : ℤ) * ℓ = q * (t : ℤ) + 1 := by exact_mod_cast hdivl.symm
    have hNc : ¬ (c₂ ∈ V ∧ q - c₂ ∈ V) := by
      rintro ⟨h1, h2⟩
      unfold Ncount at hN2
      rw [ite_eq_left h1, ite_eq_left h2] at hN2; omega
    have hq6 : (6 : ℝ) ≤ q := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      nlinarith
    -- the moving speed reaches distance at least `(2 + 4δ)/q`
    have hmove : ∀ x : ℝ, Real.sqrt δ * n ≤ x → x ≤ 2 * n →
        (2 + 4 * δ) / q ≤ dnear (2 / q + 4 * Real.sqrt δ * x / (n * q)) := by
      intro x hx1 hx2
      have hpos : 0 ≤ 2 / (q : ℝ) + 4 * Real.sqrt δ * x / (n * q) := by
        have : 0 ≤ x := le_trans (by positivity) hx1
        positivity
      have hhalf : 2 / (q : ℝ) + 4 * Real.sqrt δ * x / (n * q) ≤ 1 / 2 := by
        have : 4 * Real.sqrt δ * x / (n * q) ≤ 8 * Real.sqrt δ / q := by
          rw [div_le_div_iff₀ (by positivity) hqr]
          have := mul_le_mul_of_nonneg_left hx2 (show 0 ≤ 4 * Real.sqrt δ * q by positivity)
          nlinarith
        have : 2 / (q : ℝ) + 8 * Real.sqrt δ / q ≤ 1 / 2 := by
          rw [← add_div, div_le_iff₀ hqr]; nlinarith
        linarith
      have hge : (2 + 4 * δ) / q ≤ 2 / (q : ℝ) + 4 * Real.sqrt δ * x / (n * q) := by
        have : 4 * δ / q ≤ 4 * Real.sqrt δ * x / (n * q) := by
          rw [div_le_div_iff₀ hqr (by positivity)]
          have := mul_le_mul_of_nonneg_left hx1 (show 0 ≤ 4 * Real.sqrt δ * q by positivity)
          have e : 4 * δ * (n * q) = 4 * Real.sqrt δ * q * (Real.sqrt δ * n) := by
            calc 4 * δ * (n * q) = 4 * (Real.sqrt δ * Real.sqrt δ) * (n * q) := by
                  rw [Real.mul_self_sqrt hδ0.le]
              _ = _ := by ring
          nlinarith
        rw [add_div]; linarith
      exact le_trans hge (dnear_ge_self hpos hhalf)
    rcases hcases with hvc | hvc
    · -- `v = c₂` sits at residue `+2`
      have hcV : c₂ ∈ V := hvc ▸ hv
      have hs1 : s = 1 := by rw [hs, ite_eq_left hcV]
      set m : ℤ := 2 * (t : ℤ) - (k : ℤ) * ℓ
      have hvl : ((v * ℓ : ℕ) : ℝ) = 2 + q * m := by
        have : ((v * ℓ : ℕ) : ℤ) = 2 + q * m := by
          rw [hvc]; push_cast
          have : (c₂ : ℤ) = 2 * h - q * k := by linarith
          rw [this]; simp only [m]; linear_combination 2 * hhlZ
        exact_mod_cast this
      have : ((v * ℓ : ℕ) : ℝ) / q + s * (4 * Real.sqrt δ * v / (n * q)) =
          (2 / q + 4 * Real.sqrt δ * v / (n * q)) + (m : ℝ) := by
        rw [hvl, hs1]; field_simp; ring
      rw [this, dnear_add_int]
      have hmv : Real.sqrt δ * n ≤ v := by rw [hvc]; exact hm1
      exact le_trans htarget (hmove v hmv hvr)
    · -- `v = q - c₂` sits at residue `-2`
      have hcV : q - c₂ ∈ V := hvc ▸ hv
      have hc2V : c₂ ∉ V := fun h => hNc ⟨h, hcV⟩
      have hs1 : s = -1 := by rw [hs, ite_eq_right hc2V]
      set m : ℤ := ℓ - 2 * (t : ℤ) + (k : ℤ) * ℓ
      have hvl : ((v * ℓ : ℕ) : ℝ) = -2 + q * m := by
        have : ((v * ℓ : ℕ) : ℤ) = -2 + q * m := by
          rw [hvc]; push_cast [hc₂q.le]
          have : (c₂ : ℤ) = 2 * h - q * k := by linarith
          rw [this]; simp only [m]; linear_combination (-2) * hhlZ
        exact_mod_cast this
      have : ((v * ℓ : ℕ) : ℝ) / q + s * (4 * Real.sqrt δ * v / (n * q)) =
          -(2 / q + 4 * Real.sqrt δ * v / (n * q)) + (m : ℝ) := by
        rw [hvl, hs1]; field_simp; ring
      rw [this, dnear_add_int, dnear_neg]
      have hmv : Real.sqrt δ * n ≤ v := by rw [hvc]; exact hm2
      exact le_trans htarget (hmove v hmv hvr)

/-- Residues whose double is within `L` of `0` modulo `q`. -/
lemma card_small_double {q : ℕ} (hq : q % 2 = 1) (L : ℕ) :
    ((range q).filter (fun h => (2 * h) % q < L ∨ q - (2 * h) % q < L)).card ≤ 2 * L := by
  have hsub : ((range q).filter (fun h => (2 * h) % q < L ∨ q - (2 * h) % q < L)).image
      (fun h => (2 * h) % q) ⊆ range L ∪ (Icc (q + 1 - L) q) := by
    intro c hc
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hc
    show (2 * h) % q ∈ range L ∪ Icc (q + 1 - L) q
    obtain ⟨-, h1 | h1⟩ := mem_filter.1 hh
    · exact mem_union_left _ (mem_range.2 h1)
    · have h1' : q - (2 * h) % q < L := h1
      have h2 : (2 * h) % q < q := Nat.mod_lt (2 * h) (show 0 < q by omega)
      exact mem_union_right _ (mem_Icc.2 ⟨by omega, h2.le⟩)
  have hinj : Set.InjOn (fun h => (2 * h) % q)
      ((range q).filter (fun h => (2 * h) % q < L ∨ q - (2 * h) % q < L) : Set ℕ) :=
    (double_injOn hq).mono (by intro x hx; exact (mem_filter.1 hx).1)
  calc _ = (((range q).filter (fun h => (2 * h) % q < L ∨ q - (2 * h) % q < L)).image
          (fun h => (2 * h) % q)).card := (card_image_of_injOn hinj).symm
    _ ≤ (range L ∪ Icc (q + 1 - L) q).card := card_le_card hsub
    _ ≤ (range L).card + (Icc (q + 1 - L) q).card := card_union_le _ _
    _ ≤ 2 * L := by rw [card_range, Nat.card_Icc]; omega

/-- Multiples of `p` in `[0, q)`. -/
lemma card_multiples_range (q p : ℕ) (hp : 0 < p) :
    ((range q).filter (fun h => p ∣ h)).card ≤ q / p + 1 := by
  calc _ ≤ (range (q / p + 1)).card := by
        apply card_le_card_of_injOn (fun h => h / p)
        · intro h hh
          obtain ⟨hhq, -⟩ := mem_filter.1 hh
          simp only [coe_range, Set.mem_Iio]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.1 hhq).le)
        · intro h hh h' hh' heq
          obtain ⟨-, k, rfl⟩ := mem_filter.1 hh
          obtain ⟨-, k', rfl⟩ := mem_filter.1 hh'
          simp only [Nat.mul_div_cancel_left _ hp] at heq
          rw [heq]
    _ = q / p + 1 := card_range _

/-- **Non-primitive pairs at rough denominators.** -/
lemma sum_nonprim_le (P A B : ℕ) (hP : 1 ≤ P) (hAB : A ≤ B) (Qs : Finset ℕ)
    (hQ : ∀ q ∈ Qs, A < q ∧ q ≤ B ∧ Nat.Coprime q (primorial P)) :
    (∑ q ∈ Qs, (((range q).filter (fun h => ¬ Nat.Coprime h q)).card : ℝ)) ≤
      2 * B * rho P * ((B : ℝ) - A) / P + 2 * B * (2 + primorial P) * (1 + Real.log B) := by
  set W := primorial P
  set Pset := (Icc 1 B).filter (fun p => Nat.Prime p ∧ P < p) with hPset
  -- per denominator: a union bound over its prime factors
  have hper : ∀ q ∈ Qs, (((range q).filter (fun h => ¬ Nat.Coprime h q)).card : ℝ) ≤
      ∑ p ∈ q.primeFactors, 2 * (q : ℝ) / p := by
    intro q hq
    obtain ⟨hAq, hqB, -⟩ := hQ q hq
    have hsub : (range q).filter (fun h => ¬ Nat.Coprime h q) ⊆
        q.primeFactors.biUnion (fun p => (range q).filter (fun h => p ∣ h)) := by
      intro h hh
      obtain ⟨hhq, hnc⟩ := mem_filter.1 hh
      obtain ⟨p, hp, hph, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.1 hnc
      exact mem_biUnion.2 ⟨p, Nat.mem_primeFactors.2 ⟨hp, hpq, by omega⟩, mem_filter.2 ⟨hhq, hph⟩⟩
    calc (((range q).filter (fun h => ¬ Nat.Coprime h q)).card : ℝ)
        ≤ ((q.primeFactors.biUnion (fun p => (range q).filter (fun h => p ∣ h))).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ∑ p ∈ q.primeFactors, (((range q).filter (fun h => p ∣ h)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ p ∈ q.primeFactors, 2 * (q : ℝ) / p := by
          apply sum_le_sum
          intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hpq : p ≤ q := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
          have hpr : (0 : ℝ) < p := by exact_mod_cast hpp.pos
          have h1 := card_multiples_range q p hpp.pos
          have h2 : ((q / p : ℕ) : ℝ) ≤ q / p := Nat.cast_div_le
          have h3 : (1 : ℝ) ≤ q / p := by
            rw [le_div_iff₀ hpr]; simp only [one_mul]; exact_mod_cast hpq
          calc (((range q).filter (fun h => p ∣ h)).card : ℝ) ≤ ((q / p + 1 : ℕ) : ℝ) := by
                exact_mod_cast h1
            _ ≤ 2 * (q : ℝ) / p := by push_cast; rw [mul_div_assoc]; linarith
  -- swap the sums
  have hswap : ∑ q ∈ Qs, ∑ p ∈ q.primeFactors, 2 * (q : ℝ) / p =
      ∑ p ∈ Pset, ∑ q ∈ Qs.filter (fun q => p ∣ q), 2 * (q : ℝ) / p := by
    apply sum_comm'
    intro q p
    simp only [mem_filter, hPset, mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq, hp, hpq, hq0⟩
      obtain ⟨hAq, hqB, hcop⟩ := hQ q hq
      have hPp : P < p := by
        by_contra hc; push Not at hc
        have hpW : p ∣ W := dvd_prod_of_mem _ (mem_filter.2 ⟨mem_range.2 (by omega), hp⟩)
        have hg : p ∣ Nat.gcd q W := Nat.dvd_gcd hpq hpW
        rw [Nat.Coprime.gcd_eq_one hcop] at hg
        exact absurd (Nat.dvd_one.1 hg) hp.one_lt.ne'
      exact ⟨⟨hq, hpq⟩, ⟨hp.pos, le_trans (Nat.le_of_dvd (by omega) hpq) hqB⟩, hp, hPp⟩
    · rintro ⟨⟨hq, hpq⟩, ⟨-, -⟩, hp, -⟩
      exact ⟨hq, hp, hpq, by have := (hQ q hq).1; omega⟩
  have hρ1 : rho P ≤ 1 := by
    apply prod_le_one₀
    · intro p hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · intro p _; have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith
  have hρ0 := (rho_pos P).le
  -- rough multiples of a prime `p > P`
  have hcnt : ∀ p ∈ Pset, ((Qs.filter (fun q => p ∣ q)).card : ℝ) ≤
      rho P * (((B : ℝ) - A) / p + 1) + W := by
    intro p hp
    obtain ⟨hpB, hpp, hPp⟩ := mem_filter.1 hp
    have hp0 := hpp.pos
    have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
    have hsub : (Qs.filter (fun q => p ∣ q)).card ≤
        ((Ioc (A / p) (B / p)).filter (fun j => Nat.Coprime j W)).card := by
      apply card_le_card_of_injOn (fun q => q / p)
      · intro q hq
        obtain ⟨hqQ, j, rfl⟩ := mem_filter.1 hq
        obtain ⟨hAq, hqB, hcop⟩ := hQ (p * j) hqQ
        simp only [coe_filter, Set.mem_ofPred_eq, Nat.mul_div_cancel_left _ hp0, mem_Ioc]
        refine ⟨⟨?_, ?_⟩, Nat.Coprime.coprime_dvd_left (dvd_mul_left j p) hcop⟩
        · rw [Nat.div_lt_iff_lt_mul hp0]; linarith [mul_comm p j]
        · rw [Nat.le_div_iff_mul_le hp0]; linarith [mul_comm p j]
      · intro q hq q' hq' heq
        obtain ⟨-, j, rfl⟩ := mem_filter.1 hq
        obtain ⟨-, j', rfl⟩ := mem_filter.1 hq'
        simp only [Nat.mul_div_cancel_left _ hp0] at heq
        rw [heq]
    have hABp : A / p ≤ B / p := Nat.div_le_div_right hAB
    have hr := card_rough_approx P (A / p) (B / p) hABp
    rw [abs_le] at hr
    have h1 : ((B / p : ℕ) : ℝ) ≤ B / p := Nat.cast_div_le
    have h2 : (A : ℝ) / p - 1 ≤ ((A / p : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := A) hp0
      have : (A : ℝ) < ((A / p : ℕ) : ℝ) * p + p := by exact_mod_cast this
      rw [sub_le_iff_le_add, div_le_iff₀ hpr]; nlinarith
    have h3 : ((B / p : ℕ) : ℝ) - ((A / p : ℕ) : ℝ) ≤ ((B : ℝ) - A) / p + 1 := by
      rw [sub_div]; linarith
    calc ((Qs.filter (fun q => p ∣ q)).card : ℝ)
        ≤ (((Ioc (A / p) (B / p)).filter (fun j => Nat.Coprime j W)).card : ℝ) := by
          exact_mod_cast hsub
      _ ≤ rho P * (((B / p : ℕ) : ℝ) - ((A / p : ℕ) : ℝ)) + W := by linarith [hr.2]
      _ ≤ rho P * (((B : ℝ) - A) / p + 1) + W := by gcongr
  have hBA : (0 : ℝ) ≤ (B : ℝ) - A := by
    have : (A : ℝ) ≤ B := by exact_mod_cast hAB
    linarith
  have hinner : ∀ p ∈ Pset, ∑ q ∈ Qs.filter (fun q => p ∣ q), 2 * (q : ℝ) / p ≤
      2 * B * rho P * ((B : ℝ) - A) * (1 / (p : ℝ) ^ 2) + 2 * B * (1 + W) * (1 / (p : ℝ)) := by
    intro p hp
    obtain ⟨hpB, hpp, hPp⟩ := mem_filter.1 hp
    have hpr : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    calc ∑ q ∈ Qs.filter (fun q => p ∣ q), 2 * (q : ℝ) / p
        ≤ ∑ _q ∈ Qs.filter (fun q => p ∣ q), 2 * (B : ℝ) / p := by
          apply sum_le_sum; intro q hq
          have := (hQ q (mem_filter.1 hq).1).2.1
          have : (q : ℝ) ≤ B := by exact_mod_cast this
          gcongr
      _ = ((Qs.filter (fun q => p ∣ q)).card : ℝ) * (2 * (B : ℝ) / p) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (rho P * (((B : ℝ) - A) / p + 1) + W) * (2 * (B : ℝ) / p) := by
          gcongr; exact hcnt p hp
      _ ≤ _ := by
          have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
          have e : (rho P * (((B : ℝ) - A) / p + 1) + W) * (2 * (B : ℝ) / p) =
              2 * B * rho P * ((B : ℝ) - A) * (1 / (p : ℝ) ^ 2) + 2 * B * (rho P + W) * (1 / (p : ℝ)) := by
            field_simp; ring
          rw [e]
          have : 2 * (B : ℝ) * (rho P + W) * (1 / (p : ℝ)) ≤ 2 * B * (1 + W) * (1 / (p : ℝ)) := by
            gcongr
          linarith
  have hsq : ∑ p ∈ Pset, 1 / (p : ℝ) ^ 2 ≤ 1 / (P : ℝ) := by
    calc ∑ p ∈ Pset, 1 / (p : ℝ) ^ 2 = ∑ p ∈ Pset, ((p : ℝ) ^ 2)⁻¹ := by simp only [one_div]
      _ ≤ ∑ i ∈ Ioc P (max P B), ((i : ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨hpB, -, hPp⟩ := mem_filter.1 hp
            exact mem_Ioc.2 ⟨hPp, le_max_of_le_right (mem_Icc.1 hpB).2⟩
          · intro i _ _; positivity
      _ ≤ (P : ℝ)⁻¹ - ((max P B : ℕ) : ℝ)⁻¹ := sum_Ioc_inv_sq_le_sub (by omega) (le_max_left _ _)
      _ ≤ 1 / (P : ℝ) := by
          have : (0 : ℝ) ≤ ((max P B : ℕ) : ℝ)⁻¹ := by positivity
          rw [one_div]; linarith
  have hharm : ∑ p ∈ Pset, 1 / (p : ℝ) ≤ 1 + Real.log B := by
    calc ∑ p ∈ Pset, 1 / (p : ℝ) = ∑ p ∈ Pset, ((p : ℝ))⁻¹ := by simp only [one_div]
      _ ≤ ∑ i ∈ Icc 1 B, ((i : ℝ))⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro i _ _; positivity
      _ = (harmonic B : ℝ) := by rw [harmonic_eq_sum_Icc]; push_cast; rfl
      _ ≤ 1 + Real.log B := harmonic_le_one_add_log B
  calc (∑ q ∈ Qs, (((range q).filter (fun h => ¬ Nat.Coprime h q)).card : ℝ))
      ≤ ∑ q ∈ Qs, ∑ p ∈ q.primeFactors, 2 * (q : ℝ) / p := sum_le_sum hper
    _ = ∑ p ∈ Pset, ∑ q ∈ Qs.filter (fun q => p ∣ q), 2 * (q : ℝ) / p := hswap
    _ ≤ ∑ p ∈ Pset, (2 * B * rho P * ((B : ℝ) - A) * (1 / (p : ℝ) ^ 2) +
          2 * B * (1 + W) * (1 / (p : ℝ))) := sum_le_sum hinner
    _ = 2 * B * rho P * ((B : ℝ) - A) * ∑ p ∈ Pset, 1 / (p : ℝ) ^ 2 +
          2 * B * (1 + W) * ∑ p ∈ Pset, 1 / (p : ℝ) := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * B * rho P * ((B : ℝ) - A) * (1 / (P : ℝ)) + 2 * B * (1 + W) * (1 + Real.log B) := by
        have hlog : 0 ≤ 1 + Real.log B := by
          rcases Nat.eq_zero_or_pos B with h0 | h0
          · simp [h0]
          · have : (1 : ℝ) ≤ B := by exact_mod_cast h0
            linarith [Real.log_nonneg this]
        gcongr
    _ ≤ _ := by
        have hlog : 0 ≤ 1 + Real.log B := by
          rcases Nat.eq_zero_or_pos B with h0 | h0
          · simp [h0]
          · have : (1 : ℝ) ≤ B := by exact_mod_cast h0
            linarith [Real.log_nonneg this]
        have : 2 * (B : ℝ) * (1 + W) * (1 + Real.log B) ≤ 2 * B * (2 + W) * (1 + Real.log B) := by
          gcongr; linarith
        have e : 2 * (B : ℝ) * rho P * ((B : ℝ) - A) * (1 / (P : ℝ)) = 2 * B * rho P * ((B : ℝ) - A) / P := by
          ring
        linarith

/-- A chosen inverse of `h` modulo `q`. -/
noncomputable def invMod (q h : ℕ) : ℕ :=
  if hc : Nat.Coprime h q ∧ 1 < q then
    Classical.choose (Nat.exists_mul_mod_eq_one_of_coprime hc.1 hc.2)
  else 0

lemma invMod_spec {q h : ℕ} (hc : Nat.Coprime h q) (hq : 1 < q) :
    h * invMod q h % q = 1 ∧ invMod q h < q := by
  unfold invMod
  rw [dite_eq_left ⟨hc, hq⟩]
  have := Classical.choose_spec (Nat.exists_mul_mod_eq_one_of_coprime hc hq)
  exact ⟨this.2, this.1⟩

lemma invMod_inj {q h h' : ℕ} (hq : 1 < q) (hc : Nat.Coprime h q) (hc' : Nat.Coprime h' q)
    (hh : h < q) (hh' : h' < q) (heq : invMod q h = invMod q h') : h = h' := by
  obtain ⟨e1, -⟩ := invMod_spec hc hq
  obtain ⟨e2, -⟩ := invMod_spec hc' hq
  rw [heq] at e1
  set ℓ := invMod q h'
  have z1 : ((h * ℓ : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
    rw [ZMod.natCast_eq_natCast_iff', e1, Nat.mod_eq_of_lt hq]
  have z2 : ((h' * ℓ : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
    rw [ZMod.natCast_eq_natCast_iff', e2, Nat.mod_eq_of_lt hq]
  push_cast at z1 z2
  have : (h : ZMod q) = h' := by
    calc (h : ZMod q) = h * ((h' : ZMod q) * ℓ) := by rw [z2]; ring
      _ = h' * ((h : ZMod q) * ℓ) := by ring
      _ = h' := by rw [z1]; ring
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hh'] at this
  exact this

lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

/-- The good pairs of Step 1 at a denominator `q`. -/
noncomputable def goodSet (V : Finset ℕ) (L q : ℕ) : Finset ℕ :=
  (range q).filter (fun h => Nat.Coprime h q ∧ Ncount V q h = 0 ∧
    Ncount V q ((2 * h) % q) ≤ 1 ∧ L ≤ (2 * h) % q ∧ L ≤ q - (2 * h) % q)

set_option maxHeartbeats 1000000 in
/-- If the strict measure is small, there are few good pairs. -/
lemma good_pairs_few {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 1000) {β : ℝ} (hβ : 0 < β) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, 3 ≤ n → ∀ V : Finset ℕ, (∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * n) →
      ∀ Qs : Finset ℕ, (∀ q ∈ Qs, (2 + δ) * n < q ∧ (q : ℝ) < (2 + 2 * δ) * n ∧ q % 2 = 1) →
      strictMeasure n V < κ →
      (∑ q ∈ Qs, ((goodSet V ⌈Real.sqrt δ * n⌉₊ q).card : ℝ)) ≤ β * (n : ℝ) ^ 2 := by
  set γ : ℝ := δ / 2 with hγ
  set Bc : ℝ := 2 * Real.sqrt δ with hBc
  set K : ℝ := 2 * 3 ^ 2 * (Bc + γ / (2 * 2)) + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨β * (γ / 2) / K, by positivity, fun n hn V hV Qs hQs hmeas => ?_⟩
  by_contra hcon
  push Not at hcon
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set L := ⌈Real.sqrt δ * n⌉₊ with hL
  have hLge : Real.sqrt δ * n ≤ L := Nat.le_ceil _
  have hsq : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
  have hsqs : Real.sqrt δ ≤ 1 / 30 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  set G := Qs.sigma (fun q => goodSet V L q) with hG
  have hGcard : (G.card : ℝ) = ∑ q ∈ Qs, ((goodSet V L q).card : ℝ) := by
    rw [hG, card_sigma]; push_cast; rfl
  have hq1 : ∀ x ∈ G, 1 < x.1 := by
    intro x hx
    obtain ⟨h1, -, -⟩ := hQs x.1 (mem_sigma.1 hx).1
    have : (2 : ℝ) < x.1 := by nlinarith
    exact_mod_cast (show (1 : ℝ) < x.1 by linarith)
  set Ctr := G.image (fun x => (invMod x.1 x.2, x.1)) with hCtr
  have hinj : Set.InjOn (fun x : (_ : ℕ) × ℕ => (invMod x.1 x.2, x.1)) G := by
    rintro ⟨q, h⟩ hx ⟨q', h'⟩ hx' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨heq1, rfl⟩ := heq
    have hx1 := mem_sigma.1 hx
    have hx2 := mem_sigma.1 hx'
    obtain ⟨hhq, hco, -⟩ := mem_filter.1 hx1.2
    obtain ⟨hhq', hco', -⟩ := mem_filter.1 hx2.2
    have := invMod_inj (hq1 _ hx) hco hco' (mem_range.1 hhq) (mem_range.1 hhq') heq1
    subst this; rfl
  have hCtrcard : (Ctr.card : ℝ) = G.card := by
    rw [hCtr, card_image_of_injOn hinj]
  -- each centre is good
  have hex : ∀ k ∈ Ctr, ∃ y : ℝ, |y| ≤ Bc / (n : ℝ) ^ 2 ∧
      ∀ v ∈ V, (1 + γ) / n ≤ dnear ((v : ℝ) * ((k.1 : ℝ) / k.2 + y)) := by
    intro k hk
    obtain ⟨⟨q, h⟩, hx, rfl⟩ := mem_image.1 hk
    obtain ⟨hqQ, hhG⟩ := mem_sigma.1 hx
    obtain ⟨hhq, hco, hN0, hN2, hm1, hm2⟩ := mem_filter.1 hhG
    obtain ⟨hq1', hq2', hqodd⟩ := hQs q hqQ
    have hq1q : 1 < q := hq1 _ hx
    have hh1 : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos h with h0 | h0
      · exfalso
        rw [h0] at hco
        have := (Nat.coprime_zero_left q).1 hco
        omega
      · exact h0
    obtain ⟨y, hy, hyg⟩ := step1_good_grid hδ0 hδ hn hV hq1' hq2' hqodd hh1 (mem_range.1 hhq) hco
      hN0 hN2 (le_trans hLge (by exact_mod_cast hm1)) (le_trans hLge (by exact_mod_cast hm2))
      (invMod_spec hco hq1q).1
    refine ⟨y, ?_, by simpa [hγ] using hyg⟩
    have hqr : (2 * (n : ℝ)) < q := by nlinarith
    calc |y| ≤ 4 * Real.sqrt δ / (n * q) := hy
      _ ≤ 4 * Real.sqrt δ / (n * (2 * n)) := by gcongr
      _ = Bc / (n : ℝ) ^ 2 := by rw [hBc]; field_simp; ring
  choose! y hy hyg using hex
  have hmeas' := strictMeasure_ge_of_centres (C := 2) (b := 3) (B := Bc) (γ := γ)
    (by norm_num) (by norm_num) (by positivity) (by positivity) (by omega)
    (fun v hv => by have := (hV v hv).2; exact_mod_cast (show v ≤ 2 * n from this))
    Ctr y
    (fun k hk => by
      obtain ⟨⟨q, h⟩, hx, rfl⟩ := mem_image.1 hk
      obtain ⟨hqQ, hhG⟩ := mem_sigma.1 hx
      obtain ⟨hhq, hco, -⟩ := mem_filter.1 hhG
      obtain ⟨-, hq2', -⟩ := hQs q hqQ
      have hq1q : 1 < q := hq1 _ hx
      have hsp := invMod_spec hco hq1q
      refine ⟨by show 0 < q; omega, ?_, ?_⟩
      · exact Nat.coprime_of_mul_modEq_one h (by
          unfold Nat.ModEq; rw [mul_comm, hsp.1, Nat.mod_eq_of_lt hq1q])
      · simp only; nlinarith)
    hy
    (fun k hk => by
      obtain ⟨⟨q, h⟩, hx, rfl⟩ := mem_image.1 hk
      obtain ⟨hqQ, hhG⟩ := mem_sigma.1 hx
      obtain ⟨hhq, hco, -⟩ := mem_filter.1 hhG
      obtain ⟨hq1', hq2', -⟩ := hQs q hqQ
      have hq1q : 1 < q := hq1 _ hx
      obtain ⟨hinv1, hinvq⟩ := invMod_spec hco hq1q
      simp only
      set ℓ := invMod q h
      have hℓ1 : 1 ≤ ℓ := by
        rcases Nat.eq_zero_or_pos ℓ with h0 | h0
        · rw [h0, mul_zero, Nat.zero_mod] at hinv1; omega
        · exact h0
      have hqr : (0 : ℝ) < q := by nlinarith
      have hyk := hy (ℓ, q) hk
      rw [abs_le] at hyk
      have hl1 : (1 : ℝ) / q ≤ ℓ / q := div_le_div_of_nonneg_right (by exact_mod_cast hℓ1) hqr.le
      have hlq : (ℓ : ℝ) / q + 1 / q ≤ 1 := by
        rw [← add_div, div_le_one hqr]; have : (ℓ : ℝ) + 1 ≤ q := by exact_mod_cast hinvq
        linarith
      have hsmall : Bc / (n : ℝ) ^ 2 + γ / (2 * 2 * (n : ℝ) ^ 2) ≤ 1 / q := by
        have hq3 : (q : ℝ) ≤ 3 * n := by nlinarith
        have e1 : Bc / (n : ℝ) ^ 2 + γ / (2 * 2 * (n : ℝ) ^ 2) = (Bc + γ / 4) / (n : ℝ) ^ 2 := by
          field_simp; ring
        have hBγ : Bc + γ / 4 ≤ 1 := by rw [hBc, hγ]; nlinarith
        have e2 : (Bc + γ / 4) / (n : ℝ) ^ 2 ≤ 1 / (3 * n) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : (Bc + γ / 4) * (3 * n) ≤ 1 * (3 * n) :=
            mul_le_mul_of_nonneg_right hBγ (by positivity)
          nlinarith
        have e3 : 1 / (3 * (n : ℝ)) ≤ 1 / q := one_div_le_one_div_of_le hqr hq3
        linarith
      constructor <;> nlinarith)
    hyg
  have hlow : (Ctr.card : ℝ) * (γ / (2 * (n : ℝ) ^ 2)) > β * (n : ℝ) ^ 2 * (γ / (2 * (n : ℝ) ^ 2)) := by
    rw [hCtrcard, hGcard]
    exact mul_lt_mul_of_pos_right hcon (by positivity)
  have e : β * (n : ℝ) ^ 2 * (γ / (2 * (n : ℝ) ^ 2)) = β * (γ / 2) := by field_simp
  rw [e] at hlow
  have : β * (γ / 2) < K * strictMeasure n V := lt_of_lt_of_le hlow hmeas'
  have : K * strictMeasure n V < K * (β * (γ / 2) / K) := mul_lt_mul_of_pos_left hmeas hK0
  rw [mul_div_cancel₀ _ hK0.ne'] at this
  linarith

/-- Lower-order terms are eventually absorbed. -/
lemma lower_order_absorb {a b β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 < β) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a * n + b * n * Real.sqrt n ≤ β * (n : ℝ) ^ 2 := by
  set s₀ : ℝ := (a + b) / β + 1 with hs₀
  refine ⟨⌈s₀ ^ 2⌉₊, fun n hn => ?_⟩
  have hs0 : 1 ≤ s₀ := by
    have : 0 ≤ (a + b) / β := by positivity
    rw [hs₀]; linarith
  have hn' : s₀ ^ 2 ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have hsq : s₀ ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hn'
  set s := Real.sqrt n with hsdef
  have hs1 : 1 ≤ s := le_trans hs0 hsq
  have hns : (n : ℝ) = s ^ 2 := by rw [hsdef, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [hns]
  have key : a + b ≤ β * s := by
    have : (a + b) / β ≤ s := by linarith
    rwa [div_le_iff₀ hβ, mul_comm] at this
  have h1 : a * s ^ 2 ≤ a * s ^ 3 := by
    apply mul_le_mul_of_nonneg_left _ ha
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right key (show 0 ≤ s ^ 3 by positivity)]

/-- Rough denominators just above `2n`. -/
noncomputable def Qplus (δ : ℝ) (P n : ℕ) : Finset ℕ :=
  (Ioc ⌊(2 + δ) * n⌋₊ (⌈(2 + 2 * δ) * n⌉₊ - 1)).filter (fun q => Nat.Coprime q (primorial P))

/-- The rare pattern at a denominator. -/
noncomputable def viol (V : Finset ℕ) (q : ℕ) : ℕ :=
  ((range q).filter (fun h => 1 ≤ Ncount V q h ∧ Ncount V q ((2 * h) % q) = 2)).card

lemma mem_Qplus {δ : ℝ} (hδ0 : 0 < δ) {P n q : ℕ} (hP : 2 ≤ P) (hq : q ∈ Qplus δ P n) :
    (2 + δ) * n < q ∧ (q : ℝ) < (2 + 2 * δ) * n ∧ q % 2 = 1 ∧ Nat.Coprime q (primorial P) ∧
      ⌊(2 + δ) * n⌋₊ < q ∧ q ≤ ⌈(2 + 2 * δ) * n⌉₊ - 1 := by
  obtain ⟨hI, hc⟩ := mem_filter.1 hq
  obtain ⟨h1, h2⟩ := mem_Ioc.1 hI
  refine ⟨?_, ?_, ?_, hc, h1, h2⟩
  · have := Nat.lt_floor_add_one ((2 + δ) * n)
    have : ((⌊(2 + δ) * n⌋₊ + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast h1
    push_cast at this; linarith
  · have hc1 := Nat.ceil_lt_add_one (show 0 ≤ (2 + 2 * δ) * (n : ℝ) by positivity)
    have : (q : ℝ) + 1 ≤ ⌈(2 + 2 * δ) * (n : ℝ)⌉₊ := by
      have : q + 1 ≤ ⌈(2 + 2 * δ) * (n : ℝ)⌉₊ := by omega
      exact_mod_cast this
    linarith
  · have h2W : 2 ∣ primorial P := dvd_prod_of_mem _ (mem_filter.2 ⟨mem_range.2 (by omega), Nat.prime_two⟩)
    have : Nat.Coprime q 2 := Nat.Coprime.coprime_dvd_right h2W hc
    exact Nat.odd_iff.1 (Nat.coprime_two_right.1 this)

set_option maxHeartbeats 2000000 in
/-- **Step 1 of Proposition 3.1.** -/
theorem rare {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 1000) {P : ℕ} (hP : 3 ≤ P) {β : ℝ} (hβ : 0 < β) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ V : Finset ℕ,
      (∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * n) → V.card = n - 1 → strictMeasure n V < κ →
      (∑ q ∈ Qplus δ P n, (viol V q : ℝ)) ≤
        (6 / P + 2 * Real.sqrt δ) * rho P * δ * (n : ℝ) ^ 2 + β * (n : ℝ) ^ 2 := by
  obtain ⟨κ, hκ, hgood⟩ := good_pairs_few hδ0 hδ (show 0 < β / 2 by positivity)
  set W := primorial P
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  obtain ⟨N₁, hN₁⟩ := lower_order_absorb (a := 20 * (2 + W) + 1000 / δ) (b := 60 * (2 + W))
    (by positivity) (by positivity) (show 0 < β / 2 by positivity)
  refine ⟨κ, hκ, max N₁ (max 3 ⌈3 / δ⌉₊), fun n hn V hV hcard hmeas => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnδ : 3 / δ ≤ n := le_trans (Nat.le_ceil _)
    (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  set A := ⌊(2 + δ) * (n : ℝ)⌋₊ with hA
  set B := ⌈(2 + 2 * δ) * (n : ℝ)⌉₊ - 1 with hB
  set L := ⌈Real.sqrt δ * n⌉₊ with hL
  have hsq : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
  have hsqs : Real.sqrt δ ≤ 1 / 30 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hAr : (2 + δ) * (n : ℝ) - 1 ≤ A := by
    have := Nat.lt_floor_add_one ((2 + δ) * (n : ℝ)); linarith
  have hAr' : (A : ℝ) ≤ (2 + δ) * n := Nat.floor_le (by positivity)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (2 + 2 * δ) * (n : ℝ) by positivity)
  have hceil' := Nat.le_ceil ((2 + 2 * δ) * (n : ℝ))
  have hceil1 : 1 ≤ ⌈(2 + 2 * δ) * (n : ℝ)⌉₊ := by
    have : (1 : ℝ) ≤ ⌈(2 + 2 * δ) * (n : ℝ)⌉₊ := by nlinarith only [hδ0, hnr, hceil']
    exact_mod_cast this
  have hBr : (B : ℝ) ≤ (2 + 2 * δ) * n := by
    rw [hB, Nat.cast_sub hceil1]; push_cast; linarith
  have hBr' : (2 + 2 * δ) * (n : ℝ) - 1 ≤ B := by
    rw [hB, Nat.cast_sub hceil1]; push_cast; linarith
  have hδn : 3 ≤ δ * n := by rw [div_le_iff₀ hδ0] at hnδ; linarith
  have hAB : A ≤ B := by
    have : (A : ℝ) ≤ B := by linarith only [hAr', hBr', hδn]
    exact_mod_cast this
  have hBA : (B : ℝ) - A ≤ δ * n + 1 := by linarith
  have hBA0 : (0 : ℝ) ≤ (B : ℝ) - A := by have : (A : ℝ) ≤ B := by exact_mod_cast hAB
                                          linarith
  have hρ1 : rho P ≤ 1 := by
    apply prod_le_one₀
    · intro p hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · intro p _; have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith
  have hρ0 := (rho_pos P).le
  -- per denominator: violations are at most nonprimitive + small + good
  have hper : ∀ q ∈ Qplus δ P n, (viol V q : ℝ) ≤
      (((range q).filter (fun h => ¬ Nat.Coprime h q)).card : ℝ) + 2 * L +
        ((goodSet V L q).card : ℝ) := by
    intro q hq
    obtain ⟨hq1, hq2, hqodd, -, -, -⟩ := mem_Qplus hδ0 (by omega) hq
    have hqn : 2 * n < q := by
      have : (2 * n : ℝ) < q := by linarith only [hq1, hδn]
      exact_mod_cast this
    have hV' : ∀ v ∈ V, 1 ≤ v ∧ v < q := fun v hv => ⟨(hV v hv).1, by have := (hV v hv).2; omega⟩
    have h1 := viol_le_empty hqodd hV' (by omega)
    have hsub : (range q).filter (fun h => Ncount V q h = 0 ∧ Ncount V q ((2 * h) % q) ≤ 1) ⊆
        (range q).filter (fun h => ¬ Nat.Coprime h q) ∪
          ((range q).filter (fun h => (2 * h) % q < L ∨ q - (2 * h) % q < L) ∪ goodSet V L q) := by
      intro h hh
      obtain ⟨hhq, hN0, hN2⟩ := mem_filter.1 hh
      by_cases hco : Nat.Coprime h q
      · by_cases hs : (2 * h) % q < L ∨ q - (2 * h) % q < L
        · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hhq, hs⟩))
        · push Not at hs
          exact mem_union_right _ (mem_union_right _
            (mem_filter.2 ⟨hhq, hco, hN0, hN2, hs.1, hs.2⟩))
      · exact mem_union_left _ (mem_filter.2 ⟨hhq, hco⟩)
    have h2 := card_le_card hsub
    have h3 := card_union_le ((range q).filter (fun h => ¬ Nat.Coprime h q))
      ((range q).filter (fun h => (2 * h) % q < L ∨ q - (2 * h) % q < L) ∪ goodSet V L q)
    have h4 := card_union_le ((range q).filter (fun h => (2 * h) % q < L ∨ q - (2 * h) % q < L))
      (goodSet V L q)
    have h5 := card_small_double hqodd L
    have : viol V q ≤ ((range q).filter (fun h => ¬ Nat.Coprime h q)).card + 2 * L +
        (goodSet V L q).card := by
      unfold viol; omega
    exact_mod_cast this
  -- the three sums
  have hQ : ∀ q ∈ Qplus δ P n, A < q ∧ q ≤ B ∧ Nat.Coprime q W := fun q hq => by
    obtain ⟨-, -, -, hc, h1, h2⟩ := mem_Qplus hδ0 (by omega) hq
    exact ⟨h1, h2, hc⟩
  have hnp := sum_nonprim_le P A B (by omega) hAB (Qplus δ P n) hQ
  have hQcard : ((Qplus δ P n).card : ℝ) ≤ rho P * ((B : ℝ) - A) + W := by
    have := card_rough_approx P A B hAB
    rw [abs_le] at this
    have e : (Qplus δ P n) = (Ioc A B).filter (fun x => Nat.Coprime x W) := rfl
    rw [e]; linarith [this.2]
  have hgd := hgood n hn3 V hV (Qplus δ P n) (fun q hq => by
    obtain ⟨h1, h2, h3, -⟩ := mem_Qplus hδ0 (by omega) hq
    exact ⟨h1, h2, h3⟩) hmeas
  have hsum : (∑ q ∈ Qplus δ P n, (viol V q : ℝ)) ≤
      (∑ q ∈ Qplus δ P n, (((range q).filter (fun h => ¬ Nat.Coprime h q)).card : ℝ)) +
        ((Qplus δ P n).card : ℝ) * (2 * L) + β / 2 * (n : ℝ) ^ 2 := by
    calc (∑ q ∈ Qplus δ P n, (viol V q : ℝ))
        ≤ ∑ q ∈ Qplus δ P n, ((((range q).filter (fun h => ¬ Nat.Coprime h q)).card : ℝ) + 2 * L +
          ((goodSet V L q).card : ℝ)) := sum_le_sum hper
      _ = _ + _ + _ := by rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ _ := by linarith
  -- size bounds
  have hLr : (L : ℝ) ≤ Real.sqrt δ * n + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Real.sqrt δ * (n : ℝ) by positivity); linarith
  have hB3 : (B : ℝ) ≤ 3 * n := by nlinarith only [hBr, hδ, hnr]
  have hlogB : (1 + Real.log B) ≤ 1 + 2 * Real.sqrt (3 * n) := by
    rcases Nat.eq_zero_or_pos B with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      have := Real.sqrt_nonneg (3 * (n : ℝ)); linarith
    · have hBpos : (0 : ℝ) < B := by exact_mod_cast h0
      have := log_le_two_sqrt hBpos
      have : Real.sqrt B ≤ Real.sqrt (3 * n) := Real.sqrt_le_sqrt hB3
      linarith
  have hsq3 : Real.sqrt (3 * (n : ℝ)) ≤ 2 * Real.sqrt n := by
    rw [Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  -- main terms
  have hm1 : 2 * B * rho P * ((B : ℝ) - A) / P ≤ 6 / P * rho P * δ * (n : ℝ) ^ 2 + 6 * n := by
    have hPr : (3 : ℝ) ≤ P := by exact_mod_cast hP
    rw [div_le_iff₀ (by linarith)]
    have h1 : 2 * (B : ℝ) * rho P * ((B : ℝ) - A) ≤ 2 * ((2 + 2 * δ) * n) * rho P * (δ * n + 1) := by
      gcongr
    have h2 : 2 * ((2 + 2 * δ) * (n : ℝ)) * rho P * (δ * n + 1) ≤
        6 * rho P * δ * (n : ℝ) ^ 2 + 6 * n := by
      have e : 2 * ((2 + 2 * δ) * (n : ℝ)) * rho P * (δ * n + 1) =
          (4 + 4 * δ) * (rho P * δ * (n : ℝ) ^ 2) + (4 + 4 * δ) * rho P * n := by ring
      have h3 : (4 + 4 * δ) * (rho P * δ * (n : ℝ) ^ 2) ≤ 6 * (rho P * δ * (n : ℝ) ^ 2) := by
        have : 0 ≤ rho P * δ * (n : ℝ) ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_right (by linarith only [hδ]) this
      have h4 : (4 + 4 * δ) * rho P * n ≤ 6 * n := by
        have : (4 + 4 * δ) * rho P ≤ 6 := by nlinarith only [hδ, hρ0, hρ1]
        exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
      rw [e]; linarith
    have e : (6 / P * rho P * δ * (n : ℝ) ^ 2 + 6 * n) * P = 6 * rho P * δ * (n : ℝ) ^ 2 + 6 * n * P := by
      field_simp
    rw [e]; nlinarith only [h1, h2, hPr, hnr]
  have hm2 : ((Qplus δ P n).card : ℝ) * (2 * L) ≤
      2 * Real.sqrt δ * rho P * δ * (n : ℝ) ^ 2 + (6 + 6 * W) * n + 2 + 2 * W := by
    have hc1 : ((Qplus δ P n).card : ℝ) ≤ rho P * (δ * n + 1) + W := by
      have := mul_le_mul_of_nonneg_left hBA hρ0
      linarith
    calc ((Qplus δ P n).card : ℝ) * (2 * L) ≤ (rho P * (δ * n + 1) + W) * (2 * (Real.sqrt δ * n + 1)) := by
          gcongr
      _ = 2 * Real.sqrt δ * rho P * δ * (n : ℝ) ^ 2 + 2 * rho P * δ * n + 2 * rho P * Real.sqrt δ * n +
            2 * rho P + 2 * W * Real.sqrt δ * n + 2 * W := by ring
      _ ≤ _ := by
          have e1 : 2 * rho P * δ * n ≤ 2 * n := by
            have : rho P * δ ≤ 1 := by nlinarith only [hρ1, hδ0, hδ]
            nlinarith only [this, hnr]
          have e2 : 2 * rho P * Real.sqrt δ * n ≤ 2 * n := by
            have : rho P * Real.sqrt δ ≤ 1 := by nlinarith only [hρ1, hsq, hsqs]
            nlinarith only [this, hnr]
          have e3 : 2 * (W : ℝ) * Real.sqrt δ * n ≤ 2 * W * n := by
            have : (W : ℝ) * Real.sqrt δ ≤ W := by nlinarith only [hW, hsqs]
            nlinarith only [this, hnr]
          have e4 : (0 : ℝ) ≤ W * n := by positivity
          linarith only [e1, e2, e3, e4, hρ1]
  have hm3 : 2 * B * (2 + (W : ℝ)) * (1 + Real.log B) ≤ 6 * n * (2 + W) * (1 + 4 * Real.sqrt n) := by
    have : (1 + Real.log B) ≤ 1 + 4 * Real.sqrt n := by linarith
    have hpos : 0 ≤ 1 + Real.log B := by
      rcases Nat.eq_zero_or_pos B with h0 | h0
      · rw [h0]; simp
      · have : (1 : ℝ) ≤ B := by exact_mod_cast h0
        linarith [Real.log_nonneg this]
    calc 2 * (B : ℝ) * (2 + W) * (1 + Real.log B) ≤ 2 * (3 * n) * (2 + W) * (1 + 4 * Real.sqrt n) := by
          gcongr
      _ = _ := by ring
  have habs := hN₁ n (le_trans (le_max_left _ _) hn)
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hlow : (6 * n : ℝ) + ((6 + 6 * W) * n + 2 + 2 * W) + 6 * n * (2 + W) * (1 + 4 * Real.sqrt n) ≤
      (20 * (2 + W) + 1000 / δ) * n + 60 * (2 + W) * n * Real.sqrt n := by
    have : (2 + 2 * (W : ℝ)) ≤ (2 + 2 * W) * n := by nlinarith only [hW, hn1]
    have h1000 : 0 ≤ 1000 / δ * n := by positivity
    linarith only [this, h1000, hn1,
      show 0 ≤ (2 + (W : ℝ)) * n * Real.sqrt n by positivity,
      show 0 ≤ (W : ℝ) * n by positivity]
  linarith

end HeightTwo

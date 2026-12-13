module

public import HeightTwo.ExpSum

/-!
# Equidistribution tools for Lemma 5.1: progressions, rough numbers, arc counting
-/

@[expose] public section

namespace HeightTwo

open Finset

/-- Sums over a residue class: `|Σ_{t ∈ (A,B], t ≡ u (W)} e(tα)| ≤ W / (2‖Wα‖)`. -/
lemma progression_sum_le {W : ℕ} (hW : 0 < W) {α : ℝ} (hα : 0 < dnear ((W : ℝ) * α))
    (A B u : ℕ) :
    ‖∑ t ∈ (Ioc A B).filter (fun t => t % W = u), eC ((t : ℝ) * α)‖ ≤
      W / (2 * dnear ((W : ℝ) * α)) := by
  have hd2 : 0 < 2 * dnear ((W : ℝ) * α) := by linarith
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
  rcases lt_or_ge u W with hu | hu
  · set s0 := (A + W - u) / W with hs0
    set s1 := (B + W - u) / W with hs1
    have hset : (Ioc A B).filter (fun t => t % W = u) =
        (Ico s0 s1).image (fun s => W * s + u) := by
      ext t
      simp only [mem_filter, mem_Ioc, mem_image, mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have ht : W * (t / W) + u = t := by rw [← h3]; exact Nat.div_add_mod t W
        refine ⟨t / W, ⟨?_, ?_⟩, ht⟩
        · have : s0 < t / W + 1 := by
            rw [hs0, Nat.div_lt_iff_lt_mul hW, add_mul, one_mul, mul_comm]; omega
          omega
        · have : t / W + 1 ≤ s1 := by
            rw [hs1, Nat.le_div_iff_mul_le hW, add_mul, one_mul, mul_comm]; omega
          omega
      · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
        have k1 : A + W - u < (s + 1) * W := (Nat.div_lt_iff_lt_mul hW).1 (by omega)
        have k2 : (s + 1) * W ≤ B + W - u := (Nat.le_div_iff_mul_le hW).1 (by omega)
        rw [add_mul, one_mul, mul_comm] at k1 k2
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hu
    have hinj : Set.InjOn (fun s => W * s + u) (Ico s0 s1 : Set ℕ) := by
      intro a _ b _ hab
      simp only at hab
      exact Nat.eq_of_mul_eq_mul_left hW (by omega)
    have hterm : ∀ s : ℕ, eC (((W * s + u : ℕ) : ℝ) * α) =
        eC ((u : ℝ) * α) * eC ((s : ℝ) * ((W : ℝ) * α)) := by
      intro s; rw [← eC_add]; congr 1; push_cast; ring
    rw [hset, sum_image hinj]
    simp only [hterm]
    rw [← mul_sum, sum_Ico_eq_sum_range, norm_mul, norm_eC, one_mul]
    calc _ ≤ 1 / (2 * dnear ((W : ℝ) * α)) := norm_sum_eC_le hα s0 (s1 - s0)
      _ ≤ W / (2 * dnear ((W : ℝ) * α)) := by gcongr
  · have : (Ioc A B).filter (fun t => t % W = u) = ∅ := by
      apply filter_false_of_mem
      intro t _ h
      have := Nat.mod_lt t hW
      omega
    rw [this, sum_empty, norm_zero]
    exact div_nonneg (by positivity) hd2.le

lemma eqd_coprime_mod_iff (t W : ℕ) : Nat.Coprime (t % W) W ↔ Nat.Coprime t W := by
  unfold Nat.Coprime; rw [← Nat.gcd_rec, Nat.gcd_comm]

/-- Sums over the rough numbers (coprime to the primorial) in an interval. -/
lemma rough_sum_le (P : ℕ) {α : ℝ} (hα : 0 < dnear ((primorial P : ℝ) * α)) (A B : ℕ) :
    ‖∑ t ∈ (Ioc A B).filter (fun t => Nat.Coprime t (primorial P)), eC ((t : ℝ) * α)‖ ≤
      (primorial P : ℝ) ^ 2 / (2 * dnear ((primorial P : ℝ) * α)) := by
  set W := primorial P with hWdef
  have hW : 0 < W := primorial_pos P
  have hd2 : 0 < 2 * dnear ((W : ℝ) * α) := by linarith
  set S := (Ioc A B).filter (fun t => Nat.Coprime t W) with hS
  rw [← sum_fiberwise_of_maps_to (s := S) (t := range W) (g := fun t => t % W)
    (fun t _ => mem_range.2 (Nat.mod_lt t hW))]
  have hfib : ∀ u ∈ range W, ‖∑ t ∈ S with t % W = u, eC ((t : ℝ) * α)‖ ≤
      W / (2 * dnear ((W : ℝ) * α)) := by
    intro u _
    by_cases hu : Nat.Coprime u W
    · have : S.filter (fun t => t % W = u) = (Ioc A B).filter (fun t => t % W = u) := by
        rw [hS, filter_filter]
        apply filter_congr
        intro t _
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨?_, h⟩
          rw [← h, eqd_coprime_mod_iff] at hu
          exact hu
      rw [this]
      exact progression_sum_le hW hα A B u
    · have : S.filter (fun t => t % W = u) = ∅ := by
        rw [hS, filter_filter]
        apply filter_false_of_mem
        rintro t _ ⟨h1, h2⟩
        apply hu
        rw [← h2, eqd_coprime_mod_iff]
        exact h1
      rw [this, sum_empty, norm_zero]
      exact div_nonneg (by positivity) hd2.le
  calc _ ≤ ∑ u ∈ range W, ‖∑ t ∈ S with t % W = u, eC ((t : ℝ) * α)‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ range W, (W : ℝ) / (2 * dnear ((W : ℝ) * α)) := sum_le_sum hfib
    _ = (W : ℝ) ^ 2 / (2 * dnear ((W : ℝ) * α)) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- The real part of `e(x)`. -/
lemma eqd_re_eC (x : ℝ) : (eC x).re = Real.cos (2 * Real.pi * x) := by
  unfold eC; rw [mul_comm]; exact Complex.exp_ofReal_mul_I_re _

/-- `Re e(jy) ≥ 1/2` when `j ‖y‖ ≤ 1/8`. -/
lemma eqd_half_le_re (j : ℕ) (y : ℝ) (h : (j : ℝ) * dnear y ≤ 1 / 8) :
    1 / 2 ≤ (eC ((j : ℝ) * y)).re := by
  rw [eqd_re_eC]
  set δ := y - round y with hδ
  have hdy : dnear y = |δ| := rfl
  have e : 2 * Real.pi * ((j : ℝ) * y) =
      2 * Real.pi * j * δ + ((j * round y : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hδ]; push_cast; ring
  rw [e, Real.cos_add_int_mul_two_pi]
  have hb : |2 * Real.pi * j * δ| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * j), ← hdy]
    have := Real.pi_le_four
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [Real.pi_pos]
  have hsq : (2 * Real.pi * j * δ) ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hb
  have := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * j * δ)
  linarith

/-- The pair sums in the Fejér expansion: diagonal `|R|`, off-diagonal `E`. -/
lemma eqd_pair_bound (R : Finset ℕ) (θ : ℝ) {E K : ℝ} (hE0 : 0 ≤ E)
    (hE : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ K → ‖∑ t ∈ R, eC ((k : ℝ) * ((t : ℝ) * θ))‖ ≤ E)
    (j j' : ℕ) (hj : (j : ℝ) ≤ K) (hj' : (j' : ℝ) ≤ K) :
    ‖∑ t ∈ R, eC (((j : ℝ) - j') * ((t : ℝ) * θ))‖ ≤
      (if j = j' then (R.card : ℝ) else 0) + E := by
  rcases lt_trichotomy j j' with h | h | h
  · rw [ite_eq_right h.ne, zero_add]
    have hk := hE (j' - j) (by omega)
      (by rw [Nat.cast_sub h.le]; linarith [Nat.cast_nonneg (α := ℝ) j])
    have e : ∑ t ∈ R, eC (((j : ℝ) - j') * ((t : ℝ) * θ)) =
        (starRingEnd ℂ) (∑ t ∈ R, eC (((j' - j : ℕ) : ℝ) * ((t : ℝ) * θ))) := by
      rw [map_sum]; apply sum_congr rfl; intro t _
      rw [conj_eC, Nat.cast_sub h.le]; congr 1; ring
    rw [e, Complex.norm_conj]; exact hk
  · subst h
    rw [ite_eq_left rfl, sub_self]
    simp only [zero_mul, eC_zero, sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast]
    linarith
  · rw [ite_eq_right h.ne', zero_add]
    have hk := hE (j - j') (by omega)
      (by rw [Nat.cast_sub h.le]; linarith [Nat.cast_nonneg (α := ℝ) j'])
    rw [Nat.cast_sub h.le] at hk
    exact hk

/-- **Arc counting (Fejér kernel).** If all the sums `Σ_{t ∈ R} e(k t θ)` with
`1 ≤ k ≤ 1/(8λ)` are at most `E`, then at most `64 λ |R| + 4E` elements `t ∈ R` have
`t θ` within `λ` of `y₀` modulo one. -/
lemma arc_count (R : Finset ℕ) (θ y₀ : ℝ) {lam : ℝ} (hlam : 0 < lam) (hlam' : lam ≤ 1 / 16)
    {E : ℝ}
    (hE : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ 1 / (8 * lam) →
      ‖∑ t ∈ R, eC ((k : ℝ) * ((t : ℝ) * θ))‖ ≤ E) :
    ((R.filter (fun t : ℕ => dnear ((t : ℝ) * θ - y₀) < lam)).card : ℝ) ≤
      64 * lam * R.card + 4 * E := by
  have h8 : 0 < 8 * lam := by linarith
  set x := 1 / (8 * lam) with hx
  have hx8 : 8 * lam * x = 1 := by rw [hx]; field_simp
  have hx2 : 2 ≤ x := by rw [hx, le_div_iff₀ h8]; linarith
  have hE0 : 0 ≤ E := le_trans (norm_nonneg _) (hE 1 le_rfl (by rw [Nat.cast_one]; linarith))
  set L := ⌊x⌋₊ with hL
  have hLx : (L : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxL : x < L + 1 := Nat.lt_floor_add_one x
  have hLpos : (0 : ℝ) < L := by linarith
  have h16 : 1 ≤ 16 * lam * L := by nlinarith [mul_lt_mul_of_pos_left hxL hlam]
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℂ,
      S = fun t : ℕ => ∑ j ∈ range L, eC ((j : ℝ) * ((t : ℝ) * θ - y₀)) := ⟨_, rfl⟩
  set arc := R.filter (fun t : ℕ => dnear ((t : ℝ) * θ - y₀) < lam) with harc
  -- Lower bound on the arc.
  have hlow : ∀ t ∈ arc, (L : ℝ) ^ 2 / 4 ≤ ‖S t‖ ^ 2 := by
    intro t ht
    have hdt : dnear ((t : ℝ) * θ - y₀) < lam := (mem_filter.1 ht).2
    have hre : (L : ℝ) / 2 ≤ (S t).re := by
      simp only [hS]
      rw [Complex.re_sum]
      calc (L : ℝ) / 2 = ∑ j ∈ range L, (1 / 2 : ℝ) := by
            rw [sum_const, card_range, nsmul_eq_mul]; ring
        _ ≤ _ := by
          apply sum_le_sum; intro j hj
          apply eqd_half_le_re
          have hjL : (j : ℝ) ≤ L := by exact_mod_cast (mem_range.1 hj).le
          have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          nlinarith [mul_le_mul_of_nonneg_left hdt.le hj0, mul_le_mul_of_nonneg_right hjL hlam.le,
            mul_le_mul_of_nonneg_right hLx hlam.le]
    have h1 : (L : ℝ) / 2 ≤ ‖S t‖ := le_trans hre (Complex.re_le_norm _)
    have h2 : 0 ≤ (L : ℝ) / 2 := by positivity
    nlinarith
  -- Expansion of `|S_t|²`.
  have hexp : ∀ t : ℕ, ((‖S t‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ range L, ∑ j' ∈ range L,
      eC (-(((j : ℝ) - j') * y₀)) * eC (((j : ℝ) - j') * ((t : ℝ) * θ)) := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [hS]
    rw [map_sum, sum_mul_sum]
    apply sum_congr rfl; intro j _; apply sum_congr rfl; intro j' _
    rw [conj_eC, ← eC_add, ← eC_add]; congr 1; ring
  have hcast : ((∑ t ∈ R, ‖S t‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ range L, ∑ j' ∈ range L,
      eC (-(((j : ℝ) - j') * y₀)) * ∑ t ∈ R, eC (((j : ℝ) - j') * ((t : ℝ) * θ)) := by
    rw [Complex.ofReal_sum, sum_congr rfl (fun t _ => hexp t), sum_comm]
    apply sum_congr rfl; intro j _
    rw [sum_comm]
    apply sum_congr rfl; intro j' _
    rw [mul_sum]
  have hnn : 0 ≤ ∑ t ∈ R, ‖S t‖ ^ 2 := sum_nonneg (fun t _ => by positivity)
  have hsumR : ∑ t ∈ R, ‖S t‖ ^ 2 ≤ L * R.card + L ^ 2 * E := by
    calc ∑ t ∈ R, ‖S t‖ ^ 2 = ‖((∑ t ∈ R, ‖S t‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∑ j ∈ range L, ∑ j' ∈ range L,
            eC (-(((j : ℝ) - j') * y₀)) * ∑ t ∈ R, eC (((j : ℝ) - j') * ((t : ℝ) * θ))‖ := by
          rw [hcast]
      _ ≤ ∑ j ∈ range L, ∑ j' ∈ range L, ‖∑ t ∈ R, eC (((j : ℝ) - j') * ((t : ℝ) * θ))‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun j _ =>
            (norm_sum_le _ _).trans (sum_le_sum fun j' _ => ?_))
          rw [norm_mul, norm_eC, one_mul]
      _ ≤ ∑ j ∈ range L, ∑ j' ∈ range L, ((if j = j' then (R.card : ℝ) else 0) + E) := by
          apply sum_le_sum; intro j hj; apply sum_le_sum; intro j' hj'
          have hjx : (j : ℝ) ≤ x := le_trans (by exact_mod_cast (mem_range.1 hj).le) hLx
          have hj'x : (j' : ℝ) ≤ x := le_trans (by exact_mod_cast (mem_range.1 hj').le) hLx
          exact eqd_pair_bound R θ hE0 hE j j' hjx hj'x
      _ = ∑ j ∈ range L, ((R.card : ℝ) + L * E) := by
          apply sum_congr rfl; intro j hj
          rw [sum_add_distrib, sum_ite_eq, ite_eq_left hj, sum_const, card_range, nsmul_eq_mul]
      _ = L * R.card + L ^ 2 * E := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hlowsum : (arc.card : ℝ) * (L ^ 2 / 4) ≤ ∑ t ∈ R, ‖S t‖ ^ 2 := by
    calc (arc.card : ℝ) * (L ^ 2 / 4) = ∑ t ∈ arc, (L : ℝ) ^ 2 / 4 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ arc, ‖S t‖ ^ 2 := sum_le_sum hlow
      _ ≤ ∑ t ∈ R, ‖S t‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ => by positivity)
  have hcomb := hlowsum.trans hsumR
  have key : (arc.card : ℝ) * L ≤ 4 * R.card + 4 * L * E := by
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_left hc hLpos]
  have hR0 : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
  have key2 : (arc.card : ℝ) * L ≤ (64 * lam * R.card + 4 * E) * L := by
    nlinarith [mul_le_mul_of_nonneg_right h16 hR0]
  exact le_of_mul_le_mul_right key2 hLpos

end HeightTwo

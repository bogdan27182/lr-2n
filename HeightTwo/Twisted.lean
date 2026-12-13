module

public import HeightTwo.ExpSum

/-!
# The twisted reflection inequality (the display in the proof of Lemma 5.1)
-/

@[expose] public section

namespace HeightTwo

open Finset

lemma tw_mod_cases {v q : ℕ} (hv : v < 2 * q) :
    (v < q ∧ v % q = v) ∨ (q ≤ v ∧ v % q = v - q) := by
  by_cases h : v < q
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · push Not at h
    refine Or.inr ⟨h, ?_⟩
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

lemma tw_sub_mod {r q : ℕ} (hr : r < q) :
    (r = 0 ∧ (q - r) % q = 0) ∨ (0 < r ∧ (q - r) % q = q - r) := by
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h; exact Or.inl ⟨rfl, by simp⟩
  · exact Or.inr ⟨h, Nat.mod_eq_of_lt (by omega)⟩

/-- The signed occupants at an interior site are exactly the two possible
labels h and q − h. A label at their common midpoint contributes twice. -/
lemma nfree_eq_indicators_of_interior {n q h : ℕ} {V : Finset ℕ}
    (hV : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 2*n) (hq : q ≤ 2*n)
    (hlo : 2*n-q < h) (hhi : h + (2*n-q) < q) :
    (Nfree V q h : ℝ) = (if h ∈ V then 1 else 0) + (if q-h ∈ V then 1 else 0) := by
  have e1 : V.filter (fun v => v % q = h) = V.filter (fun v => v = h) := by
    apply filter_congr; intro v hv
    obtain ⟨_,hv2⟩ := hV v hv
    rcases tw_mod_cases (v := v) (q := q) (by omega) with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
  have e2 : V.filter (fun v => (q-v%q)%q=h) = V.filter (fun v => v=q-h) := by
    apply filter_congr; intro v hv
    obtain ⟨_,hv2⟩ := hV v hv
    have hr := Nat.mod_lt v (show 0<q by omega)
    rcases tw_sub_mod hr with ⟨_,_⟩ | ⟨_,_⟩ <;>
      rcases tw_mod_cases (v:=v) (q:=q) (by omega) with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
  unfold Nfree
  rw [e1,e2,filter_eq',filter_eq']
  split_ifs <;> norm_num

lemma tw_norm_sum_le_card (s : Finset ℕ) (f : ℕ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖∑ x ∈ s, f x‖ ≤ (s.card : ℝ) := by
  calc ‖∑ x ∈ s, f x‖ ≤ ∑ x ∈ s, ‖f x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ s, (1 : ℝ) := sum_le_sum (fun x _ => hf x)
    _ = s.card := by simp

lemma tw_norm_sum_sub_le (A B : Finset ℕ) (f : ℕ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖∑ x ∈ A, f x - ∑ x ∈ B, f x‖ ≤ ((A \ B).card : ℝ) + ((B \ A).card : ℝ) := by
  rw [← sum_sdiff_sub_sum_sdiff]
  calc _ ≤ ‖∑ x ∈ A \ B, f x‖ + ‖∑ x ∈ B \ A, f x‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (tw_norm_sum_le_card _ f hf) (tw_norm_sum_le_card _ f hf)

/-- For a denominator `q ≤ 2n` and a window `(a, b]` with `2n - q < a ≤ b` and
`b + (2n - q) < q`, put `T = Σ_{v ∈ V, a < v ≤ b} e(-vθ)` and
`T' = Σ_{v ∈ V, 2n-b ≤ v < 2n-a} e(vθ)`. Then
`|T + e(-qθ) T'| ≤ Σ_{h < q} |N_q(h) - 1| + 2 (2n - q) + |Σ_{a < h ≤ b} e(-hθ)|`.
(For `a < h ≤ b` one has `N_q(h) = [h ∈ V] + [q - h ∈ V]`.) -/
lemma twisted_reflection {V : Finset ℕ} {n q a b : ℕ} (θ : ℝ)
    (hV : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * n) (hq2 : q ≤ 2 * n) (ha : 2 * n - q < a)
    (hb : b + (2 * n - q) < q) (hab : a ≤ b) :
    ‖(∑ v ∈ V.filter (fun v => v ∈ Ioc a b), eC (-((v : ℝ) * θ))) +
        eC (-((q : ℝ) * θ)) *
          ∑ v ∈ V.filter (fun v => v ∈ Ico (2 * n - b) (2 * n - a)), eC ((v : ℝ) * θ)‖ ≤
      (∑ h ∈ range q, |(Nfree V q h : ℝ) - 1|) + 2 * ((2 * n - q : ℕ) : ℝ) +
        ‖∑ h ∈ Ioc a b, eC (-((h : ℝ) * θ))‖ := by
  have hs : 2 * n - q < q := by omega
  have hbq : b < q := by omega
  -- Step 1: for `a < h ≤ b`, `N_q(h) = [h ∈ V] + [q - h ∈ V]`.
  have hN : ∀ h ∈ Ioc a b, (Nfree V q h : ℝ) =
      (if h ∈ V then 1 else 0) + (if q - h ∈ V then 1 else 0) := by
    intro h hh
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hh
    exact nfree_eq_indicators_of_interior hV hq2 (by omega) (by omega)
  set S := Ioc a b with hS
  set e := eC (-((q : ℝ) * θ)) with he
  set TW := ∑ v ∈ V.filter (fun v => v ∈ Ico (2 * n - b) (2 * n - a)), eC ((v : ℝ) * θ)
    with hTW
  set TW' := ∑ v ∈ V.filter (fun v => v ∈ Ico (q - b) (q - a)), eC ((v : ℝ) * θ) with hTW'
  set T := ∑ v ∈ V.filter (fun v => v ∈ S), eC (-((v : ℝ) * θ)) with hT
  set G := ∑ h ∈ S, eC (-((h : ℝ) * θ)) with hG
  set M := ∑ h ∈ S.filter (fun h => q - h ∈ V), eC (-((h : ℝ) * θ)) with hM
  set D := ∑ h ∈ S, ((((Nfree V q h : ℝ) - 1 : ℝ)) : ℂ) * eC (-((h : ℝ) * θ)) with hD
  -- Step 2: `D = T + M - G`, and `M = e(-qθ) T''` with the shifted window.
  have hTsum : T = ∑ h ∈ S, if h ∈ V then eC (-((h : ℝ) * θ)) else 0 := by
    rw [hT, ← sum_filter]; congr 1; ext x; simp only [mem_filter]; tauto
  have hDeq : D = T + M - G := by
    rw [hTsum, hM, sum_filter, hD, hG, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl; intro h hh
    rw [hN h hh]; split_ifs <;> push_cast <;> ring
  have hMeq : M = e * TW' := by
    rw [hM, hTW', mul_sum]
    apply sum_nbij' (fun h => q - h) (fun v => q - v)
    · intro h hh
      simp only [hS, mem_filter, mem_Ioc, mem_Ico] at hh ⊢
      exact ⟨hh.2, by omega, by omega⟩
    · intro v hv
      simp only [hS, mem_filter, mem_Ioc, mem_Ico] at hv ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [show q - (q - v) = v by omega]; exact hv.1
    · intro h hh; simp only [hS, mem_filter, mem_Ioc] at hh; omega
    · intro v hv; simp only [mem_filter, mem_Ico] at hv; omega
    · intro h hh
      simp only [hS, mem_filter, mem_Ioc] at hh
      rw [he, ← eC_add, Nat.cast_sub (by omega)]; congr 1; ring
  -- Step 3: the two windows differ in at most `2 (2n - q)` places.
  have hW : ‖TW' - TW‖ ≤ 2 * ((2 * n - q : ℕ) : ℝ) := by
    have h1 := tw_norm_sum_sub_le (V.filter (fun v => v ∈ Ico (q - b) (q - a)))
      (V.filter (fun v => v ∈ Ico (2 * n - b) (2 * n - a))) (fun v => eC ((v : ℝ) * θ))
      (fun x => (norm_eC _).le)
    have c1 : (V.filter (fun v => v ∈ Ico (q - b) (q - a)) \
        V.filter (fun v => v ∈ Ico (2 * n - b) (2 * n - a))).card ≤ 2 * n - q := by
      calc _ ≤ (Ico (q - b) (2 * n - b)).card := by
            apply card_le_card; intro v hv
            simp only [mem_sdiff, mem_filter, mem_Ico] at hv ⊢
            obtain ⟨⟨hvV, h1, h2⟩, h3⟩ := hv
            have h3' : ¬(2 * n - b ≤ v ∧ v < 2 * n - a) := fun h => h3 ⟨hvV, h⟩
            omega
        _ = 2 * n - q := by rw [Nat.card_Ico]; omega
    have c2 : (V.filter (fun v => v ∈ Ico (2 * n - b) (2 * n - a)) \
        V.filter (fun v => v ∈ Ico (q - b) (q - a))).card ≤ 2 * n - q := by
      calc _ ≤ (Ico (q - a) (2 * n - a)).card := by
            apply card_le_card; intro v hv
            simp only [mem_sdiff, mem_filter, mem_Ico] at hv ⊢
            obtain ⟨⟨hvV, h1, h2⟩, h3⟩ := hv
            have h3' : ¬(q - b ≤ v ∧ v < q - a) := fun h => h3 ⟨hvV, h⟩
            omega
        _ = 2 * n - q := by rw [Nat.card_Ico]; omega
    have c1' : ((V.filter (fun v => v ∈ Ico (q - b) (q - a)) \
        V.filter (fun v => v ∈ Ico (2 * n - b) (2 * n - a))).card : ℝ) ≤
          ((2 * n - q : ℕ) : ℝ) := by exact_mod_cast c1
    have c2' : ((V.filter (fun v => v ∈ Ico (2 * n - b) (2 * n - a)) \
        V.filter (fun v => v ∈ Ico (q - b) (q - a))).card : ℝ) ≤
          ((2 * n - q : ℕ) : ℝ) := by exact_mod_cast c2
    rw [hTW, hTW']
    linarith
  -- Step 4: `‖D‖ ≤ Σ_{h < q} |N_q(h) - 1|`.
  have hDle : ‖D‖ ≤ ∑ h ∈ range q, |(Nfree V q h : ℝ) - 1| := by
    calc ‖D‖ ≤ ∑ h ∈ S, ‖((((Nfree V q h : ℝ) - 1 : ℝ)) : ℂ) * eC (-((h : ℝ) * θ))‖ :=
          norm_sum_le _ _
      _ = ∑ h ∈ S, |(Nfree V q h : ℝ) - 1| := by
          apply sum_congr rfl; intro h _
          rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ h ∈ range q, |(Nfree V q h : ℝ) - 1| := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro h hh; rw [hS, mem_Ioc] at hh; rw [mem_range]; omega
          · intro _ _ _; exact abs_nonneg _
  -- Step 5: combine.
  have key : T + e * TW = D + G - e * (TW' - TW) := by rw [hDeq, hMeq]; ring
  rw [key]
  have h1 := norm_sub_le (D + G) (e * (TW' - TW))
  have h2 := norm_add_le D G
  have h3 : ‖e * (TW' - TW)‖ = ‖TW' - TW‖ := by rw [norm_mul, he, norm_eC, one_mul]
  linarith

end HeightTwo

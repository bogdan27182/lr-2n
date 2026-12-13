module

public import HeightTwo.Grid
public import HeightTwo.Analytic

/-!
# Assembly of the replacement theorem
-/

@[expose] public section

namespace HeightTwo

open Finset

/-! ## Assembly -/

/-- Level-set bound used at every generation. -/
lemma card_le_of_lower {C₁ c : ℝ} (hC₁ : 0 < C₁) (hc : 0 < c) {n : ℕ} (hn : 0 < n)
    (hfp : ∀ X : ℕ, ∀ L : ℝ, 0 < L →
      (((Icc 1 X).filter (fun d => L ≤ fphi d)).card : ℝ) * L ^ 2 ≤ C₁ * X)
    (T : Finset ℕ) (hT : T ⊆ Icc 1 n) {M : ℝ} (hM : 0 < M)
    (h : ∀ d ∈ T, c * n ≤ 18 * M * fphi d) :
    (T.card : ℝ) ≤ (324 * C₁ / c ^ 2) * M ^ 2 / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set L : ℝ := c * n / (18 * M) with hL
  have hLpos : 0 < L := by positivity
  have hsub : T ⊆ (Icc 1 n).filter (fun d => L ≤ fphi d) := by
    intro d hd
    refine mem_filter.2 ⟨hT hd, ?_⟩
    rw [hL, div_le_iff₀ (by positivity)]
    linarith [h d hd]
  have h1 : (T.card : ℝ) * L ^ 2 ≤ C₁ * n := by
    calc (T.card : ℝ) * L ^ 2
        ≤ (((Icc 1 n).filter (fun d => L ≤ fphi d)).card : ℝ) * L ^ 2 := by
          gcongr
      _ ≤ C₁ * n := hfp n L hLpos
  have h2 : (T.card : ℝ) ≤ C₁ * n / L ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; exact h1
  calc (T.card : ℝ) ≤ C₁ * n / L ^ 2 := h2
    _ = (324 * C₁ / c ^ 2) * M ^ 2 / n := by
      rw [hL]; field_simp; ring

lemma holes_subset {g n : ℕ} {V : Finset ℕ} : holes g n V ⊆ Icc 1 n := by
  intro d hd
  simp only [holes, mem_filter, mem_Icc] at hd ⊢
  omega

lemma children_subset {g n : ℕ} {V : Finset ℕ} {d : ℕ} :
    children g n V d ⊆ holes g n V := filter_subset _ _

/-- The real-number inequality chain that ends the proof of
`replacement`. -/
lemma final_contradiction {C₁ K B n s h₀ h₁ h₂ b : ℝ} (hC₁ : 0 < C₁) (hK : 0 < K)
    (hn : 0 < n) (hs1 : 1 ≤ s) (hs_le : s ≤ n / (2 * B))
    (h₁0 : 0 ≤ h₁) (h₂0 : 0 ≤ h₂)
    (hb₂ : h₂ ≤ K * s ^ 2 / n) (hb₁ : h₁ ≤ K * (s + 2 * h₂) ^ 2 / n)
    (hb₀ : h₀ ≤ K * (s + 2 * h₁) ^ 2 / n) (hbig : b ≤ (25 * C₁ / 4) * s ^ 2 / n)
    (hsplit : s = h₀ + b)
    (hB : B = K * (1 + 2 * K * (1 + 2 * K) ^ 2) ^ 2 + 25 * C₁ / 4 + 1) : False := by
  have hB1 : 1 ≤ B := by
    have : 0 ≤ K * (1 + 2 * K * (1 + 2 * K) ^ 2) ^ 2 + 25 * C₁ / 4 := by positivity
    rw [hB]; linarith
  have hs0 : 0 ≤ s := by linarith
  set σ : ℝ := s / n with hσ
  have hσle : σ ≤ 1 / (2 * B) := by
    rw [hσ, div_le_iff₀ hn]
    calc s ≤ n / (2 * B) := hs_le
      _ = 1 / (2 * B) * n := by ring
  have hσ1 : σ ≤ 1 := by
    have : 1 / (2 * B) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hsn : ∀ X : ℝ, X * s ^ 2 / n = X * s * σ := by
    intro X; rw [hσ]; ring
  have e₂ : h₂ ≤ K * s := by
    calc h₂ ≤ K * s ^ 2 / n := hb₂
      _ = K * s * σ := hsn K
      _ ≤ K * s * 1 := by gcongr
      _ = K * s := by ring
  have e₁ : h₁ ≤ K * (1 + 2 * K) ^ 2 * s := by
    calc h₁ ≤ K * (s + 2 * h₂) ^ 2 / n := hb₁
      _ ≤ K * (s + 2 * (K * s)) ^ 2 / n := by gcongr
      _ = (K * (1 + 2 * K) ^ 2) * s ^ 2 / n := by ring
      _ = K * (1 + 2 * K) ^ 2 * s * σ := hsn _
      _ ≤ K * (1 + 2 * K) ^ 2 * s * 1 := by gcongr
      _ = K * (1 + 2 * K) ^ 2 * s := by ring
  have e₀ : h₀ ≤ K * (1 + 2 * K * (1 + 2 * K) ^ 2) ^ 2 * s * σ := by
    calc h₀ ≤ K * (s + 2 * h₁) ^ 2 / n := hb₀
      _ ≤ K * (s + 2 * (K * (1 + 2 * K) ^ 2 * s)) ^ 2 / n := by gcongr
      _ = (K * (1 + 2 * K * (1 + 2 * K) ^ 2) ^ 2) * s ^ 2 / n := by ring
      _ = _ := hsn _
  have eB : b ≤ 25 * C₁ / 4 * s * σ := by
    calc b ≤ (25 * C₁ / 4) * s ^ 2 / n := hbig
      _ = _ := hsn _
  have hfin : s ≤ (B - 1) * s * σ := by
    calc s = h₀ + b := hsplit
      _ ≤ K * (1 + 2 * K * (1 + 2 * K) ^ 2) ^ 2 * s * σ + 25 * C₁ / 4 * s * σ := by
          linarith
      _ = (B - 1) * s * σ := by rw [hB]; ring
  have h1 : (B - 1) * σ ≤ (B - 1) * (1 / (2 * B)) := by gcongr
  have h2 : (B - 1) * (1 / (2 * B)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]; linarith
  nlinarith

theorem replacement : ReplacementStatement := by
  obtain ⟨C₁, hC₁, hfp⟩ := card_fphi_ge_le
  obtain ⟨c, hc, N₀, hxs⟩ := card_xset_ge
  set K : ℝ := 324 * C₁ / c ^ 2 with hK
  have hKpos : 0 < K := by positivity
  set B : ℝ := K * (1 + 2 * K * (1 + 2 * K) ^ 2) ^ 2 + 25 * C₁ / 4 + 1 with hB
  have hBpos : 0 < B := by positivity
  refine ⟨1 / (2 * B), by positivity, max N₀ 3, ?_⟩
  intro n hn g hg V hV hpos hα
  have hN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_contra hno
  push Not at hno
  have hno' : ∀ t : ℝ, ¬ IsLonelyTime n V t := hno
  set S := unoffered g n V with hSdef
  set s := S.card with hsdef
  set e₀ := (silent g n V).card with he₀def
  have he₀ : e₀ ≤ s := card_silent_le hg hV
  -- `s` is at most the number of replacements
  have hs_le : (s : ℝ) ≤ n / (2 * B) := by
    have h1 : s ≤ (holes g n V).card := card_filter_le _ _
    have h2 : (holes g n V).card = (V \ template g n).card :=
      card_holes_eq_card_extras hg hV
    have h3 : (s : ℝ) ≤ ((V \ template g n).card : ℝ) := by
      exact_mod_cast h2 ▸ h1
    calc (s : ℝ) ≤ _ := h3
      _ ≤ 1 / (2 * B) * n := hα
      _ = n / (2 * B) := by ring
  -- `s ≥ 1`
  have hs1 : 1 ≤ s := by
    by_contra h0
    have hS0 : S = ∅ := by
      rw [← card_eq_zero]; omega
    exact hno' _ (lonely_of_unoffered_empty hg hn3 hV hpos hS0)
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  -- holes close to `n`
  set Big := S.filter (fun d => 4 * n < 5 * d) with hBigdef
  have hBig : (Big.card : ℝ) ≤ (25 * C₁ / 4) * (s : ℝ) ^ 2 / n := by
    have hlow : ∀ d ∈ Big, 2 * (n : ℝ) / (5 * s) ≤ fphi d := by
      intro d hd
      obtain ⟨hdS, hd5⟩ := mem_filter.1 hd
      have htot : ¬ (g = 1 ∨ 2 * e₀ < Nat.totient d) := by
        intro ht
        obtain ⟨t, ht⟩ := lonely_of_large_hole hg hn3 hpos hdS hd5 ht
        exact hno' t ht
      push Not at htot
      have hd1 : 1 ≤ d := by
        have := holes_subset (filter_subset _ _ hdS)
        simp only [mem_Icc] at this; omega
      have hphi_pos : 0 < Nat.totient d := Nat.totient_pos.2 (by omega)
      have hphi : (Nat.totient d : ℝ) ≤ 2 * s := by
        have : Nat.totient d ≤ 2 * s := by omega
        exact_mod_cast this
      have hdr : 4 * (n : ℝ) < 5 * d := by exact_mod_cast hd5
      unfold fphi
      rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hphi_pos)]
      nlinarith
    have hT : Big ⊆ Icc 1 n := fun d hd =>
      holes_subset (filter_subset _ _ (filter_subset _ _ hd))
    have hLpos : 0 < 2 * (n : ℝ) / (5 * s) := by positivity
    have h1 : (Big.card : ℝ) * (2 * (n : ℝ) / (5 * s)) ^ 2 ≤ C₁ * n := by
      calc (Big.card : ℝ) * (2 * (n : ℝ) / (5 * s)) ^ 2
          ≤ (((Icc 1 n).filter (fun d => 2 * (n : ℝ) / (5 * s) ≤ fphi d)).card : ℝ) *
              (2 * (n : ℝ) / (5 * s)) ^ 2 := by
            gcongr
            exact fun d hd => mem_filter.2 ⟨hT hd, hlow d hd⟩
        _ ≤ C₁ * n := hfp n _ hLpos
    have h2 : (Big.card : ℝ) ≤ C₁ * n / (2 * (n : ℝ) / (5 * s)) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; exact h1
    calc (Big.card : ℝ) ≤ _ := h2
      _ = (25 * C₁ / 4) * (s : ℝ) ^ 2 / n := by field_simp; ring
  -- the three generations
  set H₀ := S.filter (fun d => ¬ 4 * n < 5 * d) with hH₀def
  set H₁ := H₀.biUnion (children g n V) with hH₁def
  set H₂ := H₁.biUnion (children g n V) with hH₂def
  have hH₀holes : H₀ ⊆ holes g n V := fun d hd => filter_subset _ _ (filter_subset _ _ hd)
  have hH₁holes : H₁ ⊆ holes g n V := by
    intro h hh
    obtain ⟨d, -, hhd⟩ := mem_biUnion.1 hh
    exact children_subset hhd
  have hH₂holes : H₂ ⊆ holes g n V := by
    intro h hh
    obtain ⟨d, -, hhd⟩ := mem_biUnion.1 hh
    exact children_subset hhd
  have hhole1 : ∀ d ∈ holes g n V, 1 ≤ d ∧ d ≤ n - 1 := by
    intro d hd
    simp only [holes, mem_filter, mem_Icc] at hd; omega
  -- deficits
  have hdef₀ : ∀ d ∈ H₀, 5 * (n - d) ≥ n := by
    intro d hd
    have h5 := (mem_filter.1 hd).2
    have := hhole1 d (hH₀holes hd)
    omega
  have hdef₁ : ∀ h ∈ H₁, 100 * (n - h) ≥ 9 * n := by
    intro h hh
    obtain ⟨d, hd, hhd⟩ := mem_biUnion.1 hh
    have h0 := hdef₀ d hd
    have hc := children_deficit hhd
    have := hhole1 d (hH₀holes hd)
    have := hhole1 h (children_subset hhd)
    omega
  have hdef₂ : ∀ h ∈ H₂, 100 * (n - h) ≥ n := by
    intro h hh
    obtain ⟨d, hd, hhd⟩ := mem_biUnion.1 hh
    have h0 := hdef₁ d hd
    have hc := children_deficit hhd
    have := hhole1 d (hH₁holes hd)
    have := hhole1 h (children_subset hhd)
    omega
  -- the third generation is empty
  have hH₃ : ∀ h ∈ H₂, children g n V h = ∅ := by
    intro h hh
    obtain ⟨d₁, hd₁, hhd₁⟩ := mem_biUnion.1 hh
    obtain ⟨d₀, -, hd₁d₀⟩ := mem_biUnion.1 hd₁
    have hd₁half := children_gt_half hd₁d₀
    have hhhalf := children_gt_half hhd₁
    rcases Nat.mod_two_eq_zero_or_one d₁ with hev | hodd
    · rw [children_empty_of_even hd₁half hev] at hhd₁
      simp at hhd₁
    · exact children_empty_of_even hhhalf (children_even_of_odd hd₁half hodd hhd₁)
  -- the per-hole inequality
  have hstep : ∀ d ∈ holes g n V, 100 * (n - d) ≥ n →
      c * n ≤ 18 * ((s : ℝ) + 2 * ((children g n V d).card : ℝ)) * fphi d := by
    intro d hd hD
    have h1 := hxs n hN₀ d (hhole1 d hd).1 hD
    have h2 := card_xset_le hg hn3 hV hpos hno' hd
    have hf : 0 ≤ fphi d := by unfold fphi; positivity
    have h3 : ((xset n d).card : ℝ) ≤ 18 * ((s : ℝ) + 2 * ((children g n V d).card : ℝ)) := by
      have : (xset n d).card ≤ 18 * (s + 2 * (children g n V d).card) := by omega
      exact_mod_cast this
    calc c * n ≤ ((xset n d).card : ℝ) * fphi d := h1
      _ ≤ _ := by gcongr
  have hsub_n : ∀ T ⊆ holes g n V, T ⊆ Icc 1 n := fun T hT => hT.trans holes_subset
  -- generation bounds
  have hb₂ : (H₂.card : ℝ) ≤ K * (s : ℝ) ^ 2 / n := by
    have := card_le_of_lower hC₁ hc (by omega) hfp H₂ (hsub_n _ hH₂holes)
      (M := (s : ℝ)) (by linarith) (by
        intro d hd
        have := hstep d (hH₂holes hd) (hdef₂ d hd)
        rw [hH₃ d hd] at this
        simpa using this)
    simpa [hK] using this
  have hb₁ : (H₁.card : ℝ) ≤ K * ((s : ℝ) + 2 * H₂.card) ^ 2 / n := by
    have := card_le_of_lower hC₁ hc (by omega) hfp H₁ (hsub_n _ hH₁holes)
      (M := (s : ℝ) + 2 * H₂.card) (by positivity) (by
        intro d hd
        have h1 := hstep d (hH₁holes hd) (by have := hdef₁ d hd; omega)
        have hcard : ((children g n V d).card : ℝ) ≤ H₂.card := by
          exact_mod_cast card_le_card (subset_biUnion_of_mem _ hd)
        have hf : 0 ≤ fphi d := by unfold fphi; positivity
        calc c * n ≤ _ := h1
          _ ≤ 18 * ((s : ℝ) + 2 * H₂.card) * fphi d := by gcongr)
    simpa [hK] using this
  have hb₀ : (H₀.card : ℝ) ≤ K * ((s : ℝ) + 2 * H₁.card) ^ 2 / n := by
    have := card_le_of_lower hC₁ hc (by omega) hfp H₀ (hsub_n _ hH₀holes)
      (M := (s : ℝ) + 2 * H₁.card) (by positivity) (by
        intro d hd
        have h1 := hstep d (hH₀holes hd) (by have := hdef₀ d hd; omega)
        have hcard : ((children g n V d).card : ℝ) ≤ H₁.card := by
          exact_mod_cast card_le_card (subset_biUnion_of_mem _ hd)
        have hf : 0 ≤ fphi d := by unfold fphi; positivity
        calc c * n ≤ _ := h1
          _ ≤ 18 * ((s : ℝ) + 2 * H₁.card) * fphi d := by gcongr)
    simpa [hK] using this
  -- `s = |H₀| + |Big|`
  have hsplit : (s : ℝ) = H₀.card + Big.card := by
    have := card_filter_add_card_filter_not (s := S) (p := fun d => 4 * n < 5 * d)
    rw [hsdef, ← this]; push_cast; ring
  -- the final contradiction
  exact final_contradiction hC₁ hKpos hnr hsr hs_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hb₂ hb₁ hb₀ hBig hsplit (by rw [hB])

end HeightTwo

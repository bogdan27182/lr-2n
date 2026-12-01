import HeightTwo.Rows

/-!
# Stability (Theorem 1.2) and the main theorem from the profile extraction

The analytic part of the paper (Sections 3-6: free denominators, weak limits,
the reflection identity and monotone profiles) is packaged in the single
statement `ProfileExtraction`. Logically it is equivalent to Theorem 1.2 for
sets in `[1, 2n]` (the converse is trivial: a set near a template follows the
template's own profile), so its role is to fix the exact interface with
Sections 3-6; Section 7 and the padding of high speeds are not assumed. Everything downstream of it is proved here:
`ModelZero` via the rows lemma, the classification of Section 7, the
identification of the two profiles with the templates, Theorem 1.2, and, with
Theorem 1.3, the main theorem.
-/

namespace HeightTwo

open Finset Filter Topology

lemma model_eq_template_one {m : ℕ} (U : ZMod m → ℝ) (hU : ∀ r, U r = 1) (n : ℕ) :
    model m U n = template 1 n := by
  ext v
  simp only [model, template, mem_filter, mem_Icc, mem_image, hU, one_mul]
  constructor
  · rintro ⟨⟨h1, -⟩, h3⟩
    have : v < n := by exact_mod_cast h3
    exact ⟨v, ⟨h1, by omega⟩, rfl⟩
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    have : w < n := by omega
    exact ⟨⟨h1, by omega⟩, by exact_mod_cast this⟩

lemma model_eq_template_two {m : ℕ} (h2 : 2 ∣ m) (U : ZMod m → ℝ)
    (hU : ∀ r, U r = if ZMod.castHom h2 (ZMod 2) r = 0 then 2 else 0) (n : ℕ) :
    model m U n = template 2 n := by
  ext v
  simp only [model, template, mem_filter, mem_Icc, mem_image, hU, map_natCast]
  have hpar : ((v : ZMod 2) = 0) ↔ 2 ∣ v := ZMod.natCast_eq_zero_iff v 2
  constructor
  · rintro ⟨⟨h1, -⟩, h3⟩
    by_cases hv : (v : ZMod 2) = 0
    · rw [if_pos hv] at h3
      have hlt : v < 2 * n := by exact_mod_cast (show (v : ℝ) < 2 * n by linarith)
      obtain ⟨w, rfl⟩ := hpar.1 hv
      exact ⟨w, ⟨by omega, by omega⟩, rfl⟩
    · rw [if_neg hv] at h3
      exfalso
      have : (0 : ℝ) ≤ v := by positivity
      linarith
  · rintro ⟨w, ⟨h1, h2'⟩, rfl⟩
    have hv : (((2 * w : ℕ)) : ZMod 2) = 0 := hpar.2 (dvd_mul_right 2 w)
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [if_pos hv]
    have : 2 * w < 2 * n := by omega
    have : ((2 * w : ℕ) : ℝ) < 2 * n := by exact_mod_cast this
    linarith

/-- Replacing the speeds above `2n` by unused integers in `[1, 2n]`. -/
lemma pad_low (n : ℕ) (V : Finset ℕ) (hcard : V.card = n - 1) (hpos : ∀ v ∈ V, 0 < v) :
    ∃ W : Finset ℕ, W.card = n - 1 ∧ (∀ w ∈ W, 0 < w ∧ w ≤ 2 * n) ∧
      (V \ W).card ≤ (V.filter (fun v => 2 * n < v)).card ∧
      (W \ V).card ≤ (V.filter (fun v => 2 * n < v)).card := by
  set L := V.filter (fun v => ¬ 2 * n < v) with hL
  set H := V.filter (fun v => 2 * n < v) with hH
  set A := Icc 1 (2 * n) \ V with hA
  have hLH : L.card + H.card = n - 1 := by
    rw [hL, hH, add_comm, card_filter_add_card_filter_not, hcard]
  have hAcard : H.card ≤ A.card := by
    have h1 := le_card_sdiff V (Icc 1 (2 * n))
    rw [Nat.card_Icc] at h1
    rw [hA]; omega
  obtain ⟨F, hFA, hFcard⟩ := exists_subset_card_eq hAcard
  have hdisj : Disjoint L F := by
    rw [disjoint_left]; intro x hxL hxF
    exact (mem_sdiff.1 (hFA hxF)).2 (mem_filter.1 hxL).1
  refine ⟨L ∪ F, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hdisj, hFcard, hLH]
  · intro w hw
    rcases mem_union.1 hw with hw | hw
    · obtain ⟨hwV, hw2⟩ := mem_filter.1 hw
      exact ⟨hpos w hwV, by omega⟩
    · have := mem_Icc.1 (mem_sdiff.1 (hFA hw)).1
      exact ⟨by omega, this.2⟩
  · apply card_le_card
    intro x hx
    obtain ⟨hxV, hxW⟩ := mem_sdiff.1 hx
    refine mem_filter.2 ⟨hxV, ?_⟩
    by_contra hc
    exact hxW (mem_union_left _ (mem_filter.2 ⟨hxV, hc⟩))
  · calc ((L ∪ F) \ V).card ≤ F.card := by
          apply card_le_card
          intro x hx
          obtain ⟨hxW, hxV⟩ := mem_sdiff.1 hx
          rcases mem_union.1 hxW with h | h
          · exact absurd (mem_filter.1 h).1 hxV
          · exact h
      _ = H.card := hFcard

/-- **The analytic input (Sections 3-6 of the paper).** For sets of `n - 1` speeds in
`[1, 2n]` whose strict measure tends to `0`, along a subsequence the speeds follow a
monotone profile `U` modulo a fixed `m`: `|V \ M_n| = o(n)` for the model sets
`M_n = {v ≤ 2n : v < U (v mod m) n}`, with `0 ≤ U ≤ 2` and the reflection symmetry
`U r + U (b - r) = 2` for a unit `b`. -/
def ProfileExtraction : Prop :=
  ∀ (ns : ℕ → ℕ) (Vs : ℕ → Finset ℕ), Tendsto ns atTop atTop →
    (∀ j, (Vs j).card = ns j - 1) → (∀ j, ∀ v ∈ Vs j, 0 < v ∧ v ≤ 2 * ns j) →
    Tendsto (fun j => strictMeasure (ns j) (Vs j)) atTop (𝓝 0) →
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ (m : ℕ) (_ : NeZero m) (U : ZMod m → ℝ) (b : ZMod m),
      IsUnit b ∧ (∀ r, 0 ≤ U r ∧ U r ≤ 2) ∧ (∀ r, U r + U (b - r) = 2) ∧
      Tendsto (fun j => ((Vs (φ j) \ model m U (ns (φ j))).card : ℝ) / ns (φ j)) atTop (𝓝 0)

/-- **Theorem 1.2 (stability)**, from the profile extraction. -/
theorem stability_of_extraction (hE : ProfileExtraction) : StabilityStatement := by
  intro ns Vs hns hcard hpos hhigh hmeas
  choose Ws hWcard hWrange hVW hWV using fun j => pad_low (ns j) (Vs j) (hcard j) (hpos j)
  set k : ℕ → ℝ := fun j => (((Vs j).filter (fun v => 2 * ns j < v)).card : ℝ) / ns j with hk
  have hWpos : ∀ j, ∀ w ∈ Ws j, 0 < w := fun j w hw => (hWrange j w hw).1
  have hWmeas : Tendsto (fun j => strictMeasure (ns j) (Ws j)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun j => strictMeasure (ns j) (Vs j) + 4 * k j) atTop (𝓝 0) := by
      have := hmeas.add (hhigh.const_mul 4); simpa using this
    apply squeeze_zero' (Eventually.of_forall (fun j => ENNReal.toReal_nonneg)) _ hlim
    filter_upwards [hns.eventually_ge_atTop 1] with j hj
    have hrows := strictMeasure_le_rows (n := ns j) (by omega) (hpos j) (M := Ws j)
    have hle : 4 * ((Vs j \ Ws j).card : ℝ) / ns j ≤ 4 * k j := by
      rw [hk, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast hVW j
    show strictMeasure (ns j) (Ws j) ≤ _
    linarith
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨φ, hφ, m, hm, U, b, hb, hU, hsym, hdiff⟩ :=
    hE (ns ∘ ψ) (Ws ∘ ψ) (hns.comp hψ) (fun j => hWcard _) (fun j => hWrange _) (hWmeas.comp hψ)
  refine ⟨φ, ?_⟩
  have hzero : ModelZero m U := by
    intro κ hκ N
    have e1 := ((hns.comp hψ).comp hφ).eventually_ge_atTop (max N 1)
    have e2 := ((tendsto_order.1 ((hWmeas.comp hψ).comp hφ)).2 (κ / 2) (by positivity))
    have e3 := ((tendsto_order.1 hdiff).2 (κ / 8) (by positivity))
    obtain ⟨j, hj1, hj2, hj3⟩ := (e1.and (e2.and e3)).exists
    simp only [Function.comp] at hj1 hj2 hj3
    refine ⟨ns (ψ (φ j)), le_trans (le_max_left _ _) hj1, ?_⟩
    have hn0 : 0 < ns (ψ (φ j)) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hj1)
    have hrows := strictMeasure_le_rows hn0 (hWpos (ψ (φ j))) (M := model m U (ns (ψ (φ j))))
    have e : 4 * ((Ws (ψ (φ j)) \ model m U (ns (ψ (φ j)))).card : ℝ) / ns (ψ (φ j)) =
        4 * (((Ws (ψ (φ j)) \ model m U (ns (ψ (φ j)))).card : ℝ) / ns (ψ (φ j))) := by ring
    rw [e] at hrows
    linarith
  have hcl := model_classification U b hb hU hsym hzero
  have hle : ∀ j, (templateDist (ns (ψ (φ j))) (Vs (ψ (φ j))) : ℝ) / ns (ψ (φ j)) ≤
      ((Ws (ψ (φ j)) \ model m U (ns (ψ (φ j)))).card : ℝ) / ns (ψ (φ j)) + k (ψ (φ j)) := by
    intro j
    set n := ns (ψ (φ j))
    set V := Vs (ψ (φ j))
    set W := Ws (ψ (φ j))
    set M := model m U n
    have h1 : templateDist n V ≤ (V \ M).card := by
      rcases hcl with h1 | ⟨h2, h2'⟩
      · rw [show M = template 1 n from model_eq_template_one U h1 n]; exact min_le_left _ _
      · rw [show M = template 2 n from model_eq_template_two h2 U h2' n]; exact min_le_right _ _
    have h2 : (V \ M).card ≤ (W \ M).card + (V \ W).card := by
      calc (V \ M).card ≤ ((W \ M) ∪ (V \ W)).card := by
            apply card_le_card
            intro x hx
            obtain ⟨hxV, hxM⟩ := mem_sdiff.1 hx
            by_cases hxW : x ∈ W
            · exact mem_union_left _ (mem_sdiff.2 ⟨hxW, hxM⟩)
            · exact mem_union_right _ (mem_sdiff.2 ⟨hxV, hxW⟩)
        _ ≤ _ := card_union_le _ _
    have h3 : templateDist n V ≤ (W \ M).card + (V.filter (fun v => 2 * n < v)).card :=
      le_trans h1 (le_trans h2 (Nat.add_le_add_left (hVW _) _))
    have h3' : (templateDist n V : ℝ) ≤ (W \ M).card + (V.filter (fun v => 2 * n < v)).card := by
      exact_mod_cast h3
    rw [hk]; dsimp only
    rw [← add_div]
    exact div_le_div_of_nonneg_right h3' (Nat.cast_nonneg _)
  have hlim := hdiff.add ((hhigh.comp hψ).comp hφ)
  rw [add_zero] at hlim
  exact squeeze_zero (fun j => by positivity) hle hlim

/-- **The main theorem (Theorem 1.1)**, from the profile extraction. -/
theorem main_of_extraction (hE : ProfileExtraction) : MainStatement :=
  main_of_stability (stability_of_extraction hE)

end HeightTwo

module

public import HeightTwo.Assembly

/-!
# The main theorem from the stability and replacement theorems

* `continuous_dnear`, `exists_rat_lonely`: a lonely time can be taken rational.
* `strictMeasure n V`: the Lebesgue measure `D_n(V)` of strictly lonely times
  in `[0, 1)`.
* `StabilityStatement`: Theorem 1.2 of the paper.
* `main_of_stability : StabilityStatement → MainStatement` (Section 9).
-/

@[expose] public section

namespace HeightTwo

open Finset Filter Topology MeasureTheory

lemma dnear_eq_norm (x : ℝ) : dnear x = ‖(x : UnitAddCircle)‖ := by
  rw [UnitAddCircle.norm_eq]; rfl

lemma continuous_dnear : Continuous dnear := by
  have : dnear = fun x : ℝ => ‖(x : UnitAddCircle)‖ := funext dnear_eq_norm
  rw [this]
  exact continuous_norm.comp (AddCircle.continuous_mk' 1)

/-- If `dnear y = c` with `c > 0` then `y = round y + c` or `y = round y - c`. -/
lemma eq_of_dnear_eq {y c : ℝ} (h : dnear y = c) : y = round y + c ∨ y = round y - c := by
  unfold dnear at h
  rcases abs_eq (by rw [← h]; exact abs_nonneg _) |>.1 h with h1 | h1
  · left; linarith
  · right; linarith

/-- A lonely time can be chosen rational (Section 9 of the paper). -/
lemma exists_rat_lonely {n : ℕ} {V : Finset ℕ} (hV : ∀ v ∈ V, 0 < v) {t : ℝ}
    (ht : IsLonelyTime n V t) : ∃ q : ℚ, IsLonelyTime n V q := by
  -- if some speed sits exactly at distance `1/n`, `t` itself is rational
  by_cases hA : ∃ v ∈ V, dnear ((v : ℝ) * t) = 1 / n
  · obtain ⟨v, hv, hvt⟩ := hA
    have hv0 : (0 : ℝ) < v := by exact_mod_cast hV v hv
    rcases eq_of_dnear_eq hvt with h | h
    · refine ⟨((round ((v : ℝ) * t) : ℚ) + 1 / n) / v, ?_⟩
      have : ((((round ((v : ℝ) * t) : ℚ) + 1 / n) / v : ℚ) : ℝ) = t := by
        push_cast; field_simp; linarith
      rw [this]; exact ht
    · refine ⟨((round ((v : ℝ) * t) : ℚ) - 1 / n) / v, ?_⟩
      have : ((((round ((v : ℝ) * t) : ℚ) - 1 / n) / v : ℚ) : ℝ) = t := by
        push_cast; field_simp; linarith
      rw [this]; exact ht
  push Not at hA
  have hstrict : ∀ v ∈ V, 1 / (n : ℝ) < dnear ((v : ℝ) * t) :=
    fun v hv => lt_of_le_of_ne (ht v hv) (fun h => hA v hv h.symm)
  -- the largest breakpoint below `t`
  rcases V.eq_empty_or_nonempty with hVe | hVne
  · exact ⟨0, fun v hv => by simp [hVe] at hv⟩
  let b : ℕ → ℚ := fun v =>
    max ((⌊(v : ℝ) * t - 1 / n⌋ + 1 / (n : ℚ)) / v) ((⌊(v : ℝ) * t + 1 / n⌋ - 1 / (n : ℚ)) / v)
  let e : ℚ := V.sup' hVne b
  have hbt : ∀ v ∈ V, (b v : ℝ) ≤ t := by
    intro v hv
    have hv0 : (0 : ℝ) < v := by exact_mod_cast hV v hv
    simp only [b]
    push_cast
    apply max_le
    · rw [div_le_iff₀ hv0]
      have := Int.floor_le ((v : ℝ) * t - 1 / n); linarith
    · rw [div_le_iff₀ hv0]
      have := Int.floor_le ((v : ℝ) * t + 1 / n); linarith
  have het : (e : ℝ) ≤ t := by
    obtain ⟨v, hv, hve⟩ := exists_mem_eq_sup' hVne b
    simp only [e]; rw [hve]; exact hbt v hv
  have hbe : ∀ v ∈ V, b v ≤ e := fun v hv => le_sup' b hv
  -- every breakpoint strictly below `t` is at most `e`
  have hbreak : ∀ v ∈ V, ∀ s : ℝ, s < t → dnear ((v : ℝ) * s) = 1 / n → s ≤ e := by
    intro v hv s hst hs
    have hv0 : (0 : ℝ) < v := by exact_mod_cast hV v hv
    have hbv : (b v : ℝ) ≤ e := by exact_mod_cast hbe v hv
    have hvs : (v : ℝ) * s < v * t := by nlinarith
    rcases eq_of_dnear_eq hs with h | h
    · have hk : (round ((v : ℝ) * s) : ℤ) ≤ ⌊(v : ℝ) * t - 1 / n⌋ := by
        apply Int.le_floor.2; linarith
      have hkR : ((round ((v : ℝ) * s) : ℤ) : ℝ) ≤ ⌊(v : ℝ) * t - 1 / n⌋ := by exact_mod_cast hk
      calc s = ((round ((v : ℝ) * s) : ℝ) + 1 / n) / v := by rw [eq_div_iff hv0.ne']; linarith
        _ ≤ ((⌊(v : ℝ) * t - 1 / n⌋ : ℝ) + 1 / n) / v := by gcongr
        _ ≤ b v := by simp only [b]; push_cast; exact le_max_left _ _
        _ ≤ e := hbv
    · have hk : (round ((v : ℝ) * s) : ℤ) ≤ ⌊(v : ℝ) * t + 1 / n⌋ := by
        apply Int.le_floor.2; linarith
      have hkR : ((round ((v : ℝ) * s) : ℤ) : ℝ) ≤ ⌊(v : ℝ) * t + 1 / n⌋ := by exact_mod_cast hk
      calc s = ((round ((v : ℝ) * s) : ℝ) - 1 / n) / v := by rw [eq_div_iff hv0.ne']; linarith
        _ ≤ ((⌊(v : ℝ) * t + 1 / n⌋ : ℝ) - 1 / n) / v := by gcongr
        _ ≤ b v := by simp only [b]; push_cast; exact le_max_right _ _
        _ ≤ e := hbv
  refine ⟨e, fun v hv => ?_⟩
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousOn (fun s : ℝ => dnear ((v : ℝ) * s)) (Set.Icc (e : ℝ) t) :=
    (continuous_dnear.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc het hcont
    ⟨hlt.le, (hstrict v hv).le⟩
  have hse : s ≠ e := by rintro rfl; linarith
  have hst : s ≠ t := by rintro rfl; linarith [hstrict v hv]
  have := hbreak v hv s (lt_of_le_of_ne hs.2 hst) hseq
  exact hse (le_antisymm this hs.1)

/-- The Lebesgue measure of the strictly lonely times in `[0, 1)`. -/
noncomputable def strictMeasure (n : ℕ) (V : Finset ℕ) : ℝ :=
  (volume {t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ v ∈ V, 1 / (n : ℝ) < dnear ((v : ℝ) * t)}).toReal

/-- Number of replacements from the nearer of the two templates. -/
def templateDist (n : ℕ) (V : Finset ℕ) : ℕ :=
  min (V \ template 1 n).card (V \ template 2 n).card

/-- **Stability at height two** (Theorem 1.2 of the paper). -/
def StabilityStatement : Prop :=
  ∀ (ns : ℕ → ℕ) (Vs : ℕ → Finset ℕ), Tendsto ns atTop atTop →
    (∀ j, (Vs j).card = ns j - 1) → (∀ j, ∀ v ∈ Vs j, 0 < v) →
    Tendsto (fun j => (((Vs j).filter (fun v => 2 * ns j < v)).card : ℝ) / ns j) atTop (𝓝 0) →
    Tendsto (fun j => strictMeasure (ns j) (Vs j)) atTop (𝓝 0) →
    Tendsto (fun j => (templateDist (ns j) (Vs j) : ℝ) / ns j) atTop (𝓝 0)

lemma strictMeasure_eq_zero {n : ℕ} {V : Finset ℕ} (h : ∀ t : ℝ, ¬ IsLonelyTime n V t) :
    strictMeasure n V = 0 := by
  have hempty : {t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ v ∈ V, 1 / (n : ℝ) < dnear ((v : ℝ) * t)} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hv
    exact h t (fun v hvV => (hv v hvV).le)
  unfold strictMeasure; rw [hempty]; simp

lemma card_high_le {n : ℕ} {V : Finset ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ v ∈ V, (v : ℝ) ≤ (2 + ε) * n) :
    ((V.filter (fun v => 2 * n < v)).card : ℝ) ≤ ε * n := by
  set M := ⌊(2 + ε) * (n : ℝ)⌋₊ with hM
  have hsub : V.filter (fun v => 2 * n < v) ⊆ Ioc (2 * n) M := by
    intro v hv
    obtain ⟨hvV, hv2⟩ := mem_filter.1 hv
    exact mem_Ioc.2 ⟨hv2, Nat.le_floor (hb v hvV)⟩
  have h1 : ((V.filter (fun v => 2 * n < v)).card : ℝ) ≤ ((Ioc (2 * n) M).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  rw [Nat.card_Ioc] at h1
  have hMle : (M : ℝ) ≤ (2 + ε) * n := Nat.floor_le (by positivity)
  have h2 : ((M - 2 * n : ℕ) : ℝ) ≤ ε * n := by
    rcases le_or_gt (2 * n) M with h | h
    · rw [Nat.cast_sub h]; push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le h.le]; simp; positivity
  linarith

/-- **Main theorem** (Theorem 1.1), assuming the stability theorem. -/
theorem main_of_stability (hS : StabilityStatement) : MainStatement := by
  obtain ⟨α, hα, N, hrep⟩ := replacement
  by_contra hfail
  unfold MainStatement at hfail
  push Not at hfail
  have key : ∀ j : ℕ, ∃ n, j ≤ n ∧ ∃ V : Finset ℕ, V.card = n - 1 ∧
      (∀ v ∈ V, 0 < v ∧ (v : ℝ) ≤ (2 + 1 / ((j : ℝ) + 3)) * n) ∧
      ∀ t : ℚ, ¬ IsLonelyTime n V t :=
    fun j => hfail (1 / ((j : ℝ) + 3)) (by positivity) j
  choose ns hns Vs hcard hbound hno using key
  have hnoR : ∀ j (t : ℝ), ¬ IsLonelyTime (ns j) (Vs j) t := by
    intro j t ht
    obtain ⟨q, hq⟩ := exists_rat_lonely (fun v hv => (hbound j v hv).1) ht
    exact hno j q hq
  have hns_tend : Tendsto ns atTop atTop := tendsto_atTop_mono hns tendsto_id
  have hhigh : Tendsto (fun j => (((Vs j).filter (fun v => 2 * ns j < v)).card : ℝ) / ns j)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
    · intro j; positivity
    · intro j
      have hc := card_high_le (by positivity) (fun v hv => (hbound j v hv).2)
      have hj : 1 / ((j : ℝ) + 3) ≤ 1 / ((j : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      rcases Nat.eq_zero_or_pos (ns j) with h0 | hpos
      · simp only [h0, Nat.cast_zero, div_zero]; positivity
      · have hnr : (0 : ℝ) < ns j := by exact_mod_cast hpos
        calc (((Vs j).filter (fun v => 2 * ns j < v)).card : ℝ) / ns j
            ≤ 1 / ((j : ℝ) + 3) := by rw [div_le_iff₀ hnr]; linarith
          _ ≤ _ := hj
  have hmeas : Tendsto (fun j => strictMeasure (ns j) (Vs j)) atTop (𝓝 0) := by
    have : ∀ j, strictMeasure (ns j) (Vs j) = 0 := fun j => strictMeasure_eq_zero (hnoR j)
    simp only [this]; exact tendsto_const_nhds
  have hdist := hS ns Vs hns_tend hcard (fun j v hv => (hbound j v hv).1) hhigh hmeas
  have hev1 : ∀ᶠ j in atTop, (templateDist (ns j) (Vs j) : ℝ) / ns j < α :=
    (tendsto_order.1 hdist).2 α hα
  have hev2 : ∀ᶠ j in atTop, max N 1 ≤ ns j := tendsto_atTop.1 hns_tend (max N 1)
  obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
  have hnpos : (0 : ℝ) < ns j := by exact_mod_cast (by omega : 0 < ns j)
  have hd : (templateDist (ns j) (Vs j) : ℝ) ≤ α * ns j := by
    rw [div_lt_iff₀ hnpos] at hj1; linarith
  have h73 : ∀ v ∈ Vs j, 0 < v ∧ 3 * v ≤ 7 * ns j := by
    intro v hv
    obtain ⟨hv0, hvb⟩ := hbound j v hv
    refine ⟨hv0, ?_⟩
    have hj3 : 1 / ((j : ℝ) + 3) ≤ 1 / 3 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have : (3 : ℝ) * v ≤ 7 * ns j := by nlinarith
    exact_mod_cast this
  unfold templateDist at hd
  rcases le_total (Vs j \ template 1 (ns j)).card (Vs j \ template 2 (ns j)).card with h | h
  · rw [min_eq_left h] at hd
    obtain ⟨t, ht⟩ := hrep (ns j) (le_trans (le_max_left _ _) hj2) 1 (Or.inl rfl) (Vs j)
      (hcard j) h73 hd
    exact hnoR j t ht
  · rw [min_eq_right h] at hd
    obtain ⟨t, ht⟩ := hrep (ns j) (le_trans (le_max_left _ _) hj2) 2 (Or.inr rfl) (Vs j)
      (hcard j) h73 hd
    exact hnoR j t ht

end HeightTwo

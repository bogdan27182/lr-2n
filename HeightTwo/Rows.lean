module

public import HeightTwo.ModelClassification

/-!
# Lemma 2.1 (rows): adding a speed costs at most `4/n` of strict measure

The paper proves the sharper constant `2/n`; the weaker bound suffices here.
-/

@[expose] public section

namespace HeightTwo

open Finset MeasureTheory

/-- The times in `[0,1)` blocked by one speed `v`. -/
lemma bad_measure {n v : ℕ} (hn : 0 < n) (hv : 0 < v) :
    volume {t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧ dnear ((v : ℝ) * t) ≤ 1 / (n : ℝ)} ≤
      ENNReal.ofReal (4 / n) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have hsub : {t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧ dnear ((v : ℝ) * t) ≤ 1 / (n : ℝ)} ⊆
      ⋃ k ∈ range (v + 1), Set.Icc (((k : ℝ) - 1 / n) / v) (((k : ℝ) + 1 / n) / v) := by
    rintro t ⟨⟨ht0, ht1⟩, hd⟩
    set x := (v : ℝ) * t
    have hx0 : 0 ≤ x := mul_nonneg hvr.le ht0
    have hxv : x < v := by have := mul_lt_mul_of_pos_left ht1 hvr; simpa [x] using this
    have hr0 : 0 ≤ round x := by
      rw [round_eq]; exact Int.floor_nonneg.2 (by linarith)
    have hrv : round x ≤ v := by
      rw [round_eq]
      have : ⌊x + 1 / 2⌋ < (v : ℤ) + 1 := by
        rw [Int.floor_lt]; push_cast; linarith
      omega
    set k := (round x).toNat with hk
    have hkZ : ((k : ℤ) : ℝ) = (round x : ℝ) := by
      rw [hk, Int.toNat_of_nonneg hr0]
    have hkR : (k : ℝ) = (round x : ℝ) := by exact_mod_cast hkZ
    have hkv : k < v + 1 := by omega
    simp only [Set.mem_iUnion, Set.mem_Icc, mem_range]
    refine ⟨k, hkv, ?_, ?_⟩
    · have : |x - round x| ≤ 1 / n := hd
      rw [abs_le] at this
      rw [div_le_iff₀ hvr, hkR]; nlinarith
    · have : |x - round x| ≤ 1 / n := hd
      rw [abs_le] at this
      rw [le_div_iff₀ hvr, hkR]; nlinarith
  calc volume {t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧ dnear ((v : ℝ) * t) ≤ 1 / (n : ℝ)}
      ≤ volume (⋃ k ∈ range (v + 1), Set.Icc (((k : ℝ) - 1 / n) / v) (((k : ℝ) + 1 / n) / v)) :=
        measure_mono hsub
    _ ≤ ∑ k ∈ range (v + 1), volume (Set.Icc (((k : ℝ) - 1 / n) / v) (((k : ℝ) + 1 / n) / v)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _k ∈ range (v + 1), ENNReal.ofReal (2 / (n * v)) := by
        apply sum_congr rfl; intro k _
        rw [Real.volume_Icc]; congr 1; field_simp; ring
    _ = ENNReal.ofReal ((v + 1) * (2 / (n * v))) := by
        rw [sum_const, card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show ((v : ℝ) + 1) = ((v + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (4 / n) := by
        apply ENNReal.ofReal_le_ofReal
        rw [show ((v : ℝ) + 1) * (2 / (n * v)) = (2 * (v + 1) / v) / n by field_simp]
        apply div_le_div_of_nonneg_right _ hnr.le
        rw [div_le_iff₀ hvr]
        have : (1 : ℝ) ≤ v := by exact_mod_cast hv
        linarith

/-- **Lemma 2.1 (rows).** `D_n(M) ≤ D_n(V) + 4 |V \ M| / n`. -/
lemma strictMeasure_le_rows {n : ℕ} (hn : 0 < n) {V M : Finset ℕ} (hV : ∀ v ∈ V, 0 < v) :
    strictMeasure n M ≤ strictMeasure n V + 4 * (V \ M).card / n := by
  set S : Finset ℕ → Set ℝ := fun W =>
    {t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ v ∈ W, 1 / (n : ℝ) < dnear ((v : ℝ) * t)} with hS
  set B : ℕ → Set ℝ := fun v =>
    {t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧ dnear ((v : ℝ) * t) ≤ 1 / (n : ℝ)} with hB
  have hsub : S M ⊆ S V ∪ ⋃ v ∈ V \ M, B v := by
    rintro t ⟨ht, hM⟩
    by_cases hall : ∀ v ∈ V \ M, 1 / (n : ℝ) < dnear ((v : ℝ) * t)
    · left
      refine ⟨ht, fun v hv => ?_⟩
      by_cases hvM : v ∈ M
      · exact hM v hvM
      · exact hall v (mem_sdiff.2 ⟨hv, hvM⟩)
    · right
      push Not at hall
      obtain ⟨v, hv, hle⟩ := hall
      simp only [Set.mem_iUnion]
      exact ⟨v, hv, ht, hle⟩
  have hfin : ∀ W, volume (S W) ≤ 1 := by
    intro W
    calc volume (S W) ≤ volume (Set.Ico (0 : ℝ) 1) := measure_mono (fun t ht => ht.1)
      _ = 1 := by rw [Real.volume_Ico]; simp
  have hmeas : volume (S M) ≤ volume (S V) + ((V \ M).card : ENNReal) * ENNReal.ofReal (4 / n) := by
    calc volume (S M) ≤ volume (S V ∪ ⋃ v ∈ V \ M, B v) := measure_mono hsub
      _ ≤ volume (S V) + volume (⋃ v ∈ V \ M, B v) := measure_union_le _ _
      _ ≤ volume (S V) + ∑ v ∈ V \ M, volume (B v) := by
          gcongr; exact measure_biUnion_finset_le _ _
      _ ≤ volume (S V) + ∑ _v ∈ V \ M, ENNReal.ofReal (4 / n) := by
          gcongr with v hv
          exact bad_measure hn (hV v (mem_sdiff.1 hv).1)
      _ = volume (S V) + ((V \ M).card : ENNReal) * ENNReal.ofReal (4 / n) := by
          rw [sum_const, nsmul_eq_mul]
  have hSV : volume (S V) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hfin V)
  have hR : ((V \ M).card : ENNReal) * ENNReal.ofReal (4 / n) =
      ENNReal.ofReal (4 * (V \ M).card / n) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hR] at hmeas
  unfold strictMeasure
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hSV, ENNReal.ofReal_ne_top⟩) hmeas
  rw [ENNReal.toReal_add hSV ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at this
  exact this

end HeightTwo

module

public import HeightTwo.CellCDF
public import HeightTwo.Pairs

/-! Physical box averages as increments of the cumulative limit in one residue class. -/

@[expose] public section

namespace HeightTwo

open Finset Filter Topology

/-- An arithmetic box starting at a positive integer counts the selected labels in
its residue window, including the starting point and excluding the next box. -/
lemma boxAvg_re_mul_eq_residueWindow {m : ℕ} [NeZero m] (V : Finset ℕ) {h : ℕ}
    (hh : 1 ≤ h) (L : ℕ) (r : ZMod m) (hr : (h : ZMod m) = r) :
    (boxAvg V m L (h : ℤ)).re * L =
      ((residueWindow V r (h-1) (h-1+m*L)).card : ℝ) := by
  classical
  let S := (range L).filter (fun t => h + m*t ∈ V)
  have hm := NeZero.pos m
  have hc : S.card = (residueWindow V r (h-1) (h-1+m*L)).card := by
    apply card_bij (fun t _ => h + m*t)
    · intro t ht
      obtain ⟨ht, hv⟩ := mem_filter.mp ht
      have hmt := Nat.mul_lt_mul_of_pos_left (mem_range.mp ht) hm
      exact mem_filter.mpr ⟨hv, by omega, by omega, by simp [hr]⟩
    · intro t _ u _ heq
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel heq)
    · intro v hv
      obtain ⟨hv, h₁, h₂, hvmod⟩ := mem_filter.mp hv
      have hcong := (ZMod.natCast_eq_natCast_iff h v m).mp (hr.trans hvmod.symm)
      obtain ⟨t, rfl⟩ := (Nat.modEq_iff_exists_eq_add (by omega)).mp hcong
      have hmt : m*t < m*L := by omega
      exact ⟨t, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_of_mul_lt_mul_left hmt), hv⟩, rfl⟩
  have hs : (∑ t ∈ range L, ind V ((h : ℤ) + m*t)) = (S.card : ℂ) := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro t _
    rw [show (h : ℤ) + m*t = ((h+m*t : ℕ) : ℤ) by simp]
    simp only [ind, Int.natCast_nonneg, Int.toNat_natCast, true_and, Nat.cast_one]
  have hb : boxAvg V m L h = (((S.card : ℝ) / L : ℝ) : ℂ) := by
    rw [boxAvg, hs]
    push_cast
    ring
  rw [hb, Complex.ofReal_re, ← hc]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [S]
  · exact div_mul_cancel₀ _ (by positivity)

/-- Moving box averages along any physical subsequence tend to the normalized
increment of the CDF of their fixed residue class. -/
theorem boxAvg_re_tendsto {m : ℕ} [NeZero m] {ns : ℕ → ℕ} {Vs : ℕ → Finset ℕ}
    {C : ZMod m → ℝ → ℝ} (hC : CellCDFLimit ns Vs C) (hns : Tendsto ns atTop atTop)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (r : ZMod m) {hs Ls : ℕ → ℕ} {x l : ℝ}
    (hh : ∀ᶠ j in atTop, 1 ≤ hs j) (hr : ∀ᶠ j in atTop, (hs j : ZMod m) = r)
    (hx : Tendsto (fun j => (hs j : ℝ) / ns (φ j)) atTop (𝓝 x))
    (hL : Tendsto (fun j => (Ls j : ℝ) / ns (φ j)) atTop (𝓝 l)) (hl : 0 < l) :
    Tendsto (fun j => (boxAvg (Vs (φ j)) m (Ls j) (hs j : ℤ)).re) atTop
      (𝓝 ((C r (x + (m : ℝ)*l) - C r x) / ((m : ℝ)*l))) := by
  let A (j : ℕ) := hs j - 1
  let B (j : ℕ) := A j + m * Ls j
  have hone := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (hns.comp hφ)
  have hA : Tendsto (fun j => (A j : ℝ) / ns (φ j)) atTop (𝓝 x) := by
    apply (show Tendsto _ _ (𝓝 x) from by simpa only [sub_zero] using hx.sub hone).congr'
    filter_upwards [hh] with j hj
    dsimp [A, Function.comp_def]
    rw [Nat.cast_sub hj, Nat.cast_one, sub_div]
  have hwidth := (tendsto_const_nhds (x := (m:ℝ))).mul hL
  have hB : Tendsto (fun j => (B j : ℝ) / ns (φ j)) atTop (𝓝 (x + (m:ℝ)*l)) := by
    apply (hA.add hwidth).congr
    intro j
    dsimp [B]
    push_cast
    ring
  have hdiff := (cellCDF_moving hC hns hφ r hB).sub (cellCDF_moving hC hns hφ r hA)
  have hmR : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  apply (hdiff.div hwidth (mul_pos hmR hl).ne').congr'
  filter_upwards [hh, hr, (hns.comp hφ).eventually_ge_atTop 1,
    (tendsto_order.mp hL).1 _ hl] with j hhj hrj hnj hLj
  change 1 ≤ ns (φ j) at hnj
  have hnR : (ns (φ j) : ℝ) ≠ 0 := by exact_mod_cast (show ns (φ j) ≠ 0 by omega)
  have hLR : (Ls j : ℝ) ≠ 0 := (div_pos_iff.mp hLj).elim (fun h => h.1.ne')
    (fun h => False.elim ((Nat.cast_nonneg (Ls j)).not_gt h.1))
  have hcount := (boxAvg_re_mul_eq_residueWindow (Vs (φ j)) hhj (Ls j) r hrj).trans
    (residueWindow_card _ _ (Nat.le_add_right (A j) (m*Ls j)))
  simp only [Pi.div_apply]
  rw [cellCDF_at_int _ hnj, cellCDF_at_int _ hnj]
  change ((m:ℝ)*prefixNat _ _ (B j)/_ - (m:ℝ)*prefixNat _ _ (A j)/_) / _ = _
  rw [← sub_div, ← mul_sub, ← hcount]
  field_simp [hmR.ne', hnR, hLR]

end HeightTwo

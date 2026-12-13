module

public import HeightTwo.CellCDF
public import HeightTwo.FreePeriods

/-! Passing the physical occupancy bound to reflected increments of the cumulative limit. -/
@[expose] public section

namespace HeightTwo
open Finset Filter Topology

/-- On an interior integer window, every site which is occupied modulo `q` is
accounted for by a selected label in the window or in its exact reflection. -/
private lemma cell_reflection_count {m n q A B : ℕ} [NeZero m]
    (V : Finset ℕ) (r : ZMod m) (hrange : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 2*n)
    (hq : q ≤ 2*n) (hA : 2*n-q < A) (hB : B+(2*n-q) < q) (hAB : A ≤ B) :
    let b := (q : ZMod m)
    (B : ℝ)-A ≤ (m : ℝ) * ((prefixNat V r B : ℝ)-prefixNat V r A +
      ((prefixNat V (b-r) (q-A-1) : ℝ)-prefixNat V (b-r) (q-B-1)) +
      ((range q).filter (fun h => Nfree V q h = 0)).card + 1) := by
  dsimp only
  classical
  let S : Finset ℕ := (Ioc A B).filter (fun h : ℕ => (h : ZMod m)=r)
  let U := residueWindow V r A B
  let W := residueWindow V ((q : ZMod m)-r) (q-B-1) (q-A-1)
  let E := (range q).filter (fun h => Nfree V q h = 0)
  have sub : S ⊆ (U ∪ W.image (fun w => q-w)) ∪ E := by
    intro h hh
    obtain ⟨hI, hr⟩ := mem_filter.mp hh
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hI
    by_cases hV : h ∈ V
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hV,hlo,hhi,hr⟩))
    by_cases hW : q-h ∈ V
    · apply mem_union_left; apply mem_union_right; apply mem_image.mpr
      refine ⟨q-h, mem_filter.mpr ⟨hW, by omega, by omega, ?_⟩, by omega⟩
      rw [Nat.cast_sub (by omega : h≤q),hr]
    apply mem_union_right; apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), ?_⟩
    have hcount := nfree_eq_indicators_of_interior (h := h) hrange hq (by omega) (by omega)
    simpa [hV, hW] using hcount
  have Hc : S.card ≤ U.card + W.card + E.card := calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _)) _
  have hc : (S.card : ℝ) ≤ U.card + W.card + E.card := by exact_mod_cast Hc
  have ha := (abs_le.mp (residueWindow_full_approx r hAB)).1
  change -(1:ℝ) ≤ (S.card : ℝ) - ((B:ℝ)-A)/m at ha
  have ht : ((B:ℝ)-A)/m ≤ (U.card : ℝ)+W.card+E.card+1 := by linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have H := (div_le_iff₀ hmR).mp ht
  dsimp only [U,W,E] at H
  rw [residueWindow_card V r hAB, residueWindow_card V _ (by omega)] at H
  linarith only [H, mul_comm (m:ℝ) (((prefixNat V r B:ℝ)-prefixNat V r A)+
    ((prefixNat V ((q:ZMod m)-r) (q-A-1):ℝ)-prefixNat V ((q:ZMod m)-r) (q-B-1))+
    ((range q).filter (fun h => Nfree V q h = 0)).card+1)]

private lemma floor_ratio_limit {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun j => (⌊z * N j⌋₊ : ℝ) / N j) atTop (𝓝 z) := by
  have h1 := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp hN
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun j => z-(1:ℝ)/N j) (h := fun _ => z)
  · simpa only [sub_zero, Function.comp_def] using (tendsto_const_nhds (x := z)).sub h1
  · exact tendsto_const_nhds
  · filter_upwards [hN.eventually_ge_atTop 1] with j hj
    have H : (0:ℝ)<N j := by exact_mod_cast hj
    rw [le_div_iff₀ H, sub_mul, div_mul_cancel₀ _ H.ne']
    exact (Nat.sub_one_lt_floor _).le
  · filter_upwards [hN.eventually_ge_atTop 1] with j hj
    have H : (0:ℝ)<N j := by exact_mod_cast hj
    exact (div_le_iff₀ H).mpr (Nat.floor_le (mul_nonneg hz H.le))

/-- Every physical free period bounds the sum of the two reflected cumulative
increments below by the length of the interval. -/
theorem physical_period_cell_inequality {m : ℕ} [NeZero m] {ns : ℕ → ℕ}
    {Vs : ℕ → Finset ℕ} {C : ZMod m → ℝ → ℝ} {b : ZMod m} {Λ τ : ℝ}
    (hCDF : CellCDFLimit ns Vs C) (hns : Tendsto ns atTop atTop)
    (hrange : ∀ j v, v ∈ Vs j → 1 ≤ v ∧ v ≤ 2*ns j)
    (hper : PhysicalFreePeriod m ns Vs b Λ) (hτ : 0<τ)
    (hband : 2-3*τ ≤ Λ ∧ Λ ≤ 2-τ/16) (r : ZMod m) {x y : ℝ}
    (hx : 3*τ<x) (hxy : x<y) (hy : y<2-7*τ) :
    y-x ≤ C r y-C r x+C (b-r) (Λ-x)-C (b-r) (Λ-y) := by
  obtain ⟨φ,q,hφ,hmark,hq,hE⟩ := hper
  let N := fun j => ns (φ j)
  let V := fun j => Vs (φ j)
  let A := fun j => ⌊x*N j⌋₊
  let B := fun j => ⌊y*N j⌋₊
  let E := fun j => ((range (q j)).filter (fun h => Nfree (V j) (q j) h = 0)).card
  have hN : Tendsto N atTop atTop := hns.comp hφ
  have hA : Tendsto (fun j => (A j:ℝ)/N j) atTop (𝓝 x) := floor_ratio_limit hN (by linarith)
  have hB : Tendsto (fun j => (B j:ℝ)/N j) atTop (𝓝 y) := floor_ratio_limit hN (by linarith)
  have h1 : Tendsto (fun j => (1:ℝ)/N j) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp hN
  change Tendsto (fun j => (q j:ℝ)/N j) atTop _ at hq
  change Tendsto (fun j => (E j:ℝ)/N j) atTop _ at hE
  have inside : ∀ᶠ j in atTop, 0<N j ∧ q j ≤ 2*N j ∧ 2*N j-q j < A j ∧
      B j+(2*N j-q j) < q j ∧ A j ≤ B j := by
    have hLo := (hq.add hA).eventually (lt_mem_nhds (show (2:ℝ)<Λ+x by linarith [hband.1]))
    have hHi := ((hq.add hq).sub hB).eventually (lt_mem_nhds (show (2:ℝ)<Λ+Λ-y by linarith [hband.1]))
    filter_upwards [hN.eventually_ge_atTop 1, hq.eventually (gt_mem_nhds
      (show Λ<2 by linarith [hband.2])), hLo,hHi] with j hj hqj hlo hhi
    have hn : (0:ℝ)<N j := by exact_mod_cast hj
    change (q j:ℝ)/N j<2 at hqj
    have hqr := (div_lt_iff₀ hn).mp hqj
    change 2<(q j:ℝ)/N j + (A j:ℝ)/N j at hlo
    change 2<(q j:ℝ)/N j + (q j:ℝ)/N j - (B j:ℝ)/N j at hhi
    rw [← add_div, lt_div_iff₀ hn] at hlo
    rw [← add_div, ← sub_div, lt_div_iff₀ hn] at hhi
    have Q : q j < 2*N j := by exact_mod_cast hqr
    have L : 2*N j < q j + A j := by exact_mod_cast hlo
    have T : (2:ℝ)*N j + B j < q j + q j := by linarith
    have U : 2*N j + B j < q j + q j := by exact_mod_cast T
    refine ⟨hj,Q.le, by omega, by omega, ?_⟩
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right hxy.le hn.le)
  have reflLimit {P : ℕ → ℕ} {z : ℝ} (hP : Tendsto (fun j => (P j:ℝ)/N j) atTop (𝓝 z))
      (hpq : ∀ᶠ j in atTop, P j < q j) :
      Tendsto (fun j => ((q j-P j-1:ℕ):ℝ)/N j) atTop (𝓝 (Λ-z)) := by
    have H := (hq.sub hP).sub h1
    rw [sub_zero] at H
    apply H.congr' _
    filter_upwards [hpq] with j hj
    rw [Nat.cast_sub (by omega : 1 ≤ q j - P j), Nat.cast_sub hj.le, Nat.cast_one, sub_div, sub_div]
  have hAU := reflLimit hA (by filter_upwards [inside] with j hj; obtain ⟨_,_,_,_,_⟩ := hj; omega)
  have hBL := reflLimit hB (by filter_upwards [inside] with j hj; obtain ⟨_,_,_,_,_⟩ := hj; omega)
  have hF := ((hCDF.limit r y).comp hφ).sub ((hCDF.limit r x).comp hφ) |>.add
    (cellCDF_moving hCDF hns hφ (b-r) hAU) |>.sub (cellCDF_moving hCDF hns hφ (b-r) hBL)
  have herr := (tendsto_const_nhds (x := (m:ℝ))).mul (hE.add h1)
  have H := hF.add herr
  simp only [add_zero, mul_zero] at H
  apply le_of_tendsto_of_tendsto (hB.sub hA) H
  filter_upwards [inside] with j hj
  obtain ⟨hn,hqj,haj,hbj,hab⟩ := hj
  have hnR : (0:ℝ)<N j := by exact_mod_cast hn
  have hfin := cell_reflection_count (V j) r (hrange (φ j)) hqj haj hbj hab
  dsimp only at hfin
  rw [(hmark j).1] at hfin
  change (B j:ℝ)/N j-(A j:ℝ)/N j ≤ cellCDF (V j) (N j) r y - cellCDF (V j) (N j) r x +
    cellCDF (V j) (N j) (b-r) (((q j-A j-1:ℕ):ℝ)/N j) -
    cellCDF (V j) (N j) (b-r) (((q j-B j-1:ℕ):ℝ)/N j) + m*((E j:ℝ)/N j+1/N j)
  rw [cellCDF_at_int _ hn, cellCDF_at_int _ hn]
  change (B j:ℝ)/N j-(A j:ℝ)/N j ≤ m*prefixNat (V j) r (B j)/N j-m*prefixNat (V j) r (A j)/N j+
    m*prefixNat (V j) (b-r) (q j-A j-1)/N j-m*prefixNat (V j) (b-r) (q j-B j-1)/N j+
    m*((E j:ℝ)/N j+1/N j)
  convert (div_le_div_of_nonneg_right hfin hnR.le) using 1 <;> ring

end HeightTwo

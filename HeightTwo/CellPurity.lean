module

public import HeightTwo.CellWindows
public import HeightTwo.BoxPurity

/-! Box purity prevents a limiting cumulative function from having an interval
on which every secant slope is bounded away from both zero and one. -/
@[expose] public section

namespace HeightTwo
open Finset Filter Topology

private lemma small_box_in_band (r : ZMod Mabs) {n L : ℕ} (V : Finset ℕ)
    (hn : 0 < n) (hL : 0 < L) {a d δ : ℝ} (ha : 0 ≤ a) (had : a < d) (hd : d ≤ 2) (hδ : 0 < δ)
    (hsize : 2 * ((Mabs:ℝ)+1) ≤ (d-a)*n)
    (hpur : (∑ h ∈ Icc 1 (2*n), min (boxAvg V Mabs L (h:ℤ)).re (1-(boxAvg V Mabs L (h:ℤ)).re))
      ≤ (δ / 4) * ((d-a)/(2*Mabs)) * n) :
    ∃ h : ℕ, 1 ≤ h ∧ (h:ZMod Mabs)=r ∧ (h:ℝ)/n ∈ Set.Icc a d ∧
      min (boxAvg V Mabs L (h:ℤ)).re (1-(boxAvg V Mabs L (h:ℤ)).re) < δ/2 := by
  classical
  have hm : (0:ℝ)< Mabs := by exact_mod_cast Mabs_pos
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  let A := ⌊a*n⌋₊
  let B := ⌊d*n⌋₊
  let S := (Ioc A B).filter (fun h : ℕ => (h:ZMod Mabs)=r)
  have hAB : A ≤ B := Nat.floor_mono (mul_le_mul_of_nonneg_right had.le hnR.le)
  have hc := (abs_le.mp (residueWindow_full_approx r hAB)).1
  have hA : (A:ℝ) ≤ a*n := Nat.floor_le (mul_nonneg ha hnR.le)
  have hB : d*n-1 < (B:ℝ) := Nat.sub_one_lt_floor _
  change -1 ≤ (S.card:ℝ) - ((B:ℝ)-A)/Mabs at hc
  have hcnt : ((d-a)/(2*Mabs)) * n ≤ (S.card : ℝ) := by
    have H : ((B:ℝ)-A)/Mabs ≤ (S.card:ℝ)+1 := by linarith
    have H' := (div_le_iff₀ hm).mp H
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [H',hA,hB,hsize]
  have hmem {h : ℕ} (hh : h ∈ S) : 1 ≤ h ∧ (h:ZMod Mabs)=r ∧ (h:ℝ)/n ∈ Set.Icc a d := by
    obtain ⟨hw,hr⟩ := mem_filter.mp hh
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hw
    refine ⟨by omega, hr, (le_div_iff₀ hnR).mpr (Nat.lt_of_floor_lt hl).le, (div_le_iff₀ hnR).mpr ?_⟩
    exact le_trans (by exact_mod_cast hu : (h:ℝ)≤B) (Nat.floor_le (mul_nonneg (ha.trans had.le) hnR.le))
  have hsub : S ⊆ Icc 1 (2*n) := by
    intro h hh
    obtain ⟨hh1,_,_,hhd⟩ := hmem hh
    refine mem_Icc.mpr ⟨hh1, ?_⟩
    have hbnd := ((div_le_iff₀ hnR).mp hhd).trans (mul_le_mul_of_nonneg_right hd hnR.le)
    exact_mod_cast hbnd
  let f (h : ℕ) := min (boxAvg V Mabs L (h:ℤ)).re (1-(boxAvg V Mabs L (h:ℤ)).re)
  have hnon (h : ℕ) : 0 ≤ f h := by
    have ht := boxAvg_re_mem_Icc V Mabs L hL (h:ℤ)
    exact le_min ht.1 (sub_nonneg.mpr ht.2)
  by_contra hf
  have hall (h : ℕ) (hh : h ∈ S) : δ/2 ≤ f h := by
    by_contra! hbad
    exact hf ⟨h, (hmem hh).1, (hmem hh).2.1, (hmem hh).2.2, hbad⟩
  have ht : (S.card:ℝ)*(δ/2) ≤ ∑ h ∈ Icc 1 (2*n), f h := by
    calc (S.card:ℝ)*(δ/2) = ∑ _h ∈ S, δ/2 := by simp
      _ ≤ ∑ h ∈ S, f h := sum_le_sum hall
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnon i)
  change ∑ h ∈ Icc 1 (2*n), f h ≤ _ at hpur
  have hspos : 0 < ((d-a)/(2*Mabs)) * n := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right hcnt (show 0 ≤ δ/2 by positivity), ht, hpur, mul_pos hδ hspos]

/-- A fixed interior interval in a single residue class cannot have all its limiting
secant slopes strictly between zero and one with a uniform margin. -/
theorem cell_no_mixed {ns : ℕ → ℕ} {Vs : ℕ → Finset ℕ}
    {C : ZMod Mabs → ℝ → ℝ} (hCDF : CellCDFLimit ns Vs C) (hns : Tendsto ns atTop atTop)
    (hrange : ∀ j v, v ∈ Vs j → 1 ≤ v ∧ v ≤ 2*ns j) (hcard : ∀ j, (Vs j).card = ns j - 1)
    (hsmall : Tendsto (fun j => strictMeasure (ns j) (Vs j)) atTop (𝓝 0))
    (r : ZMod Mabs) (a b δ : ℝ) (ha : 0<a) (hab : a<b) (hb : b<2) (hδ : 0<δ) :
    ¬ (∀ x y : ℝ, a ≤ x → x < y → y ≤ b → δ*(y-x) ≤ C r y-C r x ∧ C r y-C r x ≤ (1-δ)*(y-x)) := by
  intro hmixed
  let d := (a+b)/2
  have had : a < d := by dsimp [d]; linarith
  have hdb : d < b := by dsimp [d]; linarith
  have hm : 0 < (Mabs:ℝ) := by exact_mod_cast Mabs_pos
  let ε := (δ/4)*((d-a)/(2*Mabs))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨J,hJ,κ,hκ,N,hpur⟩ := box_purity ε hε
  have hJR : 0 < (J:ℝ) := by exact_mod_cast hJ
  let l := min ((b-d)/Mabs) (1/((Mabs:ℝ)*J))
  have hl : 0 < l := lt_min (div_pos (sub_pos.mpr hdb) hm) (by positivity)
  have hfit : l*(Mabs:ℝ) ≤ b-d := (le_div_iff₀ hm).mp (min_le_left _ _)
  have hscale : l*((Mabs:ℝ)*J) ≤ 1 := (le_div_iff₀ (mul_pos hm hJR)).mp (min_le_right _ _)
  let L (j : ℕ) := ⌊l*ns j⌋₊
  have hnsR : Tendsto (fun j => (ns j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hns
  have hL : Tendsto (fun j => (L j : ℝ)/ns j) atTop (𝓝 l) := (tendsto_nat_floor_mul_div_atTop hl.le).comp hnsR
  have hLpos : ∀ᶠ j in atTop, 0 < L j := ((tendsto_nat_floor_mul_atTop l hl).comp hns).eventually_ge_atTop 1
  have hcap (j : ℕ) : L j*Mabs*J ≤ ns j := by
    have H : (L j : ℝ) ≤ l*ns j := Nat.floor_le (mul_nonneg hl.le (Nat.cast_nonneg _))
    have hbnd : (L j : ℝ)*Mabs*J ≤ ns j := calc
      _ ≤ (l*ns j)*Mabs*J := by gcongr
      _ = (l*((Mabs:ℝ)*J))*ns j := by ring
      _ ≤ 1*ns j := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg _)
      _ = _ := one_mul _
    exact_mod_cast hbnd
  have hgood : ∀ᶠ j in atTop, ∃ h : ℕ, 1 ≤ h ∧ (h:ZMod Mabs)=r ∧ (h:ℝ)/ns j ∈ Set.Icc a d ∧
      min (boxAvg (Vs j) Mabs (L j) (h:ℤ)).re (1-(boxAvg (Vs j) Mabs (L j) (h:ℤ)).re) < δ/2 := by
    filter_upwards [hns.eventually_ge_atTop N, hns.eventually_ge_atTop 1, (tendsto_order.mp hsmall).2 _ hκ,
        hLpos, hnsR.eventually_ge_atTop (2*((Mabs:ℝ)+1)/(d-a))] with j hj hj1 hv hL1 hsize
    apply small_box_in_band r (Vs j) hj1 hL1 ha.le had (hdb.le.trans hb.le) hδ
    · simpa only [mul_comm] using (div_le_iff₀ (sub_pos.mpr had)).mp hsize
    · exact hpur (ns j) hj (Vs j) (hrange j) (hcard j) hv (L j) hL1 (hcap j)
  obtain ⟨ψ,hψ,hall⟩ := exists_seq_forall_of_frequently hgood.frequently
  choose hs hhs using hall
  obtain ⟨x,hx,φ,hφ,hconv⟩ := isCompact_Icc.tendsto_subseq (fun i => (hhs i).2.2.1)
  let w := (Mabs:ℝ)*l
  have hw : 0<w := mul_pos hm hl
  have hphys := hψ.comp hφ.tendsto_atTop
  have hboxes := boxAvg_re_tendsto (hs := hs ∘ φ) (Ls := L ∘ ψ ∘ φ) hCDF hns hphys r
    (Eventually.of_forall (fun i => (hhs (φ i)).1)) (Eventually.of_forall (fun i => (hhs (φ i)).2.1))
    hconv (hL.comp hphys) hl
  let p := (C r (x+w)-C r x)/w
  change Tendsto _ atTop (𝓝 p) at hboxes
  have hlim := hboxes.min ((tendsto_const_nhds (x := (1:ℝ))).sub hboxes)
  have hbad : min p (1-p) ≤ δ/2 := le_of_tendsto hlim (Eventually.of_forall (fun i => (hhs (φ i)).2.2.2.le))
  have hsl := hmixed x (x+w) hx.1 (by linarith) (by dsimp [w]; linarith [hx.2, mul_comm l (Mabs:ℝ)])
  have hlow : δ ≤ p := (le_div_iff₀ hw).mpr (by linarith only [hsl.1, add_sub_cancel_left x w])
  have hupp : p ≤ 1-δ := (div_le_iff₀ hw).mpr (by linarith only [hsl.2, add_sub_cancel_left x w])
  have hbound : δ ≤ min p (1-p) := le_min hlow (by linarith)
  linarith

end HeightTwo

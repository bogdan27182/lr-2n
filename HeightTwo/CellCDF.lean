module

public import HeightTwo.Extraction

/-! Real cumulative functions for the rational cell limits. Counts in one residue
class are multiplied by the modulus so that a full class has limiting slope one. -/

@[expose] public section

namespace HeightTwo
open Finset Filter Topology

/-- The selected labels of one class in the integer interval `(A,B]`. -/
def residueWindow {m : ℕ} (V : Finset ℕ) (r : ZMod m) (A B : ℕ) : Finset ℕ :=
  V.filter fun v => A < v ∧ v ≤ B ∧ (v : ZMod m) = r

/-- Number of selected labels in a residue class up to an integer endpoint. -/
def prefixNat {m : ℕ} (V : Finset ℕ) (r : ZMod m) (k : ℕ) : ℕ :=
  (V.filter fun v => v ≤ k ∧ (v : ZMod m) = r).card

lemma prefixNat_mono {m : ℕ} (V : Finset ℕ) (r : ZMod m) : Monotone (prefixNat V r) := by
  intro a b hab
  apply card_le_card
  intro v hv
  obtain ⟨hv, h, hr⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hv, h.trans hab, hr⟩

lemma residueWindow_card {m : ℕ} (V : Finset ℕ) (r : ZMod m) {A B : ℕ} (h : A ≤ B) :
    ((residueWindow V r A B).card : ℝ) = (prefixNat V r B : ℝ) - prefixNat V r A := by
  set S := V.filter fun v => v ≤ A ∧ (v : ZMod m) = r
  set T := V.filter fun v => v ≤ B ∧ (v : ZMod m) = r
  have hST : S ⊆ T := by
    intro v hv
    obtain ⟨hv, ha, hr⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv, ha.trans h, hr⟩
  have he : residueWindow V r A B = T \ S := by
    ext v
    simp only [residueWindow, S, T, mem_filter]
    grind
  rw [he, card_sdiff_of_subset hST, Nat.cast_sub (card_le_card hST)]
  rfl

lemma residueWindow_full_approx {m : ℕ} [NeZero m] (r : ZMod m) {A B : ℕ} (hab : A ≤ B) :
    |(((Ioc A B).filter (fun h : ℕ => (h : ZMod m) = r)).card : ℝ) -
      ((B : ℝ) - A) / m| ≤ 1 := by
  have e : (Ioc A B).filter (fun h : ℕ => (h : ZMod m) = r) =
      (Ioc A B).filter (fun h => h ≡ r.val [MOD m]) := by
    apply filter_congr
    intro h _
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  rw [e]
  exact card_Ioc_modEq_approx A B r.val m hab (NeZero.pos m)

/-- The physical cumulative count at an arbitrary real endpoint. -/
noncomputable def cellCDF {m : ℕ} (V : Finset ℕ) (n : ℕ) (r : ZMod m) (x : ℝ) : ℝ :=
  (m : ℝ) * prefixNat V r ⌊x * n⌋₊ / n

lemma cellCDF_mono {m : ℕ} (V : Finset ℕ) (n : ℕ) (r : ZMod m) : Monotone (cellCDF V n r) := by
  intro x y h
  unfold cellCDF
  gcongr
  exact prefixNat_mono _ _ (Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))

lemma cellCDF_at_int {m : ℕ} (V : Finset ℕ) {n : ℕ} (hn : 0 < n) (r : ZMod m) (k : ℕ) :
    cellCDF V n r ((k : ℝ) / n) = (m : ℝ) * prefixNat V r k / n := by
  simp [cellCDF, div_mul_cancel₀ _ (show (n : ℝ) ≠ 0 by positivity)]

lemma cellCDF_increment {m : ℕ} [NeZero m] (V : Finset ℕ) {n : ℕ} (hn : 0 < n)
    (r : ZMod m) {x y : ℝ} (hxy : x ≤ y) :
    cellCDF V n r y - cellCDF V n r x ≤ y - x + ((m : ℝ)+1) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  set A := ⌊x * n⌋₊
  set B := ⌊y * n⌋₊
  have hAB : A ≤ B := Nat.floor_mono (mul_le_mul_of_nonneg_right hxy hnR.le)
  have hlen : (B : ℝ) - A ≤ (y-x)*n+1 := by
    by_cases hy : 0 ≤ y
    · have hB : (B : ℝ) ≤ y*n := Nat.floor_le (mul_nonneg hy hnR.le)
      have hA : x*n-1 < A := Nat.sub_one_lt_floor _
      linarith only [hA, hB, sub_mul y x (n:ℝ)]
    · have hB : B = 0 := Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hy) hnR.le)
      rw [hB, Nat.cast_zero]
      nlinarith [Nat.cast_nonneg (α := ℝ) A, mul_nonneg (sub_nonneg.mpr hxy) hnR.le]
  have hsub : residueWindow V r A B ⊆ (Ioc A B).filter (fun v : ℕ => (v : ZMod m) = r) := by
    intro v hv
    obtain ⟨_, h1, h2, h3⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1,h2⟩, h3⟩
  have hc : ((residueWindow V r A B).card : ℝ) ≤
      (((Ioc A B).filter (fun h : ℕ => (h : ZMod m) = r)).card : ℝ) := by exact_mod_cast card_le_card hsub
  have happrox := (abs_le.mp (residueWindow_full_approx r hAB)).2
  have hdiff : (m : ℝ) * ((prefixNat V r B : ℝ) - prefixNat V r A) ≤ (B : ℝ) - A + m := by
    rw [← residueWindow_card V r hAB]
    have ht : ((residueWindow V r A B).card : ℝ) ≤ ((B : ℝ) - A + m)/m := by
      rw [add_div, div_self hmR.ne']; linarith
    simpa [mul_comm] using (le_div_iff₀ hmR).mp ht
  change (m:ℝ)*prefixNat V r B/n - (m:ℝ)*prefixNat V r A/n ≤ _
  rw [← sub_div, ← mul_sub, div_le_iff₀ hnR, add_mul, div_mul_cancel₀ _ hnR.ne']
  linarith

lemma cellCDF_dist {m : ℕ} [NeZero m] (V : Finset ℕ) {n : ℕ} (hn : 0 < n)
    (r : ZMod m) (x y : ℝ) :
    dist (cellCDF V n r x) (cellCDF V n r y) ≤ dist x y + ((m : ℝ)+1)/n := by
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (cellCDF_mono V n r h)), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [cellCDF_increment V hn r h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (cellCDF_mono V n r h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact cellCDF_increment V hn r h

lemma cellCDF_rat {m : ℕ} [NeZero m] (V : Finset ℕ) (n : ℕ) (r : ZMod m) (x : ℚ)
    (hpos : ∀ v ∈ V, 0 < v) : cellCDF V n r (x:ℝ) = m * cellDensity V n m (r.val,0,x) := by
  have he : (V.filter fun v => v ≤ ⌊(x:ℝ)*n⌋₊ ∧ (v : ZMod m) = r) =
      V.filter (fun v => v ∈ Ioc ⌊((0:ℚ):ℝ)*n⌋₊ ⌊(x:ℝ)*n⌋₊ ∧ v ≡ r.val [MOD m]) := by
    apply filter_congr
    intro v hv
    simp [← ZMod.natCast_eq_natCast_iff, hpos v hv]
  simp only [cellCDF, prefixNat, cellDensity, he]
  ring

/-- The properties of the rescaled cumulative function used to identify the profile. -/
structure CellCDFLimit {m : ℕ} [NeZero m] (ns : ℕ → ℕ) (Vs : ℕ → Finset ℕ)
    (C : ZMod m → ℝ → ℝ) : Prop where
  limit : ∀ r x, Tendsto (fun j => cellCDF (Vs j) (ns j) r x) atTop (𝓝 (C r x))
  mono : ∀ r, Monotone (C r)
  lip : ∀ r, LipschitzWith 1 (C r)
  zero : ∀ r, C r 0 = 0
  flat : ∀ r x, 2 ≤ x → C r x = C r 2
  mass : ∑ r, C r 2 = (m : ℝ)

lemma cellCDF_moving {m : ℕ} [NeZero m] {ns : ℕ → ℕ} {Vs : ℕ → Finset ℕ}
    {C : ZMod m → ℝ → ℝ} (h : CellCDFLimit ns Vs C) (hns : Tendsto ns atTop atTop)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (r : ZMod m) {xs : ℕ → ℝ} {x : ℝ}
    (hx : Tendsto xs atTop (𝓝 x)) :
    Tendsto (fun j => cellCDF (Vs (φ j)) (ns (φ j)) r (xs j)) atTop (𝓝 (C r x)) := by
  have he := (tendsto_const_div_atTop_nhds_zero_nat ((m:ℝ)+1)).comp (hns.comp hφ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < ε/4 := by positivity
  filter_upwards [(hns.comp hφ).eventually_ge_atTop 1, (tendsto_order.1 he).2 _ hp,
      Metric.tendsto_nhds.mp hx _ hp, Metric.tendsto_nhds.mp ((h.limit r x).comp hφ) _ hp]
    with j hj hj' hxs hlim
  dsimp [Function.comp_def] at hj hj' hlim
  refine lt_of_le_of_lt (dist_triangle _ (cellCDF (Vs (φ j)) (ns (φ j)) r x) _) ?_
  linarith [cellCDF_dist (Vs (φ j)) hj r (xs j) x]

lemma sum_prefixNat_full {m : ℕ} [NeZero m] {V : Finset ℕ} {n : ℕ}
    (hrange : ∀ v ∈ V, v ≤ 2*n) : ∑ r : ZMod m, prefixNat V r (2*n) = V.card := by
  classical
  have he (r : ZMod m) : prefixNat V r (2*n) = (V.filter (fun v : ℕ => (v : ZMod m) = r)).card := by
    unfold prefixNat
    congr 1
    apply filter_congr
    intro v hv
    simp [hrange v hv]
  simp_rw [he]
  exact (card_eq_sum_card_fiberwise (s := V) (t := univ) (f := fun v : ℕ => (v:ZMod m))
    (fun _ _ => mem_univ _)).symm

theorem exists_cellCDFLimit {m : ℕ} [NeZero m] {ns : ℕ → ℕ} {Vs : ℕ → Finset ℕ}
    {D : ℕ → ℕ × ℚ × ℚ → ℝ} (hns : Tendsto ns atTop atTop)
    (hcard : ∀ j, (Vs j).card = ns j - 1) (hrange : ∀ j v, v ∈ Vs j → 0 < v ∧ v ≤ 2*ns j)
    (hD : ∀ M c, Tendsto (fun j => cellDensity (Vs j) (ns j) M c) atTop (𝓝 (D M c))) :
    ∃ C : ZMod m → ℝ → ℝ, CellCDFLimit ns Vs C := by
  have e0 := (tendsto_const_div_atTop_nhds_zero_nat ((m:ℝ)+1)).comp hns
  have hrat (r : ZMod m) (q : ℚ) : Tendsto (fun j => cellCDF (Vs j) (ns j) r (q:ℝ))
      atTop (𝓝 ((m:ℝ) * D m (r.val,0,q))) := by
    simpa only [cellCDF_rat _ _ _ _ (fun v hv => (hrange _ v hv).1)] using
      (tendsto_const_nhds (x := (m:ℝ))).mul (hD m (r.val,0,q))
  have hreal (r : ZMod m) (x : ℝ) : ∃ c : ℝ, Tendsto (fun j => cellCDF (Vs j) (ns j) r x) atTop (𝓝 c) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hp : 0 < ε/10 := by positivity
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x-ε/10 < x+ε/10 by linarith)
    have hdq : dist x (q:ℝ) < ε/10 := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 <| (hns.eventually_ge_atTop 1).and <|
      ((tendsto_order.1 e0).2 _ hp).and (Metric.tendsto_nhds.mp (hrat r q) _ hp)
    refine ⟨N, fun i hi j hj => ?_⟩
    obtain ⟨hi₀, hi₁, hi₂⟩ := hN i hi
    obtain ⟨hj₀, hj₁, hj₂⟩ := hN j hj
    dsimp [Function.comp_def] at hi₁ hj₁ hi₂ hj₂
    let z := (m:ℝ)*D m (r.val,0,q)
    have hix := dist_triangle (cellCDF (Vs i) (ns i) r x) (cellCDF (Vs i) (ns i) r q) z
    have hjx := dist_triangle (cellCDF (Vs j) (ns j) r x) (cellCDF (Vs j) (ns j) r q) z
    have hij := dist_triangle_right (cellCDF (Vs i) (ns i) r x) (cellCDF (Vs j) (ns j) r x) z
    dsimp [z] at hix hjx hij
    linarith [cellCDF_dist (Vs i) hi₀ r x q, cellCDF_dist (Vs j) hj₀ r x q]
  choose C hC using hreal
  refine ⟨C, hC, ?_, ?_, ?_, ?_, ?_⟩
  · intro r x y hxy
    exact le_of_tendsto_of_tendsto' (hC r x) (hC r y) (fun j => cellCDF_mono _ _ _ hxy)
  · intro r
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul]
    have ht := (tendsto_const_nhds (x := dist x y)).add e0
    rw [add_zero] at ht
    apply le_of_tendsto_of_tendsto ((hC r x).dist (hC r y)) ht
    filter_upwards [hns.eventually_ge_atTop 1] with j hj
    exact cellCDF_dist _ hj r x y
  · intro r
    have he (j : ℕ) : cellCDF (Vs j) (ns j) r 0 = 0 := by
      have hem : (Vs j).filter (fun v : ℕ => v ≤ 0 ∧ (v:ZMod m)=r) = ∅ := by
        apply filter_false_of_mem
        intro v hv; have := (hrange j v hv).1; omega
      simp only [cellCDF, prefixNat, zero_mul, Nat.floor_zero, hem, card_empty, Nat.cast_zero, mul_zero, zero_div]
    exact tendsto_nhds_unique (hC r 0) (by simpa only [he] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop)))
  · intro r x hx
    have he (j : ℕ) : cellCDF (Vs j) (ns j) r x = cellCDF (Vs j) (ns j) r 2 := by
      have h₂ : ⌊(2:ℝ)*ns j⌋₊ = 2*ns j := by rw [show (2:ℝ)*ns j = ((2*ns j:ℕ):ℝ) by push_cast; ring, Nat.floor_natCast]
      have hbound : 2*ns j ≤ ⌊x*ns j⌋₊ := h₂ ▸ Nat.floor_mono (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))
      simp only [cellCDF, h₂]
      congr 2
      unfold prefixNat
      apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
      apply filter_congr
      intro v hv
      have hv₂ := (hrange j v hv).2
      simp [hv₂, hv₂.trans hbound]
    exact tendsto_nhds_unique (hC r x) ((hC r 2).congr (fun j => (he j).symm))
  · have hs := tendsto_finsetSum (univ : Finset (ZMod m)) (fun r _ => hC r 2)
    have he (j : ℕ) : ∑ r : ZMod m, cellCDF (Vs j) (ns j) r 2 = (m:ℝ)*cellDensity (Vs j) (ns j) 1 (0,0,2) := by
      have h₂ : ⌊(2:ℝ)*ns j⌋₊ = 2*ns j := by rw [show (2:ℝ)*ns j = ((2*ns j:ℕ):ℝ) by push_cast; ring, Nat.floor_natCast]
      rw [cellDensity_total (hrange j)]
      simp only [cellCDF, h₂, ← sum_div, ← mul_sum, ← Nat.cast_sum,
        sum_prefixNat_full (m := m) (fun v hv => (hrange j v hv).2)]
      ring
    have hm := (tendsto_const_nhds (x := (m:ℝ))).mul (hD 1 (0,0,2))
    rw [cell_limit_total hns hcard hrange hD, mul_one] at hm
    exact tendsto_nhds_unique hs (hm.congr (fun j => (he j).symm))

end HeightTwo

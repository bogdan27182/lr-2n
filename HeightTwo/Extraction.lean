module

public import HeightTwo.Stability

/-!
# Compactness of cell densities for profile extraction

The limit argument of Sections 5–6 starts by passing to a subsequence along which
the cell densities of the speed sets converge for every modulus, residue and
rational interval. The diagonal extraction below uses compactness of `[0,1]^ℕ`.
-/

@[expose] public section

namespace HeightTwo

open Filter Topology

/-- **Diagonal extraction.** Countably many sequences in `[0, 1]` converge along a
common subsequence. -/
lemma diagonal_extraction (a : ℕ → ℕ → ℝ) (ha : ∀ j i, a j i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ L ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun j => a (φ j) i) atTop (𝓝 L) := by
  have hs : IsCompact (Set.pi Set.univ (fun _ : ℕ => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨L, hL, φ, hφ, hlim⟩ := hs.tendsto_subseq (x := a) (fun j => by
    simp only [Set.mem_pi, Set.mem_univ, true_implies]; exact ha j)
  refine ⟨φ, hφ, fun i => ⟨L i, hL i (Set.mem_univ _), ?_⟩⟩
  exact (tendsto_pi_nhds.1 hlim) i

/-- Diagonal extraction along a given sequence tending to infinity, in the form used
for subsequences of `n_j`: the composed index still tends to infinity. -/
lemma diagonal_extraction' (a : ℕ → ℕ → ℝ) (ha : ∀ j i, a j i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ i, ∃ L ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun j => a (φ j) i) atTop (𝓝 L) := by
  obtain ⟨φ, hφ, h⟩ := diagonal_extraction a ha
  exact ⟨φ, hφ.tendsto_atTop, h⟩

/-- Diagonal extraction for a countable family of sequences in `[0, 1]`. -/
lemma diagonal_extraction_countable {ι : Type*} [Countable ι] (a : ℕ → ι → ℝ)
    (ha : ∀ j i, a j i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ i, ∃ L ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun j => a (φ j) i) atTop (𝓝 L) := by
  have hs : IsCompact (Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨L, hL, φ, hφ, hlim⟩ := hs.tendsto_subseq (x := a) (fun j => by
    simp only [Set.mem_pi, Set.mem_univ, true_implies]; exact ha j)
  exact ⟨φ, hφ.tendsto_atTop, fun i => ⟨L i, hL i (Set.mem_univ _), (tendsto_pi_nhds.1 hlim) i⟩⟩

open Finset in
/-- The cell density of `V` at scale `n`: the number of `v ∈ V` with `v ≡ r (mod M)`
and `⌊x n⌋ < v ≤ ⌊y n⌋`, divided by `n`, for the cell `c = (r, x, y)`. -/
noncomputable def cellDensity (V : Finset ℕ) (n M : ℕ) (c : ℕ × ℚ × ℚ) : ℝ :=
  ((V.filter (fun v => v ∈ Ioc ⌊(c.2.1 : ℝ) * n⌋₊ ⌊(c.2.2 : ℝ) * n⌋₊ ∧ v ≡ c.1 [MOD M])).card : ℝ) / n

open Finset in
lemma cellDensity_mem {V : Finset ℕ} {n : ℕ} (hV : V.card ≤ n) (M : ℕ) (c : ℕ × ℚ × ℚ) :
    cellDensity V n M c ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cellDensity
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast h0)]
    exact_mod_cast le_trans (card_filter_le _ _) hV

/-- **Cell limits.** For sets with at most `n` elements, along a subsequence every
cell density converges. -/
theorem cell_limits (M : ℕ) (ns : ℕ → ℕ) (Vs : ℕ → Finset ℕ) (hcard : ∀ j, (Vs j).card ≤ ns j) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ D : ℕ × ℚ × ℚ → ℝ, ∀ c, D c ∈ Set.Icc (0 : ℝ) 1 ∧
      Tendsto (fun j => cellDensity (Vs (φ j)) (ns (φ j)) M c) atTop (𝓝 (D c)) := by
  obtain ⟨φ, hφ, h⟩ := diagonal_extraction_countable
    (fun j c => cellDensity (Vs j) (ns j) M c) (fun j c => cellDensity_mem (hcard j) M c)
  choose D hD hlim using h
  exact ⟨φ, hφ, D, fun c => ⟨hD c, hlim c⟩⟩

open Finset in
/-- Cell densities are additive in the interval. -/
lemma cellDensity_add (V : Finset ℕ) (n M r : ℕ) {x y z : ℚ} (hxy : x ≤ y) (hyz : y ≤ z) :
    cellDensity V n M (r, x, z) = cellDensity V n M (r, x, y) + cellDensity V n M (r, y, z) := by
  unfold cellDensity
  dsimp only
  rw [← add_div]
  congr 1
  have hA : ⌊(x : ℝ) * n⌋₊ ≤ ⌊(y : ℝ) * n⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hxy) (Nat.cast_nonneg _))
  have hB : ⌊(y : ℝ) * n⌋₊ ≤ ⌊(z : ℝ) * n⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hyz) (Nat.cast_nonneg _))
  set F : ℚ → ℚ → Finset ℕ := fun a b =>
    V.filter (fun v => v ∈ Ioc ⌊(a : ℝ) * n⌋₊ ⌊(b : ℝ) * n⌋₊ ∧ v ≡ r [MOD M]) with hF
  have hset : F x z = F x y ∪ F y z := by
    ext v
    simp only [hF, mem_filter, mem_union, mem_Ioc]
    constructor
    · rintro ⟨hv, ⟨h1, h2⟩, hm⟩
      by_cases hvy : v ≤ ⌊(y : ℝ) * n⌋₊
      · exact Or.inl ⟨hv, ⟨h1, hvy⟩, hm⟩
      · exact Or.inr ⟨hv, ⟨by omega, h2⟩, hm⟩
    · rintro (⟨hv, ⟨h1, h2⟩, hm⟩ | ⟨hv, ⟨h1, h2⟩, hm⟩)
      · exact ⟨hv, ⟨h1, by omega⟩, hm⟩
      · exact ⟨hv, ⟨by omega, h2⟩, hm⟩
  have hdisj : Disjoint (F x y) (F y z) := by
    rw [disjoint_left]
    intro v h1 h2
    simp only [hF, mem_filter, mem_Ioc] at h1 h2
    omega
  show ((F x z).card : ℝ) = ((F x y).card : ℝ) + ((F y z).card : ℝ)
  rw [hset, card_union_of_disjoint hdisj, Nat.cast_add]

/-- The limit cell function is additive. -/
lemma cell_limit_add {M : ℕ} {ns : ℕ → ℕ} {Vs : ℕ → Finset ℕ} {φ : ℕ → ℕ} {D : ℕ × ℚ × ℚ → ℝ}
    (hD : ∀ c, Tendsto (fun j => cellDensity (Vs (φ j)) (ns (φ j)) M c) atTop (𝓝 (D c)))
    (r : ℕ) {x y z : ℚ} (hxy : x ≤ y) (hyz : y ≤ z) :
    D (r, x, z) = D (r, x, y) + D (r, y, z) := by
  have h := (hD (r, x, y)).add (hD (r, y, z))
  have e : (fun j => cellDensity (Vs (φ j)) (ns (φ j)) M (r, x, y) +
      cellDensity (Vs (φ j)) (ns (φ j)) M (r, y, z)) =
      fun j => cellDensity (Vs (φ j)) (ns (φ j)) M (r, x, z) := by
    funext j; rw [cellDensity_add _ _ _ _ hxy hyz]
  rw [e] at h
  exact tendsto_nhds_unique (hD (r, x, z)) h

open Finset in
/-- A cell holds at most `(y - x)/M` of the scale, up to `O(1/n)`. -/
lemma cellDensity_le (V : Finset ℕ) {n M : ℕ} (hn : 0 < n) (hM : 0 < M) (r : ℕ) {x y : ℚ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    cellDensity V n M (r, x, y) ≤ (y - x : ℝ) / M + (1 / M + 1) / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set A := ⌊(x : ℝ) * n⌋₊
  set B := ⌊(y : ℝ) * n⌋₊
  have hAB : A ≤ B :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hxy) (Nat.cast_nonneg _))
  have hsub : V.filter (fun v => v ∈ Ioc A B ∧ v ≡ r [MOD M]) ⊆ (Ioc A B).filter (· ≡ r [MOD M]) := by
    intro v hv
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨h1, h2⟩
  have hcard := card_le_card hsub
  have happ := card_Ioc_modEq_approx A B r M hAB hM
  rw [abs_le] at happ
  have hB : (B : ℝ) ≤ y * n := Nat.floor_le (mul_nonneg (by exact_mod_cast (le_trans hx hxy)) hnr.le)
  have hA : (x : ℝ) * n - 1 < A := Nat.sub_one_lt_floor _
  have hcnt : ((V.filter (fun v => v ∈ Ioc A B ∧ v ≡ r [MOD M])).card : ℝ) ≤
      ((y - x : ℝ) * n + 1) / M + 1 := by
    have h1 : ((V.filter (fun v => v ∈ Ioc A B ∧ v ≡ r [MOD M])).card : ℝ) ≤
        (((Ioc A B).filter (· ≡ r [MOD M])).card : ℝ) := by exact_mod_cast hcard
    have h2 : ((B : ℝ) - A) / M ≤ ((y - x : ℝ) * n + 1) / M :=
      div_le_div_of_nonneg_right (by nlinarith) hMr.le
    linarith [happ.2]
  unfold cellDensity
  dsimp only
  rw [div_le_iff₀ hnr]
  have e : ((y - x : ℝ) / M + (1 / M + 1) / n) * n = ((y - x : ℝ) * n + 1) / M + 1 := by
    field_simp; ring
  rw [e]
  exact hcnt

/-- The limit cell function is dominated by `(y - x)/M`. -/
lemma cell_limit_le {M : ℕ} (hM : 0 < M) {ns : ℕ → ℕ} {Vs : ℕ → Finset ℕ} {φ : ℕ → ℕ}
    {D : ℕ × ℚ × ℚ → ℝ} (hns : Tendsto (fun j => ns (φ j)) atTop atTop)
    (hD : ∀ c, Tendsto (fun j => cellDensity (Vs (φ j)) (ns (φ j)) M c) atTop (𝓝 (D c)))
    (r : ℕ) {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    D (r, x, y) ≤ (y - x : ℝ) / M := by
  have hg : Tendsto (fun j => (y - x : ℝ) / M + (1 / M + 1) / (ns (φ j) : ℝ)) atTop
      (𝓝 ((y - x : ℝ) / M + 0)) :=
    tendsto_const_nhds.add ((tendsto_const_div_atTop_nhds_zero_nat (1 / (M : ℝ) + 1)).comp hns)
  rw [add_zero] at hg
  apply le_of_tendsto_of_tendsto (hD (r, x, y)) hg
  filter_upwards [hns.eventually_ge_atTop 1] with j hj
  exact cellDensity_le _ (by omega) hM r hx hxy

/-- The cell function of the cutoff profile `U` modulo `m`: the class `r` occupies
`(0, U r)` with density `1/m`. -/
def ProfileCells (m : ℕ) (U : ZMod m → ℝ) (D : ℕ × ℚ × ℚ → ℝ) : Prop :=
  ∀ r < m, ∀ x y : ℚ, 0 ≤ x → x ≤ y →
    D (r, x, y) = (min (y : ℝ) (U (r : ZMod m)) - min (x : ℝ) (U (r : ZMod m))) / m

open Finset in
set_option maxHeartbeats 1000000 in
/-- **From cell limits to the model sets (Lemma 6.2, one direction).** If the cell
densities converge to those of a cutoff profile, then `|V \ M_n| = o(n)`. -/
theorem sdiff_model_of_cells {m : ℕ} [NeZero m] (U : ZMod m → ℝ) (hU : ∀ r, 0 ≤ U r ∧ U r ≤ 2)
    {ns : ℕ → ℕ} {Vs : ℕ → Finset ℕ} (hns : Tendsto ns atTop atTop)
    (hrange : ∀ j, ∀ v ∈ Vs j, 0 < v ∧ v ≤ 2 * ns j) {D : ℕ × ℚ × ℚ → ℝ}
    (hD : ∀ c, Tendsto (fun j => cellDensity (Vs j) (ns j) m c) atTop (𝓝 (D c)))
    (hcells : ProfileCells m U D) :
    Tendsto (fun j => ((Vs j \ model m U (ns j)).card : ℝ) / ns j) atTop (𝓝 0) := by
  have hm0 : 0 < m := NeZero.pos m
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- rational cut points just below each `U r`
  have hq : ∀ r : ℕ, ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ U (r : ZMod m) ∧ U (r : ZMod m) - q < ε / 2 ∧
      ∀ v n : ℕ, 1 ≤ v → U (r : ZMod m) * n ≤ v → ⌊(q : ℝ) * n⌋₊ < v := by
    intro r
    rcases (hU (r : ZMod m)).1.lt_or_eq with hpos | hzero
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (U (r : ZMod m) - ε / 2) < U (r : ZMod m) by
        apply max_lt hpos; linarith)
      have hq0 : (0 : ℝ) ≤ q := le_trans (le_max_left _ _) hq1.le
      refine ⟨q, by exact_mod_cast hq0, hq2.le, by linarith [le_max_right 0 (U (r : ZMod m) - ε / 2)],
        fun v n hv hUv => ?_⟩
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h1 : (⌊(q : ℝ) * n⌋₊ : ℝ) ≤ q * n := Nat.floor_le (mul_nonneg hq0 hn0)
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp; omega
      · have hnr : (0 : ℝ) < n := by exact_mod_cast hn
        have h2 : (q : ℝ) * n < U (r : ZMod m) * n := mul_lt_mul_of_pos_right hq2 hnr
        have : (⌊(q : ℝ) * n⌋₊ : ℝ) < v := by linarith
        exact_mod_cast this
    · refine ⟨0, le_refl _, by rw [← hzero]; simp, by rw [← hzero]; push_cast; linarith,
        fun v n hv _ => by simp; omega⟩
  choose q hq0 hqU hqε hqv using hq
  -- the limit cell values are small
  have hDsmall : ∀ r < m, D (r, q r, 2) < ε / (2 * m) + ε / (4 * m) := by
    intro r hr
    rw [hcells r hr (q r) 2 (hq0 r) (by
      have := hqU r; have := (hU (r : ZMod m)).2
      have h : (q r : ℝ) ≤ 2 := by linarith
      exact_mod_cast h)]
    have h2 : min ((2 : ℚ) : ℝ) (U (r : ZMod m)) = U (r : ZMod m) := by
      push_cast; exact min_eq_right (hU _).2
    have hq' : min ((q r : ℚ) : ℝ) (U (r : ZMod m)) = q r := min_eq_left (hqU r)
    rw [h2, hq', div_lt_iff₀ hmr]
    have : ε / (2 * m) * m = ε / 2 := by field_simp
    have h4 : 0 < ε / (4 * m) * m := by positivity
    rw [add_mul, this]; linarith [hqε r]
  -- eventually every relevant cell density is small
  have hev : ∀ᶠ j in atTop, ∀ r ∈ range m,
      cellDensity (Vs j) (ns j) m (r, q r, 2) < ε / (2 * m) + ε / (4 * m) := by
    rw [eventually_all_finset]
    intro r hr
    exact (tendsto_order.1 (hD (r, q r, 2))).2 _ (hDsmall r (mem_range.1 hr))
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hev.and (hns.eventually_ge_atTop 1))
  refine ⟨J, fun j hj => ?_⟩
  obtain ⟨hcell, hn1⟩ := hJ j hj
  set n := ns j
  set V := Vs j
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hfloor2 : ⌊((2 : ℚ) : ℝ) * n⌋₊ = 2 * n := by
    rw [show ((2 : ℚ) : ℝ) * n = ((2 * n : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have hsub : V \ model m U n ⊆ (range m).biUnion (fun r =>
      V.filter (fun v => v ∈ Ioc ⌊((q r : ℚ) : ℝ) * n⌋₊ ⌊((2 : ℚ) : ℝ) * n⌋₊ ∧ v ≡ r [MOD m])) := by
    intro v hv
    obtain ⟨hvV, hvM⟩ := mem_sdiff.1 hv
    obtain ⟨hv1, hv2⟩ := hrange j v hvV
    rw [mem_biUnion]
    refine ⟨v % m, mem_range.2 (Nat.mod_lt _ hm0), mem_filter.2 ⟨hvV, mem_Ioc.2 ⟨?_, ?_⟩,
      (Nat.mod_modEq v m).symm⟩⟩
    · have hnot : ¬ ((v : ℝ) < U (v : ZMod m) * n) := by
        intro h; exact hvM (mem_filter.2 ⟨mem_Icc.2 ⟨hv1, hv2⟩, h⟩)
      push Not at hnot
      rw [← ZMod.natCast_mod v m] at hnot
      exact hqv (v % m) v n hv1 hnot
    · rw [hfloor2]; exact hv2
  have hcard := le_trans (card_le_card hsub) card_biUnion_le
  have hsum : ((V \ model m U n).card : ℝ) / n ≤
      ∑ r ∈ range m, cellDensity V n m (r, q r, 2) := by
    unfold cellDensity
    dsimp only
    rw [← sum_div]
    apply div_le_div_of_nonneg_right _ hnr.le
    exact_mod_cast hcard
  have hlt : ∑ r ∈ range m, cellDensity V n m (r, q r, 2) <
      ∑ _r ∈ range m, (ε / (2 * m) + ε / (4 * m)) :=
    sum_lt_sum_of_nonempty ⟨0, mem_range.2 hm0⟩ (fun r hr => hcell r hr)
  have htot : ∑ _r ∈ range m, (ε / (2 * m) + ε / (4 * m)) = 3 * ε / 4 := by
    rw [sum_const, card_range, nsmul_eq_mul]; field_simp; ring
  have hnn : 0 ≤ ((V \ model m U n).card : ℝ) / n := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- **The analytic input in cell form.** Along a subsequence, the cell densities modulo
some `m` converge to those of a cutoff profile `U` with `0 ≤ U ≤ 2` and the reflection
symmetry `U r + U (b - r) = 2` for a unit `b`. `cell_limits` supplies a
subsequence along which all cell densities converge; the identification of the
limit corresponds to Sections 3-6 of the paper. -/
def ProfileCellExtraction : Prop :=
  ∀ (ns : ℕ → ℕ) (Vs : ℕ → Finset ℕ), Tendsto ns atTop atTop →
    (∀ j, (Vs j).card = ns j - 1) → (∀ j, ∀ v ∈ Vs j, 0 < v ∧ v ≤ 2 * ns j) →
    Tendsto (fun j => strictMeasure (ns j) (Vs j)) atTop (𝓝 0) →
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ (m : ℕ) (_ : NeZero m) (U : ZMod m → ℝ) (b : ZMod m),
      IsUnit b ∧ (∀ r, 0 ≤ U r ∧ U r ≤ 2) ∧ (∀ r, U r + U (b - r) = 2) ∧
      ∃ D : ℕ × ℚ × ℚ → ℝ,
        (∀ c, Tendsto (fun j => cellDensity (Vs (φ j)) (ns (φ j)) m c) atTop (𝓝 (D c))) ∧
        ProfileCells m U D

theorem extraction_of_cells (h : ProfileCellExtraction) : ProfileExtraction := by
  intro ns Vs hns hcard hrange hmeas
  obtain ⟨φ, hφ, m, hm, U, b, hb, hU, hsym, D, hD, hcells⟩ := h ns Vs hns hcard hrange hmeas
  exact ⟨φ, hφ, m, hm, U, b, hb, hU, hsym,
    sdiff_model_of_cells U hU (hns.comp hφ) (fun j => hrange (φ j)) hD hcells⟩

/-- **The main theorem (Theorem 1.1)** from the cell form of the analytic input. -/
theorem main_of_cells (h : ProfileCellExtraction) : MainStatement :=
  main_of_extraction (extraction_of_cells h)

/-- **Cell limits for all moduli at once.** -/
theorem cell_limits_all (ns : ℕ → ℕ) (Vs : ℕ → Finset ℕ) (hcard : ∀ j, (Vs j).card ≤ ns j) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ D : ℕ → ℕ × ℚ × ℚ → ℝ, ∀ M c,
      Tendsto (fun j => cellDensity (Vs (φ j)) (ns (φ j)) M c) atTop (𝓝 (D M c)) := by
  obtain ⟨φ, hφ, h⟩ := diagonal_extraction_countable
    (fun j (k : ℕ × (ℕ × ℚ × ℚ)) => cellDensity (Vs j) (ns j) k.1 k.2)
    (fun j k => cellDensity_mem (hcard j) k.1 k.2)
  choose L _ hL using h
  exact ⟨φ, hφ, fun M c => L (M, c), fun M c => hL (M, c)⟩

/-- **Identification of cell limits**, proved in `HeightTwo.Identification`. For sets of
`n - 1` speeds in `[1, 2n]` with strict measure `→ 0` whose cell densities converge
for every modulus, the limit cell function is, for some modulus `m`, that of a cutoff
profile `U : ℤ/mℤ → [0,2]` with `U r + U (b - r) = 2` for a unit `b`. No subsequence
is extracted here: a further subsequence used inside a proof has the same limits. -/
def CellIdentification : Prop :=
  ∀ (ns : ℕ → ℕ) (Vs : ℕ → Finset ℕ) (D : ℕ → ℕ × ℚ × ℚ → ℝ), Tendsto ns atTop atTop →
    (∀ j, (Vs j).card = ns j - 1) → (∀ j, ∀ v ∈ Vs j, 0 < v ∧ v ≤ 2 * ns j) →
    Tendsto (fun j => strictMeasure (ns j) (Vs j)) atTop (𝓝 0) →
    (∀ M c, Tendsto (fun j => cellDensity (Vs j) (ns j) M c) atTop (𝓝 (D M c))) →
    ∃ (m : ℕ) (_ : NeZero m) (U : ZMod m → ℝ) (b : ZMod m),
      IsUnit b ∧ (∀ r, 0 ≤ U r ∧ U r ≤ 2) ∧ (∀ r, U r + U (b - r) = 2) ∧ ProfileCells m U (D m)

theorem cells_of_identification (h : CellIdentification) : ProfileCellExtraction := by
  intro ns Vs hns hcard hrange hmeas
  obtain ⟨φ, hφ, D, hD⟩ := cell_limits_all ns Vs (fun j => by rw [hcard j]; omega)
  obtain ⟨m, hm, U, b, hb, hU, hsym, hcells⟩ :=
    h (ns ∘ φ) (Vs ∘ φ) D (hns.comp hφ) (fun j => hcard _) (fun j => hrange _) (hmeas.comp hφ) hD
  exact ⟨φ, hφ, m, hm, U, b, hb, hU, hsym, D m, hD m, hcells⟩

/-- **The main theorem (Theorem 1.1)** from the identification of cell limits. -/
theorem main_of_identification (h : CellIdentification) : MainStatement :=
  main_of_cells (cells_of_identification h)

open Finset in
/-- The whole range `(0, 2n]` at modulus `1` holds all `n - 1` speeds. -/
lemma cellDensity_total {V : Finset ℕ} {n : ℕ} (hrange : ∀ v ∈ V, 0 < v ∧ v ≤ 2 * n) :
    cellDensity V n 1 (0, 0, 2) = (V.card : ℝ) / n := by
  have hf : V.filter (fun v => v ∈ Ioc ⌊((0 : ℚ) : ℝ) * n⌋₊ ⌊((2 : ℚ) : ℝ) * n⌋₊ ∧ v ≡ 0 [MOD 1]) = V := by
    refine filter_true_of_mem (fun v hv => ?_)
    obtain ⟨h1, h2⟩ := hrange v hv
    refine ⟨mem_Ioc.2 ⟨?_, ?_⟩, Nat.modEq_one⟩
    · simp; omega
    · rw [show ((2 : ℚ) : ℝ) * n = ((2 * n : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]; exact h2
  unfold cellDensity
  dsimp only
  rw [hf]

/-- **Total mass of the limit** (the paper's `∫ F = 1`). -/
lemma cell_limit_total {ns : ℕ → ℕ} {Vs : ℕ → Finset ℕ} {D : ℕ → ℕ × ℚ × ℚ → ℝ}
    (hns : Tendsto ns atTop atTop) (hcard : ∀ j, (Vs j).card = ns j - 1)
    (hrange : ∀ j, ∀ v ∈ Vs j, 0 < v ∧ v ≤ 2 * ns j)
    (hD : ∀ M c, Tendsto (fun j => cellDensity (Vs j) (ns j) M c) atTop (𝓝 (D M c))) :
    D 1 (0, 0, 2) = 1 := by
  have hlim : Tendsto (fun j => cellDensity (Vs j) (ns j) 1 (0, 0, 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun j => (1 : ℝ) - 1 / (ns j : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ((tendsto_const_div_atTop_nhds_zero_nat 1).comp hns)
    rw [sub_zero] at h1
    apply h1.congr'
    filter_upwards [hns.eventually_ge_atTop 1] with j hj
    rw [cellDensity_total (hrange j), hcard j]
    have hnr : (0 : ℝ) < ns j := by exact_mod_cast hj
    rw [Nat.cast_sub hj]; field_simp; push_cast; ring
  exact tendsto_nhds_unique (hD 1 (0, 0, 2)) hlim

open Finset in
/-- Refining the modulus from `M` to `k M` splits a cell into `k` cells. -/
lemma cellDensity_refine (V : Finset ℕ) (n : ℕ) {M k r : ℕ} (hM : 0 < M) (hk : 0 < k) (hr : r < M)
    (x y : ℚ) :
    cellDensity V n M (r, x, y) = ∑ i ∈ range k, cellDensity V n (k * M) (r + i * M, x, y) := by
  unfold cellDensity
  dsimp only
  rw [← sum_div]
  congr 1
  set I := Ioc ⌊(x : ℝ) * n⌋₊ ⌊(y : ℝ) * n⌋₊
  have hset : V.filter (fun v => v ∈ I ∧ v ≡ r [MOD M]) = (range k).biUnion
      (fun i => V.filter (fun v => v ∈ I ∧ v ≡ r + i * M [MOD k * M])) := by
    ext v
    simp only [mem_filter, mem_biUnion, mem_range]
    constructor
    · rintro ⟨hv, hI, hm⟩
      -- `v % (kM) = r + i M` with `i = (v % (kM)) / M`
      refine ⟨(v % (k * M)) / M, ?_, hv, hI, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hM]; exact Nat.mod_lt _ (Nat.mul_pos hk hM)
      · have h1 : v % (k * M) % M = r := by
          rw [Nat.mod_mul_left_mod]; unfold Nat.ModEq at hm; rw [hm, Nat.mod_eq_of_lt hr]
        have h2 : r + (v % (k * M)) / M * M = v % (k * M) := by
          have := Nat.mod_add_div (v % (k * M)) M
          rw [h1] at this; linarith [mul_comm M ((v % (k * M)) / M)]
        rw [h2]; exact (Nat.mod_modEq v (k * M)).symm
    · rintro ⟨i, hi, hv, hI, hm⟩
      refine ⟨hv, hI, ?_⟩
      have := Nat.ModEq.of_mul_left k hm
      calc v ≡ r + i * M [MOD M] := this
        _ ≡ r [MOD M] := by
          unfold Nat.ModEq; rw [Nat.add_mul_mod_self_right]
  rw [hset, card_biUnion]
  · push_cast; rfl
  · intro i hi j hj hij
    rw [Function.onFun, disjoint_left]
    intro v h1 h2
    simp only [mem_filter] at h1 h2
    have h := (h1.2.2.symm.trans h2.2.2)
    unfold Nat.ModEq at h
    have hi' : r + i * M < k * M := by
      have : i < k := mem_range.1 hi
      nlinarith
    have hj' : r + j * M < k * M := by
      have : j < k := mem_range.1 hj
      nlinarith
    rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at h
    exact hij (Nat.eq_of_mul_eq_mul_right hM (by omega))

/-- **Consistency of cell limits across moduli.** -/
lemma cell_limit_refine {ns : ℕ → ℕ} {Vs : ℕ → Finset ℕ} {D : ℕ → ℕ × ℚ × ℚ → ℝ}
    (hD : ∀ M c, Tendsto (fun j => cellDensity (Vs j) (ns j) M c) atTop (𝓝 (D M c)))
    {M k r : ℕ} (hM : 0 < M) (hk : 0 < k) (hr : r < M) (x y : ℚ) :
    D M (r, x, y) = ∑ i ∈ Finset.range k, D (k * M) (r + i * M, x, y) := by
  have h := tendsto_finsetSum (Finset.range k) (fun i _ => hD (k * M) (r + i * M, x, y))
  have e : (fun j => ∑ i ∈ Finset.range k, cellDensity (Vs j) (ns j) (k * M) (r + i * M, x, y)) =
      fun j => cellDensity (Vs j) (ns j) M (r, x, y) := by
    funext j; rw [cellDensity_refine _ _ hM hk hr]
  rw [e] at h
  exact tendsto_nhds_unique (hD M (r, x, y)) h

end HeightTwo

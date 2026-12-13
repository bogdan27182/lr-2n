module

public import HeightTwo.Rational

/-! Physical free denominators on lower bands approaching two, in one unit class. -/

@[expose] public section

namespace HeightTwo

open Filter Topology Finset

/-- A period obtained from free physical orders in a specified residue class, with a
vanishing proportion of empty sites. The index map tends to infinity. -/
def PhysicalFreePeriod (m : ℕ) (ns : ℕ → ℕ) (V : ℕ → Finset ℕ) (b : ZMod m) (lam : ℝ) : Prop :=
  ∃ φ q : ℕ → ℕ, Tendsto φ atTop atTop ∧
    (∀ j, (q j : ZMod m) = b ∧ ∀ v ∈ V (φ j), ¬ q j ∣ v) ∧
    Tendsto (fun j => (q j : ℝ) / ns (φ j)) atTop (𝓝 lam) ∧
    Tendsto (fun j => (((range (q j)).filter (fun h => Nfree (V (φ j)) (q j) h = 0)).card : ℝ)
      / ns (φ j)) atTop (𝓝 0)

/-- At fixed band and tolerance, the mass estimate and the empty-site estimate
supply a single free order of the required quality for every sufficiently late race. -/
private lemma eventually_good_free {m : ℕ} (hm : 0 < m) {ns : ℕ → ℕ} {V : ℕ → Finset ℕ}
    (hns : Tendsto ns atTop atTop) (hV : ∀ j v, v ∈ V j → 1 ≤ v ∧ v ≤ 2 * ns j)
    (hcard : ∀ j, (V j).card = ns j - 1)
    (hsmall : Tendsto (fun j => strictMeasure (ns j) (V j)) atTop (𝓝 0))
    {τ ε : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 100) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ q : ℕ, IsUnit (q : ZMod m) ∧ (∀ v ∈ V j, ¬ q ∣ v) ∧
      (q : ℝ) / ns j ∈ Set.Icc (2 - 3*τ) (2 - τ/16) ∧
      (((range q).filter (fun h => Nfree (V j) q h = 0)).card : ℝ) / ns j ≤ ε := by
  classical
  obtain ⟨P₀, hP₀⟩ := etaFree_spec τ hτ0 hτ
  obtain ⟨L, hL⟩ := exists_nat_gt (8 / (ε * etaFree))
  let P := max (max P₀ 3) (max m L)
  have hPP₀ : P₀ ≤ P := (le_max_left ..).trans (le_max_left ..)
  have hP3 : 3 ≤ P := (le_max_right ..).trans (le_max_left ..)
  have hmP : m ≤ P := (le_max_left ..).trans (le_max_right ..)
  have hLP : L ≤ P := (le_max_right ..).trans (le_max_right ..)
  have hPr : 0 < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hraw : 8 / (ε * etaFree) < (P : ℝ) := hL.trans_le (by exact_mod_cast hLP)
  have hcost : 4 / (P : ℝ) ≤ ε * etaFree / 2 := by
    rw [div_le_iff₀ hPr]
    have := (div_lt_iff₀ (mul_pos hε etaFree_pos)).mp hraw
    linarith [show P * (ε * etaFree) = ε * etaFree * (P : ℝ) by ring]
  let w := rho P * (47 * τ / 16)
  have hw : 0 < w := mul_pos (rho_pos P) (by positivity)
  have hβ : 0 < ε * etaFree * w / 2 := by
    have := etaFree_pos
    positivity
  obtain ⟨κ₁, hκ₁, N₁, hmiss⟩ := hP₀ P hPP₀
  obtain ⟨κ₂, hκ₂, N₂, hempty⟩ := empty_sites hτ0 hτ hP3 hβ
  filter_upwards [hns.eventually_ge_atTop (max 1 (max N₁ N₂)),
    (tendsto_order.1 hsmall).2 _ hκ₁, (tendsto_order.1 hsmall).2 _ hκ₂] with j hj hj₁ hj₂
  let n := ns j
  have hn : 1 ≤ n := (le_max_left ..).trans hj
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let Q := FreeQ τ P n (V j)
  have hcount : etaFree * w * n ≤ (Q.card : ℝ) := by
    have hl := hmiss n (by dsimp [n]; omega) (V j) (hV j) (hcard j) hj₁
    have hu : ((Miss τ P n (V j)).card : ℝ) ≤ Q.card := by
      exact_mod_cast card_le_card (miss_subset_freeQ hτ hn (hV j))
    dsimp [w]; linarith [hl.trans hu]
  have hQ : Q.Nonempty := by
    apply card_pos.mp
    exact_mod_cast (mul_pos (mul_pos etaFree_pos hw) hnR).trans_le hcount
  let cost := fun q => (((range q).filter (fun h => Nfree (V j) q h = 0)).card : ℝ)
  have ht := hempty n (by dsimp [n]; omega) (V j) (hV j) hj₂
  have hsum : ∑ q ∈ Q, cost q ≤ ∑ _q ∈ Q, ε * (n : ℝ) := by
    rw [sum_const, nsmul_eq_mul]
    calc ∑ q ∈ Q, cost q ≤ (4 / P) * w * (n : ℝ)^2 + (ε * etaFree * w / 2) * n^2 := by
                              simpa only [w, mul_assoc] using ht
         _ ≤ (ε * etaFree / 2) * w * n^2 + (ε * etaFree * w / 2) * n^2 := by gcongr
         _ = (etaFree * w * n) * (ε * n) := by ring
         _ ≤ Q.card * (ε * n) := mul_le_mul_of_nonneg_right hcount (by positivity)
  obtain ⟨q, hq, hqc⟩ := exists_le_of_sum_le hQ hsum
  obtain ⟨hqK, hc, hf⟩ := mem_filter.1 hq
  obtain ⟨_, hlo, hhi⟩ := mem_filter.1 hqK
  have hcM : q.Coprime m := by
    refine Nat.coprime_of_dvd fun p hp hpq hpm => ?_
    have hpP := hp.dvd_primorial_iff.2 ((Nat.le_of_dvd hm hpm).trans hmP)
    have hd := Nat.dvd_gcd hpq hpP
    rw [hc.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  exact ⟨q, (ZMod.isUnit_iff_coprime q m).2 hcM, hf,
    ⟨(le_div_iff₀ hnR).2 hlo.le, (div_le_iff₀ hnR).2 hhi.le⟩, (div_le_iff₀ hnR).2 hqc⟩

private lemma free_constant_subseq {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ (b : α) (φ : ℕ → ℕ), Tendsto φ atTop atTop ∧ ∀ j, f (φ j) = b := by
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber f
  have hf : ∃ᶠ j in atTop, f j = b := Nat.frequently_atTop_iff_infinite.mpr
    (Set.infinite_coe_iff.mp hb)
  obtain ⟨φ, hφ, hfφ⟩ := extraction_of_frequently_atTop hf
  exact ⟨b, φ, hφ.tendsto_atTop, hfφ⟩

private lemma period_at_one_band {m : ℕ} (hm : 0 < m) {ns : ℕ → ℕ} {V : ℕ → Finset ℕ}
    (hns : Tendsto ns atTop atTop) (hV : ∀ j v, v ∈ V j → 1 ≤ v ∧ v ≤ 2 * ns j)
    (hcard : ∀ j, (V j).card = ns j - 1)
    (hsmall : Tendsto (fun j => strictMeasure (ns j) (V j)) atTop (𝓝 0))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 100) :
    ∃ (b : ZMod m) (lam : ℝ), IsUnit b ∧ lam ∈ Set.Icc (2 - 3*τ) (2 - τ/16) ∧
      PhysicalFreePeriod m ns V b lam := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  have hchoice (i : ℕ) := eventually_good_free hm hns hV hcard hsmall hτ0 hτ
    (show 0 < 1 / ((i : ℝ) + 1) by positivity)
  have hex (i : ℕ) : ∃ j, i ≤ j ∧ ∃ q : ℕ, IsUnit (q : ZMod m) ∧
      (∀ v ∈ V j, ¬ q ∣ v) ∧ (q : ℝ) / ns j ∈ Set.Icc (2 - 3*τ) (2 - τ/16) ∧
      (((range q).filter (fun h => Nfree (V j) q h = 0)).card : ℝ) / ns j ≤ 1 / ((i : ℝ) + 1) :=
    ((eventually_ge_atTop i).and (hchoice i)).exists
  choose j hj q hunit hfree hband hcost using hex
  have hjlim : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  obtain ⟨b, σ, hσ, heq⟩ := free_constant_subseq (fun i => (q i : ZMod m))
  obtain ⟨lam, hlam, γ, hγ, hlim⟩ := isCompact_Icc.tendsto_subseq (fun i => hband (σ i))
  refine ⟨b, lam, (heq 0) ▸ hunit (σ 0), hlam,
    j ∘ σ ∘ γ, q ∘ σ ∘ γ, hjlim.comp (hσ.comp hγ.tendsto_atTop), ?_, hlim, ?_⟩
  · intro i; exact ⟨heq _, hfree _⟩
  · have hc : Tendsto (fun i => (((range (q i)).filter (fun h => Nfree (V (j i)) (q i) h = 0)).card : ℝ)
        / ns (j i)) atTop (𝓝 0) :=
      squeeze_zero (fun i => by positivity) hcost tendsto_one_div_add_atTop_nhds_zero_nat
    exact hc.comp (hσ.comp hγ.tendsto_atTop)

/-- A common unit mark has actual lower-band periods tending to two, each witnessed
by free physical denominators with a vanishing normalized count of empty sites. -/
theorem physical_free_periods {m : ℕ} (hm : 0 < m) {ns : ℕ → ℕ} {V : ℕ → Finset ℕ}
    (hns : Tendsto ns atTop atTop) (hV : ∀ j v, v ∈ V j → 1 ≤ v ∧ v ≤ 2 * ns j)
    (hcard : ∀ j, (V j).card = ns j - 1)
    (hsmall : Tendsto (fun j => strictMeasure (ns j) (V j)) atTop (𝓝 0)) :
    ∃ (b : ZMod m) (τ lams : ℕ → ℝ), IsUnit b ∧ Tendsto τ atTop (𝓝 0) ∧
      ∀ i, 0 < τ i ∧ τ i ≤ 1 / 100 ∧ lams i ∈ Set.Icc (2 - 3*τ i) (2 - τ i/16) ∧
        PhysicalFreePeriod m ns V b (lams i) := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  let t (i : ℕ) := (1 / ((i : ℝ) + 1)) / 100
  have ht0 (i : ℕ) : 0 < t i := by dsimp [t]; positivity
  have ht1 (i : ℕ) : t i ≤ 1/100 := by
    dsimp [t]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply (div_le_one (by positivity)).2
    linarith [show (0 : ℝ) ≤ i by positivity]
  have htlim : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 100
  have hs (i : ℕ) := period_at_one_band hm hns hV hcard hsmall (ht0 i) (ht1 i)
  choose b lams hunit hband hperiod using hs
  obtain ⟨b₀, σ, hσ, heq⟩ := free_constant_subseq b
  refine ⟨b₀, t ∘ σ, lams ∘ σ, (heq 0) ▸ hunit (σ 0), htlim.comp hσ, fun i => ?_⟩
  exact ⟨ht0 _, ht1 _, hband _, (heq i) ▸ hperiod (σ i)⟩

end HeightTwo

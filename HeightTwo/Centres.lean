module

public import HeightTwo.Main
public import HeightTwo.Analytic

/-!
# From many good grid points to positive strict measure (Lemma 2.4)
-/

@[expose] public section

namespace HeightTwo

open Finset MeasureTheory

lemma dnear_le_add (x y : ℝ) : dnear x ≤ dnear y + |x - y| := by
  calc dnear x ≤ |x - round y| := dnear_le x (round y)
    _ = |(x - y) + (y - round y)| := by ring_nf
    _ ≤ |x - y| + |y - round y| := abs_add_le _ _
    _ = dnear y + |x - y| := by unfold dnear; ring

/-- Distinct reduced fractions with denominators at most `Q` are at least
`1 / Q²` apart. -/
lemma frac_sep {ℓ q ℓ' q' : ℕ} (hq : 0 < q) (hq' : 0 < q') (hc : Nat.Coprime ℓ q)
    (hc' : Nat.Coprime ℓ' q') (hne : (ℓ, q) ≠ (ℓ', q')) {Q : ℝ} (hQ : (q : ℝ) ≤ Q)
    (hQ' : (q' : ℝ) ≤ Q) :
    1 / Q ^ 2 ≤ |(ℓ : ℝ) / q - (ℓ' : ℝ) / q'| := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqr' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hne' : (ℓ : ℤ) * q' - ℓ' * q ≠ 0 := by
    intro h0
    apply hne
    have h1 : ℓ * q' = ℓ' * q := by
      have : (ℓ : ℤ) * q' = ℓ' * q := by linarith
      exact_mod_cast this
    have hqq : q ∣ q' := by
      have : q ∣ ℓ * q' := ⟨ℓ', by rw [h1]; ring⟩
      exact (Nat.Coprime.symm hc).dvd_of_dvd_mul_left this
    have hqq' : q' ∣ q := by
      have : q' ∣ ℓ' * q := ⟨ℓ, by rw [← h1]; ring⟩
      exact (Nat.Coprime.symm hc').dvd_of_dvd_mul_left this
    have hqeq : q = q' := Nat.dvd_antisymm hqq hqq'
    subst hqeq
    have : ℓ = ℓ' := Nat.eq_of_mul_eq_mul_right hq h1
    rw [this]
  have h1 : (1 : ℝ) ≤ |(((ℓ : ℤ) * q' - ℓ' * q : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne'
  have heq : (ℓ : ℝ) / q - (ℓ' : ℝ) / q' = (((ℓ : ℤ) * q' - ℓ' * q : ℤ) : ℝ) / (q * q') := by
    push_cast; field_simp
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * q')]
  have hQ0 : 0 < Q := lt_of_lt_of_le hqr hQ
  calc 1 / Q ^ 2 ≤ 1 / (q * q') := by
        apply one_div_le_one_div_of_le (by positivity)
        calc (q : ℝ) * q' ≤ Q * Q := mul_le_mul hQ hQ' hqr'.le hQ0.le
          _ = Q ^ 2 := by ring
    _ ≤ _ := by
        apply div_le_div_of_nonneg_right h1 (by positivity)

/-- Points of a finite family that are pairwise at least `s` apart and lie in an
interval of length `L` number at most `L / s + 1`. -/
lemma card_sep_le {ι : Type*} (T : Finset ι) (c : ι → ℝ) {s L a : ℝ} (hs : 0 < s)
    (hL : 0 ≤ L) (hin : ∀ k ∈ T, a ≤ c k ∧ c k ≤ a + L)
    (hsep : ∀ k ∈ T, ∀ k' ∈ T, k ≠ k' → s ≤ |c k - c k'|) :
    (T.card : ℝ) ≤ L / s + 1 := by
  have hmap : ∀ k ∈ T, ⌊(c k - a) / s⌋₊ ∈ range (⌊L / s⌋₊ + 1) := by
    intro k hk
    rw [mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    apply div_le_div_of_nonneg_right _ hs.le
    linarith [(hin k hk).2]
  have hinj : Set.InjOn (fun k => ⌊(c k - a) / s⌋₊) T := by
    intro k hk k' hk' heq
    by_contra hne
    have h := hsep k hk k' hk' hne
    have hk0 : 0 ≤ (c k - a) / s := div_nonneg (by linarith [(hin k hk).1]) hs.le
    have hk0' : 0 ≤ (c k' - a) / s := div_nonneg (by linarith [(hin k' hk').1]) hs.le
    have e1 := Nat.floor_le hk0
    have e2 := Nat.lt_floor_add_one ((c k - a) / s)
    have e3 := Nat.floor_le hk0'
    have e4 := Nat.lt_floor_add_one ((c k' - a) / s)
    simp only at heq
    rw [heq] at e1 e2
    have hdiff : |(c k - a) / s - (c k' - a) / s| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have : |(c k - a) / s - (c k' - a) / s| = |c k - c k'| / s := by
      rw [← sub_div, abs_div, abs_of_pos hs]; ring_nf
    rw [this, div_lt_one hs] at hdiff
    linarith
  have hcard := card_le_card_of_injOn _ hmap hinj
  rw [card_range] at hcard
  have : ((⌊L / s⌋₊ + 1 : ℕ) : ℝ) ≤ L / s + 1 := by
    push_cast; linarith [Nat.floor_le (div_nonneg hL hs.le)]
  calc (T.card : ℝ) ≤ ((⌊L / s⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := this

/-- **Lemma 2.4.** Many good grid points force positive strict measure. -/
lemma strictMeasure_ge_of_centres {n : ℕ} {V : Finset ℕ} {C b B γ : ℝ}
    (hC : 0 < C) (hb : 0 < b) (hB : 0 ≤ B) (hγ : 0 < γ) (hn : 0 < n)
    (hV : ∀ v ∈ V, (v : ℝ) ≤ C * n)
    (Ctr : Finset (ℕ × ℕ)) (y : ℕ × ℕ → ℝ)
    (hctr : ∀ k ∈ Ctr, 0 < k.2 ∧ Nat.Coprime k.1 k.2 ∧ (k.2 : ℝ) ≤ b * n)
    (hy : ∀ k ∈ Ctr, |y k| ≤ B / (n : ℝ) ^ 2)
    (hinside : ∀ k ∈ Ctr, 0 ≤ (k.1 : ℝ) / k.2 + y k - γ / (2 * C * (n : ℝ) ^ 2) ∧
      (k.1 : ℝ) / k.2 + y k + γ / (2 * C * (n : ℝ) ^ 2) ≤ 1)
    (hgood : ∀ k ∈ Ctr, ∀ v ∈ V, (1 + γ) / n ≤ dnear ((v : ℝ) * ((k.1 : ℝ) / k.2 + y k))) :
    (Ctr.card : ℝ) * (γ / (C * (n : ℝ) ^ 2)) ≤
      (2 * b ^ 2 * (B + γ / (2 * C)) + 1) * strictMeasure n V := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set r : ℝ := γ / (2 * C * (n : ℝ) ^ 2) with hr
  have hr0 : 0 < r := by positivity
  set c : ℕ × ℕ → ℝ := fun k => (k.1 : ℝ) / k.2 + y k with hc
  set I : ℕ × ℕ → Set ℝ := fun k => Set.Ioo (c k - r) (c k + r) with hI
  set S : Set ℝ := {t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ v ∈ V, 1 / (n : ℝ) < dnear ((v : ℝ) * t)}
    with hS
  set K : ℝ := 2 * b ^ 2 * (B + γ / (2 * C)) + 1 with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 2 * b ^ 2 * (B + γ / (2 * C)) := by positivity
    rw [hK]; linarith
  -- each interval lies in the strictly lonely set
  have hIS : ∀ k ∈ Ctr, I k ⊆ S := by
    intro k hk t ht
    obtain ⟨ht1, ht2⟩ := ht
    refine ⟨⟨by linarith [(hinside k hk).1], by linarith [(hinside k hk).2]⟩, fun v hv => ?_⟩
    have hgv := hgood k hk v hv
    have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    have hdist : |(v : ℝ) * t - v * c k| ≤ C * n * r := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hv0]
      have : |t - c k| ≤ r := by rw [abs_le]; constructor <;> linarith
      calc (v : ℝ) * |t - c k| ≤ (C * n) * r := mul_le_mul (hV v hv) this (abs_nonneg _) (by positivity)
        _ = C * n * r := by ring
    have hCnr : C * n * r = γ / (2 * n) := by rw [hr]; field_simp
    have hlip := dnear_le_add ((v : ℝ) * c k) ((v : ℝ) * t)
    rw [abs_sub_comm] at hlip
    have : 1 / (n : ℝ) < (1 + γ) / n - γ / (2 * n) := by
      rw [div_sub_div _ _ hnr.ne' (by positivity), lt_div_iff₀ (by positivity)]
      field_simp; nlinarith
    simp only [hc] at hgv hdist hlip
    linarith
  -- bounded overlap
  have hoverlap : ∀ t : ℝ, ((Ctr.filter (fun k => t ∈ I k)).card : ℝ) ≤ K := by
    intro t
    have hs : (0 : ℝ) < 1 / (b * n) ^ 2 := by positivity
    have := card_sep_le (Ctr.filter (fun k => t ∈ I k)) (fun k => (k.1 : ℝ) / k.2)
      (s := 1 / (b * n) ^ 2) (L := 2 * (r + B / (n : ℝ) ^ 2)) (a := t - (r + B / (n : ℝ) ^ 2))
      hs (by positivity)
      (by
        intro k hk
        obtain ⟨hkC, ht1, ht2⟩ := mem_filter.1 hk
        have hyk := hy k hkC
        rw [abs_le] at hyk
        simp only [hc] at ht1 ht2
        constructor <;> linarith [hyk.1, hyk.2])
      (by
        intro k hk k' hk' hne
        obtain ⟨hkC, -⟩ := mem_filter.1 hk
        obtain ⟨hkC', -⟩ := mem_filter.1 hk'
        obtain ⟨hq, hco, hqb⟩ := hctr k hkC
        obtain ⟨hq', hco', hqb'⟩ := hctr k' hkC'
        have := frac_sep hq hq' hco hco' (by intro h; exact hne (Prod.ext_iff.2
          ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)) (Q := b * n) hqb hqb'
        simpa using this)
    calc ((Ctr.filter (fun k => t ∈ I k)).card : ℝ) ≤ 2 * (r + B / (n : ℝ) ^ 2) / (1 / (b * n) ^ 2) + 1 := this
      _ = K := by rw [hK, hr]; field_simp; ring
  -- the integral argument
  set U : Set ℝ := ⋃ k ∈ Ctr, I k with hU
  have hUmeas : MeasurableSet U := Finset.measurableSet_biUnion _ (fun k _ => measurableSet_Ioo)
  have hUS : U ⊆ S := by
    intro t ht
    simp only [hU, Set.mem_iUnion] at ht
    obtain ⟨k, hk, htk⟩ := ht
    exact hIS k hk htk
  have hsum : ∑ k ∈ Ctr, volume (I k) =
      ∫⁻ t, ∑ k ∈ Ctr, (I k).indicator (fun _ => (1 : ENNReal)) t := by
    rw [lintegral_finsetSum]
    · apply sum_congr rfl; intro k _
      rw [lintegral_indicator_const measurableSet_Ioo, one_mul]
    · intro k _; exact measurable_const.indicator measurableSet_Ioo
  have hpt : ∀ t, ∑ k ∈ Ctr, (I k).indicator (fun _ => (1 : ENNReal)) t ≤
      ENNReal.ofReal K * U.indicator (fun _ => (1 : ENNReal)) t := by
    intro t
    have heq : ∑ k ∈ Ctr, (I k).indicator (fun _ => (1 : ENNReal)) t =
        ((Ctr.filter (fun k => t ∈ I k)).card : ENNReal) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, sum_filter]
      apply sum_congr rfl; intro k _
      by_cases h : t ∈ I k <;> simp [h]
    rw [heq]
    by_cases htU : t ∈ U
    · rw [Set.indicator_of_mem htU, mul_one]
      have := hoverlap t
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal this
    · rw [Set.indicator_of_notMem htU, mul_zero]
      have : Ctr.filter (fun k => t ∈ I k) = ∅ := by
        rw [filter_eq_empty_iff]
        intro k hk htk
        exact htU (by simp only [hU, Set.mem_iUnion]; exact ⟨k, hk, htk⟩)
      simp [this]
  have hint : ∑ k ∈ Ctr, volume (I k) ≤ ENNReal.ofReal K * volume S := by
    rw [hsum]
    calc ∫⁻ t, ∑ k ∈ Ctr, (I k).indicator (fun _ => (1 : ENNReal)) t
        ≤ ∫⁻ t, ENNReal.ofReal K * U.indicator (fun _ => (1 : ENNReal)) t := lintegral_mono hpt
      _ = ENNReal.ofReal K * volume U := by
          rw [lintegral_const_mul _ (measurable_const.indicator hUmeas),
            lintegral_indicator_const hUmeas, one_mul]
      _ ≤ ENNReal.ofReal K * volume S := by gcongr
  have hvolI : ∀ k ∈ Ctr, volume (I k) = ENNReal.ofReal (2 * r) := by
    intro k _; simp only [hI, Real.volume_Ioo]; ring_nf
  rw [sum_congr rfl hvolI, sum_const, nsmul_eq_mul] at hint
  have hSfin : volume S ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := volume (Set.Ico (0 : ℝ) 1))
    · simp
    · exact measure_mono (fun t ht => ht.1)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin) hint
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast] at hreal
  have h2r : 2 * r = γ / (C * (n : ℝ) ^ 2) := by rw [hr]; field_simp
  rw [h2r] at hreal
  unfold strictMeasure
  exact hreal

/-- Lemma 2.3: a dense set of denominators has quadratically many reduced
numerators. -/
lemma sum_totient_ge {a b β : ℝ} (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ Qs : Finset ℕ,
      (∀ q ∈ Qs, a * n ≤ q ∧ (q : ℝ) ≤ b * n) → β * n ≤ Qs.card →
      c * (n : ℝ) ^ 2 ≤ ∑ q ∈ Qs, (Nat.totient q : ℝ) := by
  obtain ⟨C₁, hC₁, hfp⟩ := card_fphi_ge_le
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set T : ℝ := Real.sqrt (2 * C₁ * (b + 1) / β) + 1 with hT
  have hT0 : 0 < T := by positivity
  have hT2 : 2 * C₁ * (b + 1) / β ≤ T ^ 2 := by
    have h := Real.sq_sqrt (show 0 ≤ 2 * C₁ * (b + 1) / β by positivity)
    have h0 := Real.sqrt_nonneg (2 * C₁ * (b + 1) / β)
    nlinarith
  refine ⟨β * a / (2 * T), by positivity, fun n hn Qs hQ hcard => ?_⟩
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set X := ⌊b * (n : ℝ)⌋₊ with hX
  set Bad := Qs.filter (fun q => T ≤ fphi q) with hBad
  have hBadsub : Bad ⊆ (Icc 1 X).filter (fun q => T ≤ fphi q) := by
    intro q hq
    obtain ⟨hqQ, hqT⟩ := mem_filter.1 hq
    obtain ⟨h1, h2⟩ := hQ q hqQ
    refine mem_filter.2 ⟨mem_Icc.2 ⟨?_, Nat.le_floor h2⟩, hqT⟩
    have : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) h1
    exact_mod_cast this
  have hBadcard : (Bad.card : ℝ) ≤ β * n / 2 := by
    have h1 := hfp X T hT0
    have h2 : (Bad.card : ℝ) * T ^ 2 ≤ C₁ * X :=
      le_trans (by gcongr) h1
    have hXle : (X : ℝ) ≤ (b + 1) * n := by
      have := Nat.floor_le (show 0 ≤ b * (n : ℝ) by positivity); nlinarith
    have h3 : (Bad.card : ℝ) * T ^ 2 ≤ C₁ * (b + 1) * n := by nlinarith
    have h4 : (Bad.card : ℝ) * (2 * C₁ * (b + 1) / β) ≤ C₁ * (b + 1) * n := by
      calc (Bad.card : ℝ) * (2 * C₁ * (b + 1) / β) ≤ (Bad.card : ℝ) * T ^ 2 := by gcongr
        _ ≤ _ := h3
    have h5 : (Bad.card : ℝ) * (2 * C₁ * (b + 1) / β) = (Bad.card : ℝ) * 2 / β * (C₁ * (b + 1)) := by
      ring
    rw [h5] at h4
    have hpos : 0 < C₁ * (b + 1) := by positivity
    have h6 : (Bad.card : ℝ) * 2 / β ≤ n := by
      by_contra hc; push Not at hc; nlinarith
    rw [div_le_iff₀ hβ] at h6
    linarith
  set Good := Qs.filter (fun q => ¬ T ≤ fphi q) with hGood
  have hsplit := card_filter_add_card_filter_not (s := Qs) (p := fun q => T ≤ fphi q)
  have hGoodcard : β * n / 2 ≤ (Good.card : ℝ) := by
    have : (Qs.card : ℝ) = Bad.card + Good.card := by exact_mod_cast hsplit.symm
    linarith
  have hGoodphi : ∀ q ∈ Good, a * n / T ≤ (Nat.totient q : ℝ) := by
    intro q hq
    obtain ⟨hqQ, hqT⟩ := mem_filter.1 hq
    push Not at hqT
    obtain ⟨h1, -⟩ := hQ q hqQ
    have hq0 : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) h1
    have hq0' : 0 < q := by exact_mod_cast hq0
    have hphi : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq0'
    unfold fphi at hqT
    rw [div_lt_iff₀ hphi] at hqT
    rw [div_le_iff₀ hT0]
    nlinarith
  calc β * a / (2 * T) * (n : ℝ) ^ 2 = (β * n / 2) * (a * n / T) := by field_simp
    _ ≤ (Good.card : ℝ) * (a * n / T) := by gcongr
    _ = ∑ _q ∈ Good, a * n / T := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ Good, (Nat.totient q : ℝ) := sum_le_sum hGoodphi
    _ ≤ ∑ q ∈ Qs, (Nat.totient q : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

/-- The reduced numerators of a denominator `q ≥ 2`. -/
lemma card_numerators {q : ℕ} (hq : 2 ≤ q) :
    ((range q).filter (fun ℓ => 1 ≤ ℓ ∧ Nat.Coprime ℓ q)).card = Nat.totient q := by
  rw [Nat.totient]
  congr 1
  apply filter_congr
  intro ℓ hℓ
  constructor
  · rintro ⟨-, h⟩; exact h.symm
  · intro h
    refine ⟨?_, h.symm⟩
    rcases Nat.eq_zero_or_pos ℓ with rfl | h0
    · rw [Nat.coprime_zero_right] at h; omega
    · exact h0

/-- **Good grid points at a dense set of denominators give positive strict
measure.** The wrapper around Lemmas 2.3 and 2.4 used throughout the stability
proof. -/
lemma measure_of_dense_denominators {C a b B γ β : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hab : a ≤ b) (hB : 0 ≤ B) (hγ : 0 < γ) (hβ : 0 < β) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ V : Finset ℕ,
      (∀ v ∈ V, (v : ℝ) ≤ C * n) → ∀ Qs : Finset ℕ,
      (∀ q ∈ Qs, a * n ≤ q ∧ (q : ℝ) ≤ b * n) → β * n ≤ Qs.card →
      (∀ q ∈ Qs, ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < q → Nat.Coprime ℓ q →
        ∃ y : ℝ, |y| ≤ B / (n : ℝ) ^ 2 ∧
          ∀ v ∈ V, (1 + γ) / n ≤ dnear ((v : ℝ) * ((ℓ : ℝ) / q + y))) →
      κ ≤ strictMeasure n V := by
  obtain ⟨c, hc, htot⟩ := sum_totient_ge ha hab hβ
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set K : ℝ := 2 * b ^ 2 * (B + γ / (2 * C)) + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨c * (γ / C) / K, by positivity,
    ⌈b * (B + γ / (2 * C)) + 2 / a⌉₊ + 1, fun n hn V hV Qs hQ hcard hgood => ?_⟩
  have hnr : (b * (B + γ / (2 * C)) + 2 / a) < n := by
    have := Nat.le_ceil (b * (B + γ / (2 * C)) + 2 / a)
    have : ((⌈b * (B + γ / (2 * C)) + 2 / a⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this; linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : (0 : ℝ) ≤ b * (B + γ / (2 * C)) := by positivity
    have : (0 : ℝ) ≤ 2 / a := by positivity
    have h : (0 : ℝ) < n := by linarith
    have : 0 < n := by exact_mod_cast h
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by linarith
  have hn' : 1 ≤ n := by exact_mod_cast hn1
  have hq2 : ∀ q ∈ Qs, 2 ≤ q := by
    intro q hq
    have h1 := (hQ q hq).1
    have : 2 / a < n := by
      have : (0 : ℝ) ≤ b * (B + γ / (2 * C)) := by positivity
      linarith
    have : (2 : ℝ) < a * n := by rw [div_lt_iff₀ ha] at this; linarith
    have : (2 : ℝ) < q := by linarith
    exact_mod_cast this.le
  set Ctr : Finset (ℕ × ℕ) := Qs.biUnion
    (fun q => ((range q).filter (fun ℓ => 1 ≤ ℓ ∧ Nat.Coprime ℓ q)).image (fun ℓ => (ℓ, q)))
    with hCtr
  have hmemCtr : ∀ k ∈ Ctr, k.2 ∈ Qs ∧ 1 ≤ k.1 ∧ k.1 < k.2 ∧ Nat.Coprime k.1 k.2 := by
    intro k hk
    obtain ⟨q, hq, hk⟩ := mem_biUnion.1 hk
    obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.1 hk
    obtain ⟨hℓq, hℓ1, hco⟩ := mem_filter.1 hℓ
    exact ⟨hq, hℓ1, mem_range.1 hℓq, hco⟩
  have hCtrcard : ∑ q ∈ Qs, (Nat.totient q : ℝ) = (Ctr.card : ℝ) := by
    rw [hCtr, card_biUnion]
    · push_cast
      apply sum_congr rfl
      intro q hq
      rw [card_image_of_injective _ (fun x y h => by simpa using h), card_numerators (hq2 q hq)]
    · intro q _ q' _ hne
      rw [Function.onFun, disjoint_left]
      intro k hk hk'
      obtain ⟨ℓ, -, rfl⟩ := mem_image.1 hk
      obtain ⟨ℓ', -, h⟩ := mem_image.1 hk'
      exact hne (congrArg Prod.snd h).symm
  have hex : ∀ k ∈ Ctr, ∃ y : ℝ, |y| ≤ B / (n : ℝ) ^ 2 ∧
      ∀ v ∈ V, (1 + γ) / n ≤ dnear ((v : ℝ) * ((k.1 : ℝ) / k.2 + y)) := by
    intro k hk
    obtain ⟨hq, hℓ1, hℓq, hco⟩ := hmemCtr k hk
    exact hgood k.2 hq k.1 hℓ1 hℓq hco
  choose! y hy hyg using hex
  have hmeas := strictMeasure_ge_of_centres hC hb hB hγ (by exact_mod_cast hn')
    hV Ctr y
    (fun k hk => by
      obtain ⟨hq, -, -, hco⟩ := hmemCtr k hk
      exact ⟨by have := hq2 k.2 hq; omega, hco, (hQ k.2 hq).2⟩)
    hy
    (fun k hk => by
      obtain ⟨hq, hℓ1, hℓq, -⟩ := hmemCtr k hk
      have hyk := hy k hk
      rw [abs_le] at hyk
      have hqr : (0 : ℝ) < k.2 := by have := hq2 k.2 hq; exact_mod_cast (by omega : 0 < k.2)
      have hqb := (hQ k.2 hq).2
      have hl1 : (1 : ℝ) ≤ k.1 := by exact_mod_cast hℓ1
      have hlq : (k.1 : ℝ) + 1 ≤ k.2 := by exact_mod_cast hℓq
      -- `1/q ≥ 1/(bn) ≥ (B + γ/(2C))/n²`
      have hsmall : B / (n : ℝ) ^ 2 + γ / (2 * C * (n : ℝ) ^ 2) ≤ 1 / k.2 := by
        have h1 : B / (n : ℝ) ^ 2 + γ / (2 * C * (n : ℝ) ^ 2) = (B + γ / (2 * C)) / (n : ℝ) ^ 2 := by
          field_simp
        rw [h1, div_le_div_iff₀ (by positivity) hqr]
        have : b * (B + γ / (2 * C)) ≤ n := by
          have : (0 : ℝ) ≤ 2 / a := by positivity
          linarith
        calc (B + γ / (2 * C)) * k.2 ≤ (B + γ / (2 * C)) * (b * n) := by gcongr
          _ = (b * (B + γ / (2 * C))) * n := by ring
          _ ≤ n * n := by gcongr
          _ = 1 * (n : ℝ) ^ 2 := by ring
      have hlow : 1 / (k.2 : ℝ) ≤ (k.1 : ℝ) / k.2 := by
        apply div_le_div_of_nonneg_right hl1 hqr.le
      have hup : (k.1 : ℝ) / k.2 + 1 / k.2 ≤ 1 := by
        rw [← add_div, div_le_one hqr]; linarith
      constructor <;> linarith)
    hyg
  have hlow := htot n hn' Qs hQ hcard
  rw [hCtrcard] at hlow
  have h1 : c * (n : ℝ) ^ 2 * (γ / (C * (n : ℝ) ^ 2)) ≤ K * strictMeasure n V := by
    calc c * (n : ℝ) ^ 2 * (γ / (C * (n : ℝ) ^ 2)) ≤ (Ctr.card : ℝ) * (γ / (C * (n : ℝ) ^ 2)) := by
          gcongr
      _ ≤ K * strictMeasure n V := hmeas
  have h2 : c * (n : ℝ) ^ 2 * (γ / (C * (n : ℝ) ^ 2)) = c * (γ / C) := by field_simp
  rw [h2] at h1
  rw [div_le_iff₀ hK0]; linarith

end HeightTwo

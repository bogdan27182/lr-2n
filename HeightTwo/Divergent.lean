module

public import HeightTwo.Equidist
public import HeightTwo.Twisted

/-!
# Lemma 5.1 (divergent frequencies), finitary and uniform in `V`
-/

@[expose] public section

namespace HeightTwo

open Finset Complex

lemma eC_surj_unit (z : ℂ) (hz : ‖z‖ = 1) : ∃ φ : ℝ, eC φ = z := by
  refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
  unfold eC
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz] at h; push_cast at h; rw [one_mul] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  calc Complex.exp (Complex.I * ((2 * Real.pi * (Complex.arg z / (2 * Real.pi)) : ℝ) : ℂ))
      = Complex.exp (Complex.arg z * Complex.I) := by
        congr 1; push_cast; field_simp
    _ = z := h

lemma re_eC (x : ℝ) : (eC x).re = Real.cos (2 * Real.pi * x) := by
  unfold eC; rw [mul_comm]; exact Complex.exp_ofReal_mul_I_re _

/-- **One bad point.** `|B + C e(-y)| ≥ 2 ‖y - y₀‖ max(|B|, |C|)` for a suitable `y₀`. -/
lemma bad_point (B C : ℂ) :
    ∃ y₀ : ℝ, ∀ y : ℝ, 2 * dnear (y - y₀) * max ‖B‖ ‖C‖ ≤ ‖B + C * eC (-y)‖ := by
  have hD1 : ∀ x, 2 * dnear x ≤ 1 := fun x => by have := dnear_le_half x; linarith
  by_cases hB : B = 0
  · refine ⟨0, fun y => ?_⟩
    rw [hB, zero_add, norm_mul, norm_eC, mul_one, norm_zero, max_eq_right (norm_nonneg _)]
    have := hD1 (y - 0)
    nlinarith [norm_nonneg C, dnear_nonneg (y - 0)]
  by_cases hC : C = 0
  · refine ⟨0, fun y => ?_⟩
    rw [hC, zero_mul, add_zero, norm_zero, max_eq_left (norm_nonneg _)]
    have := hD1 (y - 0)
    nlinarith [norm_nonneg B, dnear_nonneg (y - 0)]
  have ha : 0 < ‖B‖ := norm_pos_iff.2 hB
  have hb : 0 < ‖C‖ := norm_pos_iff.2 hC
  set w : ℂ := (starRingEnd ℂ) B * C / ((‖B‖ * ‖C‖ : ℝ) : ℂ) with hw
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos ha hb)]
    field_simp
  obtain ⟨φ, hφ⟩ := eC_surj_unit (-(starRingEnd ℂ) w) (by rw [norm_neg, Complex.norm_conj, hwn])
  refine ⟨-φ, fun y => ?_⟩
  set d := y - -φ with hd
  set D := dnear d
  have hwe : w * eC (-y) = -eC (-d) := by
    have : eC (-y) = eC φ * eC (-d) := by rw [← eC_add]; congr 1; rw [hd]; ring
    rw [this, hφ, ← mul_assoc, mul_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq, hwn]
    push_cast; ring
  have hprod : (starRingEnd ℂ) B * (C * eC (-y)) = -(((‖B‖ * ‖C‖ : ℝ) : ℂ) * eC (-d)) := by
    have hBC : (starRingEnd ℂ) B * C = ((‖B‖ * ‖C‖ : ℝ) : ℂ) * w := by
      rw [hw]; have : ((‖B‖ * ‖C‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos ha hb).ne'
      field_simp
    rw [← mul_assoc, hBC, mul_assoc, hwe]; ring
  have hsq : ‖B + C * eC (-y)‖ ^ 2 = ‖B‖ ^ 2 + ‖C‖ ^ 2 - 2 * ‖B‖ * ‖C‖ * Real.cos (2 * Real.pi * d) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, norm_mul, norm_eC, mul_one]
    have hre : (B * (starRingEnd ℂ) (C * eC (-y))).re = ((starRingEnd ℂ) B * (C * eC (-y))).re := by
      rw [← Complex.conj_re, map_mul, Complex.conj_conj]
    rw [hre, hprod, Complex.neg_re, Complex.re_ofReal_mul, re_eC,
      show 2 * Real.pi * -d = -(2 * Real.pi * d) by ring, Real.cos_neg]
    ring
  have hcos : Real.cos (2 * Real.pi * d) = 1 - 2 * Real.sin (Real.pi * d) ^ 2 := by
    rw [show 2 * Real.pi * d = 2 * (Real.pi * d) by ring, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq (Real.pi * d); linarith
  have hsin : 2 * D ≤ |Real.sin (Real.pi * d)| := two_dnear_le_abs_sin d
  have hsin2 : 4 * D ^ 2 ≤ Real.sin (Real.pi * d) ^ 2 := by
    have h0 : 0 ≤ 2 * D := by have := dnear_nonneg d; linarith
    have := mul_le_mul hsin hsin h0 (abs_nonneg _)
    rw [← abs_mul, abs_mul_self] at this; nlinarith
  have hD : 4 * D ^ 2 ≤ 1 := by have := hD1 d; have := dnear_nonneg d; nlinarith
  have hlow : (2 * D * max ‖B‖ ‖C‖) ^ 2 ≤ ‖B + C * eC (-y)‖ ^ 2 := by
    rw [hsq, hcos]
    have hm : max ‖B‖ ‖C‖ ≤ ‖B‖ + ‖C‖ := max_le (by linarith) (by linarith)
    have hm0 : 0 ≤ max ‖B‖ ‖C‖ := le_trans ha.le (le_max_left _ _)
    have h1 : (2 * D * max ‖B‖ ‖C‖) ^ 2 ≤ 4 * D ^ 2 * (‖B‖ + ‖C‖) ^ 2 := by
      have : (2 * D * max ‖B‖ ‖C‖) ^ 2 = 4 * D ^ 2 * (max ‖B‖ ‖C‖) ^ 2 := by ring
      rw [this]; apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ hm0 hm 2
    have h2 : 4 * D ^ 2 * (‖B‖ + ‖C‖) ^ 2 ≤ (‖B‖ - ‖C‖) ^ 2 + 4 * ‖B‖ * ‖C‖ * (4 * D ^ 2) := by
      nlinarith [sq_nonneg (‖B‖ - ‖C‖), mul_pos ha hb]
    have h3 : 4 * ‖B‖ * ‖C‖ * (4 * D ^ 2) ≤ 4 * ‖B‖ * ‖C‖ * Real.sin (Real.pi * d) ^ 2 :=
      mul_le_mul_of_nonneg_left hsin2 (by positivity)
    nlinarith
  by_contra hcon
  push Not at hcon
  have h0 : 0 ≤ ‖B + C * eC (-y)‖ := norm_nonneg _
  nlinarith

/-- Missing rough labels in the band are free denominators. -/
lemma miss_subset_freeQ {τ : ℝ} (hτ : τ ≤ 1 / 100) {P n : ℕ} (hn : 1 ≤ n) {V : Finset ℕ}
    (hV : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * n) : Miss τ P n V ⊆ FreeQ τ P n V := by
  intro t ht
  obtain ⟨htK, hc, htV⟩ := mem_filter.1 ht
  refine mem_filter.2 ⟨htK, hc, fun v hv hdvd => ?_⟩
  obtain ⟨-, h1, -⟩ := mem_filter.1 htK
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have htn : n < t := by
    have : (n : ℝ) < t := by nlinarith
    exact_mod_cast this
  obtain ⟨hv1, hv2⟩ := hV v hv
  obtain ⟨j, rfl⟩ := hdvd
  rcases j with _ | _ | j
  · omega
  · exact htV (by simpa using hv)
  · have : t * (j + 1 + 1) ≥ 2 * t := by nlinarith
    omega

/-- The free denominators lie among the rough numbers of an explicit interval. -/
lemma freeQ_subset_rough {τ : ℝ} (hτ : τ ≤ 1 / 100) (P n : ℕ) (V : Finset ℕ) :
    FreeQ τ P n V ⊆ (Ioc ⌊(2 - 3 * τ) * n⌋₊ ⌊(2 - τ / 16) * n⌋₊).filter
      (fun t => Nat.Coprime t (primorial P)) := by
  intro q hq
  obtain ⟨hqK, hc, -⟩ := mem_filter.1 hq
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hqK
  refine mem_filter.2 ⟨mem_Ioc.2 ⟨?_, ?_⟩, hc⟩
  · have h0 : 0 ≤ (2 - 3 * τ) * (n : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg n)
    exact (Nat.floor_lt h0).2 h1
  · exact Nat.le_floor h2.le

/-- Size of that rough set. -/
lemma card_rough_band {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 100) (P n : ℕ) :
    (((Ioc ⌊(2 - 3 * τ) * n⌋₊ ⌊(2 - τ / 16) * n⌋₊).filter
      (fun t => Nat.Coprime t (primorial P))).card : ℝ) ≤
        rho P * (47 * τ / 16) * n + 1 + primorial P := by
  set A := ⌊(2 - 3 * τ) * (n : ℝ)⌋₊
  set B := ⌊(2 - τ / 16) * (n : ℝ)⌋₊
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hAB : A ≤ B := Nat.floor_mono (by nlinarith)
  have h := card_rough_approx P A B hAB
  rw [abs_le] at h
  have hB : (B : ℝ) ≤ (2 - τ / 16) * n := Nat.floor_le (by nlinarith)
  have hA : (2 - 3 * τ) * n - 1 < (A : ℝ) := Nat.sub_one_lt_floor _
  have hρ0 := (rho_pos P).le
  have hρ1 : rho P ≤ 1 := by
    apply prod_le_one₀
    · intro p hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · intro p _; have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith
  have : rho P * ((B : ℝ) - A) ≤ rho P * (47 * τ / 16) * n + 1 := by
    have h1 : (B : ℝ) - A ≤ 47 * τ / 16 * n + 1 := by linarith
    calc rho P * ((B : ℝ) - A) ≤ rho P * (47 * τ / 16 * n + 1) := mul_le_mul_of_nonneg_left h1 hρ0
      _ ≤ rho P * (47 * τ / 16) * n + 1 := by nlinarith
  linarith [h.2]

/-- **The averaging step.** If every `q ∈ Q` satisfies the bad-point bound
`2 ‖qθ - y₀‖ m ≤ f q`, and few elements of `R ⊇ Q` lie near `y₀`, then
`2 λ m (|Q| - #{t ∈ R : ‖tθ - y₀‖ < λ}) ≤ Σ_{q ∈ Q} f q`. -/
lemma average_off_arc {Q R : Finset ℕ} (hQR : Q ⊆ R) {θ y₀ lam m : ℝ} (hlam : 0 < lam)
    (hm : 0 ≤ m) (f : ℕ → ℝ)
    (hlow : ∀ q ∈ Q, 2 * dnear ((q : ℝ) * θ - y₀) * m ≤ f q) :
    2 * lam * m * ((Q.card : ℝ) - (R.filter (fun t : ℕ => dnear ((t : ℝ) * θ - y₀) < lam)).card) ≤
      ∑ q ∈ Q, f q := by
  set Qg := Q.filter (fun t : ℕ => ¬ dnear ((t : ℝ) * θ - y₀) < lam)
  set Qb := Q.filter (fun t : ℕ => dnear ((t : ℝ) * θ - y₀) < lam)
  have hf0 : ∀ q ∈ Q, 0 ≤ f q := fun q hq =>
    le_trans (by have := dnear_nonneg ((q : ℝ) * θ - y₀); positivity) (hlow q hq)
  have hsplit : (Q.card : ℝ) = Qg.card + Qb.card := by
    rw [add_comm]; exact_mod_cast (card_filter_add_card_filter_not _).symm
  have hQb : (Qb.card : ℝ) ≤ (R.filter (fun t : ℕ => dnear ((t : ℝ) * θ - y₀) < lam)).card := by
    exact_mod_cast card_le_card (filter_subset_filter _ hQR)
  have hgood : 2 * lam * m * (Qg.card : ℝ) ≤ ∑ q ∈ Qg, f q := by
    have e : ∑ _q ∈ Qg, 2 * lam * m = 2 * lam * m * Qg.card := by
      rw [sum_const, nsmul_eq_mul]; ring
    rw [← e]
    apply sum_le_sum
    intro q hq
    obtain ⟨hqQ, hq'⟩ := mem_filter.1 hq
    push Not at hq'
    have := hlow q hqQ
    nlinarith
  have hsub : ∑ q ∈ Qg, f q ≤ ∑ q ∈ Q, f q :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q hq _ => hf0 q hq)
  have hlm : 0 ≤ 2 * lam * m := by positivity
  have : 2 * lam * m * ((Q.card : ℝ) - (R.filter (fun t : ℕ => dnear ((t : ℝ) * θ - y₀) < lam)).card) ≤
      2 * lam * m * (Qg.card : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hlm; linarith
  linarith

/-- Geometric sums over a window `(a, b]`. -/
lemma norm_sum_Ioc_eC_le {θ : ℝ} (hθ : 0 < dnear θ) (a b : ℕ) :
    ‖∑ h ∈ Ioc a b, eC (-((h : ℝ) * θ))‖ ≤ 1 / (2 * dnear θ) := by
  have hθ' : 0 < dnear (-θ) := by rwa [dnear_neg]
  have e : ∑ h ∈ Ioc a b, eC (-((h : ℝ) * θ)) =
      ∑ j ∈ range (b + 1 - (a + 1)), eC ((((a + 1) + j : ℕ) : ℝ) * (-θ)) := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range]
    apply sum_congr rfl; intro j _; congr 1; push_cast; ring
  rw [e]
  have := norm_sum_eC_le hθ' (a + 1) (b + 1 - (a + 1))
  rwa [dnear_neg] at this

/-- The speeds outside a window `(a, b]` of `[1, 2n]` contribute at most their number. -/
lemma norm_sum_outside_le {V : Finset ℕ} {n a b : ℕ} (hV : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * n)
    (θ : ℝ) :
    ‖∑ v ∈ V, eC ((v : ℝ) * θ)‖ ≤
      ‖∑ v ∈ V.filter (fun v => v ∈ Ioc a b), eC (-((v : ℝ) * θ))‖ + (a + (2 * n - b) : ℕ) := by
  rw [← sum_filter_add_sum_filter_not V (fun v => v ∈ Ioc a b)]
  have h1 : ‖∑ v ∈ V.filter (fun v => v ∈ Ioc a b), eC ((v : ℝ) * θ)‖ =
      ‖∑ v ∈ V.filter (fun v => v ∈ Ioc a b), eC (-((v : ℝ) * θ))‖ := by
    rw [← Complex.norm_conj, map_sum]
    congr 1; apply sum_congr rfl; intro v _; rw [conj_eC]
  have h2 : ‖∑ v ∈ V.filter (fun v => ¬ v ∈ Ioc a b), eC ((v : ℝ) * θ)‖ ≤ (a + (2 * n - b) : ℕ) := by
    calc ‖∑ v ∈ V.filter (fun v => ¬ v ∈ Ioc a b), eC ((v : ℝ) * θ)‖
        ≤ ∑ v ∈ V.filter (fun v => ¬ v ∈ Ioc a b), ‖eC ((v : ℝ) * θ)‖ := norm_sum_le _ _
      _ = (V.filter (fun v => ¬ v ∈ Ioc a b)).card := by simp [norm_eC]
      _ ≤ ((Icc 1 a ∪ Ioc b (2 * n)).card : ℝ) := by
          apply Nat.cast_le.2; apply card_le_card
          intro v hv
          obtain ⟨hvV, hvI⟩ := mem_filter.1 hv
          obtain ⟨h1, h2⟩ := hV v hvV
          rw [mem_Ioc] at hvI
          rcases le_or_gt v a with h | h
          · exact mem_union_left _ (mem_Icc.2 ⟨h1, h⟩)
          · exact mem_union_right _ (mem_Ioc.2 ⟨by omega, h2⟩)
      _ ≤ (a + (2 * n - b) : ℕ) := by
          apply Nat.cast_le.2
          calc (Icc 1 a ∪ Ioc b (2 * n)).card ≤ (Icc 1 a).card + (Ioc b (2 * n)).card :=
                card_union_le _ _
            _ = a + (2 * n - b) := by simp
  calc ‖(∑ v ∈ V.filter (fun v => v ∈ Ioc a b), eC ((v : ℝ) * θ)) +
        ∑ v ∈ V.filter (fun v => ¬ v ∈ Ioc a b), eC ((v : ℝ) * θ)‖
      ≤ ‖∑ v ∈ V.filter (fun v => v ∈ Ioc a b), eC ((v : ℝ) * θ)‖ +
        ‖∑ v ∈ V.filter (fun v => ¬ v ∈ Ioc a b), eC ((v : ℝ) * θ)‖ := norm_add_le _ _
    _ ≤ _ := by rw [h1]; linarith

set_option maxHeartbeats 8000000 in
/-- **Lemma 5.1 (divergent frequencies), finitary.** For every `ε > 0` there are a frequency
range `K`, a threshold `X`, `κ > 0` and `N` such that for `n ≥ N` and every set `V` of `n - 1`
speeds in `[1, 2n]` with strict measure `< κ`: if `n ‖kθ‖ ≥ X` for all `1 ≤ k ≤ K`, then
`|Σ_{v ∈ V} e(vθ)| ≤ ε n`. -/
theorem divergent_small : ∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (X : ℝ), 0 < X ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ V : Finset ℕ, (∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * n) → V.card = n - 1 →
      strictMeasure n V < κ → ∀ θ : ℝ,
        (∀ k : ℕ, 1 ≤ k → k ≤ K → X ≤ n * dnear ((k : ℝ) * θ)) →
        ‖∑ v ∈ V, eC ((v : ℝ) * θ)‖ ≤ ε * n := by
  intro ε hε
  obtain ⟨η, hη, hprop⟩ := prop31
  set η₁ : ℝ := min η 1 with hη₁def
  have hη₁ : 0 < η₁ := lt_min hη one_pos
  have hη₁η : η₁ ≤ η := min_le_left _ _
  have hη₁1 : η₁ ≤ 1 := min_le_right _ _
  set lam : ℝ := η₁ / 256 with hlamdef
  have hlam : 0 < lam := by positivity
  have hlam16 : lam ≤ 1 / 16 := by rw [hlamdef]; linarith
  set c₀ : ℝ := ε * η₁ * lam / 8 with hc₀def
  have hc₀ : 0 < c₀ := by positivity
  set τ : ℝ := min (min (c₀ / 15) (1 / 100)) (ε / 36) with hτdef
  have hτ0 : 0 < τ := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have hτ1 : τ ≤ 1 / 100 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hτc : 15 * τ ≤ c₀ := by
    have h : τ ≤ c₀ / 15 := le_trans (min_le_left _ (ε / 36)) (min_le_left _ _)
    linarith
  have hτε : 9 * τ ≤ ε / 4 := by have := min_le_right (min (c₀ / 15) (1 / 100)) (ε / 36); linarith
  obtain ⟨P₀, hP₀⟩ := hprop τ hτ0 hτ1
  set P : ℕ := max (max P₀ 3) ⌈8 / c₀⌉₊ with hPdef
  have hPP₀ : P₀ ≤ P := le_trans (le_max_left _ _) (le_max_left _ _)
  have hP3 : 3 ≤ P := le_trans (le_max_right _ _) (le_max_left _ _)
  have hP0 : (0 : ℝ) < P := by have : (3 : ℝ) ≤ P := by exact_mod_cast hP3
                               linarith
  have hPc : 8 / (P : ℝ) ≤ c₀ := by
    have h1 : (⌈8 / c₀⌉₊ : ℝ) ≤ P := by exact_mod_cast le_max_right _ _
    have h2 := Nat.le_ceil (8 / c₀)
    rw [div_le_iff₀ hP0]; rw [div_le_iff₀ hc₀] at h2; nlinarith
  have hW1 : (1 : ℝ) ≤ (primorial P : ℕ) := by exact_mod_cast primorial_pos P
  have hρ : 0 < rho P := rho_pos P
  have hk₀ : 0 < 47 * τ / 16 := by positivity
  have hρk : 0 < rho P * (47 * τ / 16) := mul_pos hρ hk₀
  set β : ℝ := c₀ * (rho P * (47 * τ / 16)) / 3 with hβdef
  have hβ : 0 < β := by positivity
  obtain ⟨κ₁, hκ₁, N₁, hmiss⟩ := hP₀ P hPP₀
  obtain ⟨κ₂, hκ₂, N₂, hrefl⟩ := reflection_L1 hτ0 hτ1 hP3 hβ
  set X : ℝ := max (1 / c₀) (16 * ((primorial P : ℕ) : ℝ) ^ 2 / (η₁ * (rho P * (47 * τ / 16))))
    with hXdef
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hXc : 1 / X ≤ c₀ := by
    have h := le_max_left (1 / c₀) (16 * ((primorial P : ℕ) : ℝ) ^ 2 / (η₁ * (rho P * (47 * τ / 16))))
    rw [div_le_iff₀ hX0]; rw [div_le_iff₀ hc₀] at h; nlinarith
  have hXW : 16 * ((primorial P : ℕ) : ℝ) ^ 2 ≤ η₁ * (rho P * (47 * τ / 16)) * X := by
    have h := le_max_right (1 / c₀) (16 * ((primorial P : ℕ) : ℝ) ^ 2 / (η₁ * (rho P * (47 * τ / 16))))
    rw [div_le_iff₀ (by positivity)] at h; linarith
  set L : ℕ := ⌊1 / (8 * lam)⌋₊ with hLdef
  have hL1 : 1 ≤ L := by
    apply Nat.le_floor; push_cast
    rw [le_div_iff₀ (by positivity)]; linarith
  set Nn : ℕ := ⌈2 * (1 + ((primorial P : ℕ) : ℝ)) / (rho P * (47 * τ / 16)) + 8 / ε⌉₊ + 2 with hNn
  refine ⟨primorial P * L, X, hX0, min κ₁ κ₂, lt_min hκ₁ hκ₂, max (max N₁ N₂) Nn, ?_⟩
  intro n hn V hV hcard hmeas θ hdiv
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnNn : Nn ≤ n := le_trans (le_max_right _ _) hn
  have hn2 : 2 ≤ n := by omega
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hnbig : 2 * (1 + ((primorial P : ℕ) : ℝ)) / (rho P * (47 * τ / 16)) + 8 / ε ≤ n := by
    have h1 := Nat.le_ceil (2 * (1 + ((primorial P : ℕ) : ℝ)) / (rho P * (47 * τ / 16)) + 8 / ε)
    have h2 : ((⌈2 * (1 + ((primorial P : ℕ) : ℝ)) / (rho P * (47 * τ / 16)) + 8 / ε⌉₊ + 2 : ℕ) : ℝ)
        ≤ n := by have h := hnNn; rw [hNn] at h; exact_mod_cast h
    push_cast at h2; linarith
  have hnW : 2 * (1 + ((primorial P : ℕ) : ℝ)) ≤ rho P * (47 * τ / 16) * n := by
    have h : 2 * (1 + ((primorial P : ℕ) : ℝ)) / (rho P * (47 * τ / 16)) ≤ n := by
      have : 0 ≤ 8 / ε := by positivity
      linarith
    rw [div_le_iff₀ hρk] at h; linarith
  have hnε : 2 ≤ ε / 4 * n := by
    have h : 8 / ε ≤ n := by
      have : 0 ≤ 2 * (1 + ((primorial P : ℕ) : ℝ)) / (rho P * (47 * τ / 16)) := by positivity
      linarith
    rw [div_le_iff₀ hε] at h; linarith
  -- the divergence hypothesis
  have hdθ : X ≤ n * dnear θ := by
    have := hdiv 1 le_rfl (Nat.mul_pos (primorial_pos P) hL1)
    simpa using this
  have hdθpos : 0 < dnear θ := by
    by_contra hc; push Not at hc
    have : (n : ℝ) * dnear θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le hc
    linarith
  -- the sets
  set Q := FreeQ τ P n V with hQdef
  set R := (Ioc ⌊(2 - 3 * τ) * n⌋₊ ⌊(2 - τ / 16) * n⌋₊).filter
    (fun t => Nat.Coprime t (primorial P)) with hRdef
  have hQR : Q ⊆ R := freeQ_subset_rough hτ1 P n V
  have hRc : (R.card : ℝ) ≤ rho P * (47 * τ / 16) * n + 1 + (primorial P : ℕ) :=
    card_rough_band hτ0 hτ1 P n
  have hQRc : (Q.card : ℝ) ≤ R.card := by exact_mod_cast card_le_card hQR
  have hQc : η₁ * (rho P * (47 * τ / 16)) * n ≤ Q.card := by
    have h1 := hmiss n hnN₁ V hV hcard (lt_of_lt_of_le hmeas (min_le_left _ _))
    have h2 : ((Miss τ P n V).card : ℝ) ≤ Q.card := by
      exact_mod_cast card_le_card (miss_subset_freeQ hτ1 (by omega) hV)
    have h3 : η₁ * (rho P * (47 * τ / 16)) * n ≤ η * rho P * (47 * τ / 16) * n := by
      have := mul_le_mul_of_nonneg_right hη₁η (mul_nonneg hρk.le hn0.le)
      linarith
    linarith
  have hL1sum := hrefl n hnN₂ V hV hcard (lt_of_lt_of_le hmeas (min_le_right _ _))
  -- the window
  set a : ℕ := ⌊3 * τ * n⌋₊ + 1 with hadef
  set b : ℕ := ⌊(2 - 6 * τ) * n⌋₊ with hbdef
  have ha_le : (a : ℝ) ≤ 3 * τ * n + 1 := by
    rw [hadef]; push_cast; have := Nat.floor_le (show 0 ≤ 3 * τ * (n : ℝ) by positivity); linarith
  have hb_ge : (2 - 6 * τ) * n - 1 ≤ (b : ℝ) := by
    have := Nat.sub_one_lt_floor ((2 - 6 * τ) * (n : ℝ)); linarith
  have hb_le : (b : ℝ) ≤ (2 - 6 * τ) * n := Nat.floor_le (by nlinarith only [hτ1, hn0])
  have hb2n : b ≤ 2 * n := by
    have : (b : ℝ) ≤ 2 * n := by nlinarith only [hb_le, hτ0, hn0]
    exact_mod_cast this
  have hab : a ≤ b := by
    rw [hadef]; apply Nat.le_floor
    have := Nat.floor_le (show 0 ≤ 3 * τ * (n : ℝ) by positivity)
    push_cast; nlinarith only [this, hτ1, hnr]
  have hqfacts : ∀ q ∈ Q, q ≤ 2 * n ∧ 2 * n - q < a ∧ b + (2 * n - q) < q ∧
      ((2 * n - q : ℕ) : ℝ) ≤ 3 * τ * n := by
    intro q hq
    obtain ⟨hqK, -, -⟩ := mem_filter.1 hq
    obtain ⟨hqr, h1, -⟩ := mem_filter.1 hqK
    have hq2 : q ≤ 2 * n := (mem_range.1 hqr).le
    have hcast : ((2 * n - q : ℕ) : ℝ) = 2 * n - q := by
      rw [Nat.cast_sub hq2]; push_cast; ring
    have hs : ((2 * n - q : ℕ) : ℝ) ≤ 3 * τ * n := by rw [hcast]; linarith
    refine ⟨hq2, ?_, ?_, hs⟩
    · have : 2 * n - q ≤ ⌊3 * τ * (n : ℝ)⌋₊ := Nat.le_floor hs
      omega
    · have : ((b + (2 * n - q) : ℕ) : ℝ) < q := by
        push_cast; rw [hcast]; linarith
      exact_mod_cast this
  set T : ℂ := ∑ v ∈ V.filter (fun v => v ∈ Ioc a b), eC (-((v : ℝ) * θ)) with hTdef
  set T' : ℂ := ∑ v ∈ V.filter (fun v => v ∈ Ico (2 * n - b) (2 * n - a)), eC ((v : ℝ) * θ)
    with hT'def
  set m : ℝ := max ‖T‖ ‖T'‖ with hmdef
  have hm0 : 0 ≤ m := le_trans (norm_nonneg _) (le_max_left _ _)
  obtain ⟨y₀, hy₀⟩ := bad_point T T'
  -- per-denominator bound
  have hG : ‖∑ h ∈ Ioc a b, eC (-((h : ℝ) * θ))‖ ≤ n / (2 * X) := by
    refine le_trans (norm_sum_Ioc_eC_le hdθpos a b) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hdθ]
  have hper : ∀ q ∈ Q, ‖T + eC (-((q : ℝ) * θ)) * T'‖ ≤
      (∑ h ∈ range q, |(Nfree V q h : ℝ) - 1|) + (6 * τ * n + n / (2 * X)) := by
    intro q hq
    obtain ⟨hq2, ha, hb, hs⟩ := hqfacts q hq
    have := twisted_reflection θ hV hq2 ha hb hab
    linarith
  have hsumQ : ∑ q ∈ Q, ‖T + eC (-((q : ℝ) * θ)) * T'‖ ≤
      (∑ q ∈ Q, ∑ h ∈ range q, |(Nfree V q h : ℝ) - 1|) + Q.card * (6 * τ * n + n / (2 * X)) := by
    calc ∑ q ∈ Q, ‖T + eC (-((q : ℝ) * θ)) * T'‖
        ≤ ∑ q ∈ Q, ((∑ h ∈ range q, |(Nfree V q h : ℝ) - 1|) + (6 * τ * n + n / (2 * X))) :=
          sum_le_sum hper
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have havg := average_off_arc hQR hlam hm0 (fun q => ‖T + eC (-((q : ℝ) * θ)) * T'‖)
    (fun q _ => by have := hy₀ ((q : ℝ) * θ); rwa [mul_comm T' _] at this)
  -- arc counting
  have harc := arc_count R θ y₀ hlam hlam16
    (E := ((primorial P : ℕ) : ℝ) ^ 2 * n / (2 * X)) (fun k hk1 hk => by
      have hkL : k ≤ L := Nat.le_floor hk
      have hd := hdiv (primorial P * k) (Nat.one_le_iff_ne_zero.2
        (Nat.mul_ne_zero (primorial_pos P).ne' (by omega))) (Nat.mul_le_mul_left _ hkL)
      have hα : ((primorial P : ℕ) : ℝ) * ((k : ℝ) * θ) = ((primorial P * k : ℕ) : ℝ) * θ := by
        push_cast; ring
      have hdpos : 0 < dnear (((primorial P : ℕ) : ℝ) * ((k : ℝ) * θ)) := by
        rw [hα]; by_contra hc; push Not at hc
        have : (n : ℝ) * dnear (((primorial P * k : ℕ) : ℝ) * θ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hn0.le hc
        linarith
      have hrs := rough_sum_le P hdpos ⌊(2 - 3 * τ) * n⌋₊ ⌊(2 - τ / 16) * n⌋₊
      have e : ∑ t ∈ R, eC ((k : ℝ) * ((t : ℝ) * θ)) = ∑ t ∈ R, eC ((t : ℝ) * ((k : ℝ) * θ)) :=
        sum_congr rfl (fun t _ => by congr 1; ring)
      rw [e]; refine le_trans hrs ?_
      rw [hα] at hdpos ⊢
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ ((primorial P : ℕ) : ℝ) ^ 2 := by positivity
      nlinarith only [this, hd])
  -- the algebra
  set Qc : ℝ := (Q.card : ℝ)
  set Rc : ℝ := (R.card : ℝ)
  set Rb : ℝ := ((R.filter (fun t : ℕ => dnear ((t : ℝ) * θ - y₀) < lam)).card : ℝ)
  set L1 : ℝ := ∑ q ∈ Q, ∑ h ∈ range q, |(Nfree V q h : ℝ) - 1|
  have hρk' : rho P * (47 * τ / 16) * n > 0 := by positivity
  have hD0 : η₁ / 2 * (rho P * (47 * τ / 16)) * n ≤
      Qc - 64 * lam * Rc - 4 * (((primorial P : ℕ) : ℝ) ^ 2 * n / (2 * X)) := by
    have h64 : 64 * lam = η₁ / 4 := by rw [hlamdef]; ring
    have hE : 4 * (((primorial P : ℕ) : ℝ) ^ 2 * n / (2 * X)) ≤ η₁ / 8 * (rho P * (47 * τ / 16)) * n := by
      rw [show 4 * (((primorial P : ℕ) : ℝ) ^ 2 * n / (2 * X)) = 2 * ((primorial P : ℕ) : ℝ) ^ 2 * n / X by ring,
        div_le_iff₀ hX0]
      nlinarith only [hXW, hn0]
    have h1 : η₁ / 4 * Rc ≤ η₁ / 4 * (rho P * (47 * τ / 16) * n) + η₁ / 8 * (rho P * (47 * τ / 16)) * n := by
      have : η₁ / 4 * Rc ≤ η₁ / 4 * (rho P * (47 * τ / 16) * n + 1 + (primorial P : ℕ)) :=
        mul_le_mul_of_nonneg_left hRc (by positivity)
      nlinarith only [this, hnW, hη₁]
    rw [h64]; linarith only [hQc, hE, h1]
  have hRHS : L1 + Qc * (6 * τ * n + n / (2 * X)) ≤ 4 * c₀ * (rho P * (47 * τ / 16)) * n ^ 2 := by
    have hRc2 : Rc ≤ 2 * (rho P * (47 * τ / 16)) * n := by linarith
    have h1 : Qc * (6 * τ * n + n / (2 * X)) ≤ 2 * (rho P * (47 * τ / 16)) * n * (6 * τ * n + n / (2 * X)) :=
      mul_le_mul_of_nonneg_right (le_trans hQRc hRc2) (by positivity)
    have h2 : 2 * (rho P * (47 * τ / 16)) * n * (6 * τ * n + n / (2 * X)) =
        (rho P * (47 * τ / 16)) * n ^ 2 * (12 * τ + 1 / X) := by field_simp; ring
    have h3 : L1 ≤ (rho P * (47 * τ / 16)) * n ^ 2 * (3 * τ + 8 / P) + 3 * β * n ^ 2 := by
      linarith only [hL1sum]
    have h4 : 3 * β * n ^ 2 = (rho P * (47 * τ / 16)) * n ^ 2 * c₀ := by rw [hβdef]; ring
    have h5 : (rho P * (47 * τ / 16)) * n ^ 2 * (3 * τ + 8 / P) + (rho P * (47 * τ / 16)) * n ^ 2 * c₀ +
        (rho P * (47 * τ / 16)) * n ^ 2 * (12 * τ + 1 / X) =
        (rho P * (47 * τ / 16)) * n ^ 2 * (15 * τ + 8 / P + c₀ + 1 / X) := by ring
    have h6 : (rho P * (47 * τ / 16)) * n ^ 2 * (15 * τ + 8 / P + c₀ + 1 / X) ≤
        (rho P * (47 * τ / 16)) * n ^ 2 * (4 * c₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith only [h1, h2, h3, h4, h5, h6]
  have hmain : 2 * lam * m * (η₁ / 2 * (rho P * (47 * τ / 16)) * n) ≤
      4 * c₀ * (rho P * (47 * τ / 16)) * n ^ 2 := by
    have hlm : 0 ≤ 2 * lam * m := by positivity
    have h1 : 2 * lam * m * (η₁ / 2 * (rho P * (47 * τ / 16)) * n) ≤
        2 * lam * m * (Qc - 64 * lam * Rc - 4 * (((primorial P : ℕ) : ℝ) ^ 2 * n / (2 * X))) :=
      mul_le_mul_of_nonneg_left hD0 hlm
    have h2 : 2 * lam * m * (Qc - 64 * lam * Rc - 4 * (((primorial P : ℕ) : ℝ) ^ 2 * n / (2 * X))) ≤
        2 * lam * m * (Qc - Rb) := mul_le_mul_of_nonneg_left (by linarith) hlm
    linarith
  have hm : m ≤ ε / 2 * n := by
    have e : 4 * c₀ * (rho P * (47 * τ / 16)) * n ^ 2 =
        (2 * lam * (η₁ / 2 * (rho P * (47 * τ / 16)) * n)) * (ε / 2 * n) := by
      rw [hc₀def]; ring
    rw [e] at hmain
    have hpos : 0 < 2 * lam * (η₁ / 2 * (rho P * (47 * τ / 16)) * n) := by positivity
    have : (2 * lam * (η₁ / 2 * (rho P * (47 * τ / 16)) * n)) * m ≤
        (2 * lam * (η₁ / 2 * (rho P * (47 * τ / 16)) * n)) * (ε / 2 * n) := by linarith
    exact le_of_mul_le_mul_left this hpos
  -- conclusion
  have hout : ‖∑ v ∈ V, eC ((v : ℝ) * θ)‖ ≤ ‖T‖ + ((a + (2 * n - b) : ℕ) : ℝ) :=
    norm_sum_outside_le hV θ
  have hcnt : ((a + (2 * n - b) : ℕ) : ℝ) ≤ 9 * τ * n + 2 := by
    push_cast; rw [Nat.cast_sub hb2n]; push_cast; linarith
  have hT : ‖T‖ ≤ m := le_max_left _ _
  have hτn : 9 * τ * n ≤ ε / 4 * n := mul_le_mul_of_nonneg_right hτε hn0.le
  linarith

end HeightTwo

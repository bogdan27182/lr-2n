module

public import HeightTwo.Extraction

/-!
# Exponential sums: the geometric-progression bound

`e(x) = exp(2πix)`, and `|Σ_{h<N} e((a+h)θ)| ≤ 1/(2‖θ‖)`, used in Lemmas 5.1 and 5.2
of the paper.
-/

@[expose] public section

namespace HeightTwo

open Finset Complex

/-- `e(x) = exp(2πix)`. -/
noncomputable def eC (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

lemma eC_nat_mul (n : ℕ) (x : ℝ) : eC ((n : ℝ) * x) = eC x ^ n := by
  unfold eC
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast; ring

/-- Jordan's inequality at the nearest integer: `|sin(πθ)| ≥ 2‖θ‖`. -/
lemma two_dnear_le_abs_sin (θ : ℝ) : 2 * dnear θ ≤ |Real.sin (Real.pi * θ)| := by
  set k := round θ
  set t := θ - k with ht
  have hdt : dnear θ = |t| := rfl
  have ht2 : |t| ≤ 1 / 2 := dnear_le_half θ
  have hsin : Real.sin (Real.pi * θ) = (-1) ^ k * Real.sin (Real.pi * t) := by
    rw [← Real.sin_add_int_mul_pi]; congr 1; rw [ht]; ring
  have habs : |Real.sin (Real.pi * θ)| = |Real.sin (Real.pi * t)| := by
    rw [hsin, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have htb := abs_le.1 ht2
  have hpos : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      nlinarith [Real.pi_pos, htb.2]
    · rw [abs_of_neg h, show Real.pi * t = -(Real.pi * -t) by ring, Real.sin_neg, abs_neg,
        abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
      nlinarith [Real.pi_pos, htb.1]
  rw [habs, hpos, hdt]
  have hj := Real.mul_le_sin (x := Real.pi * |t|) (by positivity) (by nlinarith [Real.pi_pos])
  have e : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp
  linarith

lemma four_dnear_le_norm_eC_sub_one (θ : ℝ) : 4 * dnear θ ≤ ‖eC θ - 1‖ := by
  unfold eC
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two, show 2 * Real.pi * θ / 2 = Real.pi * θ by ring]
  have := two_dnear_le_abs_sin θ
  linarith

/-- **Geometric progressions.** `|Σ_{h<N} e((a+h)θ)| ≤ 1/(2‖θ‖)`. -/
lemma norm_sum_eC_le {θ : ℝ} (hθ : 0 < dnear θ) (a N : ℕ) :
    ‖∑ h ∈ range N, eC (((a + h : ℕ) : ℝ) * θ)‖ ≤ 1 / (2 * dnear θ) := by
  set z := eC θ with hz
  have hz1 : 0 < ‖z - 1‖ := lt_of_lt_of_le (by positivity) (four_dnear_le_norm_eC_sub_one θ)
  have hzne : z ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hz1; exact lt_irrefl _ hz1
  have hsum : ∑ h ∈ range N, eC (((a + h : ℕ) : ℝ) * θ) = z ^ a * ((z ^ N - 1) / (z - 1)) := by
    rw [← geom_sum_eq hzne, mul_sum]
    apply sum_congr rfl; intro h _
    rw [eC_nat_mul, pow_add]
  have hzn : ‖z‖ = 1 := norm_eC θ
  rw [hsum, norm_mul, norm_pow, hzn, one_pow, one_mul, norm_div]
  have hnum : ‖z ^ N - 1‖ ≤ 2 := by
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hzn, one_pow, norm_one]; norm_num
  rw [div_le_div_iff₀ hz1 (by positivity)]
  have := four_dnear_le_norm_eC_sub_one θ
  nlinarith

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma eC_zero : eC 0 = 1 := by unfold eC; simp

lemma continuous_eC : Continuous eC := by
  unfold eC; fun_prop

/-- **Orthogonality.** `∫₀¹ e(kθ) dθ = [k = 0]`. -/
lemma integral_eC_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..1, eC ((k : ℝ) * θ) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [eC_zero]
  · have hc : (2 * Real.pi * k * Complex.I : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    have e : (fun θ : ℝ => eC ((k : ℝ) * θ)) =
        fun θ : ℝ => Complex.exp ((2 * Real.pi * k * Complex.I) * θ) := by
      funext θ; unfold eC; congr 1; push_cast; ring
    rw [e, integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * Real.pi * k * Complex.I) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I k]; congr 1; push_cast; ring
    rw [h1]; simp

/-- **Convolution identity.** For finitely supported coefficients,
`∫₀¹ â(θ) b̂(θ) ĉ(-θ) dθ = Σ_{h + g = q} a(h) b(g) c(q)`, where
`â(θ) = Σ_h a(h) e(hθ)`. -/
theorem convolution_identity (Sa Sb Sc : Finset ℤ) (a b c : ℤ → ℂ) :
    ∫ θ in (0 : ℝ)..1, (∑ h ∈ Sa, a h * eC ((h : ℝ) * θ)) * (∑ g ∈ Sb, b g * eC ((g : ℝ) * θ)) *
        (∑ q ∈ Sc, c q * eC (-((q : ℝ) * θ))) =
      ∑ h ∈ Sa, ∑ g ∈ Sb, ∑ q ∈ Sc, if h + g = q then a h * b g * c q else 0 := by
  have hterm : ∀ h g q : ℤ, (fun θ : ℝ => a h * eC ((h : ℝ) * θ) * (b g * eC ((g : ℝ) * θ)) *
      (c q * eC (-((q : ℝ) * θ)))) =
      fun θ : ℝ => a h * b g * c q * eC (((h + g - q : ℤ) : ℝ) * θ) := by
    intro h g q; funext θ
    rw [show (((h + g - q : ℤ) : ℝ) * θ) = (h : ℝ) * θ + (g : ℝ) * θ + -((q : ℝ) * θ) by push_cast; ring,
      eC_add, eC_add]
    ring
  have hcont : ∀ h g q : ℤ, Continuous (fun θ : ℝ => a h * eC ((h : ℝ) * θ) *
      (b g * eC ((g : ℝ) * θ)) * (c q * eC (-((q : ℝ) * θ)))) := by
    intro h g q
    rw [hterm]
    exact continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id))
  have hexp : (fun θ : ℝ => (∑ h ∈ Sa, a h * eC ((h : ℝ) * θ)) * (∑ g ∈ Sb, b g * eC ((g : ℝ) * θ)) *
      (∑ q ∈ Sc, c q * eC (-((q : ℝ) * θ)))) = fun θ : ℝ => ∑ h ∈ Sa, ∑ g ∈ Sb, ∑ q ∈ Sc,
        a h * eC ((h : ℝ) * θ) * (b g * eC ((g : ℝ) * θ)) * (c q * eC (-((q : ℝ) * θ))) := by
    funext θ
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro h _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro g _
    rw [Finset.mul_sum]
  rw [hexp]
  rw [intervalIntegral.integral_finsetSum (fun h _ => (continuous_finsetSum _ (fun g _ =>
    continuous_finsetSum _ (fun q _ => hcont h g q))).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl; intro h _
  rw [intervalIntegral.integral_finsetSum (fun g _ => (continuous_finsetSum _ (fun q _ =>
    hcont h g q)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl; intro g _
  rw [intervalIntegral.integral_finsetSum (fun q _ => (hcont h g q).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl; intro q _
  rw [hterm, intervalIntegral.integral_const_mul, integral_eC_int]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (by omega) h2
  · exact absurd (by omega) h1
  · simp

lemma conj_eC (x : ℝ) : (starRingEnd ℂ) (eC x) = eC (-x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

/-- **Parseval** for finite exponential sums:
`∫₀¹ â(θ) conj(â(θ)) dθ = Σ_h a(h) conj(a(h))`. -/
theorem parseval (S : Finset ℤ) (a : ℤ → ℂ) :
    ∫ θ in (0 : ℝ)..1, (∑ h ∈ S, a h * eC ((h : ℝ) * θ)) *
        (starRingEnd ℂ) (∑ h ∈ S, a h * eC ((h : ℝ) * θ)) =
      ∑ h ∈ S, a h * (starRingEnd ℂ) (a h) := by
  have hconj : ∀ θ : ℝ, (starRingEnd ℂ) (∑ h ∈ S, a h * eC ((h : ℝ) * θ)) =
      ∑ q ∈ S, (starRingEnd ℂ) (a q) * eC (-((q : ℝ) * θ)) := by
    intro θ; rw [map_sum]; apply Finset.sum_congr rfl; intro q _; rw [map_mul, conj_eC]
  have hone : ∀ θ : ℝ, (∑ g ∈ ({0} : Finset ℤ), (fun _ => (1 : ℂ)) g * eC ((g : ℝ) * θ)) = 1 := by
    intro θ; simp [eC_zero]
  have e : (fun θ : ℝ => (∑ h ∈ S, a h * eC ((h : ℝ) * θ)) *
        (starRingEnd ℂ) (∑ h ∈ S, a h * eC ((h : ℝ) * θ))) =
      fun θ : ℝ => (∑ h ∈ S, a h * eC ((h : ℝ) * θ)) *
        (∑ g ∈ ({0} : Finset ℤ), (fun _ => (1 : ℂ)) g * eC ((g : ℝ) * θ)) *
        (∑ q ∈ S, (fun q => (starRingEnd ℂ) (a q)) q * eC (-((q : ℝ) * θ))) := by
    funext θ; rw [hone, mul_one, hconj]
  rw [e, convolution_identity]
  apply Finset.sum_congr rfl; intro h hh
  rw [Finset.sum_singleton]
  simp only [add_zero, mul_one]
  rw [Finset.sum_ite_eq S h (fun q => a h * (starRingEnd ℂ) (a q)), ite_eq_left hh]

lemma continuous_expSum (S : Finset ℤ) (a : ℤ → ℂ) (s : ℝ) :
    Continuous (fun θ : ℝ => ∑ h ∈ S, a h * eC (s * ((h : ℝ) * θ))) :=
  continuous_finsetSum _ (fun _ _ => continuous_const.mul
    (continuous_eC.comp (continuous_const.mul (continuous_const.mul continuous_id))))

/-- `|∫ F G H| ≤ (sup |F|) (∫|G|² + ∫|H|²)/2`. -/
lemma norm_integral_triple_le {F G H : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G)
    (hH : Continuous H) {M : ℝ} (hM : ∀ θ, ‖F θ‖ ≤ M) :
    ‖∫ θ in (0 : ℝ)..1, F θ * G θ * H θ‖ ≤
      M / 2 * ((∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2) + ∫ θ in (0 : ℝ)..1, ‖H θ‖ ^ 2) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hG2 : Continuous (fun θ => ‖G θ‖ ^ 2) := hG.norm.pow 2
  have hH2 : Continuous (fun θ => ‖H θ‖ ^ 2) := hH.norm.pow 2
  calc ‖∫ θ in (0 : ℝ)..1, F θ * G θ * H θ‖ ≤ ∫ θ in (0 : ℝ)..1, ‖F θ * G θ * H θ‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ θ in (0 : ℝ)..1, M / 2 * (‖G θ‖ ^ 2 + ‖H θ‖ ^ 2) := by
        apply intervalIntegral.integral_mono_on zero_le_one
          ((((hF.mul hG).mul hH).norm).intervalIntegrable 0 1)
          ((continuous_const.mul (hG2.add hH2)).intervalIntegrable 0 1)
        intro θ _
        show ‖F θ * G θ * H θ‖ ≤ M / 2 * (‖G θ‖ ^ 2 + ‖H θ‖ ^ 2)
        rw [norm_mul, norm_mul]
        have h1 := hM θ
        have h2 : 0 ≤ ‖G θ‖ * ‖H θ‖ := by positivity
        have h3 : 2 * (‖G θ‖ * ‖H θ‖) ≤ ‖G θ‖ ^ 2 + ‖H θ‖ ^ 2 := by
          nlinarith [sq_nonneg (‖G θ‖ - ‖H θ‖)]
        nlinarith [norm_nonneg (F θ)]
    _ = M / 2 * ((∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2) + ∫ θ in (0 : ℝ)..1, ‖H θ‖ ^ 2) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hG2.intervalIntegrable _ _) (hH2.intervalIntegrable _ _)]

/-- Parseval, real form: `∫₀¹ |â|² = Σ |a(h)|²`. -/
theorem parseval_norm (S : Finset ℤ) (a : ℤ → ℂ) :
    ∫ θ in (0 : ℝ)..1, ‖∑ h ∈ S, a h * eC ((h : ℝ) * θ)‖ ^ 2 = ∑ h ∈ S, ‖a h‖ ^ 2 := by
  have hp := parseval S a
  have e1 : (fun θ : ℝ => (∑ h ∈ S, a h * eC ((h : ℝ) * θ)) *
      (starRingEnd ℂ) (∑ h ∈ S, a h * eC ((h : ℝ) * θ))) =
      fun θ : ℝ => ((‖∑ h ∈ S, a h * eC ((h : ℝ) * θ)‖ ^ 2 : ℝ) : ℂ) := by
    funext θ; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e2 : ∑ h ∈ S, a h * (starRingEnd ℂ) (a h) = ((∑ h ∈ S, ‖a h‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; apply Finset.sum_congr rfl; intro h _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [e1, e2, intervalIntegral.integral_ofReal] at hp
  exact_mod_cast hp

/-- **Perturbation of pair sums (the replacement step of Lemma 5.3).** Replacing the
coefficients `a` by `a'` changes `Σ_{h+g=q} a(h) b(g) c(q)` by at most
`(sup_θ |â - â'|) (Σ|b|² + Σ|c|²)/2`. -/
theorem pair_sum_perturb (Sa Sb Sc : Finset ℤ) (a a' b c : ℤ → ℂ) {M : ℝ}
    (hM : ∀ θ : ℝ, ‖∑ h ∈ Sa, (a h - a' h) * eC ((h : ℝ) * θ)‖ ≤ M) :
    ‖∑ h ∈ Sa, ∑ g ∈ Sb, ∑ q ∈ Sc, if h + g = q then (a h - a' h) * b g * c q else 0‖ ≤
      M / 2 * (∑ g ∈ Sb, ‖b g‖ ^ 2 + ∑ q ∈ Sc, ‖c q‖ ^ 2) := by
  have hconv := convolution_identity Sa Sb Sc (fun h => a h - a' h) b c
  rw [← hconv]
  have hcont : ∀ (S : Finset ℤ) (f : ℤ → ℂ) (s : ℝ),
      Continuous (fun θ : ℝ => ∑ h ∈ S, f h * eC (s * ((h : ℝ) * θ))) := continuous_expSum
  have hF : Continuous (fun θ : ℝ => ∑ h ∈ Sa, (a h - a' h) * eC ((h : ℝ) * θ)) := by
    simpa using hcont Sa (fun h => a h - a' h) 1
  have hG : Continuous (fun θ : ℝ => ∑ g ∈ Sb, b g * eC ((g : ℝ) * θ)) := by
    simpa using hcont Sb b 1
  have hH : Continuous (fun θ : ℝ => ∑ q ∈ Sc, c q * eC (-((q : ℝ) * θ))) := by
    simpa using hcont Sc c (-1)
  refine le_trans (norm_integral_triple_le hF hG hH hM) (le_of_eq ?_)
  have hHn : ∀ θ : ℝ, ‖∑ q ∈ Sc, c q * eC (-((q : ℝ) * θ))‖ =
      ‖∑ q ∈ Sc, (starRingEnd ℂ) (c q) * eC ((q : ℝ) * θ)‖ := by
    intro θ
    rw [← Complex.norm_conj (∑ q ∈ Sc, (starRingEnd ℂ) (c q) * eC ((q : ℝ) * θ)), map_sum]
    congr 1; apply Finset.sum_congr rfl; intro q _
    rw [map_mul, Complex.conj_conj, conj_eC]
  simp_rw [hHn]
  rw [parseval_norm, parseval_norm]
  congr 2
  apply Finset.sum_congr rfl; intro q _
  rw [Complex.norm_conj]

end HeightTwo

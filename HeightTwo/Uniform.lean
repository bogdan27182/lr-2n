module

public import HeightTwo.Rational
public import HeightTwo.Totient

/-!
# Lemma 5.2 (uniform Fourier approximation), finitary and uniform in `V`

Let `M = Mabs = lcm {k ≥ 1 : φ(k) ≤ 1/η}` (an absolute constant). Smoothing the speeds
along residue classes modulo `M` over `L` consecutive terms multiplies the exponential sum
by the box kernel `K_L(θ) = (1/L) Σ_{t<L} e(-Mtθ)`. The difference `Â (1 - K_L)` is
uniformly small once `L M J ≤ n` with `J` large: at divergent frequencies by Lemma 5.1,
near `a/k` with `k ∣ M` because `K_L ≈ 1`, and near `a/k` with `k ∤ M` by the vanishing
lemma (`φ(k) > 1/η`).
-/

@[expose] public section

namespace HeightTwo

open Finset

/-- The absolute modulus. -/
noncomputable def Mabs : ℕ :=
  ((range (⌊2 / etaFree ^ 2⌋₊ + 1)).filter
    (fun k => 1 ≤ k ∧ (Nat.totient k : ℝ) ≤ 1 / etaFree)).lcm id

lemma dvd_Mabs {k : ℕ} (hk : 1 ≤ k) (hφ : (Nat.totient k : ℝ) ≤ 1 / etaFree) : k ∣ Mabs := by
  apply Finset.dvd_lcm (f := id)
  refine mem_filter.2 ⟨mem_range.2 ?_, hk, hφ⟩
  have h1 := totient_sq_ge k
  have hη := etaFree_pos
  have h2 : (k : ℝ) ≤ 2 / etaFree ^ 2 := by
    have : (k : ℝ) ≤ 2 * (Nat.totient k : ℝ) ^ 2 := by exact_mod_cast h1
    have h0 : (0 : ℝ) ≤ Nat.totient k := Nat.cast_nonneg _
    have : (Nat.totient k : ℝ) ^ 2 ≤ (1 / etaFree) ^ 2 := pow_le_pow_left₀ h0 hφ 2
    rw [div_pow, one_pow] at this
    rw [le_div_iff₀ (by positivity)]
    calc (k : ℝ) * etaFree ^ 2 ≤ 2 * (Nat.totient k : ℝ) ^ 2 * etaFree ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 2 * (1 / etaFree ^ 2) * etaFree ^ 2 := by gcongr
      _ = 2 := by field_simp
  have := Nat.le_floor h2
  omega

lemma Mabs_pos : 0 < Mabs := by
  apply Nat.pos_of_ne_zero
  intro h
  rw [Mabs, Finset.lcm_eq_zero_iff] at h
  obtain ⟨k, hk, hk0⟩ := h
  simp only [id] at hk0
  have := (mem_filter.1 hk).2.1
  omega

instance : NeZero Mabs := ⟨Mabs_pos.ne'⟩

/-- Reduction of a frequency close to `z/k` to lowest terms. -/
lemma reduce_rational (θ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (a k' : ℕ) (m₀ : ℤ), 1 ≤ k' ∧ k' ≤ k ∧ Nat.Coprime a k' ∧
      |θ - m₀ - (a : ℝ) / k'| ≤ dnear ((k : ℝ) * θ) / k := by
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  set z : ℤ := round ((k : ℝ) * θ) with hz
  set z' : ℕ := (z % k).toNat with hz'
  have hz'nn : 0 ≤ z % k := Int.emod_nonneg _ hk0.ne'
  have hz'eq : ((z' : ℕ) : ℤ) = z % k := Int.toNat_of_nonneg hz'nn
  have hdiv : z = k * (z / k) + z' := by rw [hz'eq]; exact (Int.mul_ediv_add_emod z k).symm
  set d := Nat.gcd z' k with hd
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  refine ⟨z' / d, k / d, z / k, ?_, ?_, Nat.coprime_div_gcd_div_gcd hd0, ?_⟩
  · exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hd0
  · exact Nat.div_le_self _ _
  · have hdz : d ∣ z' := Nat.gcd_dvd_left _ _
    have hdk : d ∣ k := Nat.gcd_dvd_right _ _
    have hfrac : ((z' / d : ℕ) : ℝ) / ((k / d : ℕ) : ℝ) = (z' : ℝ) / k := by
      rw [Nat.cast_div hdz (by exact_mod_cast hd0.ne'), Nat.cast_div hdk (by exact_mod_cast hd0.ne')]
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      field_simp
    rw [hfrac]
    have hzr : (z : ℝ) = k * ((z / k : ℤ) : ℝ) + z' := by exact_mod_cast hdiv
    have e : θ - ((z / k : ℤ) : ℝ) - (z' : ℝ) / k = ((k : ℝ) * θ - z) / k := by
      rw [hzr]; field_simp; ring
    rw [e, abs_div, abs_of_pos hkr]
    exact div_le_div_of_nonneg_right (le_of_eq rfl) hkr.le

/-- The box kernel `K_L(θ) = (1/L) Σ_{t<L} e(-Mtθ)`. -/
noncomputable def boxKernel (M L : ℕ) (θ : ℝ) : ℂ :=
  (1 / (L : ℂ)) * ∑ t ∈ range L, eC (-((M : ℝ) * t * θ))

lemma norm_one_sub_boxKernel_le_two (M L : ℕ) (hL : 0 < L) (θ : ℝ) :
    ‖1 - boxKernel M L θ‖ ≤ 2 := by
  have hK : ‖boxKernel M L θ‖ ≤ 1 := by
    unfold boxKernel
    rw [norm_mul]
    have h1 : ‖∑ t ∈ range L, eC (-((M : ℝ) * t * θ))‖ ≤ L := by
      refine le_trans (norm_sum_le _ _) ?_
      simp [norm_eC]
    have h2 : ‖(1 : ℂ) / (L : ℂ)‖ = 1 / L := by
      rw [norm_div, norm_one]; simp
    rw [h2]
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL
    rw [div_mul_eq_mul_div, one_mul, div_le_one hLr]; exact h1
  calc ‖1 - boxKernel M L θ‖ ≤ ‖(1 : ℂ)‖ + ‖boxKernel M L θ‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith

/-- Near `a/k` with `k ∣ M` the kernel is close to `1`. -/
lemma norm_one_sub_boxKernel_le (M L : ℕ) (hL : 0 < L) {θ ψ : ℝ} {a k : ℕ} {m₀ : ℤ}
    (hk : 1 ≤ k) (hkM : k ∣ M) (hθ : θ = m₀ + (a : ℝ) / k + ψ) :
    ‖1 - boxKernel M L θ‖ ≤ 2 * Real.pi * M * L * |ψ| := by
  obtain ⟨c, hc⟩ := hkM
  have hkr : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact this.ne'
  have hterm : ∀ t : ℕ, eC (-((M : ℝ) * t * θ)) = eC (-((M : ℝ) * t * ψ)) := by
    intro t
    have hint : (M : ℝ) * t * (m₀ + (a : ℝ) / k) = (((M * t : ℕ) : ℤ) * m₀ + (c * t * a : ℕ) : ℤ) := by
      rw [hc]; push_cast; field_simp
    have e : -((M : ℝ) * t * θ) = -((M : ℝ) * t * ψ) + (-(((M * t : ℕ) : ℤ) * m₀ + (c * t * a : ℕ) : ℤ) : ℤ) := by
      rw [hθ]; push_cast at hint ⊢; linarith
    rw [e, eC_add]
    have h1 : eC ((-(((M * t : ℕ) : ℤ) * m₀ + (c * t * a : ℕ) : ℤ) : ℤ) : ℝ) = 1 := by
      unfold eC
      rw [← Complex.exp_int_mul_two_pi_mul_I (-(((M * t : ℕ) : ℤ) * m₀ + (c * t * a : ℕ) : ℤ))]
      congr 1; push_cast; ring
    rw [h1, mul_one]
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  unfold boxKernel
  have e1 : (1 : ℂ) - 1 / (L : ℂ) * ∑ t ∈ range L, eC (-((M : ℝ) * t * θ)) =
      1 / (L : ℂ) * ∑ t ∈ range L, (eC 0 - eC (-((M : ℝ) * t * ψ))) := by
    rw [sum_sub_distrib, sum_const, card_range, eC_zero, nsmul_eq_mul, mul_sub]
    simp_rw [hterm]
    have : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
    congr 1; apply sum_congr rfl; intro x _; congr 1; ring
  rw [e1, norm_mul]
  have h2 : ‖(1 : ℂ) / (L : ℂ)‖ = 1 / L := by rw [norm_div, norm_one]; simp
  rw [h2]
  have h3 : ‖∑ t ∈ range L, (eC 0 - eC (-((M : ℝ) * t * ψ)))‖ ≤ L * (2 * Real.pi * M * L * |ψ|) := by
    refine le_trans (norm_sum_le _ _) ?_
    have hb : ∀ t ∈ range L, ‖eC 0 - eC (-((M : ℝ) * t * ψ))‖ ≤ 2 * Real.pi * M * L * |ψ| := by
      intro t ht
      refine le_trans (norm_eC_sub_le _ _) ?_
      have htL : (t : ℝ) ≤ L := by exact_mod_cast (mem_range.1 ht).le
      rw [zero_sub, neg_neg, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg M),
        abs_of_nonneg (Nat.cast_nonneg t)]
      have : (M : ℝ) * t * |ψ| ≤ M * L * |ψ| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htL (Nat.cast_nonneg _)) (abs_nonneg _)
      have hpi : 0 ≤ 2 * Real.pi := by positivity
      nlinarith
    calc ∑ t ∈ range L, ‖eC 0 - eC (-((M : ℝ) * t * ψ))‖ ≤ ∑ _t ∈ range L, 2 * Real.pi * M * L * |ψ| :=
          sum_le_sum hb
      _ = L * (2 * Real.pi * M * L * |ψ|) := by rw [sum_const, card_range, nsmul_eq_mul]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hLr]
  linarith

lemma eC_shift_int (v : ℕ) (θ : ℝ) (m₀ : ℤ) : eC ((v : ℝ) * (θ - m₀)) = eC ((v : ℝ) * θ) := by
  have e : (v : ℝ) * (θ - m₀) = (v : ℝ) * θ + ((-(v * m₀) : ℤ) : ℝ) := by push_cast; ring
  rw [e, eC_add]
  have h1 : eC ((-(v * m₀) : ℤ) : ℝ) = 1 := by
    unfold eC
    rw [← Complex.exp_int_mul_two_pi_mul_I (-(v * m₀))]
    congr 1; push_cast; ring
  rw [h1, mul_one]

/-- **Lemma 5.2 (uniform Fourier approximation), finitary.** For every `ε > 0` there are
`J`, `κ > 0` and `N` such that for `n ≥ N`, every set `V` of `n - 1` speeds in `[1, 2n]`
with strict measure `< κ`, every smoothing length `L ≥ 1` with `L · Mabs · J ≤ n` and
every `θ`: `|Σ_{v ∈ V} e(vθ)| · |1 - K_L(θ)| ≤ ε n`. -/
theorem fourier_close : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, 0 < J ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ V : Finset ℕ, (∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * n) → V.card = n - 1 →
      strictMeasure n V < κ → ∀ L : ℕ, 0 < L → L * Mabs * J ≤ n → ∀ θ : ℝ,
        ‖∑ v ∈ V, eC ((v : ℝ) * θ)‖ * ‖1 - boxKernel Mabs L θ‖ ≤ ε * n := by
  intro ε hε
  obtain ⟨Kd, X, hX, κ₁, hκ₁, N₁, hdiv⟩ := divergent_small (ε / 2) (by positivity)
  obtain ⟨κ₂, hκ₂, N₂, hrat⟩ := rational_small (ε / 2) (by positivity) X hX Kd
  set J : ℕ := ⌈8 * X / ε⌉₊ + 1 with hJdef
  have hJ : 8 * X / ε < J := by
    have := Nat.le_ceil (8 * X / ε); rw [hJdef]; push_cast; linarith
  have hJ0 : (0 : ℝ) < J := lt_of_le_of_lt (by positivity) hJ
  refine ⟨J, by rw [hJdef]; omega, min κ₁ κ₂, lt_min hκ₁ hκ₂, max (max N₁ N₂) 1, ?_⟩
  intro n hn V hV hcard hmeas L hL hLn θ
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hA : ‖∑ v ∈ V, eC ((v : ℝ) * θ)‖ ≤ n := by
    refine le_trans (norm_sum_le _ _) ?_
    simp only [norm_eC, sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]; exact_mod_cast Nat.sub_le n 1
  have hK2 := norm_one_sub_boxKernel_le_two Mabs L hL θ
  by_cases hd : ∀ k : ℕ, 1 ≤ k → k ≤ Kd → X ≤ n * dnear ((k : ℝ) * θ)
  · have h := hdiv n hnN₁ V hV hcard (lt_of_lt_of_le hmeas (min_le_left _ _)) θ hd
    calc ‖∑ v ∈ V, eC ((v : ℝ) * θ)‖ * ‖1 - boxKernel Mabs L θ‖ ≤ (ε / 2 * n) * 2 :=
          mul_le_mul h hK2 (norm_nonneg _) (by positivity)
      _ = ε * n := by ring
  · push Not at hd
    obtain ⟨k, hk1, hkK, hkX⟩ := hd
    obtain ⟨a, k', m₀, hk'1, hk'k, hcop, hψ⟩ := reduce_rational θ hk1
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hψX : |θ - m₀ - (a : ℝ) / k'| ≤ X / n := by
      have h1 : dnear ((k : ℝ) * θ) < X / n := by rw [lt_div_iff₀ hn0]; linarith
      have h2 : dnear ((k : ℝ) * θ) / k ≤ dnear ((k : ℝ) * θ) :=
        div_le_self (dnear_nonneg _) hkr
      linarith
    by_cases hkM : k' ∣ Mabs
    · have hKb := norm_one_sub_boxKernel_le Mabs L hL (θ := θ) (ψ := θ - m₀ - (a : ℝ) / k') (a := a)
        (m₀ := m₀) hk'1 hkM (by ring)
      have hML' : Mabs * L * J ≤ n := by
        calc Mabs * L * J = L * Mabs * J := by ring
          _ ≤ n := hLn
      have hML : ((Mabs : ℕ) : ℝ) * L * J ≤ n := by exact_mod_cast hML'
      have hsmall : 2 * Real.pi * Mabs * L * |θ - m₀ - (a : ℝ) / k'| ≤ ε := by
        have hpos : (0 : ℝ) ≤ (Mabs : ℝ) * L := by positivity
        have h1 : 2 * Real.pi * Mabs * L * |θ - m₀ - (a : ℝ) / k'| ≤ 2 * Real.pi * (Mabs * L) * (X / n) := by
          have := mul_le_mul_of_nonneg_left hψX (show (0 : ℝ) ≤ 2 * Real.pi * (Mabs * L) by positivity)
          linarith
        have h2 : (Mabs : ℝ) * L * (X / n) ≤ X / J := by
          rw [show (Mabs : ℝ) * L * (X / n) = X * (Mabs * L) / n by ring, div_le_div_iff₀ hn0 hJ0]
          have := mul_le_mul_of_nonneg_left hML hX.le
          nlinarith
        have h3 : 8 * X / J ≤ ε := by
          rw [div_le_iff₀ hJ0]; rw [div_lt_iff₀ hε] at hJ; linarith
        have h4 := Real.pi_le_four
        have h5 : 2 * Real.pi * (Mabs * L) * (X / n) ≤ 8 * (X / J) := by
          have : 0 ≤ (Mabs : ℝ) * L * (X / n) := by positivity
          nlinarith
        have : 8 * (X / J) = 8 * X / J := by ring
        linarith
      calc ‖∑ v ∈ V, eC ((v : ℝ) * θ)‖ * ‖1 - boxKernel Mabs L θ‖ ≤ n * ε :=
            mul_le_mul hA (le_trans hKb hsmall) (norm_nonneg _) hn0.le
        _ = ε * n := by ring
    · have hφ : 1 / etaFree < Nat.totient k' := by
        by_contra h; push Not at h; exact hkM (dvd_Mabs hk'1 h)
      have hθ' : |(θ - m₀) - (a : ℝ) / k'| ≤ X / n := hψX
      have h := hrat n hnN₂ V hV hcard (lt_of_lt_of_le hmeas (min_le_right _ _)) (θ - m₀) k' a
        (le_trans hk'k hkK) hφ hcop hθ'
      have hshift : ∑ v ∈ V, eC ((v : ℝ) * (θ - m₀)) = ∑ v ∈ V, eC ((v : ℝ) * θ) :=
        sum_congr rfl (fun v _ => eC_shift_int v θ m₀)
      rw [hshift] at h
      calc ‖∑ v ∈ V, eC ((v : ℝ) * θ)‖ * ‖1 - boxKernel Mabs L θ‖ ≤ (ε / 2 * n) * 2 :=
            mul_le_mul h hK2 (norm_nonneg _) (by positivity)
        _ = ε * n := by ring

end HeightTwo

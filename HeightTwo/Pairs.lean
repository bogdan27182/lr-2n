module

public import HeightTwo.Uniform

/-!
# Lemma 5.3 (pair counts), finitary: replacing `V` by its box average in pair sums
-/

@[expose] public section

namespace HeightTwo

open Finset

/-- The indicator of `V` on the integers. -/
noncomputable def ind (V : Finset ℕ) (h : ℤ) : ℂ := if 0 ≤ h ∧ h.toNat ∈ V then 1 else 0

/-- The box average of `V` along residue classes modulo `M`, over `L` terms. -/
noncomputable def boxAvg (V : Finset ℕ) (M L : ℕ) (h : ℤ) : ℂ :=
  (1 / (L : ℂ)) * ∑ t ∈ range L, ind V (h + M * t)

/-- The integer window carrying both `V ⊆ [1, 2n]` and its box average. -/
noncomputable def win (n M L : ℕ) : Finset ℤ := Icc (1 - (M * L : ℕ)) (2 * n)

/-- Shifted sums of the indicator: `Σ_{h ∈ S} 1_V(h + c) f(h) = Σ_{v ∈ V} f(v - c)` when `S`
contains `V - c`. -/
lemma sum_ind_shift {V : Finset ℕ} (S : Finset ℤ) (c : ℤ) (hS : ∀ v ∈ V, (v : ℤ) - c ∈ S)
    (f : ℤ → ℂ) : ∑ h ∈ S, ind V (h + c) * f h = ∑ v ∈ V, f ((v : ℤ) - c) := by
  have e1 : ∑ h ∈ S, ind V (h + c) * f h =
      ∑ h ∈ S.filter (fun h => 0 ≤ h + c ∧ (h + c).toNat ∈ V), f h := by
    rw [sum_filter]; apply sum_congr rfl; intro h _
    unfold ind; split_ifs <;> simp
  rw [e1]
  apply sum_nbij' (fun h => (h + c).toNat) (fun v => (v : ℤ) - c)
  · intro h hh
    exact (mem_filter.1 hh).2.2
  · intro v hv
    refine mem_filter.2 ⟨hS v hv, by omega, ?_⟩
    simpa using hv
  · intro h hh
    have := (mem_filter.1 hh).2.1
    show (((h + c).toNat : ℕ) : ℤ) - c = h
    omega
  · intro v _; simp
  · intro h hh
    have h0 := (mem_filter.1 hh).2.1
    congr 1
    have : (((h + c).toNat : ℕ) : ℤ) = h + c := Int.toNat_of_nonneg h0
    omega

lemma mem_win {n M L v t : ℕ} (hv : 1 ≤ v ∧ v ≤ 2 * n) (ht : t < L) :
    (v : ℤ) - ((M * t : ℕ) : ℤ) ∈ win n M L := by
  unfold win
  rw [mem_Icc]
  have h1 : M * t ≤ M * L := Nat.mul_le_mul_left _ ht.le
  have h2 : ((M * t : ℕ) : ℤ) ≤ ((M * L : ℕ) : ℤ) := by exact_mod_cast h1
  have h3 : (1 : ℤ) ≤ v := by exact_mod_cast hv.1
  have h4 : (v : ℤ) ≤ 2 * n := by exact_mod_cast hv.2
  have h5 : (0 : ℤ) ≤ ((M * t : ℕ) : ℤ) := Nat.cast_nonneg _
  constructor <;> linarith

/-- The transform of the indicator over the window. -/
lemma sum_ind_eC {V : Finset ℕ} {n M L : ℕ} (hV : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * n) (θ : ℝ) :
    ∑ h ∈ win n M L, ind V h * eC ((h : ℝ) * θ) = ∑ v ∈ V, eC ((v : ℝ) * θ) := by
  have := sum_ind_shift (V := V) (win n M L) 0 (fun v hv => by
      unfold win; rw [mem_Icc]
      have h3 : (1 : ℤ) ≤ v := by exact_mod_cast (hV v hv).1
      have h4 : (v : ℤ) ≤ 2 * n := by exact_mod_cast (hV v hv).2
      have h5 : (0 : ℤ) ≤ ((M * L : ℕ) : ℤ) := Nat.cast_nonneg _
      constructor <;> linarith)
    (fun h => eC ((h : ℝ) * θ))
  simpa using this

/-- **The transform of the box average** is `Â(θ) K_L(θ)`. -/
lemma sum_boxAvg_eC {V : Finset ℕ} {n M L : ℕ} (hV : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * n) (θ : ℝ) :
    ∑ h ∈ win n M L, boxAvg V M L h * eC ((h : ℝ) * θ) =
      (∑ v ∈ V, eC ((v : ℝ) * θ)) * boxKernel M L θ := by
  unfold boxAvg boxKernel
  simp only [mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  conv_rhs => rw [← Finset.sum_mul, mul_left_comm, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro t ht
  have hshift := sum_ind_shift (V := V) (win n M L) ((M * t : ℕ) : ℤ)
    (fun v hv => mem_win (hV v hv) (mem_range.1 ht)) (fun h => eC ((h : ℝ) * θ))
  push_cast at hshift
  rw [hshift, Finset.sum_mul]
  apply sum_congr rfl
  intro v _
  rw [← eC_add]; congr 1; ring

/-- Pair sums `Σ_{q ∈ Q} Σ_{h + g = q} a(h) b(g)` over a window `S`. -/
noncomputable def pairSum (S Q : Finset ℤ) (a b : ℤ → ℂ) : ℂ :=
  ∑ h ∈ S, ∑ g ∈ S, ∑ q ∈ Q, if h + g = q then a h * b g * (fun _ : ℤ => (1 : ℂ)) q else 0

lemma pairSum_sub_left (S Q : Finset ℤ) (a a' b : ℤ → ℂ) :
    pairSum S Q a b - pairSum S Q a' b =
      ∑ h ∈ S, ∑ g ∈ S, ∑ q ∈ Q,
        if h + g = q then (a h - a' h) * b g * (fun _ : ℤ => (1 : ℂ)) q else 0 := by
  unfold pairSum
  rw [← sum_sub_distrib]; apply sum_congr rfl; intro h _
  rw [← sum_sub_distrib]; apply sum_congr rfl; intro g _
  rw [← sum_sub_distrib]; apply sum_congr rfl; intro q _
  split_ifs <;> ring

lemma pairSum_comm (S Q : Finset ℤ) (a b : ℤ → ℂ) : pairSum S Q a b = pairSum S Q b a := by
  unfold pairSum
  rw [sum_comm]
  apply sum_congr rfl; intro g _; apply sum_congr rfl; intro h _; apply sum_congr rfl; intro q _
  rw [add_comm g h]; split_ifs <;> ring

lemma norm_ind_le (V : Finset ℕ) (h : ℤ) : ‖ind V h‖ ≤ 1 := by
  unfold ind; split_ifs <;> simp

lemma sum_norm_ind_shift_le (V : Finset ℕ) (S : Finset ℤ) (c : ℤ) :
    ∑ h ∈ S, ‖ind V (h + c)‖ ≤ V.card := by
  have e : ∑ h ∈ S, ‖ind V (h + c)‖ =
      ((S.filter (fun h => 0 ≤ h + c ∧ (h + c).toNat ∈ V)).card : ℝ) := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    apply sum_congr rfl; intro h _
    unfold ind; split_ifs <;> simp
  rw [e]
  apply Nat.cast_le.2
  apply card_le_card_of_injOn (fun h => (h + c).toNat)
  · intro h hh
    exact (mem_filter.1 hh).2.2
  · intro h hh h' hh' heq
    have h0 := (mem_filter.1 hh).2.1
    have h0' := (mem_filter.1 hh').2.1
    simp only at heq
    omega

lemma norm_boxAvg_le (V : Finset ℕ) (M L : ℕ) (hL : 0 < L) (h : ℤ) :
    ‖boxAvg V M L h‖ ≤ (1 / L) * ∑ t ∈ range L, ‖ind V (h + M * t)‖ := by
  unfold boxAvg
  rw [norm_mul]
  have h1 : ‖(1 : ℂ) / (L : ℂ)‖ = 1 / L := by rw [norm_div, norm_one]; simp
  rw [h1]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

lemma norm_boxAvg_le_one (V : Finset ℕ) (M L : ℕ) (hL : 0 < L) (h : ℤ) : ‖boxAvg V M L h‖ ≤ 1 := by
  refine le_trans (norm_boxAvg_le V M L hL h) ?_
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have : ∑ t ∈ range L, ‖ind V (h + M * t)‖ ≤ L := by
    refine le_trans (sum_le_sum (fun t _ => norm_ind_le V _)) ?_
    simp
  rw [div_mul_eq_mul_div, one_mul, div_le_one hLr]; exact this

lemma sum_sq_ind_le (V : Finset ℕ) (S : Finset ℤ) : ∑ h ∈ S, ‖ind V h‖ ^ 2 ≤ V.card := by
  have h2 := sum_norm_ind_shift_le V S 0
  simp only [add_zero] at h2
  calc ∑ h ∈ S, ‖ind V h‖ ^ 2 ≤ ∑ h ∈ S, ‖ind V h‖ :=
        sum_le_sum (fun h _ => by nlinarith [norm_ind_le V h, norm_nonneg (ind V h)])
    _ ≤ V.card := h2

lemma sum_sq_boxAvg_le (V : Finset ℕ) (S : Finset ℤ) (M L : ℕ) (hL : 0 < L) :
    ∑ h ∈ S, ‖boxAvg V M L h‖ ^ 2 ≤ V.card := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  calc ∑ h ∈ S, ‖boxAvg V M L h‖ ^ 2 ≤ ∑ h ∈ S, (1 / L) * ∑ t ∈ range L, ‖ind V (h + M * t)‖ := by
        apply sum_le_sum; intro h _
        have h1 := norm_boxAvg_le_one V M L hL h
        have h0 := norm_nonneg (boxAvg V M L h)
        have : ‖boxAvg V M L h‖ ^ 2 ≤ ‖boxAvg V M L h‖ := by nlinarith
        exact le_trans this (norm_boxAvg_le V M L hL h)
    _ = (1 / L) * ∑ t ∈ range L, ∑ h ∈ S, ‖ind V (h + M * t)‖ := by rw [← mul_sum, sum_comm]
    _ ≤ (1 / L) * ∑ _t ∈ range L, (V.card : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum (fun t _ => sum_norm_ind_shift_le V S _)) (by positivity)
    _ = V.card := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp

set_option maxHeartbeats 2000000 in
/-- **Lemma 5.3 (pair counts), finitary.** Replacing the speeds by their box average changes
the pair sums over any set `Q` of at most `2n` targets by at most `ε n²`. -/
theorem pair_replace : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, 0 < J ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ V : Finset ℕ, (∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * n) → V.card = n - 1 →
      strictMeasure n V < κ → ∀ L : ℕ, 0 < L → L * Mabs * J ≤ n → ∀ Q : Finset ℤ,
        Q.card ≤ 2 * n →
        ‖pairSum (win n Mabs L) Q (ind V) (ind V) -
          pairSum (win n Mabs L) Q (boxAvg V Mabs L) (boxAvg V Mabs L)‖ ≤ ε * n ^ 2 := by
  intro ε hε
  obtain ⟨J, hJ, κ, hκ, N, hfc⟩ := fourier_close (ε / 3) (by positivity)
  refine ⟨J, hJ, κ, hκ, N, ?_⟩
  intro n hn V hV hcard hmeas L hL hLn Q hQ
  set S := win n Mabs L
  have hM : ∀ θ : ℝ, ‖∑ h ∈ S, (ind V h - boxAvg V Mabs L h) * eC ((h : ℝ) * θ)‖ ≤ ε / 3 * n := by
    intro θ
    have e : ∑ h ∈ S, (ind V h - boxAvg V Mabs L h) * eC ((h : ℝ) * θ) =
        (∑ v ∈ V, eC ((v : ℝ) * θ)) * (1 - boxKernel Mabs L θ) := by
      simp_rw [sub_mul]
      rw [sum_sub_distrib, sum_ind_eC hV, sum_boxAvg_eC hV, mul_sub, mul_one]
    rw [e, norm_mul]
    exact hfc n hn V hV hcard hmeas L hL hLn θ
  have hVn : (V.card : ℝ) ≤ n := by rw [hcard]; exact_mod_cast Nat.sub_le n 1
  have hQn : (Q.card : ℝ) ≤ 2 * n := by exact_mod_cast hQ
  have hc1 : ∑ q ∈ Q, ‖(fun _ : ℤ => (1 : ℂ)) q‖ ^ 2 = Q.card := by simp
  have hstep1 : ‖pairSum S Q (ind V) (ind V) - pairSum S Q (boxAvg V Mabs L) (ind V)‖ ≤ ε / 2 * n ^ 2 := by
    rw [pairSum_sub_left]
    refine le_trans (pair_sum_perturb S S Q (ind V) (boxAvg V Mabs L) (ind V) _ hM) ?_
    rw [hc1]
    have := sum_sq_ind_le V S
    have hsum : ∑ g ∈ S, ‖ind V g‖ ^ 2 + Q.card ≤ 3 * n := by linarith
    calc ε / 3 * n / 2 * (∑ g ∈ S, ‖ind V g‖ ^ 2 + Q.card) ≤ ε / 3 * n / 2 * (3 * n) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ε / 2 * n ^ 2 := by ring
  have hstep2 : ‖pairSum S Q (boxAvg V Mabs L) (ind V) -
      pairSum S Q (boxAvg V Mabs L) (boxAvg V Mabs L)‖ ≤ ε / 2 * n ^ 2 := by
    rw [pairSum_comm S Q (boxAvg V Mabs L) (ind V), pairSum_sub_left]
    refine le_trans (pair_sum_perturb S S Q (ind V) (boxAvg V Mabs L) (boxAvg V Mabs L) _ hM) ?_
    rw [hc1]
    have := sum_sq_boxAvg_le V S Mabs L hL
    have hsum : ∑ g ∈ S, ‖boxAvg V Mabs L g‖ ^ 2 + Q.card ≤ 3 * n := by linarith
    calc ε / 3 * n / 2 * (∑ g ∈ S, ‖boxAvg V Mabs L g‖ ^ 2 + Q.card) ≤ ε / 3 * n / 2 * (3 * n) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ε / 2 * n ^ 2 := by ring
  calc ‖pairSum S Q (ind V) (ind V) - pairSum S Q (boxAvg V Mabs L) (boxAvg V Mabs L)‖
      = ‖(pairSum S Q (ind V) (ind V) - pairSum S Q (boxAvg V Mabs L) (ind V)) +
          (pairSum S Q (boxAvg V Mabs L) (ind V) - pairSum S Q (boxAvg V Mabs L) (boxAvg V Mabs L))‖ := by
        congr 1; ring
    _ ≤ ε / 2 * n ^ 2 + ε / 2 * n ^ 2 := le_trans (norm_add_le _ _) (add_le_add hstep1 hstep2)
    _ = ε * n ^ 2 := by ring

/-- The replacement step for a general pair of coefficient functions. -/
lemma pair_replace_core (S Q : Finset ℤ) (a a' : ℤ → ℂ) {B C : ℝ}
    (hM : ∀ θ : ℝ, ‖∑ h ∈ S, (a h - a' h) * eC ((h : ℝ) * θ)‖ ≤ B)
    (ha : ∑ h ∈ S, ‖a h‖ ^ 2 ≤ C) (ha' : ∑ h ∈ S, ‖a' h‖ ^ 2 ≤ C) :
    ‖pairSum S Q a a - pairSum S Q a' a'‖ ≤ B * (C + Q.card) := by
  have hc1 : ∑ q ∈ Q, ‖(fun _ : ℤ => (1 : ℂ)) q‖ ^ 2 = Q.card := by simp
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hM 0)
  have hstep1 : ‖pairSum S Q a a - pairSum S Q a' a‖ ≤ B / 2 * (C + Q.card) := by
    rw [pairSum_sub_left]
    refine le_trans (pair_sum_perturb S S Q a a' a _ hM) ?_
    rw [hc1]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hstep2 : ‖pairSum S Q a' a - pairSum S Q a' a'‖ ≤ B / 2 * (C + Q.card) := by
    rw [pairSum_comm S Q a' a, pairSum_sub_left]
    refine le_trans (pair_sum_perturb S S Q a a' a' _ hM) ?_
    rw [hc1]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc ‖pairSum S Q a a - pairSum S Q a' a'‖
      = ‖(pairSum S Q a a - pairSum S Q a' a) + (pairSum S Q a' a - pairSum S Q a' a')‖ := by
        congr 1; ring
    _ ≤ B / 2 * (C + Q.card) + B / 2 * (C + Q.card) :=
        le_trans (norm_add_le _ _) (add_le_add hstep1 hstep2)
    _ = B * (C + Q.card) := by ring

/-- The interval `[1, 2n]` is also Fourier-close to its box average. -/
lemma interval_close {ε : ℝ} (hε : 0 < ε) {n L J : ℕ} (hn : 1 ≤ n) (hL : 0 < L)
    (hJ : 16 / ε ^ 2 ≤ J) (hLn : L * Mabs * J ≤ n) (θ : ℝ) :
    ‖∑ v ∈ Icc 1 (2 * n), eC ((v : ℝ) * θ)‖ * ‖1 - boxKernel Mabs L θ‖ ≤ ε * n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hJ0 : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJ
  have hK2 := norm_one_sub_boxKernel_le_two Mabs L hL θ
  have hI : ‖∑ v ∈ Icc 1 (2 * n), eC ((v : ℝ) * θ)‖ ≤ 2 * n := by
    refine le_trans (norm_sum_le _ _) ?_
    simp [norm_eC]
  by_cases hd : 1 / (ε * n) ≤ dnear θ
  · have hdpos : 0 < dnear θ := lt_of_lt_of_le (by positivity) hd
    have hgeo : ‖∑ v ∈ Icc 1 (2 * n), eC ((v : ℝ) * θ)‖ ≤ 1 / (2 * dnear θ) := by
      have h := norm_sum_Ioc_eC_le (θ := -θ) (by rwa [dnear_neg]) 0 (2 * n)
      rw [dnear_neg] at h
      have e : ∑ h ∈ Ioc 0 (2 * n), eC (-((h : ℝ) * -θ)) = ∑ v ∈ Icc 1 (2 * n), eC ((v : ℝ) * θ) := by
        rw [show Ioc 0 (2 * n) = Icc 1 (2 * n) by ext x; simp; omega]
        apply sum_congr rfl; intro v _; congr 1; ring
      rwa [e] at h
    have h2 : 1 / (2 * dnear θ) ≤ ε * n / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [div_le_iff₀ (by positivity)] at hd
      linarith
    calc ‖∑ v ∈ Icc 1 (2 * n), eC ((v : ℝ) * θ)‖ * ‖1 - boxKernel Mabs L θ‖ ≤ (ε * n / 2) * 2 :=
          mul_le_mul (le_trans hgeo h2) hK2 (norm_nonneg _) (by positivity)
      _ = ε * n := by ring
  · push Not at hd
    have hKb := norm_one_sub_boxKernel_le Mabs L hL (θ := θ) (ψ := θ - round θ) (a := 0) (k := 1)
      (m₀ := round θ) le_rfl (one_dvd _) (by push_cast; ring)
    have hψ : |θ - round θ| = dnear θ := rfl
    rw [hψ] at hKb
    have hML : ((Mabs : ℕ) : ℝ) * L * J ≤ n := by
      have : Mabs * L * J ≤ n := by
        calc Mabs * L * J = L * Mabs * J := by ring
          _ ≤ n := hLn
      exact_mod_cast this
    have hsmall : 2 * Real.pi * Mabs * L * dnear θ ≤ ε / 2 := by
      have h1 : (Mabs : ℝ) * L * dnear θ ≤ 1 / (ε * J) := by
        have h0 : (0 : ℝ) ≤ (Mabs : ℝ) * L := by positivity
        have h3 : (Mabs : ℝ) * L * dnear θ ≤ (Mabs : ℝ) * L * (1 / (ε * n)) :=
          mul_le_mul_of_nonneg_left hd.le h0
        have h4 : (Mabs : ℝ) * L * (1 / (ε * n)) ≤ 1 / (ε * J) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      have h5 : 2 * Real.pi * (1 / (ε * J)) ≤ ε / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        rw [div_le_iff₀ (by positivity)] at hJ
        have := Real.pi_le_four
        nlinarith
      have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
      nlinarith
    calc ‖∑ v ∈ Icc 1 (2 * n), eC ((v : ℝ) * θ)‖ * ‖1 - boxKernel Mabs L θ‖ ≤ (2 * n) * (ε / 2) :=
          mul_le_mul hI (le_trans hKb hsmall) (norm_nonneg _) (by positivity)
      _ = ε * n := by ring

set_option maxHeartbeats 2000000 in
/-- **Lemma 5.3 for the complement** `A⁰ = 1_{[1,2n]} - A`, finitary. -/
theorem pair_replace_compl : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, 0 < J ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ V : Finset ℕ, (∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * n) → V.card = n - 1 →
      strictMeasure n V < κ → ∀ L : ℕ, 0 < L → L * Mabs * J ≤ n → ∀ Q : Finset ℤ,
        Q.card ≤ 2 * n →
        ‖pairSum (win n Mabs L) Q (ind (Icc 1 (2 * n) \ V)) (ind (Icc 1 (2 * n) \ V)) -
          pairSum (win n Mabs L) Q (boxAvg (Icc 1 (2 * n) \ V) Mabs L)
            (boxAvg (Icc 1 (2 * n) \ V) Mabs L)‖ ≤ ε * n ^ 2 := by
  intro ε hε
  obtain ⟨J₁, hJ₁, κ, hκ, N, hfc⟩ := fourier_close (ε / 8) (by positivity)
  set J : ℕ := max J₁ ⌈16 / (ε / 8) ^ 2⌉₊ with hJdef
  refine ⟨J, lt_of_lt_of_le hJ₁ (le_max_left _ _), κ, hκ, max N 1, ?_⟩
  intro n hn V hV hcard hmeas L hL hLn Q hQ
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hLn₁ : L * Mabs * J₁ ≤ n := le_trans (Nat.mul_le_mul_left _ (le_max_left _ _)) hLn
  have hJ16 : 16 / (ε / 8) ^ 2 ≤ (J : ℝ) := by
    have h1 := Nat.le_ceil (16 / (ε / 8) ^ 2)
    have h2 : ((⌈16 / (ε / 8) ^ 2⌉₊ : ℕ) : ℝ) ≤ J := by exact_mod_cast le_max_right _ _
    linarith
  set V' := Icc 1 (2 * n) \ V with hV'def
  have hVI : V ⊆ Icc 1 (2 * n) := fun v hv => mem_Icc.2 (hV v hv)
  have hV' : ∀ v ∈ V', 1 ≤ v ∧ v ≤ 2 * n := fun v hv => mem_Icc.1 (mem_sdiff.1 hv).1
  have hIc : ∀ v ∈ Icc 1 (2 * n), 1 ≤ v ∧ v ≤ 2 * n := fun v hv => mem_Icc.1 hv
  have hsplit : ∀ θ : ℝ, ∑ v ∈ V', eC ((v : ℝ) * θ) =
      ∑ v ∈ Icc 1 (2 * n), eC ((v : ℝ) * θ) - ∑ v ∈ V, eC ((v : ℝ) * θ) := by
    intro θ; rw [hV'def, ← sum_sdiff hVI]; ring
  have hM : ∀ θ : ℝ, ‖∑ h ∈ win n Mabs L, (ind V' h - boxAvg V' Mabs L h) * eC ((h : ℝ) * θ)‖ ≤
      ε / 4 * n := by
    intro θ
    have e : ∑ h ∈ win n Mabs L, (ind V' h - boxAvg V' Mabs L h) * eC ((h : ℝ) * θ) =
        (∑ v ∈ Icc 1 (2 * n), eC ((v : ℝ) * θ)) * (1 - boxKernel Mabs L θ) -
          (∑ v ∈ V, eC ((v : ℝ) * θ)) * (1 - boxKernel Mabs L θ) := by
      simp_rw [sub_mul]
      rw [sum_sub_distrib, sum_ind_eC hV', sum_boxAvg_eC hV', hsplit θ]
      ring
    rw [e]
    have h1 := interval_close (ε := ε / 8) (by positivity) hn1 hL hJ16 hLn θ
    have h2 := hfc n hnN V hV hcard hmeas L hL hLn₁ θ
    calc ‖(∑ v ∈ Icc 1 (2 * n), eC ((v : ℝ) * θ)) * (1 - boxKernel Mabs L θ) -
          (∑ v ∈ V, eC ((v : ℝ) * θ)) * (1 - boxKernel Mabs L θ)‖
        ≤ ‖∑ v ∈ Icc 1 (2 * n), eC ((v : ℝ) * θ)‖ * ‖1 - boxKernel Mabs L θ‖ +
          ‖∑ v ∈ V, eC ((v : ℝ) * θ)‖ * ‖1 - boxKernel Mabs L θ‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_sub_le _ _
      _ ≤ ε / 8 * n + ε / 8 * n := add_le_add h1 h2
      _ = ε / 4 * n := by ring
  have hV'c : (V'.card : ℝ) ≤ 2 * n := by
    have : V'.card ≤ 2 * n := by
      calc V'.card ≤ (Icc 1 (2 * n)).card := card_le_card sdiff_subset
        _ = 2 * n := by simp
    exact_mod_cast this
  have hQn : (Q.card : ℝ) ≤ 2 * n := by exact_mod_cast hQ
  have hcore := pair_replace_core (win n Mabs L) Q (ind V') (boxAvg V' Mabs L) hM
    (C := 2 * n) (le_trans (sum_sq_ind_le V' _) hV'c) (le_trans (sum_sq_boxAvg_le V' _ Mabs L hL) hV'c)
  refine le_trans hcore ?_
  have : (2 * n : ℝ) + Q.card ≤ 4 * n := by linarith
  calc ε / 4 * n * (2 * n + Q.card) ≤ ε / 4 * n * (4 * n) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = ε * n ^ 2 := by ring

end HeightTwo

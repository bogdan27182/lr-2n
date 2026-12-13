module

public import HeightTwo.Pairs

/-! Two-colour pair counts force the small-box averages to be nearly binary. -/
@[expose] public section

namespace HeightTwo
open Finset
noncomputable section

private def realIndicator (V : Finset ℕ) (h : ℤ) : ℝ := if 0 ≤ h ∧ h.toNat ∈ V then 1 else 0
private def realBox (V : Finset ℕ) (M L : ℕ) (h : ℤ) : ℝ :=
  (∑ t ∈ range L, realIndicator V (h + M * t)) / L

private lemma realIndicator_cast (V : Finset ℕ) (h : ℤ) : (realIndicator V h : ℂ) = ind V h := by
  unfold realIndicator ind
  split_ifs <;> simp

private lemma realBox_cast (V : Finset ℕ) (M L : ℕ) (h : ℤ) :
    (realBox V M L h : ℂ) = boxAvg V M L h := by
  unfold realBox boxAvg
  push_cast
  simp_rw [realIndicator_cast]
  ring

private lemma boxAvg_re_eq_realBox (V : Finset ℕ) (M L : ℕ) (h : ℤ) :
    (boxAvg V M L h).re = realBox V M L h := by rw [← realBox_cast]; rfl

private lemma realBox_bounds (V : Finset ℕ) (M L : ℕ) (hL : 0 < L) (h : ℤ) :
    0 ≤ realBox V M L h ∧ realBox V M L h ≤ 1 := by
  constructor
  · unfold realBox; apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg; intro t ht; unfold realIndicator; split_ifs <;> norm_num
  · have hb := norm_boxAvg_le_one V M L hL h
    rw [← realBox_cast, Complex.norm_real, Real.norm_eq_abs] at hb
    exact (le_abs_self _).trans hb

lemma boxAvg_re_mem_Icc (V : Finset ℕ) (M L : ℕ) (hL : 0 < L) (h : ℤ) :
    (boxAvg V M L h).re ∈ Set.Icc (0 : ℝ) 1 := by
  rw [boxAvg_re_eq_realBox]
  exact realBox_bounds V M L hL h

private lemma realBox_complement {n M L : ℕ} (V : Finset ℕ) (hL : 0 < L)
    {h : ℤ} (h1 : 1 ≤ h) (h2 : h + (M*L : ℕ) ≤ 2*(n:ℤ)) :
    realBox (Icc 1 (2*n) \ V) M L h + realBox V M L h = 1 := by
  unfold realBox
  rw [← add_div, ← sum_add_distrib]
  have z : ∀ t ∈ range L, realIndicator (Icc 1 (2*n) \ V) (h + ↑M * ↑t) +
      realIndicator V (h + ↑M * ↑t) = 1 := by
    intro t ht
    have mt : M*t ≤ M*L := Nat.mul_le_mul_left _ (mem_range.1 ht).le
    have H : 1 ≤ h+(M:ℤ)*t ∧ h+(M:ℤ)*t ≤ 2*(n:ℤ) := by
      have mt' : (M:ℤ)*t ≤ ((M*L:ℕ):ℤ) := by exact_mod_cast mt
      have hp : (0:ℤ) ≤ (M:ℤ)*t := by positivity
      omega
    have pos : 0 ≤ h+(M:ℤ)*t := by omega
    have inc : (h+(M:ℤ)*t).toNat ∈ Icc 1 (2*n) := mem_Icc.2 (by omega)
    simp only [realIndicator, pos, true_and, mem_sdiff, inc]
    split_ifs <;> norm_num
  rw [sum_congr rfl z]
  simp [Nat.ne_of_gt hL]

private def pairAt (S : Finset ℤ) (f : ℤ → ℝ) (q : ℕ) (h : ℤ) : ℝ :=
  if (q:ℤ)-h ∈ S then f h * f ((q:ℤ)-h) else 0

private lemma pairSum_re_eq_sum_pairAt (S : Finset ℤ) (Q : Finset ℕ) (f : ℤ → ℝ) :
    (pairSum S (Q.image (fun q : ℕ => (q:ℤ))) (fun h => (f h:ℂ)) (fun h => (f h:ℂ))).re =
      ∑ q ∈ Q, ∑ h ∈ S, pairAt S f q h := by
  classical
  unfold pairSum
  have changeQ (t : ℤ → ℂ) : (∑ z ∈ Q.image (fun i : ℕ => (i:ℤ)), t z) =
      ∑ i ∈ Q, t (i:ℤ) := by
    rw [sum_image]; intro a ha b hb; exact Int.ofNat.inj
  simp_rw [changeQ]
  simp only [Complex.re_sum, apply_ite Complex.re, mul_one, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.zero_re]
  calc
    _ = ∑ h ∈ S, ∑ q ∈ Q, ∑ g ∈ S, if h + g = (q:ℤ) then f h * f g else 0 := by
      apply sum_congr rfl; intro h hh; rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl; intro q hq; apply sum_congr rfl; intro h hh
      simp only [show ∀ g : ℤ, (h+g=(q:ℤ)) = ((q:ℤ)-h=g) by intro g; apply propext; omega]
      exact sum_ite_eq S ((q:ℤ)-h) (fun g => f h * f g)

/-- Sites where both the forward box and the box at the reflected label stay
inside the physical range and admit the two-indicator occupancy formula. -/
private def interiorWindow (n q M L : ℕ) : Finset ℤ :=
  Icc ((2*n-q+M*L+1:ℕ):ℤ) ((q:ℤ)-((2*n-q+M*L+1:ℕ):ℤ))

private lemma interiorWindow_subset (n q M L : ℕ) (hq : q ≤ 2*n) :
    interiorWindow n q M L ⊆ win n M L := by
  intro h hh
  simp only [interiorWindow, mem_Icc] at hh
  simp only [win, mem_Icc]
  omega

private lemma boundary_card_le (n q M L : ℕ) (hq : q ≤ 2*n) :
    ((win n M L \ interiorWindow n q M L).card : ℝ) ≤
      3 * ((2*n-q:ℕ):ℝ) + 3 * ((M*L:ℕ):ℝ) + 2 := by
  have H : (win n M L \ interiorWindow n q M L).card ≤ 3*(2*n-q)+3*(M*L)+2 := by
    rw [card_sdiff_of_subset (interiorWindow_subset n q M L hq)]
    simp only [win, interiorWindow, Int.card_Icc]
    omega
  exact_mod_cast H

private lemma sum_labels_le_sum_window {n M L : ℕ} (f : ℤ → ℝ) (hf : ∀ h, 0 ≤ f h) :
    ∑ h ∈ Icc 1 (2*n), f (h:ℤ) ≤ ∑ h ∈ win n M L, f h := by
  classical
  calc
    _ = ∑ h ∈ (Icc 1 (2*n)).image (fun h : ℕ => (h:ℤ)), f h := by
      rw [sum_image]; intro a ha b hb; exact Int.ofNat.inj
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun h _ _ => hf h)
      intro h hh
      obtain ⟨k,hk,rfl⟩ := mem_image.1 hh
      rw [mem_Icc] at hk
      simp only [win, mem_Icc]
      omega

private lemma interior_discrepancy_le (n q M L : ℕ) (V : Finset ℕ) :
    ∑ h ∈ interiorWindow n q M L, |(Nfree V q h.toNat : ℝ) - 1| ≤
      ∑ h ∈ range q, |(Nfree V q h : ℝ)-1| := by
  classical
  calc
    _ = ∑ k ∈ (interiorWindow n q M L).image Int.toNat, |(Nfree V q k : ℝ)-1| := by
      rw [sum_image]; intro a ha b hb heq
      change a ∈ interiorWindow n q M L at ha
      change b ∈ interiorWindow n q M L at hb
      simp only [interiorWindow, mem_Icc] at ha hb
      omega
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
      intro k hk
      obtain ⟨h,hh,rfl⟩ := mem_image.1 hk
      simp only [interiorWindow, mem_Icc] at hh
      rw [mem_range]; omega

private lemma pairAt_nonneg {S : Finset ℤ} {f : ℤ → ℝ} (hf : ∀ h, 0 ≤ f h)
    (q : ℕ) (h : ℤ) : 0 ≤ pairAt S f q h := by
  unfold pairAt; split_ifs; exacts [mul_nonneg (hf _) (hf _), le_rfl]

/-- At one denominator, impurity is bounded by the change in the two pair sums,
the signed occupancy error, and the number of sites lost at the boundary. -/
private theorem impurity_per_denominator {n q M L : ℕ} {V : Finset ℕ} (hL : 0<L) (hq : q≤2*n)
    (hV : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 2*n) :
    (∑ h ∈ Icc 1 (2*n), min (realBox V M L (h:ℤ)) (1-realBox V M L (h:ℤ))) +
      ((∑ h ∈ win n M L, pairAt (win n M L) (realIndicator V) q h) +
       (∑ h ∈ win n M L, pairAt (win n M L) (realIndicator (Icc 1 (2*n) \ V)) q h)) ≤
      ((∑ h ∈ win n M L, pairAt (win n M L) (realBox V M L) q h) +
       (∑ h ∈ win n M L, pairAt (win n M L) (realBox (Icc 1 (2*n) \ V) M L) q h)) +
      (∑ h ∈ range q, |(Nfree V q h : ℝ)-1|) +
      (9*((2*n-q:ℕ):ℝ)+9*((M*L:ℕ):ℝ)+6) := by
  classical
  let W := win n M L
  let C := interiorWindow n q M L
  let H := Icc 1 (2*n) \ V
  let A := realBox V M L
  let B := realBox H M L
  let m := fun h : ℤ => min (A h) (1-A h)
  let e := fun h : ℤ => |(Nfree V q h.toNat : ℝ)-1|
  have hm (h : ℤ) : 0 ≤ m h := le_min (realBox_bounds V M L hL h).1 (by
    have := (realBox_bounds V M L hL h).2; dsimp [A]; linarith)
  have hc : C ⊆ W := interiorWindow_subset n q M L hq
  have per (h : ℤ) (hh : h ∈ W) :
      m h + (pairAt W (realIndicator V) q h + pairAt W (realIndicator H) q h) ≤
      (pairAt W A q h + pairAt W B q h) + (if h∈C then e h else 3) := by
    by_cases hC : h ∈ C
    · rw [ite_eq_left hC]
      have hB := mem_Icc.1 (show h∈interiorWindow n q M L from hC)
      change ((2*n-q+M*L+1:ℕ):ℤ) ≤ h ∧ h ≤ (q:ℤ)-((2*n-q+M*L+1:ℕ):ℤ) at hB
      have hh1 : 1 ≤ h := by omega
      have hg1 : 1 ≤ (q:ℤ)-h := by omega
      have hgW : (q:ℤ)-h ∈ W := by
        change (q:ℤ)-h ∈ win n M L; simp only [win, mem_Icc]; omega
      simp only [pairAt, hgW, ite_true]
      have hAh := realBox_complement (n:=n) V hL (M:=M) hh1 (by omega)
      have hAg := realBox_complement (n:=n) V hL (M:=M) hg1 (by omega)
      -- The weights at the reflected site add to one, so their weighted average
      -- of the two colours at h is at least the smaller colour density.
      have hsm : m h ≤ A h * A ((q:ℤ)-h) + B h * B ((q:ℤ)-h) := by
        change B h + A h = 1 at hAh
        change B ((q:ℤ)-h) + A ((q:ℤ)-h) = 1 at hAg
        have h1 : m h ≤ A h := min_le_left _ _
        have h2 : m h ≤ B h := (min_le_right _ _).trans_eq (by linarith)
        have eq : m h = m h*A ((q:ℤ)-h)+m h*B ((q:ℤ)-h) := by
          rw [← mul_add]; rw [add_comm, hAg, mul_one]
        calc m h = _ := eq
             _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h1 (realBox_bounds V M L hL _).1)
               (mul_le_mul_of_nonneg_right h2 (realBox_bounds H M L hL _).1)
      have hn := nfree_eq_indicators_of_interior hV hq (h:=h.toNat) (by omega) (by omega)
      have eh : (q-h.toNat:ℕ) = ((q:ℤ)-h).toNat := by omega
      have hi : h.toNat ∈ Icc 1 (2*n) := mem_Icc.2 (by omega)
      have gi : ((q:ℤ)-h).toNat ∈ Icc 1 (2*n) := mem_Icc.2 (by omega)
      have hraw : realIndicator V h * realIndicator V ((q:ℤ)-h) + realIndicator H h * realIndicator H ((q:ℤ)-h) = e h := by
        dsimp only [e]
        rw [hn, eh]
        simp only [realIndicator, H, mem_sdiff, hi, gi, true_and,
          show 0≤h by omega, show 0≤(q:ℤ)-h by omega]
        split_ifs <;> norm_num
      rw [hraw]; linarith
    · rw [ite_eq_right hC]
      have ht (U : Finset ℕ) : pairAt W (realIndicator U) q h ≤ 1 := by
        unfold pairAt realIndicator; split_ifs <;> norm_num
      have ha := pairAt_nonneg (S:=W) (fun u => (realBox_bounds V M L hL u).1) q h
      have hb := pairAt_nonneg (S:=W) (fun u => (realBox_bounds H M L hL u).1) q h
      have hm1 : m h ≤ 1 := (min_le_left _ _).trans (realBox_bounds V M L hL h).2
      change 0 ≤ pairAt W A q h at ha
      change 0 ≤ pairAt W B q h at hb
      linarith [ht V, ht H]
  have sumper := sum_le_sum per
  simp only [sum_add_distrib] at sumper
  have es : (∑ h ∈ W, if h∈C then e h else 3) =
      (∑ h ∈ C, e h) + 3*((W\C).card:ℝ) := by
    rw [← sum_sdiff hc]
    have h1 : (∑ h ∈ W\C, if h∈C then e h else 3) = 3*((W\C).card:ℝ) := by
      have z := sum_congr (s₁:=W\C) rfl (g:=fun _ => (3:ℝ))
        (fun h hh => ite_eq_right (mem_sdiff.1 hh).2 : ∀ h ∈ W\C, (if h∈C then e h else 3) = 3)
      rw [z]; simp [mul_comm]
    have h2 : (∑ h ∈ C, if h∈C then e h else 3) = ∑ h ∈ C, e h :=
      sum_congr rfl (fun h hh => ite_eq_left hh)
    rw [h1,h2,add_comm]
  rw [es] at sumper
  have c1 := interior_discrepancy_le n q M L V
  have c2 := boundary_card_le n q M L hq
  have c3 := sum_labels_le_sum_window (n:=n) (M:=M) (L:=L) m hm
  change (∑ h ∈ C,e h) ≤ _ at c1
  change ((W\C).card:ℝ) ≤ _ at c2
  change (∑ h ∈ Icc 1 (2*n), m (h:ℤ)) + _ ≤ _
  dsimp only [W,A,B,H,C] at sumper c2 c1
  linarith

private lemma real_pair_gap_le {S : Finset ℤ} {Q : Finset ℕ} (f b : ℤ → ℝ) {a : ℝ}
    (h : ‖pairSum S (Q.image (fun i : ℕ => (i:ℤ))) (fun x => (f x:ℂ)) (fun x => (f x:ℂ)) -
      pairSum S (Q.image (fun i : ℕ => (i:ℤ))) (fun x => (b x:ℂ)) (fun x => (b x:ℂ))‖ ≤ a) :
    (∑ q ∈ Q, ∑ x ∈ S, pairAt S b q x) - (∑ q ∈ Q, ∑ x ∈ S, pairAt S f q x) ≤ a := by
  rw [← pairSum_re_eq_sum_pairAt, ← pairSum_re_eq_sum_pairAt, ← Complex.sub_re]
  exact (Complex.re_le_norm _).trans ((norm_sub_rev _ _).le.trans h)

set_option maxHeartbeats 3000000 in
/-- Nearly all the mass of every sufficiently short residue-box average
lies near zero or one, uniformly under small physical strict measure. -/
theorem box_purity : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, 0 < J ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ V : Finset ℕ, (∀ v ∈ V, 1 ≤ v ∧ v ≤ 2*n) → V.card = n-1 →
      strictMeasure n V < κ → ∀ L : ℕ, 0 < L → L*Mabs*J ≤ n →
      (∑ h ∈ Icc 1 (2*n), min (boxAvg V Mabs L (h:ℤ)).re
        (1 - (boxAvg V Mabs L (h:ℤ)).re)) ≤ ε * n := by
  classical
  intro ε hε
  let τ : ℝ := min (1/100) (ε*etaFree/1000)
  have ht0 : 0<τ := lt_min (by norm_num) (by have := etaFree_pos; positivity)
  have ht : τ≤1/100 := min_le_left _ _
  have htE : τ≤ε*etaFree/1000 := min_le_right _ _
  have he0 := etaFree_pos
  have he1 := etaFree_le_one
  obtain ⟨P₀,Pspec⟩ := etaFree_spec τ ht0 ht
  let P := max (max P₀ 3) ⌈1000/(ε*etaFree)⌉₊
  have hP₀ : P₀≤P := (le_max_left _ _).trans (le_max_left _ _)
  have hP₃ : 3≤P := (le_max_right _ _).trans (le_max_left _ _)
  have hP0 : (0:ℝ)<P := by exact_mod_cast (show 0<P by omega)
  have hPε : 1000/(ε*etaFree) ≤ (P:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈1000/(ε*etaFree)⌉₊≤P from le_max_right _ _))
  have p8 : 8/(P:ℝ) ≤ ε*etaFree/100 := by
    rw [div_le_iff₀ (by positivity)] at hPε
    rw [div_le_iff₀ hP0]; nlinarith
  let t : ℝ := rho P * (47*τ/16)
  have t0 : 0<t := by dsimp [t]; have := rho_pos P; positivity
  let c : ℝ := etaFree*t
  have c0 : 0<c := mul_pos he0 t0
  let δ : ℝ := ε*c/100
  have hd : 0<δ := by dsimp [δ]; positivity
  obtain ⟨κ₀,k₀,N₀,h₀⟩ := Pspec P hP₀
  obtain ⟨κ₁,k₁,N₁,h₁⟩ := reflection_L1 ht0 ht hP₃ hd
  obtain ⟨J₂,j₂,κ₂,k₂,N₂,h₂⟩ := pair_replace δ hd
  obtain ⟨J₃,j₃,κ₃,k₃,N₃,h₃⟩ := pair_replace_compl δ hd
  let R := ⌈100/ε⌉₊
  let J := max (max J₂ J₃) R
  let N := max (max (max N₀ N₁) (max N₂ N₃)) (max R 1)
  have JR : R ≤ J := le_max_right _ _
  have j2 : J₂ ≤ J := (le_max_left _ _).trans (le_max_left _ _)
  have j3 : J₃ ≤ J := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨J, j₂.trans_le j2, min (min κ₀ κ₁) (min κ₂ κ₃),
    lt_min (lt_min k₀ k₁) (lt_min k₂ k₃), N, ?_⟩
  intro n hn V hV hvcard hD L hL hLJ
  have n0 : N₀ ≤ n := by dsimp [N] at hn; omega
  have n1 : N₁ ≤ n := by dsimp [N] at hn; omega
  have n2 : N₂ ≤ n := by dsimp [N] at hn; omega
  have n3 : N₃ ≤ n := by dsimp [N] at hn; omega
  have nR : R ≤ n := by dsimp [N] at hn; omega
  have npos : 1 ≤ n := by dsimp [N] at hn; omega
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  simp only [lt_min_iff] at hD
  let Q := FreeQ τ P n V
  have qsize : c*n ≤ (Q.card:ℝ) := by
    have hh := h₀ n n0 V hV hvcard hD.1.1
    have hs := card_le_card (miss_subset_freeQ (P:=P) ht npos hV)
    calc c*n = etaFree * rho P * (47*τ/16) * n := by dsimp [c,t]; ring
         _ ≤ _ := hh.trans (by exact_mod_cast hs)
  have qpos : (0:ℝ)<Q.card := (mul_pos c0 hnR).trans_le qsize
  have qband (q : ℕ) (hq : q∈Q) : q≤2*n ∧ ((2*n-q:ℕ):ℝ) ≤ 3*τ*n := by
    obtain ⟨hm,_,_⟩ := mem_filter.1 (show q∈FreeQ τ P n V from hq)
    obtain ⟨_,hlo,hhi⟩ := mem_filter.1 hm
    have uq : q≤2*n := by
      have : (q:ℝ) ≤ 2*n := by nlinarith [mul_nonneg ht0.le hnR.le]
      exact_mod_cast this
    refine ⟨uq, ?_⟩; rw [Nat.cast_sub uq]; push_cast; nlinarith
  have Qcap : Q.card≤2*n := by
    have hs : Q⊆Icc 1 (2*n) := by
      intro q hq
      obtain ⟨hm,_,_⟩ := mem_filter.1 (show q∈FreeQ τ P n V from hq)
      obtain ⟨_,hlo,hhi⟩ := mem_filter.1 hm
      have pos : (0:ℝ)<q := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) hnR.le]
      exact mem_Icc.2 ⟨by exact_mod_cast (show 0<q by exact_mod_cast pos), (qband _ hq).1⟩
    simpa using card_le_card hs
  have IQcap : (Q.image (fun i : ℕ => (i:ℤ))).card ≤ 2*n := card_image_le.trans Qcap
  have pairV := h₂ n n2 V hV hvcard hD.2.1 L hL
    ((Nat.mul_le_mul_left _ j2).trans hLJ) _ IQcap
  have pairH := h₃ n n3 V hV hvcard hD.2.2 L hL
    ((Nat.mul_le_mul_left _ j3).trans hLJ) _ IQcap
  have idF (U : Finset ℕ) : ind U = fun h => (realIndicator U h : ℂ) := funext (fun h => (realIndicator_cast U h).symm)
  have boxF (U : Finset ℕ) : boxAvg U Mabs L = fun h => (realBox U Mabs L h : ℂ) :=
    funext (fun h => (realBox_cast U Mabs L h).symm)
  simp only [idF,boxF] at pairV pairH
  let W := win n Mabs L
  let H := Icc 1 (2*n) \ V
  have aV := real_pair_gap_le (S:=W) (Q:=Q) (realIndicator V) (realBox V Mabs L) pairV
  have aH := real_pair_gap_le (S:=W) (Q:=Q) (realIndicator H) (realBox H Mabs L) pairH
  have r1 := h₁ n n1 V hV hvcard hD.1.2
  change (∑ q ∈ Q, ∑ h ∈ range q, |(Nfree V q h:ℝ)-1|) ≤ _ at r1
  have coeff : (3*τ+8/(P:ℝ))*t ≤ ε*c/50 := by
    dsimp [c]
    have := mul_le_mul_of_nonneg_right (show 3*τ+8/(P:ℝ)≤ε*etaFree/50 by linarith) t0.le
    linarith
  have coeff2 := mul_le_mul_of_nonneg_right coeff (sq_nonneg (n:ℝ))
  have rbound : (∑ q ∈ Q, ∑ h ∈ range q, |(Nfree V q h:ℝ)-1|) ≤
      (ε*c/50 + 3*δ)*n^2 := by
    dsimp only [t] at coeff2
    nlinarith only [r1, coeff2]
  have rR : 100/ε ≤ (R:ℝ) := Nat.le_ceil _
  have bigN : 100 ≤ ε*n := by
    have : 100/ε ≤ (n:ℝ) := rR.trans (by exact_mod_cast nR)
    rw [div_le_iff₀ hε] at this; linarith
  have bigJ : 100 ≤ ε*J := by
    have : 100/ε ≤ (J:ℝ) := rR.trans (by exact_mod_cast JR)
    rw [div_le_iff₀ hε] at this; linarith
  have boxsmall : 100*((Mabs*L:ℕ):ℝ) ≤ ε*n := by
    have hn' : ((Mabs*L:ℕ):ℝ)*J ≤ (n:ℝ) := by
      exact_mod_cast (show Mabs*L*J≤n by simpa [Nat.mul_comm L Mabs] using hLJ)
    have H₁ := mul_le_mul_of_nonneg_left bigJ (show (0:ℝ)≤(Mabs*L:ℕ) by positivity)
    have H₂ := mul_le_mul_of_nonneg_left hn' hε.le
    nlinarith only [H₁,H₂]
  let d : ℝ := ∑ h ∈ Icc 1 (2*n), min (realBox V Mabs L (h:ℤ)) (1-realBox V Mabs L (h:ℤ))
  have each (q : ℕ) (hq : q∈Q) :
      d + ((∑ h ∈ W, pairAt W (realIndicator V) q h) + (∑ h ∈ W,pairAt W (realIndicator H) q h)) ≤
      ((∑ h ∈ W,pairAt W (realBox V Mabs L) q h) + (∑ h ∈ W,pairAt W (realBox H Mabs L) q h)) +
      (∑ h ∈ range q, |(Nfree V q h:ℝ)-1|) + ε*n/2 := by
    refine (impurity_per_denominator hL (qband q hq).1 hV).trans (add_le_add_right ?_ _)
    have b := (qband q hq).2
    have et := mul_le_mul_of_nonneg_right htE hnR.le
    have e1 := mul_le_mul_of_nonneg_left he1 (mul_nonneg hε.le hnR.le)
    nlinarith only [b,et,e1,boxsmall,bigN]
  have total := sum_le_sum each
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at total
  have scale := mul_le_mul_of_nonneg_right qsize (mul_nonneg hε.le hnR.le)
  have fit : (ε*c/50+5*δ)*(n:ℝ)^2 ≤ (Q.card:ℝ)*(ε*n/2) := by
    dsimp [δ]; nlinarith only [scale, mul_nonneg (mul_nonneg hε.le c0.le) (sq_nonneg (n:ℝ))]
  have final : (Q.card:ℝ)*d ≤ (Q.card:ℝ)*(ε*n) := by
    linarith only [total,aV,aH,rbound,fit]
  simp_rw [boxAvg_re_eq_realBox]
  exact (mul_le_mul_iff_right₀ qpos).mp final

end
end HeightTwo

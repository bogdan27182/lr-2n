module

public import HeightTwo.Basic

/-!
# The replacement theorem (Theorem 1.3, Section 8 of the paper)

Each lemma below corresponds to a step of the proof in Section 8 of the
paper. The matching is reformulated without a choice
function: an extra is *offered* to at most one hole, `S` is the set of holes
that receive no offer and `E0` the set of extras that make no offer. Then
`|E0| ≤ |S|`, and a blocking extra either lies in `E0` or is offered to a
child hole, each child receiving at most two offers.
-/

@[expose] public section

namespace HeightTwo

open Finset

/-- Holes: template labels `d ∈ [1, n-1]` with `g d ∉ V`. -/
def holes (g n : ℕ) (V : Finset ℕ) : Finset ℕ :=
  (Icc 1 (n - 1)).filter (fun d => g * d ∉ V)

/-- Extras: elements of `V` outside the template. -/
def extras (g n : ℕ) (V : Finset ℕ) : Finset ℕ := V \ template g n

/-- The hole to which a speed is offered, if any. In template units
`w = v / g`, a speed with `w ∈ (n, 2n)` is offered to `w / 2` and a speed
with `w ∈ (2n, 7n/3]` to `w / 3`, provided these are holes. -/
def offer (g n : ℕ) (V : Finset ℕ) (v : ℕ) : Option ℕ :=
  if g ∣ v ∧ n < v / g ∧ v / g < 2 * n ∧ 2 ∣ v / g ∧ v / g / 2 ∈ holes g n V then
    some (v / g / 2)
  else if g ∣ v ∧ 2 * n < v / g ∧ 3 * (v / g) ≤ 7 * n ∧ 3 ∣ v / g ∧
      v / g / 3 ∈ holes g n V then
    some (v / g / 3)
  else none

/-- Holes that receive no offer. -/
def unoffered (g n : ℕ) (V : Finset ℕ) : Finset ℕ :=
  (holes g n V).filter (fun d => ∀ v ∈ extras g n V, offer g n V v ≠ some d)

/-- Extras that make no offer. -/
def silent (g n : ℕ) (V : Finset ℕ) : Finset ℕ :=
  (extras g n V).filter (fun v => offer g n V v = none)

/-- `f(d) = d / φ(d)`. -/
noncomputable def fphi (d : ℕ) : ℝ := (d : ℝ) / (Nat.totient d : ℝ)

/-- The admissible `x` for a hole `d` (formula (8.1) of the paper):
`n + D/20 < x < n + D/10`, `gcd(x, 6d) = 1`, and `x ≡ -d (mod 4)` if `d` is
odd, where `D = n - d`. -/
def xset (n d : ℕ) : Finset ℕ :=
  (range (3 * n)).filter (fun x =>
    20 * n + (n - d) < 20 * x ∧ 10 * x < 10 * n + (n - d) ∧
    Nat.Coprime x (6 * d) ∧ (d % 2 = 1 → (x + d) % 4 = 0))

/-- The list (8.2) of integral speeds, in template units, that can block the
grid attached to `(d, x)`, apart from the hole `d` itself. -/
def blockList (d x : ℕ) : Finset ℕ :=
  {x, 2 * x, x + d, 2 * x + d, 2 * x + 2 * d}

/-- Children of a hole `d`: holes offered an extra that lies, in template
units, in the block list of some admissible `x`. -/
def children (g n : ℕ) (V : Finset ℕ) (d : ℕ) : Finset ℕ :=
  (holes g n V).filter (fun h => ∃ x ∈ xset n d, ∃ v ∈ extras g n V,
    offer g n V v = some h ∧ g ∣ v ∧ v / g ∈ blockList d x)

/-- What an offer says. -/
lemma offer_some {g n : ℕ} {V : Finset ℕ} {v h : ℕ} (H : offer g n V v = some h) :
    g ∣ v ∧ ((n < v / g ∧ v / g < 2 * n ∧ v / g = 2 * h) ∨
      (2 * n < v / g ∧ 3 * (v / g) ≤ 7 * n ∧ v / g = 3 * h)) ∧ h ∈ holes g n V := by
  unfold offer at H
  split_ifs at H with h1 h2
  · obtain ⟨hg, h1a, h1b, h1c, h1d⟩ := h1
    simp only [Option.some.injEq] at H
    subst H
    refine ⟨hg, Or.inl ⟨h1a, h1b, ?_⟩, h1d⟩
    omega
  · obtain ⟨hg, h2a, h2b, h2c, h2d⟩ := h2
    simp only [Option.some.injEq] at H
    subst H
    refine ⟨hg, Or.inr ⟨h2a, h2b, ?_⟩, h2d⟩
    omega

/-! ## Counting holes and extras -/

lemma card_holes_eq_card_extras {g n : ℕ} (hg : g = 1 ∨ g = 2) {V : Finset ℕ}
    (hV : V.card = n - 1) : (holes g n V).card = (extras g n V).card := by
  have hg0 : g ≠ 0 := by omega
  have hinj : Function.Injective (fun d : ℕ => g * d) := mul_right_injective₀ hg0
  have hT : (template g n).card = n - 1 := by
    rw [template, card_image_of_injective _ hinj, Nat.card_Icc]; omega
  have himg : (holes g n V).image (fun d => g * d) = template g n \ V := by
    ext v
    simp only [holes, template, mem_image, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨d, ⟨hd, hdV⟩, rfl⟩
      exact ⟨⟨d, hd, rfl⟩, hdV⟩
    · rintro ⟨⟨d, hd, rfl⟩, hdV⟩
      exact ⟨d, ⟨hd, hdV⟩, rfl⟩
  have h1 : (holes g n V).card = (template g n \ V).card := by
    rw [← himg, card_image_of_injective _ hinj]
  have h2 := card_sdiff_add_card_inter (template g n) V
  have h3 := card_sdiff_add_card_inter V (template g n)
  rw [inter_comm] at h3
  simp only [extras]
  omega

lemma card_silent_le {g n : ℕ} (hg : g = 1 ∨ g = 2) {V : Finset ℕ}
    (hV : V.card = n - 1) : (silent g n V).card ≤ (unoffered g n V).card := by
  set O := (holes g n V).filter (fun d => ¬ ∀ v ∈ extras g n V, offer g n V v ≠ some d)
  set OE := (extras g n V).filter (fun v => ¬ offer g n V v = none)
  have hholes : (unoffered g n V).card + O.card = (holes g n V).card :=
    card_filter_add_card_filter_not _
  have hextras : (silent g n V).card + OE.card = (extras g n V).card :=
    card_filter_add_card_filter_not _
  have hsurj : O.card ≤ OE.card := by
    apply card_le_card_of_surjOn (fun v => (offer g n V v).getD 0)
    intro d hd
    obtain ⟨-, hd⟩ := mem_filter.1 hd
    push Not at hd
    obtain ⟨v, hv, hvd⟩ := hd
    refine ⟨v, mem_filter.2 ⟨hv, by simp [hvd]⟩, by simp [hvd]⟩
  have := card_holes_eq_card_extras hg hV
  omega

lemma card_extras_le_unoffered {g n : ℕ} {V : Finset ℕ} :
    (unoffered g n V).card ≤ (holes g n V).card :=
  card_filter_le _ _

/-! ## Lonely times, holes close to `n`, and children of a hole -/

/-- If no hole is unoffered, `1/(gn)` is a lonely time. -/
lemma lonely_of_unoffered_empty {g n : ℕ} (hg : g = 1 ∨ g = 2) (hn : 3 ≤ n)
    {V : Finset ℕ} (hV : V.card = n - 1) (_hpos : ∀ v ∈ V, 0 < v ∧ 3 * v ≤ 7 * n)
    (hS : unoffered g n V = ∅) :
    IsLonelyTime n V (1 / ((g : ℝ) * n)) := by
  have hsil : silent g n V = ∅ := by
    have := card_silent_le hg hV
    rw [hS, card_empty] at this
    exact card_eq_zero.1 (by omega)
  have hg0 : (g : ℝ) ≠ 0 := by rcases hg with rfl | rfl <;> norm_num
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  intro v hv
  -- write `v = g * w` with `w` not divisible by `n`
  have key : ∃ w : ℕ, v = g * w ∧ ¬ n ∣ w := by
    by_cases hT : v ∈ template g n
    · obtain ⟨d, hd, rfl⟩ := mem_image.1 hT
      rw [mem_Icc] at hd
      refine ⟨d, rfl, fun ⟨k, hk⟩ => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · omega
      · have : n ≤ n * k := Nat.le_mul_of_pos_right n hk0
        omega
    · have hE : v ∈ extras g n V := mem_sdiff.2 ⟨hv, hT⟩
      have hnone : offer g n V v ≠ none := by
        intro h0
        have : v ∈ silent g n V := mem_filter.2 ⟨hE, h0⟩
        rw [hsil] at this; simp at this
      obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 hnone
      obtain ⟨hgv, hcase, -⟩ := offer_some hh
      refine ⟨v / g, (Nat.mul_div_cancel' hgv).symm, fun ⟨k, hk⟩ => ?_⟩
      rcases hcase with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
      · rw [hk] at h1 h2
        have : 1 < k := by
          by_contra hk1; push Not at hk1; interval_cases k <;> omega
        have : n * 2 ≤ n * k := Nat.mul_le_mul_left n this
        omega
      · rw [hk] at h1 h2
        have : 2 < k := by
          by_contra hk1; push Not at hk1; interval_cases k <;> omega
        have : n * 3 ≤ n * k := Nat.mul_le_mul_left n this
        omega
  obtain ⟨w, rfl, hw⟩ := key
  have hw' : ¬ (n : ℤ) ∣ (w : ℤ) := by exact_mod_cast hw
  have hval : ((g * w : ℕ) : ℝ) * (1 / ((g : ℝ) * n)) = (w : ℝ) / n := by
    push_cast; field_simp
  rw [hval]
  have := dnear_div_ge (w : ℝ) hnr 1 (fun j => by
    have := one_le_abs_sub_of_not_dvd hw' j
    exact_mod_cast this)
  simpa using this

lemma offer_double {g n : ℕ} (hg : g = 1 ∨ g = 2) {V : Finset ℕ} {d : ℕ}
    (hd : d ∈ holes g n V) (h1 : n < 2 * d) (h2 : 2 * d < 2 * n) :
    offer g n V (g * (2 * d)) = some d := by
  have hg0 : 0 < g := by omega
  have hdiv : g * (2 * d) / g = 2 * d := Nat.mul_div_cancel_left _ hg0
  have hd2 : 2 * d / 2 = d := by omega
  unfold offer
  rw [ite_eq_left ⟨dvd_mul_right _ _, by rw [hdiv]; exact h1, by rw [hdiv]; exact h2,
    by rw [hdiv]; exact dvd_mul_right _ _, by rw [hdiv, hd2]; exact hd⟩, hdiv, hd2]

/-- Distance bound at a rational time `m / q`, packaged for lonely times. -/
lemma dnear_ge_inv_of_far {n : ℕ} (_hn : 0 < n) {m q : ℕ} (hq : 0 < q) (hqn : q ≤ n)
    (h : ∀ j : ℤ, (1 : ℝ) ≤ |(m : ℝ) - j * q|) : (1 : ℝ) / n ≤ dnear ((m : ℝ) / q) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 := dnear_div_ge (m : ℝ) hqr 1 h
  have h2 : (1 : ℝ) / n ≤ 1 / q :=
    one_div_le_one_div_of_le hqr (by exact_mod_cast hqn)
  linarith

lemma large_hole_g1 {n : ℕ} (hn : 3 ≤ n) {V : Finset ℕ}
    (hpos : ∀ v ∈ V, 0 < v ∧ 3 * v ≤ 7 * n)
    {d : ℕ} (hd : d ∈ unoffered 1 n V) (hd' : 4 * n < 5 * d) :
    IsLonelyTime n V (1 / d) := by
  obtain ⟨hdH, hdoff⟩ := mem_filter.1 hd
  have hdH' := hdH
  simp only [holes, mem_filter, mem_Icc, one_mul] at hdH'
  obtain ⟨⟨hd1, hdn⟩, hgdV⟩ := hdH'
  intro v hv
  have hndvd : ¬ d ∣ v := by
    rintro ⟨k, rfl⟩
    have hv0 := (hpos _ hv).1
    have hv7 := (hpos _ hv).2
    rcases k with _ | _ | _ | k
    · simp at hv0
    · exact hgdV (by simpa using hv)
    · have hT : d * 2 ∉ template 1 n := by
        simp only [template, mem_image, mem_Icc, one_mul, not_exists, not_and]
        intro x hx1 hx2; omega
      have hE : d * 2 ∈ extras 1 n V := mem_sdiff.2 ⟨by simpa using hv, hT⟩
      have := offer_double (Or.inl rfl) hdH (by omega) (by omega)
      exact hdoff _ hE (by simpa [mul_comm] using this)
    · have : d * 3 ≤ d * (k + 1 + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  have hval : (v : ℝ) * (1 / d) = (v : ℝ) / d := by ring
  rw [hval]
  exact dnear_ge_inv_of_far (by omega) (by omega) (by omega) (fun j =>
    one_le_abs_sub_of_not_dvd (w := (v : ℤ)) (n := d) (by exact_mod_cast hndvd) j)

lemma odd_subset_silent {n : ℕ} {V : Finset ℕ} :
    V.filter (fun v => v % 2 = 1) ⊆ silent 2 n V := by
  intro v hv
  obtain ⟨hvV, hodd⟩ := mem_filter.1 hv
  have hT : v ∉ template 2 n := by
    simp only [template, mem_image, not_exists, not_and]
    intro x _ hx; omega
  refine mem_filter.2 ⟨mem_sdiff.2 ⟨hvV, hT⟩, ?_⟩
  unfold offer
  have : ¬ (2 ∣ v) := by omega
  simp [this]

/-- For fixed `v`, at most two residues `a < m` satisfy `a v ≡ ±1 (mod m)`. -/
lemma card_pm_one_le {m v : ℕ} (U : Finset ℕ) (hU : U ⊆ range m) :
    (U.filter (fun a => ((a * v : ℕ) : ZMod m) = 1 ∨ ((a * v : ℕ) : ZMod m) = -1)).card
      ≤ 2 := by
  have key : ∀ e : ZMod m, (U.filter (fun a => ((a * v : ℕ) : ZMod m) = e)).card ≤ 1 →
      True := fun _ _ => trivial
  have hone : ∀ e : ZMod m, (e = 1 ∨ e = -1) →
      (U.filter (fun a => ((a * v : ℕ) : ZMod m) = e)).card ≤ 1 := by
    intro e he
    rw [card_le_one]
    intro a ha a' ha'
    obtain ⟨haU, hae⟩ := mem_filter.1 ha
    obtain ⟨haU', hae'⟩ := mem_filter.1 ha'
    push_cast at hae hae'
    have heq : (a : ZMod m) = (a' : ZMod m) := by
      rcases he with rfl | rfl
      · calc (a : ZMod m) = a * ((a' : ZMod m) * v) := by rw [hae']; ring
          _ = a' * ((a : ZMod m) * v) := by ring
          _ = a' := by rw [hae]; ring
      · calc (a : ZMod m) = -(a * ((a' : ZMod m) * v)) := by rw [hae']; ring
          _ = -(a' * ((a : ZMod m) * v)) := by ring
          _ = a' := by rw [hae]; ring
    rw [ZMod.natCast_eq_natCast_iff'] at heq
    have h1 := mem_range.1 (hU haU)
    have h2 := mem_range.1 (hU haU')
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq
  calc _ ≤ (U.filter (fun a => ((a * v : ℕ) : ZMod m) = 1) ∪
          U.filter (fun a => ((a * v : ℕ) : ZMod m) = -1)).card := by
        apply card_le_card
        intro a ha
        obtain ⟨haU, h⟩ := mem_filter.1 ha
        rcases h with h | h
        · exact mem_union_left _ (mem_filter.2 ⟨haU, h⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨haU, h⟩)
    _ ≤ _ := card_union_le _ _
    _ ≤ 1 + 1 := add_le_add (hone 1 (Or.inl rfl)) (hone (-1) (Or.inr rfl))

lemma large_hole_g2 {n : ℕ} (hn : 3 ≤ n) {V : Finset ℕ}
    (hpos : ∀ v ∈ V, 0 < v ∧ 3 * v ≤ 7 * n)
    {d : ℕ} (hd : d ∈ unoffered 2 n V) (hd' : 4 * n < 5 * d)
    (htot : 2 * (silent 2 n V).card < Nat.totient d) :
    ∃ t : ℝ, IsLonelyTime n V t := by
  obtain ⟨hdH, -⟩ := mem_filter.1 hd
  have hdH' := hdH
  simp only [holes, mem_filter, mem_Icc] at hdH'
  obtain ⟨⟨hd1, hdn⟩, hgdV⟩ := hdH'
  set m := 2 * d with hm
  have hm0 : 0 < m := by omega
  set U := (range m).filter (fun a => m.Coprime a) with hU
  have hUcard : U.card = Nat.totient m := rfl
  have hphi : Nat.totient d ≤ Nat.totient m :=
    Nat.le_of_dvd (Nat.totient_pos.2 hm0) (Nat.totient_dvd_of_dvd ⟨2, by ring⟩)
  set O := V.filter (fun v => v % 2 = 1) with hO
  set Bad := O.biUnion (fun v =>
    U.filter (fun a => ((a * v : ℕ) : ZMod m) = 1 ∨ ((a * v : ℕ) : ZMod m) = -1)) with hBad
  have hBadcard : Bad.card ≤ 2 * O.card := by
    calc Bad.card ≤ ∑ v ∈ O, (U.filter (fun a => ((a * v : ℕ) : ZMod m) = 1 ∨
          ((a * v : ℕ) : ZMod m) = -1)).card := card_biUnion_le
      _ ≤ ∑ _v ∈ O, 2 := sum_le_sum (fun v _ => card_pm_one_le U (filter_subset _ _))
      _ = 2 * O.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hOcard : O.card ≤ (silent 2 n V).card := card_le_card odd_subset_silent
  obtain ⟨a, haU, haBad⟩ := exists_mem_notMem_of_card_lt_card
    (s := Bad) (t := U) (by omega)
  obtain ⟨-, hcop⟩ := mem_filter.1 haU
  have hcop' : Nat.Coprime a m := hcop.symm
  have hcopd : Nat.Coprime a d := Nat.Coprime.coprime_dvd_right ⟨2, by ring⟩ hcop'
  have hcop2 : Nat.Coprime a 2 := Nat.Coprime.coprime_dvd_right ⟨d, by ring⟩ hcop'
  have haodd : a % 2 = 1 := Nat.odd_iff.1 (Nat.coprime_two_right.1 hcop2)
  refine ⟨(a : ℝ) / m, fun v hv => ?_⟩
  have hv0 := (hpos v hv).1
  have hv7 := (hpos v hv).2
  have hval : (v : ℝ) * ((a : ℝ) / m) = ((a * v : ℕ) : ℝ) / m := by push_cast; ring
  rcases Nat.mod_two_eq_zero_or_one v with hev | hodd
  · -- even speed `v = 2 w`
    obtain ⟨w, rfl⟩ : 2 ∣ v := Nat.dvd_of_mod_eq_zero hev
    have hndvd : ¬ d ∣ w := by
      rintro ⟨k, rfl⟩
      rcases k with _ | _ | k
      · simp at hv0
      · exact hgdV (by simpa using hv)
      · have : d * 2 ≤ d * (k + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
    have hndvd' : ¬ d ∣ a * w := fun h => hndvd (hcopd.symm.dvd_of_dvd_mul_left h)
    have hval2 : (((2 * w : ℕ) : ℝ)) * ((a : ℝ) / m) = ((a * w : ℕ) : ℝ) / d := by
      rw [hm]; push_cast; field_simp
    rw [hval2]
    exact dnear_ge_inv_of_far (by omega) (by omega) (by omega) (fun j =>
      one_le_abs_sub_of_not_dvd (w := ((a * w : ℕ) : ℤ)) (n := d)
        (by exact_mod_cast hndvd') j)
  · -- odd speed
    have hvO : v ∈ O := mem_filter.2 ⟨hv, hodd⟩
    have hnot : ¬ (((a * v : ℕ) : ZMod m) = 1 ∨ ((a * v : ℕ) : ZMod m) = -1) := by
      intro h
      exact haBad (mem_biUnion.2 ⟨v, hvO, mem_filter.2 ⟨haU, h⟩⟩)
    have hfar : ∀ j : ℤ, (2 : ℝ) ≤ |((a * v : ℕ) : ℝ) - j * m| := by
      intro j
      by_contra hlt
      push Not at hlt
      set k : ℤ := ((a * v : ℕ) : ℤ) - j * m with hk
      have hk' : |(k : ℝ)| < 2 := by rw [hk]; push_cast at hlt ⊢; exact hlt
      have hk2 : |k| < 2 := by exact_mod_cast hk'
      have hkcases : k = -1 ∨ k = 0 ∨ k = 1 := by
        rw [abs_lt] at hk2; omega
      have hcast : ((a * v : ℕ) : ZMod m) = (k : ZMod m) := by
        have : ((a * v : ℕ) : ℤ) = k + j * m := by rw [hk]; ring
        have h2 := congrArg (fun z : ℤ => (z : ZMod m)) this
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
          mul_zero, add_zero] at h2
        exact_mod_cast h2
      rcases hkcases with h | h | h
      · exact hnot (Or.inr (by rw [hcast, h]; simp))
      · have hz : ((a * v : ℕ) : ZMod m) = 0 := by rw [hcast, h]; simp
        have hmv : m ∣ a * v := (ZMod.natCast_eq_zero_iff (a * v) m).1 hz
        have h2 : 2 ∣ a * v := dvd_trans ⟨d, by ring⟩ hmv
        have : (a * v) % 2 = 1 := by rw [Nat.mul_mod, haodd, hodd]
        omega
      · exact hnot (Or.inl (by rw [hcast, h]; simp))
    rw [hval]
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
    have h1 := dnear_div_ge ((a * v : ℕ) : ℝ) hmr 2 hfar
    have h2 : (1 : ℝ) / n ≤ 2 / m := by
      rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < n)) hmr, hm]
      push_cast
      have : (d : ℝ) ≤ n := by exact_mod_cast (by omega : d ≤ n)
      linarith
    linarith

/-- Unoffered holes close to `n` (Section 8, "Holes close to n"). For `g = 1`
they give a lonely time. For `g = 2` they give one unless `φ(d) ≤ 2 |E0|`. -/
lemma lonely_of_large_hole {g n : ℕ} (hg : g = 1 ∨ g = 2) (hn : 3 ≤ n)
    {V : Finset ℕ} (hpos : ∀ v ∈ V, 0 < v ∧ 3 * v ≤ 7 * n)
    {d : ℕ} (hd : d ∈ unoffered g n V) (hd' : 4 * n < 5 * d)
    (htot : g = 1 ∨ 2 * (silent g n V).card < Nat.totient d) :
    ∃ t : ℝ, IsLonelyTime n V t := by
  rcases hg with rfl | rfl
  · exact ⟨_, large_hole_g1 hn hpos hd hd'⟩
  · exact large_hole_g2 hn hpos hd hd' (htot.resolve_left (by norm_num))


/-- Arithmetic facts about admissible `x`. -/
lemma xset_facts {n d x : ℕ} (hx : x ∈ xset n d) :
    20 * n + (n - d) < 20 * x ∧ 10 * x < 10 * n + (n - d) ∧ x % 2 = 1 ∧ x % 3 ≠ 0 ∧
      (d % 2 = 1 → (x + d) % 4 = 0) := by
  simp only [xset, mem_filter, mem_range] at hx
  obtain ⟨-, h1, h2, hc, h4⟩ := hx
  have h2' : Nat.Coprime x 2 := Nat.Coprime.coprime_dvd_right ⟨3 * d, by ring⟩ hc
  have h3' : Nat.Coprime x 3 := Nat.Coprime.coprime_dvd_right ⟨2 * d, by ring⟩ hc
  refine ⟨h1, h2, ?_, ?_, h4⟩
  · have := Nat.coprime_two_right.1 h2'  -- `Odd x`
    exact Nat.odd_iff.1 this
  · intro h0
    have : 3 ∣ x := Nat.dvd_of_mod_eq_zero h0
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm h3') this
    omega

lemma mem_children {g n : ℕ} {V : Finset ℕ} {d h : ℕ} (hh : h ∈ children g n V d) :
    ∃ x ∈ xset n d, ∃ w, (w = x ∨ w = 2 * x ∨ w = x + d ∨ w = 2 * x + d ∨
      w = 2 * x + 2 * d) ∧ ((n < w ∧ w < 2 * n ∧ w = 2 * h) ∨
      (2 * n < w ∧ 3 * w ≤ 7 * n ∧ w = 3 * h)) := by
  obtain ⟨-, x, hx, v, -, hoff, -, hbl⟩ := mem_filter.1 hh
  obtain ⟨-, hcase, -⟩ := offer_some hoff
  refine ⟨x, hx, v / g, ?_, hcase⟩
  simpa [blockList] using hbl

/-- Structure of children (Section 8). -/
lemma children_gt_half {g n : ℕ} {V : Finset ℕ} {d h : ℕ}
    (hh : h ∈ children g n V d) : n < 2 * h := by
  obtain ⟨x, -, w, -, hc⟩ := mem_children hh
  omega

lemma children_empty_of_even {g n : ℕ} {V : Finset ℕ} {d : ℕ}
    (hd : n < 2 * d) (hev : d % 2 = 0) : children g n V d = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro h hh
  obtain ⟨x, hx, w, hw, hc⟩ := mem_children hh
  obtain ⟨h1, h2, hodd, h3, -⟩ := xset_facts hx
  omega

lemma children_even_of_odd {g n : ℕ} {V : Finset ℕ} {d h : ℕ}
    (hd : n < 2 * d) (hodd : d % 2 = 1) (hh : h ∈ children g n V d) :
    h % 2 = 0 := by
  obtain ⟨x, hx, w, hw, hc⟩ := mem_children hh
  obtain ⟨h1, h2, hxodd, h3, h4⟩ := xset_facts hx
  have h4' := h4 hodd
  omega

lemma children_deficit {g n : ℕ} {V : Finset ℕ} {d h : ℕ}
    (hh : h ∈ children g n V d) :
    9 * (n - d) ≤ 20 * (n - h) ∨ 2 * n ≤ 9 * (n - h) := by
  obtain ⟨x, hx, w, hw, hc⟩ := mem_children hh
  obtain ⟨h1, h2, hxodd, h3, h4⟩ := xset_facts hx
  omega

end HeightTwo

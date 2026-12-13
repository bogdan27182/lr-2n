module

public import HeightTwo.Replacement

/-!
# The grid attached to a hole (Section 8): classification of blockers
-/

@[expose] public section

namespace HeightTwo

open Finset
open scoped Classical

/-- Bounds on `q = 2x + d` for admissible `x`. -/
lemma q_bounds {n d x : ℕ} (hx : x ∈ xset n d) (hd1 : 1 ≤ d) (_hdn : d ≤ n - 1) :
    2 * n < 2 * x + d ∧ 2 * x + d < 3 * n ∧ n < x ∧ 10 * x < 11 * n := by
  obtain ⟨h1, h2, -, -, -⟩ := xset_facts hx
  omega

/-- From `dnear (m / q) < 1 / n` with `q < 3n`, the integer `m` is within `2`
of a multiple of `q`. -/
lemma near_multiple {m : ℤ} {q n : ℕ} (hq : 0 < q) (hqn : q < 3 * n)
    (h : dnear ((m : ℝ) / q) < 1 / n) : ∃ j r : ℤ, m = r + j * q ∧ -2 ≤ r ∧ r ≤ 2 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h' : dnear ((m : ℝ) / q) < ((q : ℝ) / n) / q := by
    have : ((q : ℝ) / n) / q = 1 / n := by field_simp
    rw [this]; exact h
  obtain ⟨j, hj⟩ := exists_near_of_dnear_lt (m : ℝ) hqr _ h'
  have h3 : (q : ℝ) / n < 3 := by
    rw [div_lt_iff₀ hnr]; exact_mod_cast hqn
  have habs : |((m - j * q : ℤ) : ℝ)| < 3 := by push_cast; linarith
  have habs' : |m - j * q| < 3 := by exact_mod_cast habs
  rw [abs_lt] at habs'
  exact ⟨j, m - j * q, by ring, by omega, by omega⟩

/-- Variant of `near_multiple` with a general constant `c`. -/
lemma near_multiple' {m : ℤ} {q n c : ℕ} (hq : 0 < q) (hqn : q < c * n)
    (h : dnear ((m : ℝ) / q) < 1 / n) : ∃ j r : ℤ, m = r + j * q ∧ |r| < c := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hnr : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at hqn
    · exact_mod_cast h0
  have h' : dnear ((m : ℝ) / q) < ((q : ℝ) / n) / q := by
    have : ((q : ℝ) / n) / q = 1 / n := by field_simp
    rw [this]; exact h
  obtain ⟨j, hj⟩ := exists_near_of_dnear_lt (m : ℝ) hqr _ h'
  have h3 : (q : ℝ) / n < c := by
    rw [div_lt_iff₀ hnr]; exact_mod_cast hqn
  have habs : |((m - j * q : ℤ) : ℝ)| < c := by push_cast; linarith
  have habs' : |m - j * q| < c := by exact_mod_cast habs
  exact ⟨j, m - j * q, by ring, habs'⟩

/-- An integral blocker of the grid `(d, x)` lies in the block list, or is
the hole `d` itself (formula (8.2)). -/
lemma int_blocker {n d x w a ℓ g : ℕ} (hx : x ∈ xset n d) (hd1 : 1 ≤ d)
    (hdn : d ≤ n - 1) (hw1 : 1 ≤ w) (hw7 : 3 * w ≤ 7 * n)
    (hax : a * x = 1 + ℓ * (g * (2 * x + d)))
    (hb : dnear ((((w * a : ℕ) : ℤ) : ℝ) / ((2 * x + d : ℕ) : ℝ)) < 1 / n) :
    w ∈ blockList d x ∨ w = d := by
  obtain ⟨hq1, hq2, hxn, hx11⟩ := q_bounds hx hd1 hdn
  obtain ⟨j, r, hm, hr⟩ := near_multiple' (c := 3) (by omega) hq2 hb
  rw [abs_lt] at hr
  have hax' : (a : ℤ) * x = 1 + ℓ * (g * (2 * x + d)) := by exact_mod_cast hax
  push_cast at hm
  have hw_eq : (w : ℤ) = r * x + (2 * x + d) * (j * x - w * ℓ * g) := by
    linear_combination (x : ℤ) * hm - (w : ℤ) * hax'
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = j * x - w * ℓ * g := ⟨_, rfl⟩
  rw [← hk] at hw_eq
  clear hk hm hax'
  simp only [blockList, mem_insert, mem_singleton]
  obtain ⟨hr1, hr2⟩ := hr
  have hr1' : -3 < r := by exact_mod_cast hr1
  have hr2' : r < 3 := by exact_mod_cast hr2
  have hx0 : (0 : ℤ) ≤ 2 * x + d := by positivity
  have hxnZ : (n : ℤ) < x := by exact_mod_cast hxn
  have hw7Z : 3 * (w : ℤ) ≤ 7 * n := by exact_mod_cast hw7
  have hw1Z : (1 : ℤ) ≤ w := by exact_mod_cast hw1
  have hdZ : (1 : ℤ) ≤ d := by exact_mod_cast hd1
  interval_cases r <;>
  · have hk1 : k ≤ 2 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_left (show (3 : ℤ) ≤ k by omega) hx0
      nlinarith
    have hk2 : -2 ≤ k := by
      by_contra hc
      have := mul_le_mul_of_nonneg_left (show k ≤ -3 by omega) hx0
      nlinarith
    interval_cases k <;> omega

/-- An odd blocker (template step `2`) has the form `(4k+e)x + 2kd` with
`|k| ≤ 1` and `e ∈ {±1, ±3, ±5}`. -/
lemma odd_blocker {n d x v a ℓ : ℕ} (hx : x ∈ xset n d) (hd1 : 1 ≤ d)
    (hdn : d ≤ n - 1) (hv1 : 1 ≤ v) (hv7 : 3 * v ≤ 7 * n) (hvodd : v % 2 = 1)
    (haodd : a % 2 = 1) (hax : a * x = 1 + ℓ * (2 * (2 * x + d)))
    (hb : dnear ((((v * a : ℕ) : ℤ) : ℝ) / ((2 * (2 * x + d) : ℕ) : ℝ)) < 1 / n) :
    ∃ k e : ℤ, -1 ≤ k ∧ k ≤ 1 ∧ -5 ≤ e ∧ e ≤ 5 ∧ e % 2 = 1 ∧
      (v : ℤ) = (4 * k + e) * x + 2 * k * d := by
  obtain ⟨hq1, hq2, hxn, hx11⟩ := q_bounds hx hd1 hdn
  obtain ⟨j, r, hm, hr⟩ := near_multiple' (c := 6) (by omega) (by omega) hb
  rw [abs_lt] at hr
  obtain ⟨hr1, hr2⟩ := hr
  have hr1' : -6 < r := by exact_mod_cast hr1
  have hr2' : r < 6 := by exact_mod_cast hr2
  have hax' : (a : ℤ) * x = 1 + ℓ * (2 * (2 * x + d)) := by exact_mod_cast hax
  push_cast at hm
  -- `r` is odd
  have hva : ((v * a : ℕ) : ℤ) % 2 = 1 := by
    have : (v * a) % 2 = 1 := by rw [Nat.mul_mod, hvodd, haodd]
    exact_mod_cast this
  push_cast at hva
  have hrodd : r % 2 = 1 := by
    have : (v : ℤ) * a = r + 2 * (j * (2 * x + d)) := by rw [hm]; ring
    omega
  have hv_eq : (v : ℤ) = r * x + 2 * (2 * x + d) * (j * x - v * ℓ) := by
    linear_combination (x : ℤ) * hm - (v : ℤ) * hax'
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = j * x - v * ℓ := ⟨_, rfl⟩
  rw [← hk] at hv_eq
  clear hk hm hax'
  have hx0 : (0 : ℤ) ≤ 2 * x + d := by positivity
  have hxnZ : (n : ℤ) < x := by exact_mod_cast hxn
  have hv7Z : 3 * (v : ℤ) ≤ 7 * n := by exact_mod_cast hv7
  have hv1Z : (1 : ℤ) ≤ v := by exact_mod_cast hv1
  have hdZ : (1 : ℤ) ≤ d := by exact_mod_cast hd1
  have hrx1 : -5 * (x : ℤ) ≤ r * x := by
    have := mul_le_mul_of_nonneg_right (show (-5 : ℤ) ≤ r by omega) (Nat.cast_nonneg x)
    linarith
  have hrx2 : r * (x : ℤ) ≤ 5 * x := by
    have := mul_le_mul_of_nonneg_right (show r ≤ (5 : ℤ) by omega) (Nat.cast_nonneg x)
    linarith
  have hk1 : k ≤ 1 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ k by omega) hx0
    nlinarith
  have hk2 : -1 ≤ k := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (show k ≤ -2 by omega) hx0
    nlinarith
  exact ⟨k, r, hk2, hk1, by omega, by omega, hrodd, by rw [hv_eq]; ring⟩

/-- The blocking relation established by `int_blocker` and `odd_blocker`. -/
def Blocks (g d x v : ℕ) : Prop :=
  (g ∣ v ∧ v / g ∈ blockList d x) ∨
  (g = 2 ∧ v % 2 = 1 ∧ ∃ k e : ℤ, -1 ≤ k ∧ k ≤ 1 ∧ -5 ≤ e ∧ e ≤ 5 ∧ e % 2 = 1 ∧
    (v : ℤ) = (4 * k + e) * x + 2 * k * d)

/-- A fixed integral value `w` lies in at most five block lists. -/
lemma card_int_mult (n d w : ℕ) :
    ((xset n d).filter (fun x => w ∈ blockList d x)).card ≤ 5 := by
  calc _ ≤ ([w, w / 2, w - d, (w - d) / 2, (w - 2 * d) / 2].toFinset).card := by
        apply card_le_card
        intro x hx
        obtain ⟨-, hx⟩ := mem_filter.1 hx
        simp only [blockList, mem_insert, mem_singleton] at hx
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
        omega
    _ ≤ 5 := List.toFinset_card_le _

/-- A fixed odd value `v` has at most eighteen representations. -/
lemma card_odd_mult (n d v : ℕ) :
    ((xset n d).filter (fun x : ℕ => ∃ k e : ℤ, -1 ≤ k ∧ k ≤ 1 ∧ -5 ≤ e ∧ e ≤ 5 ∧
      e % 2 = 1 ∧ (v : ℤ) = (4 * k + e) * (x : ℤ) + 2 * k * d)).card ≤ 18 := by
  set P : Finset (ℤ × ℤ) := Icc (-1 : ℤ) 1 ×ˢ (Icc (-5 : ℤ) 5).filter (fun e => e % 2 = 1)
  have hP : P.card = 18 := by decide
  calc _ ≤ (P.image (fun p : ℤ × ℤ => (((v : ℤ) - 2 * p.1 * d) / (4 * p.1 + p.2)).toNat)).card := by
        apply card_le_card
        intro x hx
        obtain ⟨-, k, e, hk1, hk2, he1, he2, he, hv⟩ := mem_filter.1 hx
        refine mem_image.2 ⟨(k, e), ?_, ?_⟩
        · simp only [P, mem_product, mem_Icc, mem_filter]
          exact ⟨⟨hk1, hk2⟩, ⟨he1, he2⟩, he⟩
        · have hne : 4 * k + e ≠ 0 := by omega
          have : (v : ℤ) - 2 * k * d = (4 * k + e) * x := by rw [hv]; ring
          simp only
          rw [this, Int.mul_ediv_cancel_left _ hne, Int.toNat_natCast]
    _ ≤ P.card := card_image_le
    _ = 18 := hP

lemma card_blocks_le {g : ℕ} (hg : g = 1 ∨ g = 2) (n d v : ℕ) :
    ((xset n d).filter (fun x => Blocks g d x v)).card ≤ 18 := by
  by_cases hodd : g = 2 ∧ v % 2 = 1
  · calc _ ≤ ((xset n d).filter (fun x : ℕ => ∃ k e : ℤ, -1 ≤ k ∧ k ≤ 1 ∧ -5 ≤ e ∧ e ≤ 5 ∧
          e % 2 = 1 ∧ (v : ℤ) = (4 * k + e) * (x : ℤ) + 2 * k * d)).card := by
          apply card_le_card
          intro x hx
          obtain ⟨hxs, hb⟩ := mem_filter.1 hx
          refine mem_filter.2 ⟨hxs, ?_⟩
          rcases hb with ⟨hdv, -⟩ | ⟨-, -, h⟩
          · obtain ⟨rfl, hv⟩ := hodd; omega
          · exact h
      _ ≤ 18 := card_odd_mult n d v
  · calc _ ≤ ((xset n d).filter (fun x => v / g ∈ blockList d x)).card := by
          apply card_le_card
          intro x hx
          obtain ⟨hxs, hb⟩ := mem_filter.1 hx
          refine mem_filter.2 ⟨hxs, ?_⟩
          rcases hb with ⟨-, h⟩ | ⟨h1, h2, -⟩
          · exact h
          · exact absurd ⟨h1, h2⟩ hodd
      _ ≤ 5 := card_int_mult n d (v / g)
      _ ≤ 18 := by norm_num

/-- The inverse of `x` modulo `g (2x + d)`. -/
lemma exists_inverse {g n d x : ℕ} (hg : g = 1 ∨ g = 2) (hx : x ∈ xset n d)
    (hd1 : 1 ≤ d) (hdn : d ≤ n - 1) :
    ∃ a ℓ : ℕ, a * x = 1 + ℓ * (g * (2 * x + d)) := by
  obtain ⟨hq1, hq2, hxn, hx11⟩ := q_bounds hx hd1 hdn
  obtain ⟨-, -, hxodd, -, -⟩ := xset_facts hx
  have hcop6 : Nat.Coprime x (6 * d) := by
    simp only [xset, mem_filter] at hx; exact hx.2.2.2.1
  have hcopd : Nat.Coprime x d := Nat.Coprime.coprime_dvd_right ⟨6, by ring⟩ hcop6
  have hcopq : Nat.Coprime x (2 * x + d) := by
    rw [show 2 * x + d = d + 2 * x by ring, Nat.coprime_add_mul_right_right]; exact hcopd
  have hcopg : Nat.Coprime x g := by
    rcases hg with rfl | rfl
    · exact Nat.coprime_one_right _
    · exact Nat.coprime_two_right.2 (Nat.odd_iff.2 hxodd)
  have hcop : Nat.Coprime x (g * (2 * x + d)) := Nat.Coprime.mul_right hcopg hcopq
  have hgq : 1 < g * (2 * x + d) := by rcases hg with rfl | rfl <;> omega
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hgq
  refine ⟨a, x * a / (g * (2 * x + d)), ?_⟩
  have := Nat.div_add_mod (x * a) (g * (2 * x + d))
  rw [ha] at this
  linarith [mul_comm a x, mul_comm (g * (2 * x + d)) (x * a / (g * (2 * x + d)))]

/-- Every admissible `x` has a blocking extra, if there is no lonely time. -/
lemma blocker_exists {g n : ℕ} (hg : g = 1 ∨ g = 2) (hn : 3 ≤ n) {V : Finset ℕ}
    (hpos : ∀ v ∈ V, 0 < v ∧ 3 * v ≤ 7 * n) (hno : ∀ t : ℝ, ¬ IsLonelyTime n V t)
    {d : ℕ} (hd : d ∈ holes g n V) {x : ℕ} (hx : x ∈ xset n d) :
    ∃ v ∈ extras g n V, Blocks g d x v := by
  have hd' := hd
  simp only [holes, mem_filter, mem_Icc] at hd'
  obtain ⟨⟨hd1, hdn⟩, hgdV⟩ := hd'
  obtain ⟨hq1, hq2, hxn, hx11⟩ := q_bounds hx hd1 hdn
  obtain ⟨a, ℓ, hax⟩ := exists_inverse hg hx hd1 hdn
  have hg0 : 0 < g := by omega
  have hnl := hno ((a : ℝ) / ((g : ℝ) * (2 * x + d : ℕ)))
  unfold IsLonelyTime at hnl
  push Not at hnl
  obtain ⟨v, hv, hlt⟩ := hnl
  have hv0 := (hpos v hv).1
  have hv7 := (hpos v hv).2
  have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
  have hqr : ((2 * x + d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * x + d ≠ 0)
  by_cases hgv : g ∣ v
  · obtain ⟨w, rfl⟩ := hgv
    have hw1 : 1 ≤ w := Nat.pos_of_ne_zero (by rintro rfl; simp at hv0)
    have hw7 : 3 * w ≤ 7 * n := by rcases hg with rfl | rfl <;> omega
    have hb : dnear ((((w * a : ℕ) : ℤ) : ℝ) / ((2 * x + d : ℕ) : ℝ)) < 1 / n := by
      have : ((g * w : ℕ) : ℝ) * ((a : ℝ) / ((g : ℝ) * (2 * x + d : ℕ))) =
          (((w * a : ℕ) : ℤ) : ℝ) / ((2 * x + d : ℕ) : ℝ) := by
        push_cast; field_simp
      rw [← this]; exact hlt
    rcases int_blocker hx hd1 hdn hw1 hw7 hax hb with hbl | hwd
    · have hwn : n ≤ w := by
        simp only [blockList, mem_insert, mem_singleton] at hbl; omega
      have hT : g * w ∉ template g n := by
        intro hmem
        obtain ⟨d', hd', heq⟩ := mem_image.1 hmem
        rw [mem_Icc] at hd'
        have := Nat.eq_of_mul_eq_mul_left hg0 heq
        omega
      refine ⟨g * w, mem_sdiff.2 ⟨hv, hT⟩, Or.inl ⟨dvd_mul_right _ _, ?_⟩⟩
      rwa [Nat.mul_div_cancel_left _ hg0]
    · exact absurd (hwd ▸ hv) hgdV
  · have hg2 : g = 2 := by
      rcases hg with rfl | rfl
      · exact absurd (one_dvd v) hgv
      · rfl
    subst hg2
    have hvodd : v % 2 = 1 := by omega
    have haodd : a % 2 = 1 := by
      have hax2 : a * x = 1 + 2 * (ℓ * (2 * x + d)) := by rw [hax]; ring
      have : (a * x) % 2 = 1 := by omega
      rcases Nat.mod_two_eq_zero_or_one a with h | h
      · rw [Nat.mul_mod, h] at this; simp at this
      · exact h
    have hb : dnear ((((v * a : ℕ) : ℤ) : ℝ) / ((2 * (2 * x + d) : ℕ) : ℝ)) < 1 / n := by
      have : (v : ℝ) * ((a : ℝ) / ((2 : ℕ) * (2 * x + d : ℕ) : ℝ)) =
          (((v * a : ℕ) : ℤ) : ℝ) / ((2 * (2 * x + d) : ℕ) : ℝ) := by
        push_cast; field_simp
      rw [← this]; exact hlt
    obtain ⟨k, e, h1, h2, h3, h4, h5, h6⟩ :=
      odd_blocker hx hd1 hdn (by omega) hv7 hvodd haodd hax hb
    have hT : v ∉ template 2 n := by
      simp only [template, mem_image, not_exists, not_and]
      intro x' _ hx'; omega
    exact ⟨v, mem_sdiff.2 ⟨hv, hT⟩, Or.inr ⟨rfl, hvodd, k, e, h1, h2, h3, h4, h5, h6⟩⟩

/-- The blocking count for one hole: if there is no lonely time, every
admissible `x` is blocked by a silent extra or by an extra offered to a
child, and each speed blocks at most `18` values of `x`. -/
lemma card_xset_le {g n : ℕ} (hg : g = 1 ∨ g = 2) (hn : 3 ≤ n)
    {V : Finset ℕ} (_hV : V.card = n - 1) (hpos : ∀ v ∈ V, 0 < v ∧ 3 * v ≤ 7 * n)
    (hno : ∀ t : ℝ, ¬ IsLonelyTime n V t)
    {d : ℕ} (hd : d ∈ holes g n V) :
    (xset n d).card ≤ 18 * ((silent g n V).card + 2 * (children g n V d).card) := by
  have hex : ∀ x ∈ xset n d, ∃ v, v ∈ extras g n V ∧ Blocks g d x v := fun x hx => by
    obtain ⟨v, hv, hb⟩ := blocker_exists hg hn hpos hno hd hx
    exact ⟨v, hv, hb⟩
  choose! β hβE hβB using hex
  set OC := (extras g n V).filter
    (fun v => ∃ h ∈ children g n V d, offer g n V v = some h) with hOC
  set T := silent g n V ∪ OC with hT
  have hmaps : ∀ x ∈ xset n d, β x ∈ T := by
    intro x hx
    rcases hβB x hx with ⟨hgv, hbl⟩ | ⟨hg2, hodd, -⟩
    · cases hoff : offer g n V (β x) with
      | none => exact mem_union_left _ (mem_filter.2 ⟨hβE x hx, hoff⟩)
      | some h =>
        refine mem_union_right _ (mem_filter.2 ⟨hβE x hx, h, ?_, hoff⟩)
        exact mem_filter.2 ⟨(offer_some hoff).2.2, x, hx, β x, hβE x hx, hoff, hgv, hbl⟩
    · subst hg2
      exact mem_union_left _ (odd_subset_silent
        (mem_filter.2 ⟨(mem_sdiff.1 (hβE x hx)).1, hodd⟩))
  have hfib_le : ∀ v ∈ T, ((xset n d).filter (fun x => β x = v)).card ≤ 18 := by
    intro v _
    calc _ ≤ ((xset n d).filter (fun x => Blocks g d x v)).card := by
          apply card_le_card
          intro x hx
          obtain ⟨hxs, rfl⟩ := mem_filter.1 hx
          exact mem_filter.2 ⟨hxs, hβB x hxs⟩
      _ ≤ 18 := card_blocks_le hg n d v
  have hOCcard : OC.card ≤ 2 * (children g n V d).card := by
    calc OC.card ≤ ((children g n V d).biUnion
          (fun h => ({g * (2 * h), g * (3 * h)} : Finset ℕ))).card := by
          apply card_le_card
          intro v hv
          obtain ⟨-, h, hh, hoff⟩ := mem_filter.1 hv
          obtain ⟨hgv, hcase, -⟩ := offer_some hoff
          refine mem_biUnion.2 ⟨h, hh, ?_⟩
          have hvg : v = g * (v / g) := (Nat.mul_div_cancel' hgv).symm
          simp only [mem_insert, mem_singleton]
          rcases hcase with ⟨-, -, h2⟩ | ⟨-, -, h3⟩
          · left; rw [hvg, h2]
          · right; rw [hvg, h3]
      _ ≤ ∑ h ∈ children g n V d, ({g * (2 * h), g * (3 * h)} : Finset ℕ).card :=
          card_biUnion_le
      _ ≤ ∑ _h ∈ children g n V d, 2 := sum_le_sum (fun h _ => card_le_two)
      _ = 2 * (children g n V d).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hTcard : T.card ≤ (silent g n V).card + 2 * (children g n V d).card := by
    calc T.card ≤ (silent g n V).card + OC.card := card_union_le _ _
      _ ≤ _ := by omega
  calc (xset n d).card = ∑ v ∈ T, ((xset n d).filter (fun x => β x = v)).card :=
        card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _v ∈ T, 18 := sum_le_sum hfib_le
    _ = 18 * T.card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hTcard

end HeightTwo

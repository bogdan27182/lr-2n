module

public import Mathlib

/-! # Identifying the cumulative profile from reflected interval inequalities -/

@[expose] public section

namespace HeightTwo

open Filter Topology Finset

/-- A continuous function with nonpositive centered second differences at arbitrarily
small scales lies above every chord. A strictly concave quadratic turns a violated
chord into an impossible interior minimum. -/
private lemma cutoff_chord (f : ℝ → ℝ) (hf : Continuous f)
    (hmid : ∀ z, 0 < z → z < 2 → ∀ ε > (0 : ℝ), ∃ s, 0 < s ∧ s < ε ∧
      f (z - s) + f (z + s) ≤ 2 * f z)
    {a v b : ℝ} (ha : 0 ≤ a) (hav : a < v) (hvb : v < b) (hb : b ≤ 2) :
    (b-v)*f a + (v-a)*f b ≤ (b-a)*f v := by
  by_contra! h
  let E := ((b-v)*f a + (v-a)*f b - (b-a)*f v) / (2*(v-a)*(b-v))
  have he : 0 < E := div_pos (by linarith) (by positivity)
  have heq : E * (2*(v-a)*(b-v)) = (b-v)*f a + (v-a)*f b - (b-a)*f v :=
    div_mul_cancel₀ _ (by positivity)
  let F := fun w => (b-a)*f w - (b-w)*f a - (w-a)*f b + E*(w-a)*(b-w)
  have hFa : F a = 0 := by dsimp [F]; ring
  have hFb : F b = 0 := by dsimp [F]; ring
  have hFv : F v < 0 := by dsimp [F]; nlinarith only [h, heq]
  obtain ⟨z, hz, hm⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.2 (hav.trans hvb).le) (f := F) (by dsimp [F]; fun_prop)
  have hzv : F z ≤ F v := hm ⟨hav.le, hvb.le⟩
  have haz : a < z := lt_of_le_of_ne hz.1 (by rintro rfl; linarith)
  have hzb : z < b := lt_of_le_of_ne hz.2 (by rintro rfl; linarith)
  obtain ⟨s, hs, hsz, hfs⟩ := hmid z (by linarith) (by linarith)
    (min (z-a) (b-z)) (lt_min (by linarith) (by linarith))
  obtain ⟨hs₁, hs₂⟩ := lt_min_iff.mp hsz
  have hminus : F z ≤ F (z-s) := hm ⟨by linarith, by linarith⟩
  have hplus : F z ≤ F (z+s) := hm ⟨by linarith, by linarith⟩
  have hdiff := mul_le_mul_of_nonneg_left hfs (show 0 ≤ b-a by linarith)
  have hpos : 0 < E*s^2 := by positivity
  dsimp only [F] at hminus hplus
  nlinarith only [hminus,hplus,hdiff,hpos]

/-- The reflected empty-interval bounds and local purity identify every cumulative
function with a single cutoff and determine the reflected cutoff height. -/
theorem identify_cutoff {m : ℕ} [NeZero m] (b : ZMod m) (C : ZMod m → ℝ → ℝ)
    (τ Λ : ℕ → ℝ) (hmono : ∀ r, Monotone (C r)) (hlip : ∀ r, LipschitzWith 1 (C r))
    (hzero : ∀ r, C r 0 = 0) (hflat : ∀ r x, 2 ≤ x → C r x = C r 2)
    (hmass : ∑ r, C r 2 = (m : ℝ)) (hpos : ∀ i, 0 < τ i)
    (hτ : Tendsto τ atTop (𝓝 0))
    (hΛ : ∀ i, 2-3*τ i ≤ Λ i ∧ Λ i ≤ 2-τ i/16)
    (hpair : ∀ i r x y, 3*τ i < x → x < y → y < 2-7*τ i →
      y-x ≤ C r y-C r x+C (b-r) (Λ i-x)-C (b-r) (Λ i-y))
    (hpure : ∀ r a b' δ, 0<a → a<b' → b'<2 → 0<δ →
      ¬ (∀ x y, a≤x → x<y → y≤b' → δ*(y-x) ≤ C r y-C r x ∧
        C r y-C r x ≤ (1-δ)*(y-x))) :
    (∀ r x, 0≤x → C r x = min x (C r 2)) ∧ (∀ r, C r 2 + C (b-r) 2 = 2) := by
  classical
  have hc : ∀ r, Continuous (C r) := fun r => (hlip r).continuous
  have hL : Tendsto Λ atTop (𝓝 2) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun i => 2-3*τ i)
      (h := fun _ => 2)
    · simpa using (tendsto_const_nhds (x := (2:ℝ))).sub
        ((tendsto_const_nhds (x := (3:ℝ))).mul hτ)
    · exact tendsto_const_nhds
    · exact fun i => (hΛ i).1
    · intro i; linarith [(hΛ i).2, hpos i]
  have hlim : ∀ r x y, 0≤x → x≤y → y≤2 →
      y-x ≤ C r y - C r x + C (b-r) (2-x) - C (b-r) (2-y) := by
    intro r x y hx hxy hy
    obtain he | he := hxy.eq_or_lt
    · subst y; simp
    let X := fun i => x+4*τ i
    let Y := fun i => y-8*τ i
    have hX : Tendsto X atTop (𝓝 x) := by
      simpa [X] using (tendsto_const_nhds (x := x)).add
        ((tendsto_const_nhds (x := (4:ℝ))).mul hτ)
    have hY : Tendsto Y atTop (𝓝 y) := by
      simpa [Y] using (tendsto_const_nhds (x := y)).sub
        ((tendsto_const_nhds (x := (8:ℝ))).mul hτ)
    apply le_of_tendsto_of_tendsto (hY.sub hX) ((((hc r).tendsto y |>.comp hY).sub
      ((hc r).tendsto x |>.comp hX)).add ((hc (b-r)).tendsto _ |>.comp (hL.sub hX)) |>.sub
      ((hc (b-r)).tendsto _ |>.comp (hL.sub hY)))
    filter_upwards [hτ.eventually (gt_mem_nhds (show (0:ℝ) < (y-x)/13 by linarith))] with i hi
    apply hpair
    · dsimp [X]; linarith [hpos i]
    · dsimp [X,Y]; change τ i < _ at hi; linarith
    · dsimp [Y]; linarith [hpos i]
  have hsum : ∑ r, C (b-r) 2 = ∑ r, C r 2 := by
    let e : ZMod m ≃ ZMod m := ⟨fun r => b-r, fun r => b-r, by intro r; change b-(b-r)=r; ring, by intro r; change b-(b-r)=r; ring⟩
    exact Fintype.sum_equiv e _ _ (fun r => rfl)
  have hge : ∀ r, 2 ≤ C r 2 + C (b-r) 2 := by
    intro r; simpa [hzero] using hlim r 0 2 le_rfl (by norm_num) le_rfl
  have hsym : ∀ r, C r 2 + C (b-r) 2 = 2 := by
    have hS : ∑ r, (C r 2 + C (b-r) 2 - 2) = 0 := by
      rw [sum_sub_distrib, sum_add_distrib, hsum, hmass]; simp; ring
    have hz := (sum_eq_zero_iff_of_nonneg (fun r _ => sub_nonneg.2 (hge r))).1 hS
    intro r; exact sub_eq_zero.mp (hz r (mem_univ r))
  have heq : ∀ r x y, 0≤x → x≤y → y≤2 →
      y-x = C r y - C r x + C (b-r) (2-x) - C (b-r) (2-y) := by
    intro r x y hx hxy hy
    apply le_antisymm (hlim r x y hx hxy hy)
    have H₁ := hlim r 0 x le_rfl hx (hxy.trans hy)
    have H₂ := hlim r y 2 (hx.trans hxy) hy le_rfl
    simp only [sub_zero, sub_self, hzero] at H₁ H₂
    linarith [hsym r]
  refine ⟨?_, hsym⟩
  intro r x hx
  have hl : ∀ {u v : ℝ}, u ≤ v → C r v - C r u ≤ v-u := by
    intro u v huv
    simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono r huv)),
      abs_of_nonneg (sub_nonneg.mpr huv)] using (hlip r).dist_le_mul v u
  have hupper : C r x ≤ x := by have H := hl hx; rw [hzero] at H; linarith
  by_cases hx₂ : 2 ≤ x
  · rw [hflat r x hx₂, min_eq_right]; linarith [hl (show (0:ℝ) ≤ 2 by norm_num), hzero r]
  have hxe : x < 2 := lt_of_not_ge hx₂
  apply le_antisymm (le_min hupper (hmono r hxe.le))
  by_contra! h
  have hxlow := lt_of_lt_of_le h (min_le_left _ _)
  have hxhi := lt_of_lt_of_le h (min_le_right _ _)
  have hmid : ∀ z, 0 < z → z < 2 → ∀ ε > (0:ℝ), ∃ s, 0 < s ∧ s < ε ∧
      C r (z-s) + C r (z+s) ≤ 2*C r z := by
    intro z hz hz₂ ε hε
    have hv : ∀ᶠ i in atTop, τ i < min (min z (2-z)) ε / 10 :=
      hτ.eventually (gt_mem_nhds (by positivity))
    obtain ⟨i, hi⟩ := hv.exists
    have htz : τ i < z/10 := by linarith [min_le_left (min z (2-z)) ε, min_le_left z (2-z)]
    have htZ : τ i < (2-z)/10 := by linarith [min_le_left (min z (2-z)) ε, min_le_right z (2-z)]
    have htε : τ i < ε/10 := by linarith [min_le_right (min z (2-z)) ε]
    let s := 2-Λ i
    have hs : 0<s := by dsimp [s]; linarith [(hΛ i).2, hpos i]
    have hst : s ≤ 3*τ i := by dsimp [s]; linarith [(hΛ i).1]
    refine ⟨s, hs, by linarith, ?_⟩
    have H := hpair i (b-r) (2-(z+s)) (2-z) (by linarith) (by linarith) (by linarith)
    have H' := heq (b-r) (2-(z+s)) (2-z) (by linarith) (by linarith) (by linarith)
    have e₁ : b-(b-r) = r := by ring
    have e₂ : Λ i - (2-(z+s)) = z := by dsimp [s]; ring
    have e₃ : Λ i - (2-z) = z-s := by dsimp [s]; ring
    rw [e₁,e₂,e₃] at H
    rw [e₁, show (2:ℝ)-(2-(z+s)) = z+s by ring, show (2:ℝ)-(2-z) = z by ring] at H'
    linarith only [H,H']
  let a := (x+C r x)/2
  let c := x+(C r 2-C r x)/2
  have hnon : 0 ≤ C r x := by simpa [hzero] using hmono r hx
  have hax : a < x := by dsimp [a]; linarith
  have ha : 0 < a := by dsimp [a]; linarith
  have hxc : x < c := by dsimp [c]; linarith
  have hc₂ : c < 2 := by dsimp [c]; linarith [hl hxe.le]
  have haf : C r a < a := by have := hmono r hax.le; dsimp [a] at *; linarith
  have hcf : C r c < C r 2 := by have := hl hxc.le; dsimp [c] at *; linarith
  let δ := min ((a-C r a)/2) ((C r 2-C r c)/2)
  have hδa : 2*δ ≤ a-C r a := by have := min_le_left ((a-C r a)/2) ((C r 2-C r c)/2); dsimp [δ]; linarith
  have hδc : 2*δ ≤ C r 2-C r c := by have := min_le_right ((a-C r a)/2) ((C r 2-C r c)/2); dsimp [δ]; linarith
  have hδ : 0<δ := lt_min (by linarith) (by linarith)
  apply hpure r a c δ ha (hax.trans hxc) hc₂ hδ
  intro u v hu huv hv
  have hu₀ := lt_of_lt_of_le ha hu
  have hv₂ := lt_of_le_of_lt hv hc₂
  have hsec₁ := cutoff_chord (C r) (hc r) hmid (a := 0) (v := u) (b := v)
    le_rfl hu₀ huv hv₂.le
  have hsec₂ := cutoff_chord (C r) (hc r) hmid (a := u) (v := v) (b := 2)
    hu₀.le huv hv₂ le_rfl
  rw [hzero] at hsec₁
  have hdefu : δ*u ≤ u-C r u := by
    have H := hl hu
    nlinarith only [H, hδa, mul_nonneg hδ.le (show 0≤2-u by linarith)]
  have hdefv : δ*(2-u) ≤ C r 2-C r u := by
    have H := hmono r (huv.le.trans hv)
    nlinarith only [H,hδc,mul_nonneg hδ.le hu₀.le]
  constructor
  · apply le_of_mul_le_mul_left (a := 2-u) _ (by linarith)
    nlinarith only [hsec₂, mul_le_mul_of_nonneg_right hdefv (sub_nonneg.mpr huv.le)]
  · apply le_of_mul_le_mul_left (a := u) _ hu₀
    nlinarith only [hsec₁, mul_le_mul_of_nonneg_right hdefu (sub_nonneg.mpr huv.le)]

end HeightTwo

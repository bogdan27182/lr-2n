module

public import HeightTwo.CellReflection
public import HeightTwo.CellPurity
public import HeightTwo.Cutoff

/-! # Height-two cell identification and the unconditional theorems -/

@[expose] public section

namespace HeightTwo
open Filter Topology

/-- Rational cell counts recover the increments of the real cutoff cumulative function. -/
private theorem identified_cells {m : ℕ} [NeZero m] {ns : ℕ → ℕ} {Vs : ℕ → Finset ℕ}
    {D : ℕ × ℚ × ℚ → ℝ} {C : ZMod m → ℝ → ℝ} (hCDF : CellCDFLimit ns Vs C)
    (hpos : ∀ j v, v ∈ Vs j → 0 < v)
    (hD : ∀ c, Tendsto (fun j => cellDensity (Vs j) (ns j) m c) atTop (𝓝 (D c)))
    (hcut : ∀ r x, 0 ≤ x → C r x = min x (C r 2)) :
    ProfileCells m (fun r => C r 2) D := by
  intro r hr x y hx hxy
  have he (z : ℚ) : C (r : ZMod m) (z : ℝ) = (m : ℝ) * D (r,0,z) := by
    apply tendsto_nhds_unique (hCDF.limit (r : ZMod m) (z : ℝ))
    have h := (tendsto_const_nhds (x := (m : ℝ))).mul (hD (r,0,z))
    simpa only [cellCDF_rat _ _ _ _ (hpos _), ZMod.val_natCast, Nat.mod_eq_of_lt hr] using h
  have add := cell_limit_add (ns:=ns) (Vs:=Vs) (φ:=id) hD r hx hxy
  have xm : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have ym : (0 : ℝ) ≤ y := by exact_mod_cast (hx.trans hxy)
  rw [← hcut _ _ ym, ← hcut _ _ xm, he, he]
  have mm : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  apply (eq_div_iff mm).2
  rw [add]; ring

/-- The limiting occupied marks form a cutoff in each residue class, paired by
reflection about a single unit residue. -/
theorem cellIdentification : CellIdentification := by
  classical
  intro ns Vs D hns hcard hrange hsmall hD
  obtain ⟨C,hC⟩ := exists_cellCDFLimit (m:=Mabs) hns hcard hrange hD
  obtain ⟨b,τ,Λ,hb,hτ,hper⟩ := physical_free_periods Mabs_pos hns hrange hcard hsmall
  have hpair := fun i r x y hx hxy hy => physical_period_cell_inequality hC hns hrange
    (hper i).2.2.2 (hper i).1 (hper i).2.2.1 r (x:=x) (y:=y) hx hxy hy
  obtain ⟨hcut,href⟩ := identify_cutoff b C τ Λ hC.mono hC.lip hC.zero hC.flat hC.mass
    (fun i => (hper i).1) hτ (fun i => (hper i).2.2.1) hpair
    (cell_no_mixed hC hns hrange hcard hsmall)
  have hbound (r : ZMod Mabs) : 0 ≤ C r 2 ∧ C r 2 ≤ 2 := by
    constructor
    · simpa only [hC.zero] using hC.mono r (show (0:ℝ) ≤ 2 by norm_num)
    · rw [hcut r 2 (by norm_num)]; exact min_le_left _ _
  exact ⟨Mabs, inferInstance, (fun r => C r 2), b, hb, hbound, href,
    identified_cells hC (fun j v hv => (hrange j v hv).1) (hD Mabs) hcut⟩

/-- Vanishing strict-time measure at height two forces sublinear edit distance
from the ordinary or doubled prefix. -/
theorem height_two_stability : StabilityStatement :=
  stability_of_extraction (extraction_of_cells (cells_of_identification cellIdentification))

/-- Ordinary lonely-runner clearance holds at all sufficiently large sizes for
integer speeds bounded by a fixed factor strictly above two times the population. -/
theorem height_two : MainStatement := main_of_identification cellIdentification

end HeightTwo

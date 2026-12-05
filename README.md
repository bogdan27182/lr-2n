# Lonely runners slightly above twice their number: a Lean formalization

A Lean 4 and Mathlib formalization of the main results of the paper *The lonely runner
conjecture for speeds slightly above twice the number of runners*.

Lean and Mathlib are pinned to `v4.33.1`. Import `HeightTwo` for the public theorems.

| Theorem | Lean declaration |
|---|---|
| Some absolute ε > 0 gives a rational lonely time for every sufficiently large race of height at most (2 + ε)n | `HeightTwo.height_two : MainStatement` |
| Vanishing strict-time measure and o(n) speeds above 2n imply o(n) edits to the nearer ordinary or doubled prefix | `HeightTwo.height_two_stability : StabilityStatement` |
| Convergent cell counts at height two are given by reflected initial intervals | `HeightTwo.cellIdentification : CellIdentification` |
| At height at most 7n/3, a sufficiently small fraction of edits to either prefix preserves ordinary clearance | `HeightTwo.replacement : ReplacementStatement` |

Here n includes the stationary runner. A rational lonely time t satisfies
‖vt‖ ≥ 1/n for each of the n − 1 distinct positive integer speeds v, where ‖·‖
is distance to the nearest integer. The constants ε and n₀ are existential.

From this directory, the following commands fetch the prebuilt Mathlib cache,
build the package and report the transitive axioms of 59 declarations, including
all four theorems above. The audit reports only `propext`,
`Classical.choice`, and `Quot.sound`.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

## Files

| File | Content |
|---|---|
| `HeightTwo/Basic.lean` | `dnear`, `IsLonelyTime`, `template`, the statements `MainStatement` (Theorem 1.1) and `ReplacementStatement` (Theorem 1.3), distance lemmas |
| `HeightTwo/Replacement.lean`, `Grid.lean`, `Analytic.lean`, `Assembly.lean` | Theorem 1.3 (Section 8 of the paper) |
| `HeightTwo/Main.lean` | rational lonely times, `strictMeasure`, `StabilityStatement` (Theorem 1.2), `main_of_stability` (Section 9) |
| `HeightTwo/Centres.lean` | Lemmas 2.3 and 2.4: good grid points give positive strict measure |
| `HeightTwo/FreeDenom.lean` | Proposition 3.1, Step 2 (`low_doubles`) |
| `HeightTwo/Rough.lean` | rough numbers: interval counts, CRT products, `ρ_P³ e^{25/4} P ≥ 1`, three-term density |
| `HeightTwo/Rare.lean` | Proposition 3.1, Step 1 (`rare`): counting identity, good grids, non-primitive pairs |
| `HeightTwo/Step3.lean` | Proposition 3.1, Step 3 and the full statement `prop31` |
| `HeightTwo/Reflection.lean` | Lemma 4.1: `empty_sites` (4.2) and `reflection_L1` (4.3) |
| `HeightTwo/Classification.lean` | Section 7: `profile_classification` (the combinatorics of the classification, from the three grid-point conclusions), model sets, `model_U0` (first grid lemma) |
| `HeightTwo/PairCount.lean` | `pair_count`: `≫ n²` coprime pairs `(q, h)` in a box with `q ≡ b`, `h ≡ c (mod m)` |
| `HeightTwo/StepLemma.lean` | Section 7, second grid lemma `model_step` (`U r ≥ 1` or `U (r+b) = 2`) |
| `HeightTwo/DoubleLemma.lean` | Section 7, third grid lemma `model_double` (Lemma 7.4, doubling) |
| `HeightTwo/ModelClassification.lean` | `model_classification`: Proposition 7.5 from `ModelZero`, symmetry and bounds |
| `HeightTwo/Rows.lean` | Lemma 2.1 (rows), with the constant `4` in place of the paper's `2`: `D_n(M) ≤ D_n(V) + 4 |V \ M| / n` |
| `HeightTwo/Stability.lean` | `ProfileExtraction` (the analytic input), `stability_of_extraction` (Theorem 1.2), `main_of_extraction` (Theorem 1.1) |
| `HeightTwo/ExpSum.lean` | `e(x)`, Jordan's inequality `|sin πθ| ≥ 2‖θ‖`, geometric sums `|Σ_{h<N} e((a+h)θ)| ≤ 1/(2‖θ‖)`, orthogonality `∫₀¹ e(kθ) = [k=0]`, the convolution identity `∫ â b̂ ĉ(-·) = Σ_{h+g=q} a(h) b(g) c(q)`, Parseval, and `pair_sum_perturb` (replacing `a` by `a'` changes a pair sum by `≤ sup|â - â'| (Σ|b|² + Σ|c|²)/2`, the replacement step of Lemma 5.3) |
| `HeightTwo/Extraction.lean` | diagonal extraction, cell densities (`cellDensity`), `cell_limits_all`, additivity and domination of cell limits, `sdiff_model_of_cells`, `CellIdentification` and `main_of_identification` |
| `HeightTwo/Equidist.lean` | exponential sums over progressions and rough numbers; arc counting with the Fejér kernel |
| `HeightTwo/Twisted.lean` | the twisted reflection inequality (display in the proof of Lemma 5.1) |
| `HeightTwo/Divergent.lean` | `bad_point`, averaging off an arc, `divergent_small` (**Lemma 5.1**, finitary) |
| `HeightTwo/RoughClass.lean`, `Totient.lean` | rough numbers in a residue class; `k ≤ 2 φ(k)²` |
| `HeightTwo/Rational.lean` | `etaFree`, `one_bad_class`, `rational_small` (the vanishing lemma at rational frequencies with large totient) |
| `HeightTwo/Uniform.lean` | `Mabs`, the box kernel, `fourier_close` (**Lemma 5.2**, finitary) |
| `HeightTwo/Pairs.lean` | box averages, pair sums, `pair_replace` and `pair_replace_compl` (**Lemma 5.3**, finitary, for `A` and `A⁰`) |
| `HeightTwo/CellCDF.lean` | normalized cumulative functions in each residue, including convergence at moving real endpoints |
| `HeightTwo/FreePeriods.lean` | free denominators in a common unit residue with scaled periods approaching two from below |
| `HeightTwo/CellReflection.lean` | reflected interval inequality from the count of empty sites |
| `HeightTwo/BoxPurity.lean` | finite pair estimates for speeds and holes force box averages close to zero or one in mean |
| `HeightTwo/CellWindows.lean` | exact window counts and their limits as increments of the cumulative functions |
| `HeightTwo/CellPurity.lean` | exclusion of an interval on which all secant slopes stay away from both zero and one |
| `HeightTwo/Cutoff.lean` | reflection, concavity and identification of the cutoff heights |
| `HeightTwo/Identification.lean` | `cellIdentification`, `height_two_stability` and `height_two` |
| `Audit.lean` | `#print axioms` for every main result |

## How the cell limits determine a cutoff

1. **Cumulative counts.** Fix the absolute modulus M = `Mabs`. On a sequence of
   races with convergent rational cell counts, let Cᵣ(x) be the limit of M/n
   times the number of speeds in residue r up to xn. Convergence on rational
   endpoints and the bound on the number of sites in an interval give a
   1-Lipschitz cumulative function in each residue. The same limit holds at
   moving endpoints converging to x. In particular, Σᵣ Cᵣ(2) = M.
2. **Reflection.** Fix a closed band just below 2 and choose free denominators
   q with o(n) empty signed sites. The unit residues form a finite set and q/n
   lies in a compact real interval. Along a subsequence the residue is constant
   and q/n converges to a period λ in that band. Repeating this over shrinking
   bands and taking a subsequence of bands fixes one unit residue b and gives
   periods λᵢ → 2 from below. Each physical subsequence inherits the original
   cell limits. For each λᵢ, counting empty sites gives an inequality for the mass
   of an interval and its reflection in the residue b − r. At period 2 the
   total mass forces equality. The inequalities at the smaller periods then
   imply concavity of each Cᵣ on [0,2].
3. **Purity.** Apply the finite pair-count estimates to both the indicator of
   the speeds and the indicator of the holes. For box averages x,y in [0,1],
   xy + (1 − x)(1 − y) ≥ min(x,1 − x). This bounds the mean distance of the
   physical box averages from {0,1}. If every secant slope of Cᵣ on an
   interior interval belonged to [δ,1 − δ] for some δ > 0, the
   moving-window limit on that interval would contradict this finite bound.
4. **Identification.** A nondecreasing concave 1-Lipschitz function with
   Cᵣ(0) = 0 which falls strictly below min(x,Cᵣ(2)) has precisely such an
   interval of intermediate slopes. Thus Cᵣ(x) = min(x,Uᵣ) for x ≥ 0,
   with Uᵣ = Cᵣ(2). Reflection gives U(r) + U(b − r) = 2. For every
   rational 0 ≤ x ≤ y, the limiting cell density in residue r is
   (min(y,Uᵣ) − min(x,Uᵣ))/M. This proves `cellIdentification`.

The diagonal extraction `cell_limits_all` gives a common subsequence for all
moduli and rational cells by compactness of the countable product of copies of
[0,1] with its product topology. The identified counts give
`|V ∖ Mₙ| = o(n)` for the corresponding model Mₙ by `sdiff_model_of_cells`.
The classification and padding arguments in `HeightTwo.Stability` give
`height_two_stability`. Applying replacement gives `height_two`.

## Finitary Fourier estimates for the pair counts

The paper proves Lemmas 5.1–5.3 along subsequences, with weak limits. Here they are
proved as explicit inequalities, uniformly in the set `V`: no limits and no subsequences.

* `divergent_small` (**Lemma 5.1**): for every `ε` there are `K, X, κ, N` such that for
  `n ≥ N` and `|V| = n-1`, `V ⊆ [1,2n]`, `D_n(V) < κ`: if `n‖kθ‖ ≥ X` for `1 ≤ k ≤ K`, then
  `|Σ_{v∈V} e(vθ)| ≤ εn`. Proof:
  - Sum the twisted reflection inequality (`twisted_reflection`) over the free denominators.
  - `|B + C e(-y)| ≥ 2‖y - y₀‖ max(|B|,|C|)` (`bad_point`).
  - Count the denominators with `qθ` near `y₀` by a Fejér kernel (`arc_count`), using
    geometric sums over the progressions that make up the rough numbers.
* `rational_small` (the vanishing lemma): the same conclusion for `θ = a/k + φ` with
  `gcd(a,k) = 1`, `φ(k) > 1/η`, `|φ| ≤ X/n`. The points `qa/k` for different classes mod `k`
  are `1/k` apart (`one_bad_class`), and one class holds at most a `1/φ(k) < η` share of
  the rough numbers (`card_rough_class_le`).
* `fourier_close` (**Lemma 5.2**): with `M = Mabs = lcm{k : φ(k) ≤ 1/η}` (finite by
  `totient_sq_ge`) and the box kernel `K_L(θ) = L⁻¹ Σ_{t<L} e(-Mtθ)`,
  `|Â(θ)| |1 - K_L(θ)| ≤ εn` for all `θ`, whenever `L M J ≤ n` with `J = J(ε)`.
  - **Design change from the paper:** the step-function approximation of `F` is replaced
    by the box average of `V` along residue classes mod `M`. Its transform is exactly
    `Â K_L` (`sum_boxAvg_eC`), so no approximation of `F` in `L¹` is needed.
  - The cases are: divergent `θ` (Lemma 5.1); `θ ≈ a/k` with `k ∣ M` (`K_L ≈ 1`); and
    `θ ≈ a/k` with `k ∤ M` (the vanishing lemma).
* `pair_replace`, `pair_replace_compl` (**Lemma 5.3**): for any set `Q` of at most `2n`
  targets, replacing `A` (or `A⁰ = 1_{[1,2n]} - A`) by its box average changes
  `Σ_{q∈Q} Σ_{h+g=q} a(h) a(g)` by at most `εn²`.

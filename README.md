# The lonely runner conjecture for speeds slightly above twice the number of runners

This Lean formalization proves Theorems 1.1–1.3 of the December 2026 manuscript
by Bogdan Dumitru and Mihai Nacu.

Count the stationary observer among the n runners. The other k = n − 1 runners
start with the observer on the unit circle and move at distinct positive integer
speeds v. A **lonely time** t satisfies ‖vt‖ ≥ 1/n for every speed v, where
‖·‖ denotes distance to the nearest integer. A **strictly lonely time** satisfies
all these inequalities strictly.

| Paper | Result | Lean declaration |
|---|---|---|
| Theorem 1.1 | There is an absolute ε > 0 such that, for all sufficiently large n, speeds at most (2 + ε)n admit a **rational** lonely time. | `HeightTwo.height_two` |
| Theorem 1.2 | As n tends to infinity, suppose only o(n) speeds exceed 2n and the measure of strictly lonely times in [0,1) tends to zero. Then o(n) replacements suffice to reach {1,…,n − 1} or {2,4,…,2(n − 1)}. | `HeightTwo.height_two_stability` |
| Theorem 1.3 | There is an absolute α > 0 such that for all sufficiently large n, replacing at most αn elements of either template preserves a lonely time if all resulting speeds are at most 7n/3. | `HeightTwo.replacement` |

For sets of the same size, a replacement removes one speed and inserts another.
The nearer template in Theorem 1.2 can vary along the sequence. Theorems 1.1
and 1.3 allow equality at 1/n. In Lean, Theorem 1.3 establishes the existence
of α and a threshold N. The manuscript's further observation that these
constants are computable lies outside the formal claim. These results
leave the conjecture for unrestricted speeds unresolved.

## Verification

Lean and Mathlib are pinned to `v4.36.0`. Use `import HeightTwo` for the
proved declarations. From the project root, fetch Mathlib's cache, build
the proofs and inspect the transitive axioms of 59 declarations.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit covers the three theorems and the supporting result
`HeightTwo.cellIdentification`. The only axioms used are `propext`,
`Classical.choice` and `Quot.sound`.

On Linux with bubblewrap available, compare all three proofs with their
independently stated targets and replay them in Lean's kernel.

```sh
lake comparator
```

`Challenge.lean` states the three results using only Mathlib. It has three
deliberate `sorry` placeholders, one for each proof to be checked.
`Solution.lean` imports the completed proofs through `HeightTwo`. The default
build and the axiom audit exclude the challenge. The configuration in
`comparator.json` selects exactly the three results in the table.

To check every supporting module as well, run the following optional check.
It starts a fresh `leanchecker` process for each module because a single
invocation over the whole library can crash with Lean 4.36.0.

```sh
lake env sh -ec '
  for file in HeightTwo/*.lean; do
    name=${file##*/}
    leanchecker -v "HeightTwo.${name%.lean}"
  done
'
```

## Sources and authorship

For k moving runners, [Tao](https://arxiv.org/abs/1701.02048) obtained the
speed bound 1.2k. [Bohman and Peng](https://doi.org/10.1112/mtk.12131)
approached 2k from below, and [Pomerance](https://math.colgate.edu/~integers/w2/w2.pdf)
reduced the deficit to a constant times (log k)². These bounds give context
for Theorem 1.1, which goes above 2k by a fixed proportion for large k.
The Lean proofs use no assumptions from those papers.

This version ports the [Lean 4.33.1 development cited in the manuscript](https://github.com/bogdan27182/lr-2n/tree/d0e9501e5db12962b0fe3297b265223a886e2bfa)
to the Lean module system. The three theorem statements agree with the
manuscript. The proof uses a weaker constant in the auxiliary row estimate
and obtains the limiting profiles through finite Fourier estimates and
cumulative counts, as detailed below.

The authors directed the search and checked the mathematical proof. Claude
and Codex developed arguments and wrote the Lean formalization. Gemini
reviewed arguments and references. Codex carried out the port and local
checks. See `formalization.yaml` for the roles and scope of review.

The Lean project is licensed under the [Apache License 2.0](LICENSE).

## Guide to the proof files

| File | Content |
|---|---|
| `HeightTwo/Basic.lean` | `dnear`, `IsLonelyTime`, `template`, the statements `MainStatement` (Theorem 1.1) and `ReplacementStatement` (Theorem 1.3), distance lemmas |
| `HeightTwo/Replacement.lean`, `Grid.lean`, `Analytic.lean`, `Assembly.lean` | Theorem 1.3 (Section 8 of the paper) |
| `HeightTwo/Main.lean` | rational lonely times, `strictMeasure`, `StabilityStatement` (Theorem 1.2), `main_of_stability` (Section 9) |
| `HeightTwo/Centres.lean` | Lemmas 2.3 and 2.4 on good grid points and positive strict measure |
| `HeightTwo/FreeDenom.lean` | Proposition 3.1, Step 2 (`low_doubles`) |
| `HeightTwo/Rough.lean` | interval counts for rough numbers, CRT products, `ρ_P³ e^{25/4} P ≥ 1`, three-term density |
| `HeightTwo/Rare.lean` | Proposition 3.1, Step 1 (`rare`), counting identity, good grids, non-primitive pairs |
| `HeightTwo/Step3.lean` | Proposition 3.1, Step 3 and the full statement `prop31` |
| `HeightTwo/Reflection.lean` | Lemma 4.1, `empty_sites` (4.2) and `reflection_L1` (4.3) |
| `HeightTwo/Classification.lean` | Section 7, `profile_classification` (the combinatorics of the classification, from the three grid-point conclusions), model sets, `model_U0` (first grid lemma) |
| `HeightTwo/PairCount.lean` | `pair_count` gives `≫ n²` coprime pairs `(q, h)` in a box with `q ≡ b`, `h ≡ c (mod m)` |
| `HeightTwo/StepLemma.lean` | Section 7, second grid lemma `model_step` (`U r ≥ 1` or `U (r+b) = 2`) |
| `HeightTwo/DoubleLemma.lean` | Section 7, third grid lemma `model_double` (Lemma 7.4, doubling) |
| `HeightTwo/ModelClassification.lean` | `model_classification` proves Proposition 7.5 from `ModelZero`, symmetry and bounds |
| `HeightTwo/Rows.lean` | Lemma 2.1 (rows), with the constant `4` in place of the paper's `2`, giving `D_n(M) ≤ D_n(V) + 4 \|V \ M\| / n` |
| `HeightTwo/Stability.lean` | `ProfileExtraction` (the analytic input), `stability_of_extraction` (Theorem 1.2), `main_of_extraction` (Theorem 1.1) |
| `HeightTwo/ExpSum.lean` | `e(x)`, Jordan's inequality `\|sin πθ\| ≥ 2‖θ‖`, geometric sums `\|Σ_{h<N} e((a+h)θ)\| ≤ 1/(2‖θ‖)`, orthogonality `∫₀¹ e(kθ) = [k=0]`, the convolution identity `∫ â b̂ ĉ(-·) = Σ_{h+g=q} a(h) b(g) c(q)`, Parseval, and `pair_sum_perturb` (replacing `a` by `a'` changes a pair sum by `≤ sup\|â - â'\| (Σ\|b\|² + Σ\|c\|²)/2`, the replacement step of Lemma 5.3) |
| `HeightTwo/Extraction.lean` | diagonal extraction, cell densities (`cellDensity`), `cell_limits_all`, additivity and domination of cell limits, `sdiff_model_of_cells`, `CellIdentification` and `main_of_identification` |
| `HeightTwo/Equidist.lean` | exponential sums over progressions and rough numbers and arc counting with the Fejér kernel |
| `HeightTwo/Twisted.lean` | the twisted reflection inequality (display in the proof of Lemma 5.1) |
| `HeightTwo/Divergent.lean` | `bad_point`, averaging off an arc, `divergent_small` (**Lemma 5.1**, finitary) |
| `HeightTwo/RoughClass.lean`, `Totient.lean` | rough numbers in a residue class and the bound `k ≤ 2 φ(k)²` |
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

1. **Cumulative counts.** Fix the absolute modulus M = `Mabs`. Take races with
   n tending to infinity, all speeds at most 2n, vanishing strict-time
   measure and convergent rational cell counts. Let Cᵣ(x) be the limit of M/n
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
Classification gives one of the two templates. Padding the low speeds
and bounding the effect of the removed rows extends this conclusion to o(n)
outliers above 2n, giving `height_two_stability`.

If Theorem 1.1 failed, there would be a sequence of failures with n tending
to infinity and maximum speed at most (2 + o(1))n. A lonely time can be
chosen rational whenever one exists (`exists_rat_lonely`), so these races
have no lonely time and hence zero strict-time measure. Distinctness leaves
only o(n) speeds above 2n. Stability puts the races within o(n) replacements
of a template, and eventually every speed is at most 7n/3. Theorem 1.3 now
gives a contradiction.

## Finitary Fourier estimates for the pair counts

The proof in Lean replaces the weak-limit argument of Lemmas 5.1–5.3 with
uniform estimates for finite sets. Write Dₙ(V) for the measure of strictly
lonely times in [0,1), A for the indicator of V and e(x) = exp(2πix).
Fix ε > 0. Each estimate applies for suitable κ > 0 and N, whenever n ≥ N,
V ⊆ {1,…,2n}, |V| = n − 1 and Dₙ(V) < κ.

1. **Frequencies away from small denominators.** In `divergent_small`
   there are K and X > 0 such that if n‖kθ‖ ≥ X for every 1 ≤ k ≤ K, then
   `|Σ_{v ∈ V} e(vθ)| ≤ εn`. Sum `twisted_reflection` over the free denominators.
   For some y₀, the lower bound
   `|B + C e(−y)| ≥ 2‖y − y₀‖ max(|B|,|C|)` holds for all y
   (`bad_point`). A Fejér kernel and geometric sums bound the number of
   denominators q for which qθ is close to y₀ (`arc_count`).
2. **Rational frequencies.** Let η = `etaFree` be the positive constant
   from the free denominator estimate. For fixed X > 0 and K, `rational_small`
   gives the same conclusion for |θ − a/k| ≤ X/n when 1 ≤ k ≤ K,
   gcd(a,k) = 1 and φ(k) > 1/η. At most one class of q modulo k can have
   ‖qa/k − y₀‖ < 1/(2k) (`one_bad_class`). Among integers in a long interval
   coprime to the primorial of P, a single class has relative density at
   most 1/φ(k) < η up to a boundary error, for P ≥ K (`card_rough_class_le`).
3. **Box averages.** Set M = `Mabs`, the least common multiple of the
   positive k with φ(k) ≤ 1/η. This set is finite since k ≤ 2φ(k)².
   Average A(h + Mt) over 0 ≤ t < L. The Fourier transform of this average
   is exactly Â(θ)K_L(θ), where `K_L(θ) = L⁻¹ Σ_{0 ≤ t < L} e(−Mtθ)`.
   Near a rational whose denominator divides M, this kernel is close to one.
   The preceding two bounds handle the remaining frequencies.
   Thus `fourier_close` gives a positive J such that
   `|Â(θ)| |1 − K_L(θ)| ≤ εn` for all θ and all L ≥ 1 with LMJ ≤ n.
4. **Replacing both factors.** Under the same size conditions, with J, κ and
   N chosen for this estimate, take any set Q of at most 2n integer targets.
   Replacing a by its box average changes
   `Σ_{q ∈ Q} Σ_{h + g = q} a(h) a(g)` by at most εn². This holds for
   the indicator of V (`pair_replace`) and for the indicator of its complement
   in {1,…,2n} (`pair_replace_compl`).

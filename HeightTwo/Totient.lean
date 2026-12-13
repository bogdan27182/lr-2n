module

public import HeightTwo.Divergent

/-!
# A lower bound for Euler's totient: `k ≤ 2 φ(k)²`
-/

@[expose] public section

namespace HeightTwo

/-- Prime powers: `p^n ≤ 2 φ(p^n)²`, and `p^n ≤ φ(p^n)²` when `p^n` is odd. -/
theorem tot_prime_pow (p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    p ^ n ≤ 2 * (Nat.totient (p ^ n)) ^ 2 ∧
      (Odd (p ^ n) → p ^ n ≤ (Nat.totient (p ^ n)) ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.totient_prime_pow_succ hp]
  have h2 := hp.two_le
  have hpm : p ^ m ≤ p ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · have hkey : q + 1 ≤ 2 * q ^ 2 := by nlinarith
    calc (q + 1) ^ (m + 1) = (q + 1) ^ m * (q + 1) := pow_succ _ _
      _ ≤ (q + 1) ^ (2 * m) * (2 * q ^ 2) := Nat.mul_le_mul hpm hkey
      _ = 2 * ((q + 1) ^ m * q) ^ 2 := by ring
  · intro hodd
    have hq : 2 ≤ q := by
      rcases hp.eq_two_or_odd' with h | h
      · exfalso
        rw [h] at hodd
        exact Nat.not_even_iff_odd.mpr hodd (Nat.even_pow.mpr ⟨even_two, by omega⟩)
      · obtain ⟨r, hr⟩ := h
        omega
    have hkey : q + 1 ≤ q ^ 2 := by nlinarith
    calc (q + 1) ^ (m + 1) = (q + 1) ^ m * (q + 1) := pow_succ _ _
      _ ≤ (q + 1) ^ (2 * m) * q ^ 2 := Nat.mul_le_mul hpm hkey
      _ = ((q + 1) ^ m * q) ^ 2 := by ring

/-- `k ≤ 2 φ(k)²`, and `k ≤ φ(k)²` when `k` is odd. -/
theorem tot_aux (k : ℕ) :
    k ≤ 2 * (Nat.totient k) ^ 2 ∧ (Odd k → k ≤ (Nat.totient k) ^ 2) := by
  induction k using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn => exact tot_prime_pow p n hp hn
  | zero => simp
  | one => simp
  | coprime a b _ _ hab iha ihb =>
    rw [Nat.totient_mul hab, mul_pow]
    obtain ⟨hA, hA'⟩ := iha
    obtain ⟨hB, hB'⟩ := ihb
    rcases Nat.even_or_odd a with hae | hao
    · have hbo : Odd b := by
        rcases Nat.even_or_odd b with hbe | hbo
        · exfalso
          have h := Nat.dvd_gcd (even_iff_two_dvd.mp hae) (even_iff_two_dvd.mp hbe)
          rw [Nat.Coprime.gcd_eq_one hab] at h
          omega
        · exact hbo
      refine ⟨?_, fun h => ?_⟩
      · calc a * b ≤ (2 * Nat.totient a ^ 2) * Nat.totient b ^ 2 := Nat.mul_le_mul hA (hB' hbo)
          _ = 2 * (Nat.totient a ^ 2 * Nat.totient b ^ 2) := by ring
      · exact absurd (Nat.odd_mul.mp h).1 (Nat.not_odd_iff_even.mpr hae)
    · rcases Nat.even_or_odd b with hbe | hbo
      · refine ⟨?_, fun h => ?_⟩
        · calc a * b ≤ Nat.totient a ^ 2 * (2 * Nat.totient b ^ 2) := Nat.mul_le_mul (hA' hao) hB
            _ = 2 * (Nat.totient a ^ 2 * Nat.totient b ^ 2) := by ring
        · exact absurd (Nat.odd_mul.mp h).2 (Nat.not_odd_iff_even.mpr hbe)
      · have h := Nat.mul_le_mul (hA' hao) (hB' hbo)
        exact ⟨by omega, fun _ => h⟩

/-- `φ(k) ≥ √(k/2)`, in the form `k ≤ 2 φ(k)²`. -/
theorem totient_sq_ge (k : ℕ) : k ≤ 2 * (Nat.totient k) ^ 2 :=
  (tot_aux k).1

end HeightTwo

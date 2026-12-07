import Mathlib.Data.Nat.Prime.Nth

/-!
# OEIS A192062: Iterated prime-index quotients of the array A191971

Source: https://oeis.org/A192062
Companion array: https://oeis.org/A191971
Credit: @alan008

The recurrences in the two entries define the columns for all `j ≥ 0`.
In the conjecture, `quotient 0` is A, `quotient 1` is B, and so on. The
successive multipliers are the primes starting at 3, since 2 already
appears in the relation between the two arrays.
-/

namespace OMA.S_oeis_a192062

/-- Column `j` of A192062. -/
def denominator (j : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => denominator j n +
      (if n % 2 = 0 then 1 else (j : ℤ)) * denominator j (n + 1)

/-- Column `j` of A191971. -/
def companion (j : ℕ) : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n + 2 => companion j n +
      (if n % 2 = 0 then (j : ℤ) else 1) * companion j (n + 1)

theorem main :
    (∀ n j : ℕ, denominator j (2 * n) = companion j n * denominator j n) ∧
    ∃ quotient : ℕ → ℕ → ℕ → ℤ,
      (∀ n j : ℕ, quotient 0 n j = companion j n) ∧
      (∀ k n j : ℕ,
        quotient k (Nat.nth Nat.Prime (k + 1) * n) j =
          quotient k n j * quotient (k + 1) n j) := by
  sorry

end OMA.S_oeis_a192062

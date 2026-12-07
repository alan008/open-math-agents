import Mathlib.Data.Nat.Prime.Basic

/-!
# OEIS A161795: Prime gaps compared with intervals between squares

Source: https://oeis.org/A161795
Maximum-gap sequence: https://oeis.org/A161794
Credit: @alan008

We read “grows slower” in the asymptotic sense: the maximum gap in A161794
divided by the interval length `(n + 1)^2 - n^2 = 2 * n + 1` tends to zero.
The statement uses integer factors to express the ratio bound and tests
every gap below the square cutoff, which is equivalent to testing the maximum.
-/

namespace OMA.S_oeis_a161795

/-- `p` and `q` are adjacent entries in the increasing sequence of primes. -/
def ConsecutivePrimes (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬ r.Prime

theorem main :
    ∀ factor : ℕ, 0 < factor → ∃ cutoff : ℕ, 1 ≤ cutoff ∧
      ∀ n p q : ℕ, cutoff ≤ n → ConsecutivePrimes p q → q < (n + 1)^2 →
        factor * (q - p) ≤ 2 * n + 1 := by
  sorry

end OMA.S_oeis_a161795

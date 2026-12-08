import OMAStatements.S_oeis_a172487

-- The first proof is credited to @rickmanelius.
-- The shared divisor argument also appears in PR #161647.

open OMA.S_oeis_a172487

private theorem residue {p : ℕ} (h : InA172487 p) (hp : 3 < p) : p % 6 = 5 := by
  have exclude {q : ℕ} (hq : q.Prime) (hlt : 3 < q) : ¬ 3 ∣ q := by
    rw [hq.dvd_iff_eq (by decide : 3 ≠ 1)]
    omega
  obtain ⟨k, hk⟩ := h.1.2.1
  have := exclude h.2.1 hp
  have := exclude h.2.2 (by omega)
  have : p % 3 = 2 := by omega
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a172487.main := by
  intro n hn hp h
  have step : a n < a (n + 1) :=
    Nat.nth_lt_nth' (by omega) (Nat.lt_card_toFinset_of_nth_ne_zero h.2.1.ne_zero)
  have : a n % 6 = 5 := residue (Nat.nth_mem_of_ne_zero (by omega : a n ≠ 0)) hp
  have := residue h (hp.trans step)
  omega

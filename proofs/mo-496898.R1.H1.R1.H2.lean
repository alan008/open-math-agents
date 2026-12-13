import OMAReductions.R_mo_496898_R1_H1_R1

-- Credit: @alan008
-- uses note #2503375
lemma omitted_shift (f : ℕ → ℕ) {p : ℕ} (c : Fin p) (h : ∀ n, f n % p ≠ c.val) :
    ∃ b : Fin p, ∀ n, (f n + b.val) % p ≠ 0 := by
  by_cases e : c.val = 0
  · exact ⟨c, fun n => by simpa [e] using h n⟩
  refine ⟨⟨p - c.val, by omega⟩, ?_⟩
  intro n t
  apply h n
  have a := congrArg (fun y => (y + c.val) % p) t
  dsimp only at a
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel c.isLt.le, Nat.add_mod_right,
    zero_add, Nat.mod_eq_of_lt c.isLt] at a
  exact a

theorem OMA.solution : OMA.R_mo_496898_R1_H1_R1.H2 := by
  intro f _hf avoid
  -- The same shift works for all prefixes, so we can keep every index.
  refine ⟨id, strictMono_id, ?_⟩
  intro _k p hp
  obtain ⟨c, hc⟩ := avoid p hp
  obtain ⟨b, hb⟩ := omitted_shift f c hc
  exact ⟨b, fun i _ => hb i⟩

import OMAStatements.S_mo_344874

open OMA.S_mo_344874

-- The two original signs must agree after removing the square roots.
private lemma compareRays (x y u v : ℝ) (hx : 0 < x) (hy : 0 < y) :
    u * Real.sqrt x = v * Real.sqrt y ↔
      0 ≤ u*v ∧ u^2*x = v^2*y := by
  have hs : 0 < Real.sqrt x * Real.sqrt y :=
    mul_pos (Real.sqrt_pos.2 hx) (Real.sqrt_pos.2 hy)
  have he : u * Real.sqrt x * (v * Real.sqrt y) =
      u*v * (Real.sqrt x * Real.sqrt y) := by ring
  rw [← Real.sq_sqrt hx.le, ← Real.sq_sqrt hy.le]
  rw [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _),
      ← mul_pow, ← mul_pow]
  constructor
  · intro h
    refine ⟨le_of_mul_le_mul_right ?_ hs, by rw [h]⟩
    rw [zero_mul, ← he, h]
    exact mul_self_nonneg _
  · rintro ⟨hu, h⟩
    have hp := mul_nonneg hu hs.le
    rw [← he] at hp
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact h
    · rw [h] at hp ⊢
      nlinarith [sq_nonneg (v * Real.sqrt y)]

private lemma expandRay (t u v b : ℝ) :
    (t+u)^2*t = (t+v)^2*(t+b) ↔ (equation u v b).eval t = 0 := by
  rw [← sub_eq_zero, show (t+u)^2*t - (t+v)^2*(t+b) =
    (equation u v b).eval t by simp only [Quad.eval, equation]; ring]

private lemma reduceView (g : Data) :
    projects g ↔ ∃ t, admissible g t ∧
      (equation g.u g.v g.b).eval t = 0 ∧ (equation g.u g.w g.c).eval t = 0 := by
  constructor
  · rintro ⟨h, r, e, f⟩
    let t := g.a+h^2
    have h₁ := (compareRays t (t+g.b) _ _ r.1 r.2.1).mp e
    have h₂ := (compareRays t (t+g.c) _ _ r.1 r.2.2).mp f
    exact ⟨t, ⟨le_add_of_nonneg_right (sq_nonneg _), r, h₁.1, h₂.1⟩,
      (expandRay ..).mp h₁.2, (expandRay ..).mp h₂.2⟩
  · rintro ⟨t, ⟨ht, r, s, z⟩, e, f⟩
    refine ⟨Real.sqrt (t-g.a), ?_⟩
    dsimp only
    rw [Real.sq_sqrt (sub_nonneg.mpr ht), add_sub_cancel]
    exact ⟨r, (compareRays _ _ _ _ r.1 r.2.1).mpr ⟨s, (expandRay ..).mpr e⟩,
      (compareRays _ _ _ _ r.1 r.2.2).mpr ⟨z, (expandRay ..).mpr f⟩⟩

-- The cross product must be D times (t²,t,1).
private lemma necessary (p q : Quad) (t : ℝ)
    (hp : p.eval t = 0) (hq : q.eval t = 0) :
    septic p q = 0 ∧ num p q = t * pivot p q := by
  unfold Quad.eval at hp hq
  have hn : num p q = t * pivot p q := by
    unfold num pivot
    linear_combination q.a * hp - p.a * hq
  have hk : minor p q = t^2 * pivot p q := by
    unfold minor pivot
    linear_combination p.b * hq - q.b * hp
  refine ⟨?_, hn⟩
  rw [septic, hn, hk]
  ring

private lemma recover (p q : Quad) (hd : pivot p q ≠ 0) (hs : septic p q = 0) :
    p.eval (num p q / pivot p q) = 0 ∧ q.eval (num p q / pivot p q) = 0 := by
  have ht : (num p q / pivot p q)^2 = minor p q / pivot p q := by
    rw [div_pow, sub_eq_zero.mp hs]
    field_simp
  unfold Quad.eval
  rw [ht]
  constructor <;> field_simp <;> unfold minor num pivot <;> ring

private lemma rootCases (p : Quad) (t : ℝ) (hp : p.eval t = 0)
    (F : ℝ → Prop) (h : F t) :
    tryRoots p F ∨ ∀ x, p.eval x = 0 := by
  unfold Quad.eval at hp
  by_cases ha : p.a = 0
  · rw [ha, zero_mul, zero_add] at hp
    by_cases hb : p.b = 0
    · right
      simp [hb] at hp
      simp [Quad.eval, ha, hb, hp]
    · have he : -p.c / p.b = t := (div_eq_iff hb).mpr (by linarith)
      exact Or.inl (Or.inr ⟨ha, hb, he.symm ▸ h⟩)
  have he : p.b^2-4*p.a*p.c = (2*p.a*t+p.b)^2 := by
    linear_combination -4*p.a * hp
  have hd : 2*p.a ≠ 0 := mul_ne_zero (by norm_num) ha
  left
  left
  refine ⟨ha, ?_⟩
  rw [he, Real.sqrt_sq_eq_abs]
  rcases le_total 0 (2*p.a*t+p.b) with ht | ht
  · left
    rw [abs_of_nonneg ht, show (-p.b + (2*p.a*t+p.b))/(2*p.a) = t from
      (div_eq_iff hd).mpr (by ring)]
    exact h
  · right
    rw [abs_of_nonpos ht, show (-p.b - -(2*p.a*t+p.b))/(2*p.a) = t from
      (div_eq_iff hd).mpr (by ring)]
    exact h

private lemma extractRoot (p : Quad) (F : ℝ → Prop) (h : tryRoots p F) :
    ∃ t, F t := by
  rcases h with ⟨_, h | h⟩ | ⟨_, _, h⟩ <;> exact ⟨_, h⟩

private lemma sampleOK (g : Data) : admissible g (sample g) := by
  have bound (x : ℝ) (hx : |x| < sample g) : 0 < sample g + x := by
    linarith [neg_le_abs x]
  have ha : |g.a| < sample g := by
    unfold sample
    linarith [abs_nonneg g.b, abs_nonneg g.c, abs_nonneg g.u, abs_nonneg g.v, abs_nonneg g.w]
  have hs : ∀ x : ℝ, |x| ≤ |g.b| ∨ |x| ≤ |g.c| ∨ |x| ≤ |g.u| ∨
      |x| ≤ |g.v| ∨ |x| ≤ |g.w| → 0 < sample g + x := by
    intro x h
    apply bound
    unfold sample
    rcases h with h | h | h | h | h <;>
      linarith [abs_nonneg g.a, abs_nonneg g.b, abs_nonneg g.c,
        abs_nonneg g.u, abs_nonneg g.v, abs_nonneg g.w]
  have hb := hs g.b (by simp)
  have hc := hs g.c (by simp)
  have hu := hs g.u (by simp)
  have hv := hs g.v (by simp)
  have hw := hs g.w (by simp)
  exact ⟨(le_abs_self _).trans ha.le, ⟨lt_of_le_of_lt (abs_nonneg _) ha, hb, hc⟩,
    mul_nonneg hu.le hv.le, mul_nonneg hu.le hw.le⟩

private lemma identify (g : Data) : projects g ↔ onCurve g := by
  let p := equation g.u g.v g.b
  let q := equation g.u g.w g.c
  let test := fun t => admissible g t ∧ p.eval t = 0 ∧ q.eval t = 0
  rw [reduceView]
  change (∃ t, test t) ↔ _
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hs, hn⟩ := necessary p q t ht.2.1 ht.2.2
    refine ⟨hs, ?_⟩
    by_cases hd : pivot p q = 0
    · refine Or.inr ⟨hd, ?_⟩
      rcases rootCases p t ht.2.1 test ht with h | hp
      · exact Or.inl h
      rcases rootCases q t ht.2.2 test ht with h | hq
      · exact Or.inr (Or.inl h)
      exact Or.inr (Or.inr ⟨sampleOK g, hp _, hq _⟩)
    · have h : num p q / pivot p q = t := (div_eq_iff hd).mpr hn
      exact Or.inl ⟨hd, h.symm ▸ ht.1⟩
  · rintro ⟨hs, ⟨hd, h⟩ | ⟨_, h | h | h⟩⟩
    · exact ⟨_, h, recover p q hd hs⟩
    · exact extractRoot p test h
    · exact extractRoot q test h
    · exact ⟨sample g, h⟩

theorem OMA.solution : type_of% @OMA.S_mo_344874.main := by
  intro B C E _
  exact identify (atFoot B C E)

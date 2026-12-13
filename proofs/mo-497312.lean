import OMAStatements.S_mo_497312

open Filter Topology MeasureTheory Set OMA.S_mo_497312

private lemma phase_cont : Continuous phase := by
  unfold phase
  fun_prop

private lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

-- Rounding down moves a point by at most one mesh width.
private lemma rounding (x : ℝ) (s : ℕ → ℝ) (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => (⌊x * s n⌋ : ℝ) * (s n)⁻¹) atTop (𝓝 x) := by
  have hlo : Tendsto (fun n => x - (s n)⁻¹) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub (tendsto_inv_atTop_zero.comp hs)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
    rw [← div_eq_mul_inv]
    rw [le_div_iff₀ hn, sub_mul, inv_mul_cancel₀ hn.ne']
    linarith [Int.lt_floor_add_one (x * s n)]
  · filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
    rw [← div_eq_mul_inv, div_le_iff₀ hn]
    exact Int.floor_le _

private lemma sqrt_top : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private lemma torus_limit (g : ℤ → ℂ) (hg : Summable g) (θ : ℝ) (j : ℕ → ℤ)
    (hj : Tendsto (fun n => (j n : ℝ) / n) atTop (𝓝 θ)) :
    Tendsto (fun n => dft n g (j n)) atTop
      (𝓝 (∑' k : ℤ, g k * phase ((k : ℝ) * θ))) := by
  let a := fun (n : ℕ) (k : ℤ) =>
    if k ∈ grid n then g k * phase ((k : ℝ) * ((j n : ℝ) / n)) else 0
  have he (n : ℕ) : dft n g (j n) = ∑' k, a n k := by
    rw [tsum_eq_sum (s := grid n) (fun k hk => if_neg hk)]
    exact Finset.sum_congr rfl fun k hk => (if_pos hk).symm
  simp_rw [he]
  refine tendsto_tsum_of_dominated_convergence hg.norm ?_ ?_
  · intro k
    have ht := phase_cont.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (k : ℝ))).mul hj)
    apply ((tendsto_const_nhds (x := g k)).mul ht).congr'
    filter_upwards [eventually_ge_atTop (2 * k.natAbs + 2)] with n hn
    have hk : k ∈ grid n := by
      rw [grid, Finset.mem_Ico]
      omega
    exact (if_pos hk).symm
  · exact Eventually.of_forall fun n k => by
      unfold a
      split
      · simp [phase_norm]
      · simp

-- Each real point eventually lies in the expanding centred window.
private lemma in_window (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, ⌊x * Real.sqrt n⌋ ∈ grid n := by
  filter_upwards [sqrt_top.eventually (eventually_gt_atTop (2 * |x| + 2))] with n hn
  have h : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
  have h' : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
  have h₁ := mul_le_mul_of_nonneg_right (neg_le_abs x) (Real.sqrt_nonneg n)
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self x) (Real.sqrt_nonneg n)
  have h₃ := mul_lt_mul_of_pos_right hn (show 0 < Real.sqrt n by linarith [abs_nonneg x])
  rw [grid, Finset.mem_Ico, Int.le_floor, Int.floor_lt]
  simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast]
  constructor <;> nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), abs_nonneg x]

private def cell (n : ℕ) (k : ℤ) : Set ℝ :=
  Ico ((k : ℝ) * mesh n) ((k : ℝ) * mesh n + mesh n)

private lemma cell_iff {n : ℕ} (hn : 0 < n) (k : ℤ) (x : ℝ) :
    x ∈ cell n k ↔ ⌊x * Real.sqrt n⌋ = k := by
  have hp : 0 < Real.sqrt n := by positivity
  rw [cell, mem_Ico, Int.floor_eq_iff]
  rw [← add_one_mul]
  simp only [mesh, ← div_eq_mul_inv, div_le_iff₀ hp, lt_div_iff₀ hp]

private noncomputable def blockSum (n : ℕ) (a : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ grid n, (cell n k).indicator (fun _ => a k) x

private lemma block_int (n : ℕ) (a : ℤ → ℂ) :
    Integrable (blockSum n a) ∧ (∫ x, blockSum n a x) = mesh n • ∑ k ∈ grid n, a k := by
  have hi (k : ℤ) (_ : k ∈ grid n) :
      Integrable ((cell n k).indicator (fun _ => a k)) := by
    exact (integrable_indicator_iff measurableSet_Ico).2
      (integrableOn_const measure_Ico_lt_top.ne)
  refine ⟨integrable_finsetSum (grid n) hi, ?_⟩
  unfold blockSum
  rw [integral_finsetSum (grid n) hi, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cell, integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico,
    add_sub_cancel_left, max_eq_left (show 0 ≤ mesh n by unfold mesh; positivity)]

private lemma block_eval {n : ℕ} (hn : 0 < n) (a : ℤ → ℂ) (x : ℝ) :
    blockSum n a x =
      if ⌊x * Real.sqrt n⌋ ∈ grid n then a ⌊x * Real.sqrt n⌋ else 0 := by
  unfold blockSum
  simp only [Set.indicator, cell_iff hn, Finset.sum_ite_eq]

private lemma mesh_phase (n : ℕ) (k j : ℤ) :
    (k : ℝ) * mesh n * ((j : ℝ) * mesh n) = k * ((j : ℝ) / n) := by
  unfold mesh
  rw [mul_mul_mul_comm, ← pow_two, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

-- A nonzero sampled value puts the entire cell within distance one of the support.
private lemma block_bound (f : ℝ → ℂ) (j : ℕ → ℤ) (R C : ℝ)
    (hr : tsupport f ⊆ Metric.closedBall 0 R) (hc : ∀ x, ‖f x‖ ≤ C)
    (n : ℕ) (x : ℝ) :
    ‖blockSum n (fun k => f ((k : ℝ) * mesh n) *
        phase ((k : ℝ) * mesh n * ((j n : ℝ) * mesh n))) x‖ ≤
      (Icc (-R - 1) (R + 1)).indicator (fun _ => C) x := by
  have hc0 := (norm_nonneg _).trans (hc 0)
  have h0 : 0 ≤ (Icc (-R - 1) (R + 1)).indicator (fun _ => C) x :=
    Set.indicator_nonneg (fun _ _ => hc0) _
  by_cases hn : n = 0
  · subst n
    simpa [blockSum, grid] using h0
  have hp := Nat.pos_of_ne_zero hn
  rw [block_eval hp]
  split
  · rw [norm_mul, phase_norm, mul_one]
    let k := ⌊x * Real.sqrt n⌋
    by_cases hz : f ((k : ℝ) * mesh n) = 0
    · rw [hz, norm_zero]
      exact h0
    have hr' := hr (subset_tsupport f (show (k : ℝ) * mesh n ∈ Function.support f from hz))
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hr'
    have hx := (cell_iff hp k x).2 rfl
    rw [cell, mem_Ico] at hx
    have hm : mesh n ≤ 1 := by
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hp))
    have hmem : x ∈ Icc (-R - 1) (R + 1) := by
      constructor <;> linarith
    rw [Set.indicator_of_mem hmem]
    exact hc _
  · rw [norm_zero]
    exact h0

private lemma line_limit (f : ℝ → ℂ) (hf : Continuous f) (hs : HasCompactSupport f)
    (ξ : ℝ) (j : ℕ → ℤ) (hj : Tendsto (fun n => (j n : ℝ) * mesh n) atTop (𝓝 ξ)) :
    Tendsto (fun n => mesh n • dft n (fun k => f ((k : ℝ) * mesh n)) (j n)) atTop
      (𝓝 (∫ x : ℝ, f x * phase (x * ξ))) := by
  let a := fun (n : ℕ) (k : ℤ) => f ((k : ℝ) * mesh n) *
    phase ((k : ℝ) * mesh n * ((j n : ℝ) * mesh n))
  have he (n : ℕ) : mesh n • dft n (fun k => f ((k : ℝ) * mesh n)) (j n) =
      ∫ x, blockSum n (a n) x := by
    rw [(block_int n (a n)).2]
    simp only [a, mesh_phase, dft]
  simp_rw [he]
  obtain ⟨R, hr⟩ := hs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨C, hc⟩ := hs.exists_bound_of_continuous hf
  refine tendsto_integral_of_dominated_convergence
    ((Icc (-R - 1) (R + 1)).indicator (fun _ => C))
    (fun n => (block_int n (a n)).1.aestronglyMeasurable)
    ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne))
    (fun n => ae_of_all _ (block_bound f j R C hr hc n)) (ae_of_all _ ?_)
  intro x
  have hx : Tendsto (fun n : ℕ => (⌊x * Real.sqrt n⌋ : ℝ) * mesh n) atTop (𝓝 x) :=
    rounding x _ sqrt_top
  apply ((hf.continuousAt.tendsto.comp hx).mul
    (phase_cont.continuousAt.tendsto.comp (hx.mul hj))).congr'
  filter_upwards [eventually_gt_atTop 0, in_window x] with n hn hw
  rw [block_eval hn, if_pos hw]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_497312.main := by
  refine ⟨?_, torus_limit, ?_, line_limit⟩
  · intro θ
    refine ⟨fun n => ⌊θ * (n : ℝ)⌋, ?_⟩
    simp only [div_eq_mul_inv]
    exact rounding θ _ tendsto_natCast_atTop_atTop
  · intro ξ
    exact ⟨fun n => ⌊ξ * Real.sqrt n⌋, rounding ξ _ sqrt_top⟩

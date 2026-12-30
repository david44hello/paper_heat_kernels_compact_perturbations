-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem flow_scaled_kernel {μ : Measure E} (D : Data E) (A : Flow E μ)
    (H : FlowBounds D A) (U : E → ℝ) (hu : Valid U) (x y : E) (t : ℝ) (ht : 1 < t) :
    Real.exp (D.bot U * t) * D.K U x y t =
      Real.exp (D.bot U) * (Real.exp (D.bot U * (t - 1)) *
        ⟪A.row U x, A.T U (t - 1) (A.row U y)⟫) := by
  rw [H.kernel U hu x y t ht, ← mul_assoc, ← Real.exp_add,
    show D.bot U + D.bot U * (t - 1) = D.bot U * t by ring]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem flow_scaled_projection {μ : Measure E} (D : Data E) (A : Flow E μ)
    (H : FlowBounds D A) (U : E → ℝ) (hu : Valid U) (hs : SimpleState D A U)
    (x y : E) :
    Real.exp (D.bot U) *
      (⟪A.row U x, A.state U⟫ * ⟪A.row U y, A.state U⟫) =
        D.ground U x * D.ground U y := by
  rw [H.evaluation U hu hs x, H.evaluation U hu hs y]
  calc
    _ = (Real.exp (D.bot U) * Real.exp (-D.bot U / 2) *
          Real.exp (-D.bot U / 2)) * (D.ground U x * D.ground U y) := by ring
    _ = D.ground U x * D.ground U y := by
      rw [← Real.exp_add, ← Real.exp_add,
        show D.bot U + -D.bot U / 2 + -D.bot U / 2 = 0 by ring,
        Real.exp_zero, one_mul]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem kernel_upper {μ : Measure E} (D : Data E) (A : Flow E μ) (H : FlowBounds D A)
    (U : E → ℝ) (hu : Valid U) :
    ∃ M : ℝ, ∀ᶠ t : ℝ in atTop, ∀ x y, Real.exp (D.bot U * t) * D.K U x y t ≤ M := by
  obtain ⟨M, hM, hrow⟩ := H.row_bound U hu
  refine ⟨Real.exp (D.bot U) * (M * M), ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  intro x y
  rw [flow_scaled_kernel D A H U hu x y t ht]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (le_abs_self _).trans
    ((H.bound U hu (t - 1) (sub_pos.mpr ht) (A.row U x) (A.row U y)).trans
      (mul_le_mul (hrow x) (hrow y) (norm_nonneg _) hM))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem kernel_limit {μ : Measure E} (D : Data E) (A : Flow E μ) (H : FlowBounds D A)
    (U : E → ℝ) (c : ℝ) (hu : Valid U) (hc : Flat U c) (hl : D.bot U < c)
    (hs : SimpleState D A U) : GroundLimit D U := by
  obtain ⟨M, hM, hrow⟩ := H.row_bound U hu
  obtain ⟨δ, hδ, hgap⟩ := H.gap U c hu hc hl hs
  have hshift : Tendsto (fun t : ℝ => t - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b + 1)] with t ht
    exact le_sub_iff_add_le.mpr ht
  have hmul : Tendsto (fun t : ℝ => δ * (t - 1)) atTop atTop :=
    hshift.const_mul_atTop hδ
  have hdecay : Tendsto (fun t : ℝ => Real.exp (-δ * (t - 1)))
      atTop (𝓝 0) := by
    simp only [neg_mul]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  have hlim : Tendsto (fun t : ℝ => Real.exp (D.bot U) * (M * M) *
      Real.exp (-δ * (t - 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      hdecay.const_mul (Real.exp (D.bot U) * (M * M))
  intro ε hε
  have hsmall : ∀ᶠ t : ℝ in atTop,
      Real.exp (D.bot U) * (M * M) * Real.exp (-δ * (t - 1)) < ε :=
    hlim.eventually (gt_mem_nhds hε)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hsmall] with t ht herr
  intro x y
  rw [flow_scaled_kernel D A H U hu x y t ht,
    ← flow_scaled_projection D A H U hu hs x y,
    ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine lt_of_le_of_lt ?_ herr
  rw [mul_assoc (Real.exp (D.bot U)) (M * M)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (hgap (t - 1) (sub_pos.mpr ht) (A.row U x) (A.row U y)).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul (hrow x) (hrow y) (norm_nonneg _) hM)
      (Real.exp_pos _).le)

end Heat
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem row_sq_integral (D : Data E) (A : Flow E μ) (h : KernelFacts D A)
    (U : E → ℝ) (hu : Valid U) (t : ℝ) (ht : 0 < t) (x : E) :
    (∫ z, D.K U x z t ^ 2 ∂μ) = D.K U x x (t+t) := by
  rw [h.compose U hu x x t t ht ht]
  apply integral_congr_ae
  filter_upwards with z
  rw [pow_two, h.symm U hu z x t ht]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem ltwo_inner_integral (f g : Ltwo μ) :
    ⟪f, g⟫ = ∫ z, f z * g z ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards with z
  calc
    ⟪f z, g z⟫ = ⟪f z • (1 : ℝ), g z • (1 : ℝ)⟫ := by simp
    _ = f z * g z := by
      rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
      simp

omit [FiniteDimensional ℝ E] in
theorem row_mem (D : Data E) (A : Flow E μ) (b : Basic D) (h : KernelFacts D A)
    (U : E → ℝ) (hu : Valid U) (t : ℝ) (ht : 0 < t) (x : E) :
    (⇑(kernelRow D μ U t x)) =ᵐ[μ] fun y => D.K U x y t := by
  have hi : Integrable (fun z => D.K U x z t ^ 2) μ := by
    by_contra hn
    have he := row_sq_integral D A h U hu t ht x
    rw [integral_undef hn] at he
    exact (b.positive U hu x x (t+t) (add_pos ht ht)).ne he
  have hc : Continuous (fun z => D.K U x z t) := by
    exact (b.continuous U hu t ht).comp
      (show Continuous (fun z : E => (x, z)) from
        continuous_const.prodMk continuous_id)
  have hm : MemLp (fun z => D.K U x z t) 2 μ :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 hi
  simpa only [kernelRow, dite_eq_left hm] using hm.coeFn_toLp

theorem row_norm (D : Data E) (A : Flow E μ) (b : Basic D) (h : KernelFacts D A)
    (U : E → ℝ) (hu : Valid U) (t : ℝ) (ht : 0 < t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖kernelRow D μ U t x‖ ≤ M := by
  obtain ⟨C, _, hC⟩ := h.domination U hu (t+t) (add_pos ht ht)
  refine ⟨Real.sqrt (C * normalDensity (Module.finrank ℝ E) (t+t) (0 : E)),
    Real.sqrt_nonneg _, ?_⟩
  intro x
  have hs : ‖kernelRow D μ U t x‖ ^ 2 = D.K U x x (t+t) := by
    rw [← real_inner_self_eq_norm_sq, ltwo_inner_integral,
      ← row_sq_integral D A h U hu t ht x]
    apply integral_congr_ae
    filter_upwards [row_mem D A b h U hu t ht x] with z hz
    rw [hz, pow_two]
  calc
    ‖kernelRow D μ U t x‖ = Real.sqrt (‖kernelRow D μ U t x‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (C * normalDensity (Module.finrank ℝ E) (t+t) (0 : E)) := by
      apply Real.sqrt_le_sqrt
      rw [hs]
      simpa only [sub_self] using hC x x

theorem row_kernel (D : Data E) (A : Flow E μ) (b : Basic D) (h : KernelFacts D A)
    (U : E → ℝ) (hu : Valid U) (x y : E) (t : ℝ) (ht : 1 < t) :
    D.K U x y t = ⟪kernelRow D μ U (1/2) x,
      A.T U (t-1) (kernelRow D μ U (1/2) y)⟫ := by
  have hs : 0 < t - 1 := sub_pos.mpr ht
  have hh : (0 : ℝ) < 1/2 := by norm_num
  have hy (z : E) :
      asIntegral D U (t-1) (kernelRow D μ U (1/2) y) z =
        D.K U z y ((t-1) + 1/2) := by
    rw [asIntegral, h.compose U hu z y (t-1) (1/2) hs hh]
    apply integral_congr_ae
    filter_upwards [row_mem D A b h U hu (1/2) hh y] with w hw
    exact congrArg (fun a : ℝ => D.K U z w (t-1) * a)
      (hw.trans (h.symm U hu y w (1/2) hh))
  calc
    D.K U x y t = D.K U x y (1/2 + ((t-1) + 1/2)) := by
      exact congrArg (D.K U x y) (by ring)
    _ = ∫ z, D.K U x z (1/2) * D.K U z y ((t-1) + 1/2) ∂μ :=
      h.compose U hu x y (1/2) ((t-1) + 1/2) hh (add_pos hs hh)
    _ = ⟪kernelRow D μ U (1/2) x,
        A.T U (t-1) (kernelRow D μ U (1/2) y)⟫ := by
      rw [ltwo_inner_integral]
      apply integral_congr_ae
      filter_upwards [row_mem D A b h U hu (1/2) hh x,
        h.action U hu (t-1) hs (kernelRow D μ U (1/2) y)] with z hx hz
      exact congrArg₂ (fun a b : ℝ => a * b) hx.symm (hz.trans (hy z)).symm

end Heat
end

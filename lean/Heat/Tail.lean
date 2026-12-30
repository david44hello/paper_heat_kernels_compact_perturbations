-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] in
theorem gaussian_tail (μ : Measure E) (g : E → ℝ) (m : E) (ρ R A : ℝ)
    (hρ : R < ρ) (hm : ‖m‖ ≤ R) (hg : ∀ z, 0 ≤ g z) (hi : Integrable g μ)
    (hi2 : Integrable (fun z => ‖z-m‖^2 * g z) μ)
    (h2 : (∫ z, ‖z-m‖^2 * g z ∂μ) ≤ A) :
    (∫ z in {z : E | ρ ≤ ‖z‖}, g z ∂μ) ≤ A / (ρ-R)^2 := by
  have hpos : 0 < ρ - R := sub_pos.mpr hρ
  have hs : MeasurableSet {z : E | ρ ≤ ‖z‖} :=
    measurableSet_le measurable_const measurable_norm
  rw [le_div_iff₀ (pow_pos hpos 2), mul_comm, ← integral_const_mul]
  calc
    (∫ z in {z : E | ρ ≤ ‖z‖}, (ρ - R)^2 * g z ∂μ)
        ≤ ∫ z in {z : E | ρ ≤ ‖z‖}, ‖z - m‖^2 * g z ∂μ := by
      refine setIntegral_mono_on (hi.const_mul _).integrableOn hi2.integrableOn hs ?_
      intro z hz
      change ρ ≤ ‖z‖ at hz
      have ht : ‖z‖ ≤ ‖z - m‖ + ‖m‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z - m) m
      have hle : ρ - R ≤ ‖z - m‖ := by linarith
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le hle 2) (hg z)
    _ ≤ ∫ z, ‖z - m‖^2 * g z ∂μ := by
      exact setIntegral_le_integral hi2
        (Filter.Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (hg z))
    _ ≤ A := h2

end Heat
end

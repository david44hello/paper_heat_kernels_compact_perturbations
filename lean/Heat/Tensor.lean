-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs
public import Heat.Core

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {n : ℕ}

theorem free_product (L : Data ℝ) (N : Data (Space n)) (D : Data (Space (n+1)))
    (T : TensorLaw L N D) : ProductFormula L D := by
  have hzero (v : ℝ → ℝ) : splitPotential v (0 : Space n → ℝ) = v ∘ coord (n+1) := by
    ext x
    simp [splitPotential]
  constructor
  · intro v hv t ht
    refine ⟨normalDensity n t (0 : Space n), ?_, fun x => ?_⟩
    · unfold normalDensity
      positivity
    · have hk := T.kernel v 0 hv valid_zero x x t ht
      rw [hzero, T.free _ _ t ht, sub_self] at hk
      exact hk
  · intro v hv
    have hsp := T.spectrum v 0 hv valid_zero
    rw [hzero, T.free_spectrum] at hsp
    simpa using hsp

end Heat
end

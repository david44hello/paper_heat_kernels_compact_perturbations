-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Local
public import Heat.Spectral
public import Heat.Representative
public import Heat.Projection
public import Heat.Tensor
public import Heat.Lift

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable {D : Data E} {A : Flow E μ} {Q : Form E μ} {ess : (E → ℝ) → Set ℝ}

theorem AnalysisFacts.bounds (H : AnalysisFacts D A Q ess) :
    FlowBounds (regular D A) (observed D A) := by
  have hh : (0:ℝ) < 1/2 := by norm_num
  refine ⟨fun U hu x => row_mem D A H.basic H.kernels U hu (1/2) hh x,
    fun U hu => row_norm D A H.basic H.kernels U hu (1/2) hh,
    fun U hu => row_kernel D A H.basic H.kernels U hu,
    fun U hu => matrix_bound D A H.calculus U hu, ?_, ?_⟩
  · intro U _ _ x
    change ⟪kernelRow D μ U (1/2) x, A.state U⟫ =
      Real.exp (-D.bot U / 2) * (Real.exp (D.bot U / 2) * ⟪kernelRow D μ U (1/2) x, A.state U⟫)
    rw [← mul_assoc, ← Real.exp_add, show -D.bot U / 2 + D.bot U / 2 = 0 by ring,
      Real.exp_zero, one_mul]
  · intro U c hu hc hl hs
    exact projection_bound D A H.calculus U hu (A.state U) hs.eigen hs.normalized hs.simple
      (isolated_bottom H.states U hu c hc hl)

theorem AnalysisFacts.locality (H : AnalysisFacts D A Q ess) : LocalBound D :=
  local_bound D μ H.order H.free H.duhamel

theorem AnalysisFacts.comparison [μ.IsOpenPosMeasure] (H : AnalysisFacts D A Q ess) :
    GapLaw D := by
  intro U V hu hv huv hn c hf hf' hlt
  exact gap_law (regular D A) (observed D A) H.bounds H.spectral U V hu hv huv hn c hf hf' hlt

theorem line_example {L : Data ℝ} {F : Flow ℝ volume} {Q₁ : Form ℝ volume}
    {ess₁ : (ℝ → ℝ) → Set ℝ} (H : AnalysisFacts L F Q₁ ess₁)
    (ode : LineRegularity L F) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ Box v ∧ Decays v ∧ v 0 = 1 ∧ Oscillates L v 1 := by
  have b := H.basic
  have br : Basic (regular L F) :=
    ⟨b.positive,b.continuous,b.anti,b.bottom_mono,b.bottom_nonneg,b.domain⟩
  exact one_dimensional (regular L F) br H.locality
    (ground_law (regular L F) (observed L F) H.bounds H.spectral) (line_of_regular H ode)

end Heat
end

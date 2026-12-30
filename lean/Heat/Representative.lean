-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Regular
public import Heat.SmoothRows
public import Heat.BoundDerivative

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable {D : Data E} {A : Flow E μ} {Q : Form E μ} {ess : (E → ℝ) → Set ℝ}

theorem simple_state [μ.IsOpenPosMeasure] (H : AnalysisFacts D A Q ess)
    (U : E → ℝ) (hu : Valid U) (c : ℝ) (hc : Flat U c) (hl : D.bot U < c) :
    SimpleState (regular D A) (observed D A) U := by
  obtain ⟨hpos,hn,hm,hsp⟩ := H.states.ground U hu (H.states.minimum U hu)
    (below_essential H.states U hu c hc hl)
  refine ⟨?_, ?_, regular_value H U hu hm, hn, hm, hsp⟩
  · have hrow := row_smooth D H.basic U hu _ (half_time_pair H U hu)
    exact continuous_const.mul (hrow.inner continuous_const)
  · intro x
    apply mul_pos (Real.exp_pos _)
    refine inner_strict_pos _ _ ?_ hpos
    filter_upwards [row_mem D A H.basic H.kernels U hu (1/2) (by norm_num) x] with y hy
    rw [hy]
    exact H.order.positive U hu x y _ (by norm_num)

theorem AnalysisFacts.spectral [μ.IsOpenPosMeasure] (H : AnalysisFacts D A Q ess) :
    SpectralFacts (regular D A) (observed D A) := by
  constructor
  · intro U c hu hf hl
    exact simple_state H U hu c hf hl
  · intro U V hu hv hs
    have hf : FormFacts (regular D A) Q :=
      ⟨H.form.rayleigh, H.form.integrable, H.form.dirichlet⟩
    exact compare_energy (regular D A) (observed D A) Q hf H.energy U V hu hv hs

theorem pointwise_bound (H : AnalysisFacts D A Q ess)
    (U : E → ℝ) (hu : Valid U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |(regular D A).ground U x| ≤ M := by
  obtain ⟨M, hM, hrow⟩ := row_norm D A H.basic H.kernels U hu (1/2) (by norm_num)
  refine ⟨Real.exp (D.bot U / 2) * (M * ‖A.state U‖), by positivity, fun x => ?_⟩
  change |Real.exp (D.bot U / 2) * ⟪kernelRow D μ U (1/2) x, A.state U⟫| ≤ _
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hrow x) (norm_nonneg _))

theorem line_of_regular {L : Data ℝ} {F : Flow ℝ volume} {Q₁ : Form ℝ volume}
    {ess₁ : (ℝ → ℝ) → Set ℝ} (H : AnalysisFacts L F Q₁ ess₁)
    (ode : LineRegularity L F) : LineFacts (regular L F) := by
  constructor
  intro U c hu hf hl e he
  have hs := simple_state H U hu c hf hl
  let v := (regular L F).ground U
  obtain ⟨p, hd, hp⟩ := ode U hu v hs.continuous (F.state U) hs.eigen hs.representative e he
  obtain ⟨M,hM,hb⟩ := pointwise_bound H U hu
  obtain ⟨C,hC⟩ := hu.2
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hv : ∀ s : ℝ, |v (s • e)| ≤ M := fun s => hb _
  refine ⟨p,hd,hp,⟨M,hv⟩,?_⟩
  refine bounded_derivative _ p _ hd hp ⟨M,hM,hv⟩ ⟨(C + |L.bot U|) * M, by positivity, ?_⟩
  intro x
  rw [abs_mul]
  have hc := (abs_sub (U (x • e)) (L.bot U)).trans (add_le_add (hC _) le_rfl)
  exact mul_le_mul hc (hv x) (abs_nonneg _) (by positivity)

end Heat
end

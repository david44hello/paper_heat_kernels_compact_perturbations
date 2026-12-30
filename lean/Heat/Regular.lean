-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Rows
public import Heat.Forms
public import Heat.Green
public import Heat.Core

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable {D : Data E} {A : Flow E μ} {Q : Form E μ} {ess : (E → ℝ) → Set ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem basic_estimates (D : Data E) (Q : Form E μ) (ho : OrderLaws D) (hq : FormFacts D Q) :
    Basic D :=
  ⟨ho.positive, ho.continuous, ho.anti, ho.bottom_mono, ho.bottom_nonneg, domain_from_trial D Q hq⟩

theorem AnalysisFacts.basic (H : AnalysisFacts D A Q ess) : Basic D :=
  basic_estimates D Q H.order H.form

omit [MeasurableSpace E] [BorelSpace E] in
theorem flat_limit {U : E → ℝ} {c : ℝ} (hf : Flat U c) :
    Tendsto U (cocompact E) (𝓝 c) := by
  obtain ⟨R, hR⟩ := hf
  apply (tendsto_const_nhds (x := c)).congr'
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop R)] with x hx
  exact (hR x hx).symm

omit [BorelSpace E] in
theorem below_essential (hs : BoundStates D A ess) (U : E → ℝ) (hu : Valid U) (c : ℝ)
    (hf : Flat U c) (hlt : D.bot U < c) : D.bot U ∉ ess U := by
  rw [hs.essential U c hu (flat_limit hf)]
  exact not_le.mpr hlt

theorem isolated_bottom (hs : BoundStates D A ess) (U : E → ℝ) (hu : Valid U) (c : ℝ)
    (hf : Flat U c) (hlt : D.bot U < c) : Isolated (D.spec U) (D.bot U) := by
  obtain ⟨δ,hδ,hsep⟩ := hs.isolated U hu (D.bot U) (hs.minimum U hu)
    (below_essential hs U hu c hf hlt)
  refine ⟨δ, hδ, fun x hx hn => ?_⟩
  have hmin : D.bot U ≤ x := csInf_le (hs.semibounded U hu) hx
  have hl := hsep x hx hn
  rw [abs_of_nonneg (sub_nonneg.mpr hmin)] at hl
  linarith

theorem half_time_pair (H : AnalysisFacts D A Q ess) (U : E → ℝ) (hu : Valid U)
    (x y : E) : ⟪kernelRow D μ U (1/2) x, kernelRow D μ U (1/2) y⟫ = D.K U x y 1 := by
  have ht : (0 : ℝ) < 1/2 := by norm_num
  have eq := H.kernels.compose U hu x y (1/2) (1/2) ht ht
  rw [show (1:ℝ)/2 + 1/2 = 1 by norm_num] at eq
  rw [eq, ltwo_inner_integral]
  apply integral_congr_ae
  filter_upwards [row_mem D A H.basic H.kernels U hu (1/2) ht x,
    row_mem D A H.basic H.kernels U hu (1/2) ht y] with z hx hy
  exact congrArg₂ (fun a b : ℝ => a*b) hx (hy.trans (H.kernels.symm U hu y z (1/2) ht))

theorem regular_value (H : AnalysisFacts D A Q ess) (U : E → ℝ) (hu : Valid U)
    (hm : BottomMode D A U (A.state U)) :
    (⇑(A.state U)) =ᵐ[μ] (regular D A).ground U := by
  have ht : (0 : ℝ) < 1/2 := by norm_num
  have hT := H.kernels.action U hu (1/2) ht (A.state U)
  rw [hm _ ht] at hT
  have hae := (Lp.coeFn_smul (Real.exp (-D.bot U * (1/2))) (A.state U)).symm.trans hT
  filter_upwards [hae] with x hx
  have hi : ⟪kernelRow D μ U (1/2) x, A.state U⟫ = asIntegral D U (1/2) (A.state U) x := by
    rw [ltwo_inner_integral, asIntegral]
    apply integral_congr_ae
    filter_upwards [row_mem D A H.basic H.kernels U hu (1/2) ht x] with y hy
    exact congrArg (fun a : ℝ => a * A.state U y) hy
  change Real.exp (-D.bot U * (1/2)) * A.state U x = _ at hx
  change A.state U x = Real.exp (D.bot U / 2) * _
  rw [hi, ← hx, ← mul_assoc, ← Real.exp_add]
  rw [show D.bot U / 2 + -D.bot U * (1/2) = 0 by ring, Real.exp_zero, one_mul]

end Heat
end

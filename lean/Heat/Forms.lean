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

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem domain_from_trial (D : Data E) (Q : Form E μ) (h : FormFacts D Q) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 1 ≤ L ∧ ∀ U, Valid U →
      ∀ z : E, (∀ x, ‖x-z‖ ≤ L → U x = 0) → D.bot U < ε := by
  intro ε hε
  obtain ⟨C, _, hdir⟩ := h.dirichlet
  let L : ℝ := max 1 (C / ε + 1)
  have hL : 1 ≤ L := le_max_left _ _
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hdiv : C / ε < L := by
    have hmax : C / ε + 1 ≤ L := le_max_right _ _
    linarith
  have hsq : L ≤ L^2 := by
    nlinarith [sq_nonneg (L - 1)]
  have hsmall : C / L^2 < ε := by
    rw [div_lt_iff₀ (pow_pos hLp 2), mul_comm ε]
    exact (div_lt_iff₀ hε).mp (hdiv.trans_le hsq)
  refine ⟨L, hL, ?_⟩
  intro U hu z hz
  obtain ⟨f, hf, hsupport, henergy⟩ := hdir z L hLp
  have hpot : potentialTerm U f = 0 := by
    unfold potentialTerm
    apply integral_eq_zero_of_ae
    filter_upwards [hsupport] with x hx
    change U x * (f x)^2 = 0
    by_cases hball : ‖x-z‖ ≤ L
    · simp [hz x hball]
    · simp [hx (lt_of_not_ge hball)]
  have hr := h.rayleigh U hu f hf
  rw [hpot, add_zero] at hr
  exact (hr.trans henergy).trans_lt hsmall

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem compare_energy (D : Data E) (A : Flow E μ) (Q : Form E μ)
    (h : FormFacts D Q) (he : EigenEnergy D A Q) (U V : E → ℝ)
    (hu : Valid U) (hv : Valid V) (hs : SimpleState D A V) :
    Integrable (fun x => (V x - U x) * (D.ground V x)^2) μ ∧
    D.bot U ≤ D.bot V - ∫ x, (V x - U x) * (D.ground V x)^2 ∂μ := by
  let f : Ltwo μ := A.state V
  obtain ⟨hf, hV⟩ := he V hv f hs.eigen hs.normalized
  have hU := h.rayleigh U hu f hf
  have hiU := h.integrable U hu f
  have hiV := h.integrable V hv f
  have hdiff :
      (fun x => (V x - U x) * (D.ground V x)^2) =ᵐ[μ]
      (fun x => V x * (f x)^2 - U x * (f x)^2) := by
    filter_upwards [hs.representative] with x hx
    change f x = D.ground V x at hx
    simp only [hx, sub_mul]
  refine ⟨(hiV.sub hiU).congr hdiff.symm, ?_⟩
  rw [integral_congr_ae hdiff, integral_sub hiV hiU]
  change D.bot U ≤ D.bot V - (potentialTerm V f - potentialTerm U f)
  linarith only [hU, hV]

end Heat
end

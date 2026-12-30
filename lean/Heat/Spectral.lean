-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.FlowBounds
public import Heat.GroundBounds

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

theorem ground_law (D : Data E) (A : Flow E μ) (H : FlowBounds D A)
    (sf : SpectralFacts D A) : GroundLaw D := by
  intro U hu c hc hl
  have h := sf.discrete U c hu hc hl
  exact ⟨h.continuous, h.positive, kernel_limit D A H U c hu hc hl h⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem strict_shift [μ.IsOpenPosMeasure] (D : Data E) (A : Flow E μ) (sf : SpectralFacts D A)
    (U V : E → ℝ) (hu : Valid U) (hv : Valid V) (hUV : U ≤ V) (hne : U ≠ V)
    (c : ℝ) (hf : Flat V c) (hlt : D.bot U < c) : D.bot U < D.bot V := by
  by_cases hb : D.bot V < c
  · have hs := sf.discrete V c hv hf hb
    obtain ⟨hi, htrial⟩ := sf.trial U V hu hv hs
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
    have hn : 0 < V x - U x := sub_pos.mpr (lt_of_le_of_ne (hUV x) hx)
    have hpos : 0 < ∫ z, (V z - U z) * (D.ground V z)^2 ∂μ := by
      exact integral_pos_of_integrable_nonneg_ne_zero
        ((hv.1.sub hu.1).mul (hs.continuous.pow 2)) hi
        (fun y => mul_nonneg (sub_nonneg.mpr (hUV y)) (sq_nonneg _))
        (mul_pos hn (pow_pos (hs.positive x) 2)).ne'
    exact htrial.trans_lt (sub_lt_self _ hpos)
  · exact hlt.trans_le (le_of_not_gt hb)

theorem gap_law [μ.IsOpenPosMeasure] (D : Data E) (A : Flow E μ)
    (H : FlowBounds D A) (sf : SpectralFacts D A) : GapLaw D := by
  intro U V hu hv huv hn c hf hf' hlt
  obtain ⟨hc,hp,hl⟩ := ground_law D A H sf U hu c hf hlt
  exact gap_of_ground D U V hp hc hl
    (strict_shift D A sf U V hu hv huv hn c hf' hlt) (kernel_upper D A H V hv)

/-- Lemma 2.2. The convergence in the first part is uniform on the entire space.
The eventual exponential comparison in the second part holds on every fixed ball. -/
theorem spectral_gap [μ.IsOpenPosMeasure] (D : Data E) (A : Flow E μ)
    (H : FlowBounds D A) (sf : SpectralFacts D A)
    (U V : E → ℝ) (hu : Valid U) (hv : Valid V) (huv : U ≤ V) (hn : U ≠ V)
    (c : ℝ) (hf : Flat U c) (hf' : Flat V c) (hlt : D.bot U < c) :
    (SimpleState D A U ∧ GroundLimit D U) ∧ GapComparison D U V :=
  ⟨⟨sf.discrete U c hu hf hlt, (ground_law D A H sf U hu c hf hlt).2.2⟩,
    gap_law D A H sf U V hu hv huv hn c hf hf' hlt⟩

end Heat
end

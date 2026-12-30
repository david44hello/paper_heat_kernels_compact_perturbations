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
theorem row_smooth (D : Data E) (b : Basic D) (U : E → ℝ) (hu : Valid U)
    (r : E → Ltwo μ) (hr : ∀ x y, ⟪r x, r y⟫ = D.K U x y 1) :
    Continuous r := by
  have hK := b.continuous U hu 1 one_pos
  rw [continuous_iff_continuousAt]
  intro y
  have hxx : Continuous (fun x => D.K U x x 1) :=
    hK.comp (continuous_id.prodMk continuous_id)
  have hxy : Continuous (fun x => D.K U x y 1) :=
    hK.comp (continuous_id.prodMk continuous_const)
  have heq : (fun x => dist (r x) (r y)) =
      (fun x => Real.sqrt (D.K U x x 1 - 2 * D.K U x y 1 + D.K U y y 1)) := by
    funext x
    rw [dist_eq_norm, ← hr x x, ← hr x y, ← hr y y,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ← norm_sub_sq_real, Real.sqrt_sq (norm_nonneg _)]
  have hd : Continuous (fun x => dist (r x) (r y)) := by
    rw [heq]
    exact Real.continuous_sqrt.comp
      ((hxx.sub (continuous_const.mul hxy)).add continuous_const)
  have ht : Tendsto (fun x => dist (r x) (r y)) (𝓝 y)
      (𝓝 (dist (r y) (r y))) := hd.continuousAt
  rw [dist_self] at ht
  exact tendsto_iff_dist_tendsto_zero.mpr ht

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem inner_strict_pos [μ.IsOpenPosMeasure] (f g : Ltwo μ)
    (hf : ∀ᵐ z ∂μ, 0 < f z) (hg : ∀ᵐ z ∂μ, 0 < g z) :
    0 < ⟪f, g⟫ := by
  have hpos : ∀ᵐ z ∂μ, 0 < ⟪f z, g z⟫ := by
    filter_upwards [hf, hg] with z hzf hzg
    rw [Real.inner_apply]
    positivity
  have hnonneg : 0 ≤ᵐ[μ] (fun z => ⟪f z, g z⟫) :=
    hpos.mono fun _ hz => hz.le
  have hint : Integrable (fun z => ⟪f z, g z⟫) μ := by
    apply MeasureTheory.L2.integrable_inner
  rw [MeasureTheory.L2.inner_def]
  apply (integral_pos_iff_support_of_nonneg_ae hnonneg hint).mpr
  have hμ : 0 < μ (Set.univ : Set E) :=
    isOpen_univ.measure_pos μ Set.univ_nonempty
  refine lt_of_lt_of_le hμ (measure_mono_ae ?_)
  filter_upwards [hpos] with z hz
  intro _
  exact hz.ne'

end Heat
end

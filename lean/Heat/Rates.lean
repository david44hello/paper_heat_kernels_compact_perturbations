-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Any prescribed subexponential factor is beaten by an admissible rate. -/
theorem beat_subexponential (f : ℝ → ℝ) (hf : ∀ t > 0, 1 ≤ f t)
    (hl : Tendsto (fun t => Real.log (f t) / t) atTop (𝓝 0))
    (hp : ∀ t > 0, 0 < rate t) (hz : Tendsto rate atTop (𝓝 0))
    (he : Tendsto (fun t : ℝ => Real.exp (-rate t * t)) atTop (𝓝 0)) :
    ∃ w : ℝ → ℝ, (∀ t > 0, 0 < w t) ∧ Tendsto w atTop (𝓝 0) ∧
      Tendsto (fun t => Real.exp (w t * t) / f t) atTop atTop := by
  refine ⟨fun t => Real.log (f t) / t + rate t, ?_, ?_, ?_⟩
  · intro t ht
    exact add_pos_of_nonneg_of_pos
      (div_nonneg (Real.log_nonneg (hf t ht)) ht.le) (hp t ht)
  · simpa only [zero_add] using hl.add hz
  · refine tendsto_atTop.2 ?_
    intro M
    have hM : 0 < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      he.eventually (Iio_mem_nhds (inv_pos.mpr hM))] with t ht h
    change Real.exp (-rate t * t) < (max 1 M)⁻¹ at h
    rw [neg_mul, Real.exp_neg] at h
    have hbound : M ≤ Real.exp (rate t * t) :=
      (le_max_right (1 : ℝ) M).trans
        ((inv_lt_inv₀ (Real.exp_pos _) hM).mp h).le
    have hft : 0 < f t := lt_of_lt_of_le zero_lt_one (hf t ht)
    change M ≤ Real.exp ((Real.log (f t) / t + rate t) * t) / f t
    rw [le_div_iff₀ hft, add_mul, div_mul_cancel₀ _ ht.ne',
      Real.exp_add, Real.exp_log hft, mul_comm (f t)]
    exact mul_le_mul_of_nonneg_right hbound hft.le

theorem ratio_below_exponential (f g : ℝ → ℝ) (hf : ∀ t > 0, 0 < f t)
    (hg : ∀ t > 0, 0 < g t)
    (hl : Tendsto (fun t => Real.log (f t) / t) atTop (𝓝 0))
    (hk : Tendsto (fun t => Real.log (g t) / t) atTop (𝓝 0)) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, Real.exp (-c*t) < f t / g t ∧ f t / g t < Real.exp (c*t) := by
  have hd : Tendsto (fun t => Real.log (f t) / t - Real.log (g t) / t)
      atTop (𝓝 0) := by
    simpa only [sub_zero] using hl.sub hk
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hd.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hc) hc)] with t ht h
  change -c < Real.log (f t) / t - Real.log (g t) / t ∧
    Real.log (f t) / t - Real.log (g t) / t < c at h
  rw [← sub_div, ← Real.log_div (hf t ht).ne' (hg t ht).ne'] at h
  have h₁ := Real.exp_lt_exp.mpr ((lt_div_iff₀ ht).mp h.1)
  have h₂ := Real.exp_lt_exp.mpr ((div_lt_iff₀ ht).mp h.2)
  rw [Real.exp_log (div_pos (hf t ht) (hg t ht))] at h₁ h₂
  exact ⟨h₁, h₂⟩

end Heat
end

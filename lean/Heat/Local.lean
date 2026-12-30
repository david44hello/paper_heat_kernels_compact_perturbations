-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Core
public import Heat.Defs
public import Heat.Bridge
public import Heat.Tail

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

private theorem bridge_variance {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    2 * (s*(t-s)/t) ≤ t / 2 := by
  have ht := hs.trans hst
  field_simp
  nlinarith [sq_nonneg (2*s-t)]

omit [FiniteDimensional ℝ E] in
private theorem local_integrand (D : Data E) (h : OrderLaws D) (μ : Measure E)
    (g : GaussianFacts D μ) (du : Duhamel D μ)
    (U V : E → ℝ) (hu : Valid U) (hv : Valid V) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hd : ∀ z, |U z - V z| ≤ 1) (ρ R : ℝ) (hr : R < ρ)
    (ha : ∀ z, ‖z‖ < ρ → U z = V z)
    (x y : E) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (t s : ℝ) (hs : 0 < s) (hst : s < t) :
    |∫ z, interaction D U V x y t s z ∂μ| ≤
      (Module.finrank ℝ E : ℝ) * (t/2) / (ρ-R)^2 * D.K 0 x y t := by
  let d := Module.finrank ℝ E
  let u := s*(t-s)/t
  let m := center x y s t
  let G (z : E) := normalDensity d u (z-m)
  let S := {z : E | ρ ≤ ‖z‖}
  have ht := hs.trans hst
  have hts := sub_pos.mpr hst
  have hu0 : 0 < u := by unfold u; positivity
  have hmeas : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hpos := (h.positive 0 valid_zero x y t ht).le
  have hgi : Integrable G μ := g.integrable m u hu0
  have hgn : ∀ z, 0 ≤ G z := by
    intro z
    unfold G normalDensity
    positivity
  have bound : (∫ z in S, G z ∂μ) ≤ (d : ℝ) * (t/2) / (ρ-R)^2 := by
    obtain ⟨hi, hi'⟩ := g.square m u hu0
    refine gaussian_tail μ G m ρ R _ hr (center_norm x y s t R hs hst hx hy) hgn hgi hi ?_
    exact hi'.le.trans (mul_le_mul_of_nonneg_left (bridge_variance hs hst) (by positivity))
  calc
    _ ≤ ∫ z, |interaction D U V x y t s z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z, S.indicator G z * D.K 0 x y t ∂μ := by
      refine integral_mono (du.space U V hu hv x y t s hs hst).abs
        ((hgi.indicator hmeas).mul_const _) ?_
      intro z
      change |interaction D U V x y t s z| ≤ S.indicator G z * D.K 0 x y t
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz]
        have ht1 := h.positive U hu x z s hs
        have ht2 := h.positive V hv z y (t-s) hts
        have hfree : G z * D.K 0 x y t = D.K 0 x z s * D.K 0 z y (t-s) := by
          rw [g.free x y t ht, g.free x z s hs, g.free z y (t-s) hts,
            bridge_product _ x y z s t hs hst, mul_comm]
        rw [hfree, interaction, abs_mul, abs_of_pos (mul_pos ht1 ht2), abs_sub_comm]
        refine (mul_le_of_le_one_left (mul_pos ht1 ht2).le (hd z)).trans ?_
        exact mul_le_mul (h.anti 0 U valid_zero hu hU x z s hs)
          (h.anti 0 V valid_zero hv hV z y (t-s) hts) ht2.le (h.positive 0 valid_zero x z s hs).le
      · have hlt : ‖z‖ < ρ := lt_of_not_ge hz
        simp [interaction, ha z hlt, indicator_of_notMem hz]
    _ ≤ _ := by
      rw [integral_mul_const, integral_indicator hmeas]
      exact mul_le_mul_of_nonneg_right bound hpos

omit [FiniteDimensional ℝ E] in
/-- Lemma 2.1. Local comparison of bounded nonnegative continuous potentials. -/
theorem local_bound (D : Data E) (μ : Measure E) (h : OrderLaws D)
    (g : GaussianFacts D μ) (du : Duhamel D μ) : LocalBound D := by
  intro U V hu hv hU hV hd ρ R hr ha x y hx hy t ht
  let C := (Module.finrank ℝ E : ℝ) * (t / 2) / (ρ-R)^2 * D.K 0 x y t
  have hfin : volume (Ioo (0:ℝ) t) ≠ ⊤ := by simp [Real.volume_Ioo]
  rw [du.formula U V hu hv x y t ht]
  calc
    _ ≤ ∫ s in Ioo (0:ℝ) t, |∫ z, interaction D U V x y t s z ∂μ| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _ in Ioo (0:ℝ) t, C := by
      exact setIntegral_mono_on (du.time U V hu hv x y t ht).abs (integrableOn_const hfin)
        measurableSet_Ioo (fun s hs => local_integrand D h μ g du U V hu hv hU hV hd
          ρ R hr ha x y hx hy t s hs.1 hs.2)
    _ = _ := by
      rw [setIntegral_const]
      simp only [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ht.le,
        smul_eq_mul, C]
      rw [div_mul_eq_div_div]
      ring

end Heat
end

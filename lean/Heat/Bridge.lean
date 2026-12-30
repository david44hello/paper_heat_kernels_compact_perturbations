-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma bridge_factor (d : ℕ) (s t : ℝ) (hs : 0 < s) (hst : s < t) :
    (Real.sqrt (4 * Real.pi * s))⁻¹ ^ d *
      (Real.sqrt (4 * Real.pi * (t - s)))⁻¹ ^ d =
    (Real.sqrt (4 * Real.pi * t))⁻¹ ^ d *
      (Real.sqrt (4 * Real.pi * (s * (t - s) / t)))⁻¹ ^ d := by
  have ht : 0 < t := hs.trans hst
  have h :
      (4 * Real.pi * s) * (4 * Real.pi * (t - s)) =
      (4 * Real.pi * t) * (4 * Real.pi * (s * (t - s) / t)) := by
    field_simp
  rw [← mul_pow, ← mul_pow, ← mul_inv, ← mul_inv,
    ← Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi * s),
    ← Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi * t), h]

private lemma bridge_exponent (x y z : E) (s t : ℝ) (hs : 0 < s) (hst : s < t) :
    -‖x - z‖ ^ 2 / (4 * s) + -‖z - y‖ ^ 2 / (4 * (t - s)) =
    -‖x - y‖ ^ 2 / (4 * t) +
      -‖z - center x y s t‖ ^ 2 / (4 * (s * (t - s) / t)) := by
  have ht : 0 < t := hs.trans hst
  have hts : 0 < t - s := sub_pos.mpr hst
  unfold center
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_sub_left,
    inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x y, real_inner_comm x z, real_inner_comm y z]
  field_simp; ring

theorem bridge_product (d : ℕ) (x y z : E) (s t : ℝ) (hs : 0 < s) (hst : s < t) :
    normalDensity d s (x-z) * normalDensity d (t-s) (z-y) =
    normalDensity d t (x-y) * normalDensity d (s*(t-s)/t) (z - center x y s t) := by
  unfold normalDensity
  conv_lhs => rw [mul_mul_mul_comm, ← Real.exp_add]
  conv_rhs => rw [mul_mul_mul_comm, ← Real.exp_add]
  rw [bridge_factor d s t hs hst, bridge_exponent x y z s t hs hst]

theorem center_norm (x y : E) (s t R : ℝ) (hs : 0 < s) (hst : s < t)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) : ‖center x y s t‖ ≤ R := by
  have ht : 0 < t := hs.trans hst
  have h₁ : 0 ≤ (t - s) / t := div_nonneg (sub_nonneg.mpr hst.le) ht.le
  have h₂ : 0 ≤ s / t := div_nonneg hs.le ht.le
  unfold center
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h₁, Real.norm_of_nonneg h₂]
  calc
    _ ≤ (t - s) / t * R + s / t * R :=
      add_le_add (mul_le_mul_of_nonneg_left hx h₁)
        (mul_le_mul_of_nonneg_left hy h₂)
    _ = R := by field_simp; ring

end Heat
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

theorem bounded_derivative (f p q : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (p x) x)
    (hp : ∀ x, HasDerivAt p (q x) x)
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M)
    (hq : ∃ N : ℝ, 0 ≤ N ∧ ∀ x, |q x| ≤ N) :
    ∃ B : ℝ, ∀ x, |p x| ≤ B := by
  obtain ⟨M, _, hM⟩ := hb
  obtain ⟨N, hN0, hN⟩ := hq
  have hfc : Continuous f :=
    continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hpc : Continuous p :=
    continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  refine ⟨2 * M + N, ?_⟩
  intro x
  have hx : x < x + 1 := by linarith
  obtain ⟨c, hc, he⟩ :=
    exists_hasDerivAt_eq_slope (f := f) (f' := p) hx
      hfc.continuousOn (fun t _ => hf t)
  have heq : p c = f (x + 1) - f x := by
    simpa only [slope_def_field, show x + 1 - x = 1 by ring, div_one] using he
  have hbound : |p c| ≤ 2 * M := by
    rw [heq]
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hM (x + 1))
    obtain ⟨h₃, h₄⟩ := abs_le.mp (hM x)
    apply abs_le.mpr
    constructor <;> linarith
  obtain ⟨d, _, hd⟩ :=
    exists_hasDerivAt_eq_slope (f := p) (f' := q) hc.1
      hpc.continuousOn (fun t _ => hp t)
  have hpos : 0 < c - x := sub_pos.mpr hc.1
  have hlen : c - x ≤ 1 := by linarith [hc.2]
  have hdq : q d = (p c - p x) / (c - x) := by
    simpa only [slope_def_field] using hd
  have hdiff : p c - p x = q d * (c - x) :=
    ((eq_div_iff hpos.ne').mp hdq).symm
  have hdiff_bound : |p c - p x| ≤ N := by
    rw [hdiff, abs_mul, abs_of_pos hpos]
    calc
      |q d| * (c - x) ≤ N * (c - x) :=
        mul_le_mul_of_nonneg_right (hN d) hpos.le
      _ ≤ N := mul_le_of_le_one_right hN0 hlen
  obtain ⟨h₁, h₂⟩ := abs_le.mp hbound
  obtain ⟨h₃, h₄⟩ := abs_le.mp hdiff_bound
  apply abs_le.mpr
  constructor <;> linarith

end Heat
end

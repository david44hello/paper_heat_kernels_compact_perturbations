-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem valid_box {U : E → ℝ} (hc : Continuous U) (hb : Box U) : Valid U := by
  refine ⟨hc, 1, fun x => ?_⟩
  rw [abs_of_nonneg (hb x).1]
  exact (hb x).2

theorem Stage.valid (a : Stage E) : Valid a.u := valid_box a.smooth.continuous a.box

omit [InnerProductSpace ℝ E] in
theorem valid_zero : Valid (0 : E → ℝ) := ⟨continuous_const, 0, by simp⟩

omit [InnerProductSpace ℝ E] in
theorem valid_add {U V : E → ℝ} (hu : Valid U) (hv : Valid V) : Valid (U+V) := by
  obtain ⟨hc, C, hC⟩ := hu
  obtain ⟨hd, B, hB⟩ := hv
  exact ⟨hc.add hd, C+B, fun x => (abs_add_le (U x) (V x)).trans (add_le_add (hC x) (hB x))⟩

omit [InnerProductSpace ℝ E] in
theorem valid_neg {U : E → ℝ} (hu : Valid U) : Valid (-U) := by
  obtain ⟨hc, C, hC⟩ := hu
  exact ⟨hc.neg, C, fun x => by simpa using hC x⟩

omit [InnerProductSpace ℝ E] in
theorem valid_sub {U V : E → ℝ} (hu : Valid U) (hv : Valid V) : Valid (U-V) := by
  rw [sub_eq_add_neg]
  exact valid_add hu (valid_neg hv)

omit [InnerProductSpace ℝ E] in
theorem valid_compact {W : E → ℝ} (hc : Continuous W) (hs : HasCompactSupport W) :
    Valid W := by
  have hk : IsCompact (tsupport W) := hs
  obtain ⟨C, hC⟩ := (hk.image hc.abs).bddAbove
  refine ⟨hc, max C 0, fun x => ?_⟩
  by_cases hx : W x = 0
  · rw [hx, abs_zero]
    exact le_max_right _ _
  · have hxt : x ∈ tsupport W := subset_closure (show x ∈ Function.support W from hx)
    exact le_trans (hC ⟨x, hxt, rfl⟩) (le_max_left _ _)

omit [InnerProductSpace ℝ E] in
theorem localized_sum {V W : E → ℝ} (h : Tendsto V (cocompact E) (𝓝 0))
    (hc : HasCompactSupport W) : Tendsto (V+W) (cocompact E) (𝓝 0) := by
  apply h.congr'
  have hk : IsCompact (tsupport W) := hc
  filter_upwards [hk.compl_mem_cocompact] with x hx
  have hz : W x = 0 := by
    by_contra hn
    exact hx (subset_closure (show x ∈ Function.support W from hn))
  simp [hz]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem boxed_zero {V : E → ℝ} (h : Box V) : 0 ≤ V := fun x => (h x).1

theorem Stage.ne_zero (a : Stage E) : a.u ≠ 0 := by
  intro h
  have h1 := a.core 0 (by simp)
  simp [h] at h1

end Heat
end

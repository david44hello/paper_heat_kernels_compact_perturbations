-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem gap_of_ground (D : Data E) (U V : E → ℝ) (hpos : ∀ x, 0 < D.ground U x)
    (hc : Continuous (D.ground U)) (hlim : GroundLimit D U)
    (hgap : D.bot U < D.bot V)
    (hupper : ∃ M : ℝ, ∀ᶠ t : ℝ in atTop, ∀ x y, Real.exp (D.bot V * t) * D.K V x y t ≤ M) :
    GapComparison D U V := by
  refine ⟨hgap, ?_⟩
  intro R
  obtain ⟨M, hM⟩ := hupper
  have hne : (Metric.closedBall (0 : E) (max 0 R)).Nonempty := by
    refine ⟨0, ?_⟩
    rw [Metric.mem_closedBall, dist_self]
    exact le_max_left _ _
  obtain ⟨p, _, hpmin⟩ :=
    (isCompact_closedBall (0 : E) (max 0 R)).exists_isMinOn hne hc.continuousOn
  let m := D.ground U p
  have hm : 0 < m := hpos p
  have hlower : ∀ z : E, ‖z‖ ≤ R → m ≤ D.ground U z := by
    intro z hz
    have hz' : z ∈ Metric.closedBall (0 : E) (max 0 R) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hz.trans (le_max_right _ _)
    exact hpmin hz'
  have hm2 : 0 < m ^ 2 / 2 := by positivity
  have hδ : 0 < (D.bot V - D.bot U) / 2 := by
    linarith only [hgap]
  have hlarge : ∀ᶠ t : ℝ in atTop,
      M ≤ Real.exp ((D.bot V - D.bot U) / 2 * t) * (m ^ 2 / 2) := by
    filter_upwards [eventually_ge_atTop
      ((M / (m ^ 2 / 2)) / ((D.bot V - D.bot U) / 2))] with t ht
    apply (div_le_iff₀ hm2).mp
    have ht' := (div_le_iff₀ hδ).mp ht
    rw [mul_comm t] at ht'
    exact ht'.trans ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _))
  filter_upwards [hM, hlim (m ^ 2 / 2) hm2, hlarge] with t htM htlim htlarge
  intro x y hx hy
  have hprod : m ^ 2 ≤ D.ground U x * D.ground U y := by
    rw [sq]
    exact mul_le_mul (hlower x hx) (hlower y hy) hm.le (hpos x).le
  have hK : m ^ 2 / 2 ≤ Real.exp (D.bot U * t) * D.K U x y t := by
    linarith only [hprod, (abs_lt.mp (htlim x y)).1]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (D.bot V * t))
  calc
    Real.exp (D.bot V * t) * D.K V x y t ≤ M := htM x y
    _ ≤ Real.exp ((D.bot V - D.bot U) / 2 * t) * (m ^ 2 / 2) := htlarge
    _ ≤ Real.exp ((D.bot V - D.bot U) / 2 * t) *
        (Real.exp (D.bot U * t) * D.K U x y t) :=
      mul_le_mul_of_nonneg_left hK (Real.exp_pos _).le
    _ = Real.exp (D.bot V * t) *
        (Real.exp (-(D.bot V - D.bot U) * t / 2) * D.K U x y t) := by
      rw [← mul_assoc, ← Real.exp_add,
        show (D.bot V - D.bot U) / 2 * t + D.bot U * t =
          D.bot V * t + -(D.bot V - D.bot U) * t / 2 by ring,
        Real.exp_add, mul_assoc]

end Heat
end

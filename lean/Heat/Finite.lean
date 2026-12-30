-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Core
public import Heat.CompareTime
public import Heat.Control
public import Heat.Transfer

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An observation that survives every sufficiently distant subsequent change. -/
def Retained (P : ℕ → (E → ℝ) → ℝ → Prop) (n : ℕ) (U : E → ℝ) (t : ℝ) : Prop :=
  ∀ᶠ S : ℝ in atTop, ∀ V : E → ℝ, Valid V → Box V → V ≤ U → Agree V U S → P n V t

theorem unperturbed_control (D : Data E) (h : Basic D) (hl : LocalBound D)
    (a : Stage E) (R t δ : ℝ) (hr : 0 ≤ R) (ht : 0 < t) (hd : 0 < δ) :
    ∀ᶠ S : ℝ in atTop, ∀ V : E → ℝ, Valid V → Box V → Agree V a.u S →
      ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → D.K V x y t ≤ (1+δ) * D.K a.u x y t := by
  simpa only [add_zero] using
    fixed_time_control D h hl a.u a.valid a.box 0 valid_zero le_rfl R t δ hr ht hd

theorem keep_tests (D : Data E) (h : Basic D) (hl : LocalBound D) (hg : GapLaw D)
    (w : ℕ → E → ℝ) (hw : ∀ j, Continuous (w j) ∧ HasCompactSupport (w j) ∧ w j ≠ 0 ∧ 0 ≤ w j)
    (wRate : ℝ → ℝ) (hwRate : Tendsto wRate atTop (𝓝 0)) (n : ℕ) (a : Stage E)
    (hs : D.bot a.u < a.c) :
    ∀ᶠ t : ℝ in atTop, (n : ℝ) + 1 ≤ t ∧ Retained (Tests D w wRate) n a.u t := by
  filter_upwards [eventually_ge_atTop ((n : ℝ)+1),
    comparison_time D h hg a.u a.valid a.c a.flat hs w hw wRate hwRate n] with t htn ht
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) htn
  have validw (j : ℕ) : Valid (w j) := valid_compact (hw j).1 (hw j).2.1
  have hc : ∀ᶠ S : ℝ in atTop, ∀ j ∈ Iic n, ∀ V : E → ℝ, Valid V → Box V →
      Agree V a.u S → ∀ x y : E, ‖x‖ ≤ (n : ℝ) → ‖y‖ ≤ (n : ℝ) →
      D.K (V+w j) x y t ≤ 2 * D.K (a.u+w j) x y t := by
    rw [eventually_all_finite (finite_Iic n)]
    intro j _
    simpa only [one_add_one_eq_two] using
      fixed_time_control D h hl a.u a.valid a.box (w j) (validw j) (hw j).2.2.2
        n t 1 (by positivity) ht0 one_pos
  refine ⟨htn, ?_⟩
  unfold Retained
  filter_upwards [hc, unperturbed_control D h hl a n t 1 (by positivity) ht0 one_pos]
    with S hup hu
  intro V hv hb hm he j hj x y hx hy
  obtain ⟨hp, hn⟩ := ht j hj x y hx hy
  constructor
  · exact (hup j hj V hv hb he x y hx hy).trans
      (hp.trans (mul_le_mul_of_nonneg_left
        (h.anti V a.u hv a.valid hm x y t ht0) (Real.exp_pos _).le))
  · have hv' := hu V hv hb he x y hx hy
    rw [one_add_one_eq_two] at hv'
    exact hv'.trans (hn.trans (mul_le_mul_of_nonneg_left
      (h.anti (V-w j) (a.u-w j) (valid_sub hv (validw j)) (valid_sub a.valid (validw j))
        (sub_le_sub hm le_rfl) x y t ht0) (Real.exp_pos _).le))

end Heat
end

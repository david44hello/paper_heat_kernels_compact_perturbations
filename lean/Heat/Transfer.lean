-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def Tests (D : Data E) (w : ℕ → E → ℝ) (wRate : ℝ → ℝ) (n : ℕ) (V : E → ℝ)
    (t : ℝ) : Prop :=
  ∀ j ≤ n, ∀ x y, ‖x‖ ≤ (n : ℝ) → ‖y‖ ≤ (n : ℝ) →
    (D.K (V + w j) x y t ≤ Real.exp (-wRate t * t) * D.K V x y t) ∧
    (D.K V x y t ≤ Real.exp (-wRate t * t) * D.K (V - w j) x y t)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem transfer_valid_compact {U : E → ℝ}
    (hu : Continuous U) (hc : HasCompactSupport U) : Valid U := by
  have hk : IsCompact (tsupport U) := hc
  obtain ⟨C, hC⟩ := (hk.image hu.abs).bddAbove
  refine ⟨hu, max C 0, fun x => ?_⟩
  by_cases hx : U x = 0
  · rw [hx, abs_zero]
    exact le_max_right _ _
  · have hxt : x ∈ tsupport U :=
      subset_closure (show x ∈ Function.support U from hx)
    have hb : |U x| ≤ C := hC ⟨x, hxt, rfl⟩
    exact hb.trans (le_max_left _ _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem transfer_valid_add {U W : E → ℝ}
    (hu : Valid U) (hw : Valid W) : Valid (U + W) := by
  obtain ⟨cu, A, hA⟩ := hu
  obtain ⟨cw, B, hB⟩ := hw
  refine ⟨cu.add cw, A + B, fun x => ?_⟩
  change |U x + W x| ≤ A + B
  exact (abs_add_le (U x) (W x)).trans (add_le_add (hA x) (hB x))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem transfer_valid_sub {U W : E → ℝ}
    (hu : Valid U) (hw : Valid W) : Valid (U - W) := by
  rw [sub_eq_add_neg]
  apply transfer_valid_add hu
  obtain ⟨cw, B, hB⟩ := hw
  refine ⟨cw.neg, B, fun x => ?_⟩
  change |-(W x)| ≤ B
  rw [abs_neg]
  exact hB x

theorem from_tests (D : Data E) (h : Basic D) (V : E → ℝ) (hv : Valid V) (t : ℕ → ℝ)
    (ht : Tendsto t atTop atTop) (w : ℕ → E → ℝ)
    (hw : ∀ j, Continuous (w j) ∧ HasCompactSupport (w j) ∧ w j ≠ 0 ∧ 0 ≤ w j)
    (hc : ∀ W : E → ℝ, Continuous W → W ≠ 0 → 0 ≤ W → ∃ j, w j ≤ W)
    (wRate : ℝ → ℝ) (hs : ∀ n, Tests D w wRate n V (t n)) :
    Separation D wRate V t := by
  intro W hW hcomp hne R _
  have habs : (fun x => |W x|) ≠ (0 : E → ℝ) := by
    intro he
    apply hne
    funext x
    have hx : |W x| = 0 := congrFun he x
    exact abs_eq_zero.mp hx
  obtain ⟨j, hj⟩ := hc (fun x => |W x|) hW.abs habs
    (fun x => abs_nonneg (W x))
  have hWv : Valid W := transfer_valid_compact hW hcomp
  have hwj : Valid (w j) := transfer_valid_compact (hw j).1 (hw j).2.1
  have hVW : Valid (V + W) := transfer_valid_add hv hWv
  have hplus : Valid (V + w j) := transfer_valid_add hv hwj
  have hminus : Valid (V - w j) := transfer_valid_sub hv hwj
  have hR : ∀ᶠ n : ℕ in atTop, R ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
        (eventually_ge_atTop R)
  have htpos : ∀ᶠ n in atTop, 0 < t n :=
    ht.eventually (eventually_gt_atTop 0)
  filter_upwards [eventually_ge_atTop j, hR, htpos] with n hjn hRn htn
  intro x y hx hy
  obtain ⟨hp, hm⟩ := hs n j hjn x y (hx.trans hRn) (hy.trans hRn)
  constructor
  · intro hpos
    have hle : V + w j ≤ V + W := by
      intro z
      change V z + w j z ≤ V z + W z
      have hz : w j z ≤ |W z| := hj z
      rw [abs_of_nonneg (show 0 ≤ W z from hpos z)] at hz
      exact add_le_add le_rfl hz
    exact (h.anti (V + w j) (V + W) hplus hVW hle x y (t n) htn).trans hp
  · intro hneg
    have hle : V + W ≤ V - w j := by
      intro z
      change V z + W z ≤ V z - w j z
      have hz : w j z ≤ |W z| := hj z
      rw [abs_of_nonpos (show W z ≤ 0 from hneg z)] at hz
      have hz' := neg_le_neg hz
      rw [neg_neg] at hz'
      rw [sub_eq_add_neg]
      exact add_le_add le_rfl hz'
    exact hm.trans (mul_le_mul_of_nonneg_left
      (h.anti (V + W) (V - w j) hVW hminus hle x y (t n) htn)
      (Real.exp_pos _).le)

end Heat
end

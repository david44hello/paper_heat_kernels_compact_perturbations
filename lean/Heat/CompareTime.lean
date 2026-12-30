-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem compact_valid_flat (W : E → ℝ) (hc : Continuous W)
    (hs : HasCompactSupport W) : Valid W ∧ Flat W 0 := by
  have hk : IsCompact (closure (Function.support W)) := hs
  have hmem (x : E) (hx : W x ≠ 0) : x ∈ closure (Function.support W) :=
    subset_closure (show x ∈ Function.support W from hx)
  constructor
  · obtain ⟨M, hM⟩ := (hk.image hc.abs).bddAbove
    refine ⟨hc, max M 0, ?_⟩
    intro x
    by_cases hx : W x = 0
    · rw [hx, abs_zero]
      exact le_max_right _ _
    · have hb : |W x| ≤ M := hM ⟨x, hmem x hx, rfl⟩
      exact hb.trans (le_max_left _ _)
  · obtain ⟨R, hR⟩ :=
      (hk.image (continuous_norm : Continuous (fun x : E => ‖x‖))).bddAbove
    refine ⟨R + 1, ?_⟩
    intro x hx
    by_contra hne
    have hb : ‖x‖ ≤ R := hR ⟨x, hmem x hne, rfl⟩
    linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem valid_flat_perturbations (U W : E → ℝ) (c : ℝ)
    (hu : Valid U) (hf : Flat U c) (hw : Valid W) (hz : Flat W 0) :
    Valid (U + W) ∧ Valid (U - W) ∧ Flat (U + W) c ∧ Flat (U - W) c := by
  obtain ⟨A, hA⟩ := hu.2
  obtain ⟨B, hB⟩ := hw.2
  obtain ⟨r, hr⟩ := hf
  obtain ⟨s, hs⟩ := hz
  refine ⟨⟨hu.1.add hw.1, A + B, ?_⟩, ⟨hu.1.sub hw.1, A + B, ?_⟩,
    ⟨max r s, ?_⟩, ⟨max r s, ?_⟩⟩
  · intro x
    change |U x + W x| ≤ A + B
    exact (abs_add_le _ _).trans (add_le_add (hA x) (hB x))
  · intro x
    change |U x - W x| ≤ A + B
    rw [sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    exact add_le_add (hA x) (hB x)
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := max_le_iff.mp hx
    rw [Pi.add_apply, hr x hx₁, hs x hx₂, add_zero]
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := max_le_iff.mp hx
    rw [Pi.sub_apply, hr x hx₁, hs x hx₂, sub_zero]

private theorem exp_gap_eventually (gap : ℝ) (hgap : 0 < gap)
    (wRate : ℝ → ℝ) (hlim : Tendsto wRate atTop (𝓝 0)) :
    ∀ᶠ t : ℝ in atTop,
      Real.exp (-gap * t / 2) * 2 ≤ Real.exp (-wRate t * t) := by
  have hr : ∀ᶠ r : ℝ in 𝓝 0, r < gap / 4 :=
    Iio_mem_nhds (show (0 : ℝ) < gap / 4 by positivity)
  filter_upwards [hlim.eventually hr, eventually_ge_atTop (4 * Real.log 2 / gap),
    eventually_ge_atTop (0 : ℝ)] with t ht htlog ht0
  have hwt : wRate t * t ≤ gap / 4 * t :=
    mul_le_mul_of_nonneg_right (le_of_lt ht) ht0
  have htg : 4 * Real.log 2 ≤ t * gap := (div_le_iff₀ hgap).mp htlog
  calc
    Real.exp (-gap * t / 2) * 2 =
        Real.exp (-gap * t / 2) * Real.exp (Real.log 2) := by
          rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ = Real.exp (-gap * t / 2 + Real.log 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-wRate t * t) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hwt, htg]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem comparison_pair (D : Data E) (h : Basic D) (U V : E → ℝ)
    (hu : Valid U) (hgap : GapComparison D U V)
    (wRate : ℝ → ℝ) (hlim : Tendsto wRate atTop (𝓝 0)) (R : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R →
      2 * D.K V x y t ≤ Real.exp (-wRate t * t) * D.K U x y t := by
  have hd : 0 < D.bot V - D.bot U := sub_pos.mpr hgap.1
  filter_upwards [hgap.2 R, exp_gap_eventually _ hd wRate hlim,
    eventually_gt_atTop (0 : ℝ)] with t hk he ht
  intro x y hx hy
  calc
    2 * D.K V x y t ≤
        2 * (Real.exp (-(D.bot V - D.bot U) * t / 2) * D.K U x y t) :=
      mul_le_mul_of_nonneg_left (hk x y hx hy) (by norm_num)
    _ = Real.exp (-(D.bot V - D.bot U) * t / 2) * 2 * D.K U x y t := by
      ring
    _ ≤ Real.exp (-wRate t * t) * D.K U x y t :=
      mul_le_mul_of_nonneg_right he (h.positive U hu x y t ht).le

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem comparison_time (D : Data E) (h : Basic D) (g : GapLaw D) (U : E → ℝ)
    (hu : Valid U) (c : ℝ) (hf : Flat U c) (hlt : D.bot U < c)
    (w : ℕ → E → ℝ) (hw : ∀ j, Continuous (w j) ∧ HasCompactSupport (w j) ∧ w j ≠ 0 ∧ 0 ≤ w j)
    (wRate : ℝ → ℝ) (hlim : Tendsto wRate atTop (𝓝 0)) (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ j ≤ n, ∀ x y : E, ‖x‖ ≤ (n : ℝ) → ‖y‖ ≤ (n : ℝ) →
      (2 * D.K (U + w j) x y t ≤ Real.exp (-wRate t * t) * D.K U x y t) ∧
      (2 * D.K U x y t ≤ Real.exp (-wRate t * t) * D.K (U - w j) x y t) := by
  change ∀ᶠ t : ℝ in atTop, ∀ j ∈ Set.Iic n, ∀ x y : E,
    ‖x‖ ≤ (n : ℝ) → ‖y‖ ≤ (n : ℝ) →
      (2 * D.K (U + w j) x y t ≤ Real.exp (-wRate t * t) * D.K U x y t) ∧
      (2 * D.K U x y t ≤ Real.exp (-wRate t * t) * D.K (U - w j) x y t)
  rw [Filter.eventually_all_finite (Set.finite_Iic n)]
  intro j _
  obtain ⟨hwc, hws, hwne, hw0⟩ := hw j
  obtain ⟨hwv, hwf⟩ := compact_valid_flat (w j) hwc hws
  obtain ⟨hp, hm, hfp, hfm⟩ :=
    valid_flat_perturbations U (w j) c hu hf hwv hwf
  have hup : U ≤ U + w j := le_add_of_nonneg_right hw0
  have hmu : U - w j ≤ U := sub_le_self _ hw0
  have hnep : U ≠ U + w j := by
    intro he
    apply hwne
    exact add_left_cancel (he.symm.trans (add_zero U).symm)
  have hnem : U - w j ≠ U := by
    intro he
    apply hnep
    calc
      U = (U - w j) + w j := (sub_add_cancel _ _).symm
      _ = U + w j := congrArg (fun f : E → ℝ => f + w j) he
  have hltm : D.bot (U - w j) < c :=
    lt_of_le_of_lt (h.bottom_mono (U - w j) U hm hu hmu) hlt
  have hgp : GapComparison D U (U + w j) :=
    g U (U + w j) hu hp hup hnep c hf hfp hlt
  have hgm : GapComparison D (U - w j) U :=
    g (U - w j) U hm hu hmu hnem c hfm hf hltm
  filter_upwards [comparison_pair D h U (U + w j) hu hgp wRate hlim (n : ℝ),
    comparison_pair D h (U - w j) U hm hgm wRate hlim (n : ℝ)] with t ht₁ ht₂
  intro x y hx hy
  exact ⟨ht₁ x y hx hy, ht₂ x y hx hy⟩

end Heat
end

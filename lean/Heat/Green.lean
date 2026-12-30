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
private lemma green_positive_addition (D : Data E)
    (lap : (E → ℝ) → (E → ℝ) → Prop) (h : GreenFacts D lap)
    (U : E → ℝ) (hU : Valid U) (hpos : 0 ≤ U) (hne : U ≠ 0) :
    Subcritical D U := by
  by_contra hnot
  have hnn : ∀ x, 0 ≤ (0 : E → ℝ) x + U x * 1 := by
    intro x
    simpa using (show 0 ≤ U x from hpos x)
  have hz := h.alternative U hU (fun _ => 1) 0 continuous_const continuous_const h.constant
    (fun _ => zero_lt_one) hnn hnot
  apply hne
  funext x
  simpa using hz x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma green_abs_support (W : E → ℝ) (hW : HasCompactSupport W) :
    HasCompactSupport (fun x => |W x|) := by
  rw [hasCompactSupport_iff_eventuallyEq] at hW ⊢
  filter_upwards [hW] with x hx
  change W x = 0 at hx
  change |W x| = 0
  rw [hx, abs_zero]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma green_support_bound (W f : E → ℝ)
    (hW : HasCompactSupport W) (hf : Continuous f) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x, W x ≠ 0 → f x ≤ M := by
  have hK : IsCompact (tsupport W) := hW
  obtain ⟨B, hB⟩ := (hK.image hf).bddAbove
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro x hx
  have hmem : x ∈ tsupport W := by
    change x ∈ closure (Function.support W)
    exact subset_closure (show x ∈ Function.support W from hx)
  have hfx : f x ≤ B := hB (mem_image_of_mem f hmem)
  exact hfx.trans (le_max_right _ _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma green_perturbed_valid (U W : E → ℝ)
    (hU : Valid U) (hWc : Continuous W) (hW : HasCompactSupport W)
    (ε : ℝ) : Valid (U + ε • W) := by
  obtain ⟨hUc, C, hC⟩ := hU
  obtain ⟨B, hB, hbound⟩ :=
    green_support_bound W (fun x => |W x|) hW hWc.abs
  refine ⟨?_, C + |ε| * B, ?_⟩
  · change Continuous (fun x => U x + ε * W x)
    exact hUc.add (continuous_const.mul hWc)
  · intro x
    have hWx : |W x| ≤ B := by
      by_cases hx : W x = 0
      · rw [hx, abs_zero]
        exact le_trans zero_le_one hB
      · exact hbound x hx
    change |U x + ε * W x| ≤ C + |ε| * B
    apply le_trans (abs_add_le _ _)
    rw [abs_mul]
    exact add_le_add (hC x) (mul_le_mul_of_nonneg_left hWx (abs_nonneg ε))

private lemma green_strict_inequality {w u ε M : ℝ}
    (hw : w ≠ 0) (hu : 0 < u) (huM : u ≤ M)
    (hM : 0 < M) (hε : |ε| < 1 / M) :
    0 < |w| + ε * w * u := by
  have hsmall : |ε| * u < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left huM (abs_nonneg ε))
      ((lt_div_iff₀ hM).mp hε)
  have hlt : |ε * w * u| < |w| := by
    calc
      |ε * w * u| = |ε| * u * |w| := by
        rw [abs_mul, abs_mul, abs_of_pos hu]
        ring
      _ < 1 * |w| := mul_lt_mul_of_pos_right hsmall (abs_pos.mpr hw)
      _ = |w| := one_mul _
  linarith only [neg_le_abs (ε * w * u), hlt]

private lemma green_compact_stability_nonzero (D : Data E)
    (lap : (E → ℝ) → (E → ℝ) → Prop) (h : GreenFacts D lap)
    (U W : E → ℝ) (hU : Valid U) (hsub : Subcritical D U)
    (hWc : Continuous W) (hW : HasCompactSupport W) (hne : W ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ → Subcritical D (U + ε • W) := by
  have habs_ne : (fun x => |W x|) ≠ (0 : E → ℝ) := by
    intro he
    apply hne
    funext x
    change W x = 0
    exact abs_eq_zero.mp (show |W x| = 0 from congrFun he x)
  have habs_nn : (0 : E → ℝ) ≤ (fun x => |W x|) := by
    intro x
    exact abs_nonneg (W x)
  obtain ⟨u, huc, hup, hlap⟩ :=
    h.green U hU hsub (fun x => |W x|) hWc.abs
      (green_abs_support W hW) habs_nn habs_ne
  obtain ⟨M, hM, hbound⟩ := green_support_bound W u hW huc
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  refine ⟨1 / M, div_pos zero_lt_one hMp, ?_⟩
  intro ε hε
  have hid (x : E) :
      (|W x| - U x * u x) + (U + ε • W) x * u x =
        |W x| + ε * W x * u x := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hstrict (x : E) (hx : W x ≠ 0) :
      0 < (|W x| - U x * u x) + (U + ε • W) x * u x := by
    rw [hid x]
    exact green_strict_inequality hx (hup x) (hbound x hx) hMp hε
  have hnn : ∀ x, 0 ≤ (|W x| - U x * u x) + (U + ε • W) x * u x := by
    intro x
    by_cases hx : W x = 0
    · rw [hid x, hx]
      simp
    · exact (hstrict x hx).le
  by_contra hnot
  have hz := h.alternative (U + ε • W)
    (green_perturbed_valid U W hU hWc hW ε)
    u (fun x => |W x| - U x * u x) huc (hWc.abs.sub (hU.1.mul huc)) hlap hup hnn hnot
  apply hne
  funext x
  change W x = 0
  by_contra hx
  exact (ne_of_gt (hstrict x hx)) (hz x)

private lemma green_compact_stability (D : Data E)
    (lap : (E → ℝ) → (E → ℝ) → Prop) (h : GreenFacts D lap)
    (U W : E → ℝ) (hU : Valid U) (hsub : Subcritical D U)
    (hWc : Continuous W) (hW : HasCompactSupport W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ → Subcritical D (U + ε • W) := by
  by_cases hzero : W = 0
  · subst W
    refine ⟨1, zero_lt_one, ?_⟩
    intro ε _
    simpa only [smul_zero, add_zero] using hsub
  · exact green_compact_stability_nonzero D lap h U W hU hsub hWc hW hzero

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma green_spectrum_at_zero (D : Data E)
    (lap : (E → ℝ) → (E → ℝ) → Prop) (h : GreenFacts D lap)
    (U : E → ℝ) (hU : Valid U) (hlim : Tendsto U (cocompact E) (𝓝 0))
    (hbot : 0 ≤ D.bot U) : D.spec U = Ici 0 := by
  refine Set.Subset.antisymm ?_ (h.essential U hU hlim)
  intro a ha
  change 0 ≤ a
  apply le_trans hbot
  exact csInf_le (h.bounded_below U hU) ha

theorem criticality_of_green (D : Data E) (lap : (E → ℝ) → (E → ℝ) → Prop)
    (h : GreenFacts D lap) : Criticality D := by
  exact ⟨green_positive_addition D lap h,
    green_compact_stability D lap h,
    green_spectrum_at_zero D lap h⟩

end Heat
end

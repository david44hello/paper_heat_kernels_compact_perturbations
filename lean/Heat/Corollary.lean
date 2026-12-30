-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Core
public import Heat.NoComparison

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem half_line {D : Data E} (h : Criticality D) {U : E → ℝ} (hu : Valid U)
    (hz : Tendsto U (cocompact E) (𝓝 0)) (hs : Subcritical D U) :
    D.bot U = 0 ∧ D.spec U = Ici 0 := by
  have he := h.spectrum_at_zero U hu hz hs.1
  exact ⟨by rw [Data.bot, he, csInf_Ici], he⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem scalar_sign {W : E → ℝ} (h : 0 ≤ W ∨ W ≤ 0) (ε : ℝ) :
    0 ≤ ε • W ∨ ε • W ≤ 0 := by
  rcases le_total 0 ε with hp | hm <;> rcases h with hp' | hm'
  · exact Or.inl fun x => mul_nonneg hp (hp' x)
  · exact Or.inr fun x => mul_nonpos_of_nonneg_of_nonpos hp (hm' x)
  · exact Or.inr fun x => mul_nonpos_of_nonpos_of_nonneg hm (hp' x)
  · exact Or.inl fun x => mul_nonneg_of_nonpos_of_nonpos hm (hm' x)

omit [FiniteDimensional ℝ E] in
/-- Corollary 1.2. Small parameters keep both spectral conditions, and all nonzero
parameters break kernel equivalence for any smooth compact perturbation of one sign. -/
theorem corollary_two (D : Data E) (b : Basic D) (p : Criticality D)
    (V : E → ℝ) (t : ℕ → ℝ) (hv : ContDiff ℝ ∞ V) (hb : Box V) (hz : Decays V)
    (hne : V ≠ 0) (ht : Tendsto t atTop atTop) (hs : Separation D rate V t) :
    Corollary D V := by
  intro W hw hc hw0 hsign
  have hval := valid_box hv.continuous hb
  have sub := p.positive_addition V hval (boxed_zero hb) hne
  obtain ⟨δ,hd,hδ⟩ := p.compact_stability V W hval sub hw.continuous hc
  have hcont (ε : ℝ) : Continuous (ε • W) := continuous_const.smul hw.continuous
  have hcs (ε : ℝ) : HasCompactSupport (ε • W) := by
    rw [hasCompactSupport_iff_eventuallyEq]
    filter_upwards [hasCompactSupport_iff_eventuallyEq.mp hc] with x hx
    simp [show W x = 0 from hx]
  constructor
  · refine ⟨δ, hd, fun ε he => ⟨hδ ε he, ?_⟩⟩
    exact half_line p (valid_add hval (valid_compact (hcont ε) (hcs ε)))
      (localized_sum hz.1 (hcs ε)) (hδ ε he)
  · intro ε he
    exact inequivalent_of_separation D b V hval t ht hs (ε • W)
      (hcont ε) (hcs ε) (smul_ne_zero he hw0) (scalar_sign hsign ε)

end Heat
end

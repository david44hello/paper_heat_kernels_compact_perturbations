-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Integrate

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem compact_test (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ W : E → ℝ, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ W ≠ 0 ∧ 0 ≤ W := by
  let W : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  refine ⟨W, W.contDiff, W.hasCompactSupport, ?_, fun x => W.nonneg⟩
  intro hz
  have hk := W.one_of_mem_closedBall (x := (0:E)) (by simp [W])
  rw [hz] at hk
  simp at hk

omit [FiniteDimensional ℝ E] in
theorem positive_perturbations (D : Data E) (h : Basic D) (p : Criticality D)
    (V : E → ℝ) (t : ℕ → ℝ) (hw : Witness D rate V t) :
    ∀ W : E → ℝ, Continuous W → HasCompactSupport W → 0 ≤ W → W ≠ 0 →
      Subcritical D (V+W) ∧ D.spec (V+W) = Ici 0 ∧ ¬ Comparable D V (V+W) := by
  intro W hc hcs hnonneg hn
  obtain ⟨_,hv,hb,hz,hne,_,ht,hsep⟩ := hw
  have hu := valid_box hv.continuous hb
  have happ := valid_add hu (valid_compact hc hcs)
  have hV := boxed_zero hb
  have hne' : V+W ≠ 0 := by
    intro heq
    exact hne (le_antisymm ((le_add_of_nonneg_right hnonneg).trans heq.le) hV)
  have hsub := p.positive_addition _ happ (add_nonneg hV hnonneg) hne'
  exact ⟨hsub, (half_line p happ (localized_sum hz.1 hcs) hsub).2,
    inequivalent_of_separation D h V hu t ht hsep W hc hcs hn (Or.inl hnonneg)⟩

omit [FiniteDimensional ℝ E] in
theorem negative_perturbations (D : Data E) (p : Criticality D)
    (V : E → ℝ) (t : ℕ → ℝ) (hw : Witness D rate V t) (hs : Subcritical D V)
    (W : E → ℝ) (hc : Continuous W) (hcs : HasCompactSupport W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ →
      Subcritical D (V+ε • W) ∧ D.spec (V+ε • W) = Ici 0 := by
  obtain ⟨_,hv,hb,hz,_⟩ := hw
  have hu := valid_box hv.continuous hb
  obtain ⟨δ,hδ,hstable⟩ := p.compact_stability V W hu hs hc hcs
  refine ⟨δ,hδ,fun ε he => ⟨hstable ε he, ?_⟩⟩
  have hcs' : HasCompactSupport (ε • W) := by
    rw [hasCompactSupport_iff_eventuallyEq]
    filter_upwards [hasCompactSupport_iff_eventuallyEq.mp hcs] with x hx
    simp [show W x = 0 from hx]
  have happ := valid_add hu (valid_compact (continuous_const.smul hc) hcs')
  exact (half_line p happ (localized_sum hz.1 hcs') (hstable ε he)).2

end Heat
end

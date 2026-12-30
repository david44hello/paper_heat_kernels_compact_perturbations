-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Jets
public import Heat.Construction

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {d : ℕ} [NeZero d]

theorem axis_norm (d : ℕ) [NeZero d] : ‖axis d‖ = 1 := by
  simp [axis]

theorem axis_coord (d : ℕ) [NeZero d] : coord d (axis d) = 1 := by
  simp [axis, coord, EuclideanSpace.single]

theorem same_ratios (L : Data ℝ) (D : Data (Space d)) (pr : ProductFormula L D)
    (v : ℝ → ℝ) (hv : Valid v) (hos : Oscillates L v 1) :
    Oscillates D (v ∘ coord d) (axis d) := by
  have heq (t : ℝ) (ht : 0 < t) :
      D.K (v ∘ coord d) (axis d) (axis d) t / D.K (v ∘ coord d) (-axis d) (-axis d) t =
      L.K v 1 1 t / L.K v (-1) (-1) t := by
    obtain ⟨p, hp, hl⟩ := pr.diagonal v hv t ht
    rw [hl, hl, map_neg, axis_coord, mul_div_mul_right _ _ hp.ne']
  constructor
  · intro a ha
    rw [frequently_atTop]
    intro b
    obtain ⟨t, ht, hc⟩ := frequently_atTop.mp (hos.1 a ha) (max b 1)
    exact ⟨t, (le_max_left _ _).trans ht, by rw [heq t (by linarith [le_max_right b 1])]; exact hc⟩
  · intro a ha
    rw [frequently_atTop]
    intro b
    obtain ⟨t, ht, hc⟩ := frequently_atTop.mp (hos.2 a ha) (max b 1)
    exact ⟨t, (le_max_left _ _).trans ht, by rw [heq t (by linarith [le_max_right b 1])]; exact hc⟩

theorem product_spectrum (L : Data ℝ) (D : Data (Space d)) (pr : ProductFormula L D)
    (v : ℝ → ℝ) (hv : Valid v) (hs : L.spec v = Ici 0) :
    D.spec (v ∘ coord d) = Ici 0 := by
  rw [pr.spectrum v hv, hs]
  ext s
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    apply add_nonneg (show 0 ≤ a from ha)
    split at hb
    · exact le_of_eq (mem_singleton_iff.mp hb).symm
    · exact hb
  · intro hs
    exact ⟨s, hs, 0, by split <;> simp, add_zero _⟩

theorem lift_line (L : Data ℝ) (D : Data (Space d)) (pr : ProductFormula L D)
    (cL : Criticality L) (cD : Criticality D) (v : ℝ → ℝ) (hs : ContDiff ℝ ∞ v)
    (hb : Box v) (hz : Decays v) (ho : v 0 = 1) (hos : Oscillates L v 1) :
    Davies D (axis d) := by
  have hv := valid_box hs.continuous hb
  have hn : v ≠ 0 := by intro h; simp [h] at ho
  have hsl := cL.positive_addition v hv (boxed_zero hb) hn
  have hsp := (half_line cL hv hz.1 hsl).2
  have hs' : ContDiff ℝ ∞ (v ∘ coord d) := hs.comp (coord d).contDiff
  have hb' : Box (v ∘ coord d) := fun x => hb _
  have hn' : v ∘ coord d ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [ho] at h0
  refine ⟨v ∘ coord d, hs', hb',
    bounded_jets_comp hs (bounded_jets_of_decay hs hz) (coord d),
    cD.positive_addition _ (valid_box hs'.continuous hb') (boxed_zero hb') hn',
    product_spectrum L D pr v hv hsp, same_ratios L D pr v hv hos, ?_⟩
  intro hdim
  exact hz.1.comp (projection_proper (coord d) (axis d) (axis_coord d) hdim)

end Heat
end

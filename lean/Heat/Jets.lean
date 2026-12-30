-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem bounded_jets_of_decay {v : ℝ → ℝ} (hs : ContDiff ℝ ∞ v) (hd : Decays v) :
    BoundedJets v := by
  intro k
  have hc : Continuous (iteratedFDeriv ℝ k v) := by
    apply hs.continuous_iteratedFDeriv
    simp
  have hsmall : ∀ᶠ x in cocompact ℝ, ‖iteratedFDeriv ℝ k v x‖ < 1 :=
    (hd.2 k).norm.eventually (gt_mem_nhds (by simp))
  obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp hsmall
  obtain ⟨C, hC⟩ := (hK.image hc.norm).bddAbove
  refine ⟨max C 1, fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact le_trans (hC ⟨x, hx, rfl⟩) (le_max_left _ _)
  · have hx' : x ∈ Kᶜ := hx
    have hlt : ‖iteratedFDeriv ℝ k v x‖ < 1 := hsub hx'
    exact le_trans hlt.le (le_max_right _ _)

omit [FiniteDimensional ℝ E] in
theorem bounded_jets_comp {v : ℝ → ℝ} (hs : ContDiff ℝ ∞ v) (hb : BoundedJets v)
    (π₁ : E →L[ℝ] ℝ) : BoundedJets (v ∘ π₁) := by
  intro k
  obtain ⟨C, hC⟩ := hb k
  refine ⟨C * ‖π₁‖ ^ k, fun x => ?_⟩
  have hcomp : iteratedFDeriv ℝ k (v ∘ π₁) x =
      (iteratedFDeriv ℝ k v (π₁ x)).compContinuousLinearMap (fun _ => π₁) := by
    apply ContinuousLinearMap.iteratedFDeriv_comp_right
    all_goals try exact hs
    simp
  rw [hcomp]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k v (π₁ x)‖ * ∏ _i : Fin k, ‖π₁‖ := by
      apply ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    _ = ‖iteratedFDeriv ℝ k v (π₁ x)‖ * ‖π₁‖ ^ k := by simp
    _ ≤ C * ‖π₁‖ ^ k :=
      mul_le_mul_of_nonneg_right (hC (π₁ x)) (pow_nonneg (norm_nonneg _) _)

theorem projection_proper (π₁ : E →L[ℝ] ℝ) (e : E) (he : π₁ e = 1)
    (hd : Module.finrank ℝ E = 1) : Tendsto π₁ (cocompact E) (cocompact ℝ) := by
  have hsurj : Function.Surjective π₁ := by
    intro r
    refine ⟨r • e, ?_⟩
    simp [map_smul, he]
  have hinj : Function.Injective π₁.toLinearMap := by
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hsurj
    · simp [hd]
  have hker : LinearMap.ker π₁.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  have hrange : LinearMap.range π₁.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  let f : E ≃ₜ ℝ := (ContinuousLinearEquiv.ofBijective π₁ hker hrange).toHomeomorph
  change Tendsto f (cocompact E) (cocompact ℝ)
  rw [Filter.tendsto_def]
  intro s hs
  obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp hs
  refine mem_cocompact.mpr ⟨f.symm '' K, hK.image f.symm.continuous, ?_⟩
  intro x hx
  change f x ∈ s
  apply hsub
  intro hxK
  exact hx ⟨f x, hxK, f.symm_apply_apply x⟩

end Heat
end

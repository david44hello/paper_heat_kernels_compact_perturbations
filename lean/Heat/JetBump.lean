-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem compact_jet_bound {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  have hc : Continuous (iteratedFDeriv ℝ k f) :=
    hf.continuous_iteratedFDeriv (by simp)
  have hsk : HasCompactSupport (iteratedFDeriv ℝ k f) := by
    apply HasCompactSupport.iteratedFDeriv
    exact hs
  have hk : IsCompact (tsupport (iteratedFDeriv ℝ k f)) := hsk
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 M, le_max_left _ _, fun x => ?_⟩
  by_cases hx : iteratedFDeriv ℝ k f x = 0
  · rw [hx, norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  · have hx' : x ∈ tsupport (iteratedFDeriv ℝ k f) :=
      subset_closure (show x ∈ Function.support (iteratedFDeriv ℝ k f) from hx)
    exact (hM x hx').trans (le_max_right _ _)

omit [FiniteDimensional ℝ E] in
private theorem scaled_jet_bound {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (C : ℝ) (hC : ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C)
    (a : ℝ) (ha : ‖a‖ ≤ 1) (z x : E) :
    ‖iteratedFDeriv ℝ k (fun y : E => f (a • (y + -z))) x‖ ≤ C := by
  have hscale : iteratedFDeriv ℝ k (fun y : E => f (a • y)) =
      fun y => a ^ k • iteratedFDeriv ℝ k f (a • y) := by
    apply iteratedFDeriv_comp_const_smul
    exact hf.of_le (by simp)
  let g : E → ℝ := fun y => f (a • y)
  change ‖iteratedFDeriv ℝ k (fun y => g (y + -z)) x‖ ≤ C
  rw [iteratedFDeriv_comp_add_right]
  change ‖iteratedFDeriv ℝ k (fun y : E => f (a • y)) (x + -z)‖ ≤ C
  rw [hscale, norm_smul, norm_pow]
  have hpow : ‖a‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) ha
  exact (mul_le_of_le_one_left (norm_nonneg _) hpow).trans (hC _)

theorem bump_family (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ (B : E → ℝ → E → ℝ) (C : ℕ → ℝ), (∀ k, 1 ≤ C k) ∧
      ∀ (z : E) (r : ℝ), 1 ≤ r →
      ContDiff ℝ ∞ (B z r) ∧ Box (B z r) ∧
      (∀ x, ‖x-z‖ ≤ r → B z r x = 1) ∧
      (∀ x, 2*r ≤ ‖x-z‖ → B z r x = 0) ∧
      (z = 0 → Radial (B z r)) ∧
      ∀ k x, ‖iteratedFDeriv ℝ k (B z r) x‖ ≤ C k := by
  let := FiniteDimensional.proper ℝ E
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : E → ℝ := fun x => b ‖x‖
  have hb : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have h1 (x : E) (hx : ‖x‖ ≤ 1) : f x = 1 := by
    change b ‖x‖ = 1
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg x)]
    exact hx
  have h2 (x : E) (hx : 2 ≤ ‖x‖) : f x = 0 := by
    change b ‖x‖ = 0
    apply b.zero_of_le_dist
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
    exact hx
  have hf : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      have he : f =ᶠ[𝓝 (0 : E)] (fun _ : E => (1 : ℝ)) := by
        filter_upwards [Metric.ball_mem_nhds (0 : E) zero_lt_one] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        exact h1 y hy.le
      have hc : ContDiffAt ℝ ∞ (fun _ : E => (1 : ℝ)) (0 : E) :=
        contDiffAt_const
      exact hc.congr_of_eventuallyEq he
    · have hn : ContDiffAt ℝ ∞ (fun y : E => ‖y‖) x := by
        have hid : ContDiffAt ℝ ∞ (fun y : E => y) x :=
          contDiff_id.contDiffAt
        exact hid.norm ℝ hx
      exact hb.contDiffAt.comp x hn
  have hfs : HasCompactSupport f := by
    change IsCompact (closure (Function.support f))
    refine (isCompact_closedBall (0 : E) 2).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ Metric.isClosed_closedBall)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt (fun h => hx (h2 x h.le))
  choose C hC1 hC using compact_jet_bound hf hfs
  refine ⟨fun z r x => f (r⁻¹ • (x + -z)), C, hC1, ?_⟩
  intro z r hr
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hinv : ‖r⁻¹‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), inv_eq_one_div,
      div_le_iff₀ hr0, one_mul]
    exact hr
  have hn (x : E) : ‖r⁻¹ • (x + -z)‖ = ‖x - z‖ / r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0),
      ← sub_eq_add_neg, div_eq_mul_inv, mul_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hg : ContDiff ℝ ∞ (fun x : E => r⁻¹ • (x + -z)) := by
      fun_prop
    exact hf.comp hg
  · intro x
    change b ‖r⁻¹ • (x + -z)‖ ∈ Icc (0 : ℝ) 1
    constructor
    · apply b.nonneg
    · apply b.le_one
  · intro x hx
    apply h1
    rw [hn, div_le_iff₀ hr0, one_mul]
    exact hx
  · intro x hx
    apply h2
    rw [hn]
    exact (le_div_iff₀ hr0).mpr hx
  · intro hz
    subst z
    intro x y hxy
    change b ‖r⁻¹ • (x + -(0 : E))‖ = b ‖r⁻¹ • (y + -(0 : E))‖
    simp [norm_smul, hxy]
  · intro k x
    exact scaled_jet_bound hf k (C k) (hC k) r⁻¹ hinv z x

end Heat
end

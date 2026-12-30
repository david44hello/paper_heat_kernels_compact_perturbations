-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Factors

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]



variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable {D : Data E} {A : Flow E μ} {Q : Form E μ} {ess : (E → ℝ) → Set ℝ}


theorem diagonal_step (H : AnalysisFacts D A Q ess) (U : E → ℝ) (hu : Valid U)
    (x : E) (t : ℝ) (ht : 0 < t) :
    Real.exp (D.bot U * t) * D.K U x x (2*t) ≤ D.K U x x t := by
  let r := kernelRow D μ U (t/2) x
  have hr := row_mem D A H.basic H.kernels U hu (t/2) (half_pos ht) x
  have hv (s : ℝ) (hs : 0 < s) (z : E) :
      asIntegral D U s r z = D.K U z x (s+t/2) := by
    rw [asIntegral, H.kernels.compose U hu z x s (t/2) hs (half_pos ht)]
    apply integral_congr_ae
    filter_upwards [hr] with w hw
    exact congrArg (fun a : ℝ => D.K U z w s * a)
      (hw.trans (H.kernels.symm U hu x w (t/2) (half_pos ht)))
  have hnorm : ‖r‖*‖r‖ = D.K U x x t := by
    rw [← sq, ← real_inner_self_eq_norm_sq, ltwo_inner_integral]
    have hc := H.kernels.compose U hu x x (t/2) (t/2) (half_pos ht) (half_pos ht)
    rw [add_halves] at hc
    rw [hc]
    apply integral_congr_ae
    filter_upwards [hr] with z hz
    exact congrArg₂ (fun a b : ℝ => a*b) hz (hz.trans (H.kernels.symm U hu x z _ (half_pos ht)))
  have htwice : D.K U x x (2*t) = ⟪r, A.T U t r⟫ := by
    have hc := H.kernels.compose U hu x x (t/2) (t+t/2) (half_pos ht) (by positivity)
    rw [show t/2+(t+t/2) = 2*t by ring] at hc
    rw [hc, ltwo_inner_integral]
    apply integral_congr_ae
    filter_upwards [hr, H.kernels.action U hu t ht r] with z hz hw
    exact congrArg₂ (fun a b : ℝ => a*b) hz.symm (hw.trans (hv t ht z)).symm
  rw [htwice, ← hnorm]
  exact (le_abs_self _).trans (matrix_bound D A H.calculus U hu t ht r r)

theorem stage_positive (h : Basic D) (hg : GapLaw D) (b : Stage E)
    (hbot : D.bot b.u < b.c) : 0 < D.bot b.u := by
  let W : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  let U : E → ℝ := b.u - ⇑W
  have hu : Valid U := valid_sub b.valid (valid_compact (show ContDiff ℝ ∞ (⇑W : E → ℝ) from W.contDiff).continuous W.hasCompactSupport)
  have heq (x : E) (hx : 2 ≤ ‖x‖) : W x = 0 :=
    W.zero_of_le_dist (by simpa [W, dist_zero_right] using hx)
  have hle : U ≤ b.u := sub_le_self _ (show 0 ≤ (⇑W : E → ℝ) from fun _ => W.nonneg)
  have hne : U ≠ b.u := by
    intro hh
    have h1 := W.one_of_mem_closedBall (x := (0:E)) (by simp [W])
    have h0 : b.u 0 - W 0 = b.u 0 := congrFun hh 0
    linarith
  have hf : Flat U b.c := by
    obtain ⟨r, hr⟩ := b.flat
    refine ⟨max r 2, fun x hx => ?_⟩
    change b.u x - W x = b.c
    rw [heq x ((le_max_right _ _).trans hx), sub_zero]
    exact hr x ((le_max_left _ _).trans hx)
  have hp : 0 ≤ U := by
    intro x
    change 0 ≤ b.u x - W x
    by_cases hx : 2 ≤ ‖x‖
    · rw [heq x hx, sub_zero]
      exact (b.box x).1
    · rw [b.core x (by linarith)]
      exact sub_nonneg.mpr W.le_one
  have hl := (h.bottom_mono U b.u hu b.valid hle).trans_lt hbot
  exact (h.bottom_nonneg U hu hp).trans_lt (hg U b.u hu b.valid hle hne b.c hf b.flat hl).1

def Collapse (D : Data E) (n : ℕ) (V : E → ℝ) (t : ℝ) : Prop :=
  ∀ x, ‖x‖ ≤ (n : ℝ) → ((n : ℝ)+1) * D.K V x x t < D.K V x x (t/2)

theorem keep_collapse [μ.IsOpenPosMeasure] (H : AnalysisFacts D A Q ess) (n : ℕ)
    (b : Stage E) (hbot : D.bot b.u < b.c) :
    ∀ᶠ t : ℝ in atTop, Retained (Collapse D) n b.u t := by
  have hpos := stage_positive H.basic H.comparison b hbot
  have hinf : Tendsto (fun t : ℝ => Real.exp (D.bot b.u * (t/2))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop hpos (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)))
  filter_upwards [eventually_gt_atTop (0:ℝ),
    hinf.eventually (eventually_gt_atTop (((n:ℝ)+1)*2))] with t ht hbig
  change ((n:ℝ)+1)*2 < Real.exp (D.bot b.u * (t/2)) at hbig
  unfold Retained
  filter_upwards [unperturbed_control D H.basic H.locality b n t 1 (by positivity) ht one_pos]
    with S hS
  intro V hv hb hm hag x hx
  have h1 := hS V hv hb hag x x hx hx
  rw [one_add_one_eq_two] at h1
  have h2 := diagonal_step H b.u b.valid x (t/2) (half_pos ht)
  rw [show 2*(t/2) = t by ring] at h2
  calc
    _ ≤ ((n:ℝ)+1)*2*D.K b.u x x t := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ < _ := (mul_lt_mul_of_pos_right hbig (H.basic.positive b.u b.valid x x t ht)).trans_le
      (h2.trans (H.basic.anti V b.u hv b.valid hm x x (t/2) (half_pos ht)))

end Heat
end

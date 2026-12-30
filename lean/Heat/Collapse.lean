-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Direct

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]



variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable {D : Data E} {A : Flow E μ} {Q : Form E μ} {ess : (E → ℝ) → Set ℝ}


omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem vanishing_diagonal (D : Data E) (h : Basic D)
    (V : E → ℝ) (hv : Valid V) (t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (htop : Tendsto t atTop atTop) (hc : ∀ n, Collapse D n V (t n)) : ∀ x, ¬ Doubling D V x := by
  rintro x ⟨C,hC⟩
  obtain ⟨T,hT⟩ := eventually_atTop.1 hC
  obtain ⟨n,hn,hx,hc'⟩ := ((htop.eventually (eventually_ge_atTop (2*T))).and
    (((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually
      (eventually_ge_atTop ‖x‖)).and
      ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually
        (eventually_ge_atTop C)))).exists
  change 2*T ≤ t n at hn
  change C ≤ (n:ℝ) at hc'
  have hcomp := hT (t n /2) (by linarith)
  rw [show 2*(t n/2) = t n by ring] at hcomp
  exact (not_lt_of_ge (hcomp.trans (mul_le_mul_of_nonneg_right
    (show C ≤ (n:ℝ)+1 by linarith) (h.positive V hv x x _ (ht n)).le))) (hc n x hx)

theorem radial_both [μ.IsOpenPosMeasure] (H : AnalysisFacts D A Q ess)
    (F : Cutoffs E) (e : E) (he : ‖e‖ = 1)
    (w : ℕ → E → ℝ) (hw : ∀ j, Continuous (w j) ∧ HasCompactSupport (w j) ∧ w j ≠ 0 ∧ 0 ≤ w j) :
    CanAdvance True (jetBound F) (fun n V t => Tests D w rate n V t ∧ Collapse D n V t) := by
  intro n a ha R hr hf
  obtain ⟨b, hb, hext, hbot, _⟩ := low_bottom_stage D H.basic F e he a True ha R hr hf
    (a.c/2) (half_pos a.cp)
  rw [← hext.half] at hbot
  obtain ⟨t, ⟨htn, hp⟩, hd⟩ :=
    ((keep_tests D H.basic H.locality H.comparison w hw rate rate_limits.2.1 n b hbot).and
     (keep_collapse H n b hbot)).exists
  obtain ⟨S, hS, hpass, hkeep⟩ := ((eventually_ge_atTop (R+1)).and (hp.and hd)).exists
  exact ⟨b, t, S, hb, hext, htn, hS,
    fun V hv hbox hm hag => ⟨hpass V hv hbox hm hag, hkeep V hv hbox hm hag⟩⟩

theorem counterexample [μ.IsOpenPosMeasure] (H : AnalysisFacts D A Q ess)
    (p : Criticality D) (e : E) (he : ‖e‖ = 1) :
    ∃ V t, Witness D rate V t ∧ Subcritical D V ∧ D.spec V = Ici 0 ∧ Corollary D V ∧
      ∀ x, ¬ Doubling D V x := by
  obtain ⟨F⟩ := cutoffs_exist E
  obtain ⟨w, hw, hw'⟩ := countable_tests E
  obtain ⟨V,t,hr,hs,hb,hz,ho,hp,ht,hboth⟩ :=
    infinite_wells True (jetBound F) (fun n V t => Tests D w rate n V t ∧ Collapse D n V t)
      (jetBound_nonneg F) (radial_both H F e he w hw)
  have hu := valid_box hs.continuous hb
  have hn : V ≠ 0 := by intro heq; simp [heq] at ho
  have hsep := from_tests D H.basic V hu t ht w hw hw' rate (fun n => (hboth n).1)
  have hsub := p.positive_addition V hu (boxed_zero hb) hn
  exact ⟨V,t,⟨hr trivial,hs,hb,hz,hn,hp,ht,hsep⟩, hsub, (half_line p hu hz.1 hsub).2,
    corollary_two D H.basic p V t hs hb hz hn ht hsep,
    vanishing_diagonal D H.basic V hu t hp ht (fun n => (hboth n).2)⟩

end Heat
end

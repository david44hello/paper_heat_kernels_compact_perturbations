-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.JetBump
public import Heat.NewStage
public import Heat.Infinite
public import Heat.Bumps
public import Heat.Finite
public import Heat.Corollary
public import Heat.ODE

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem cutoffs_exist (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Nonempty (Cutoffs E) := by
  obtain ⟨B, C, hC, hB⟩ := bump_family E
  exact ⟨⟨B, C, hC, hB⟩⟩

def jetBound (F : Cutoffs E) (k : ℕ) := 3 * F.C k

omit [FiniteDimensional ℝ E] in
theorem jetBound_nonneg (F : Cutoffs E) (k : ℕ) : 0 ≤ jetBound F k := by
  unfold jetBound
  linarith [F.lower k]

/-- A well of any required width can be placed beyond the protected ball. -/
theorem low_bottom_stage (D : Data E) (h : Basic D) (F : Cutoffs E)
    (e : E) (he : ‖e‖ = 1) (a : Stage E) (rad : Prop) (hs : SymmIf rad a.u)
    (R : ℝ) (hr : 5 ≤ R) (hf : ∀ x : E, R-1 ≤ ‖x‖ → a.u x = a.c)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ b : Stage E, SymmIf rad b.u ∧ Extends a b R (jetBound F) ∧ D.bot b.u < ε ∧
      (¬rad → ∀ s : ℝ, s ≤ -(2*R) → b.u (s • e) = b.c) := by
  obtain ⟨l, hl, htest⟩ := h.domain ε hε
  let L := max R l
  have hrl : R ≤ L := le_max_left _ _
  have hll : l ≤ L := le_max_right _ _
  obtain ⟨H⟩ := make_hole F e he rad L (hl.trans hll)
  obtain ⟨b, hb, hext, hw, hback⟩ := new_stage F a e he rad hs R L hr hrl hf H
  exact ⟨b, hb, hext, htest b.u b.valid ((6*L) • e) (fun x hx => hw x (hx.trans hll)), hback⟩

theorem radial_step (D : Data E) (h : Basic D) (hl : LocalBound D) (hg : GapLaw D)
    (F : Cutoffs E) (e : E) (he : ‖e‖ = 1)
    (w : ℕ → E → ℝ) (hw : ∀ j, Continuous (w j) ∧ HasCompactSupport (w j) ∧ w j ≠ 0 ∧ 0 ≤ w j)
    (wRate : ℝ → ℝ) (hlim : Tendsto wRate atTop (𝓝 0)) :
    CanAdvance True (jetBound F) (Tests D w wRate) := by
  intro n a ha R hr hf
  obtain ⟨b, hb, hext, hbot, _⟩ := low_bottom_stage D h F e he a True ha R hr hf
    (a.c/2) (half_pos a.cp)
  rw [← hext.half] at hbot
  obtain ⟨t, htn, hp⟩ := (keep_tests D h hl hg w hw wRate hlim n b hbot).exists
  obtain ⟨S, hS, hpass⟩ := ((eventually_ge_atTop (R+1)).and hp).exists
  exact ⟨b, t, S, hb, hext, htn, hS, hpass⟩

theorem radial_construction (D : Data E) (h : Basic D) (hl : LocalBound D) (hg : GapLaw D)
    (e : E) (he : ‖e‖ = 1) (wRate : ℝ → ℝ) (hlim : Tendsto wRate atTop (𝓝 0)) :
    ∃ V t, Witness D wRate V t := by
  obtain ⟨F⟩ := cutoffs_exist E
  obtain ⟨w, hw, hc⟩ := countable_tests E
  obtain ⟨V, t, hsym, hs, hb, hd, ho, hp, ht, htests⟩ :=
    infinite_wells True (jetBound F) (Tests D w wRate) (jetBound_nonneg F)
      (radial_step D h hl hg F e he w hw wRate hlim)
  exact ⟨V, t, hsym trivial, hs, hb, hd, by intro hz; simp [hz] at ho,
    hp, ht, from_tests D h V (valid_box hs.continuous hb) t ht w hw hc wRate htests⟩

def orientation (n : ℕ) : ℝ := if Even n then 1 else -1

theorem directional_step (D : Data ℝ) (h : Basic D) (hl : LocalBound D)
    (hg : GroundLaw D) (ho : LineFacts D) (F : Cutoffs ℝ) :
    CanAdvance False (jetBound F) (fun n => Wins D (orientation n)) := by
  intro n a ha R hr hf
  let e := orientation n
  have he : ‖e‖ = 1 := by unfold e orientation; split <;> simp
  let r := 2*R
  have hr' : 5 ≤ r := by unfold r; linarith
  have hrp : 0 < r+1 := by linarith
  let α := min (Real.sqrt (a.c/4)) ((1/4)/(r+1))
  have hac : 0 < a.c := a.cp
  have hα : 0 < α := by unfold α; positivity
  have hsmall : α * (r+1) ≤ 1/4 := (le_div_iff₀ hrp).mp (min_le_right _ _)
  have hsquare : α^2 ≤ a.c/4 := by
    have hb : α ≤ Real.sqrt (a.c/4) := min_le_left _ _
    exact (pow_le_pow_left₀ hα.le hb 2).trans (Real.sq_sqrt (by positivity)).le
  obtain ⟨b, hb, hext, hbot, hback⟩ := low_bottom_stage D h F e he a False ha R hr hf
    (min (α^2) (1/4)) (by positivity)
  have h1 := hbot.trans_le (min_le_left _ _)
  have h2 := hbot.trans_le (min_le_right _ _)
  have h3 : α^2 ≤ b.c/2 := by rw [hext.half]; linarith
  have hbc : D.bot b.u < b.c := by linarith [b.cp]
  obtain ⟨_, hpos, hlim⟩ := hg b.u b.valid b.c b.flat hbc
  have hgain := logarithmic_gain D ho b e r α he hr' hα hsmall h3 (hback id) h1.le h2.le hpos
  obtain ⟨t, htn, hp⟩ := keep_win D h hl e he b hlim hpos hgain n
  obtain ⟨S, hS, hpass⟩ := ((eventually_ge_atTop (R+1)).and hp).exists
  exact ⟨b, t, S, hb, hext, htn, hS, hpass⟩

theorem one_dimensional (D : Data ℝ) (h : Basic D) (hl : LocalBound D)
    (hg : GroundLaw D) (ho : LineFacts D) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ Box v ∧ Decays v ∧ v 0 = 1 ∧ Oscillates D v 1 := by
  obtain ⟨F⟩ := cutoffs_exist ℝ
  obtain ⟨V, t, _, hs, hb, hd, hv, _, ht, hw⟩ :=
    infinite_wells False (jetBound F) (fun n => Wins D (orientation n)) (jetBound_nonneg F)
      (directional_step D h hl hg ho F)
  exact ⟨V, hs, hb, hd, hv, alternate_limits D 1 V h (valid_box hs.continuous hb) t ht hw⟩

end Heat
end

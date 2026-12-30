-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Core
public import Heat.Riccati
public import Heat.HalfLine
public import Heat.Limits
public import Heat.Finite

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem logarithmic_gain (D : Data ℝ) (facts : LineFacts D) (b : Stage ℝ)
    (e r a : ℝ) (he : ‖e‖ = 1) (hr : 5 ≤ r)
    (ha : 0 < a) (hs : a * (r+1) ≤ 1/4) (hc : a^2 ≤ b.c / 2)
    (ht : ∀ s : ℝ, s ≤ -r → b.u (s • e) = b.c)
    (hl : D.bot b.u ≤ a^2) (hl' : D.bot b.u ≤ 1/4)
    (hp : ∀ x, 0 < D.ground b.u x) :
    Real.exp (6/5) * D.ground b.u (-e) ≤ D.ground b.u e := by
  have hbot : D.bot b.u < b.c := by linarith [b.cp]
  obtain ⟨p, hder, hode, hfb, hpb⟩ := facts.ode b.u b.c b.valid b.flat hbot e he
  let f (s : ℝ) := D.ground b.u (s • e)
  let q (s : ℝ) := p s / f s
  have hf (s : ℝ) : 0 < f s := hp _
  have hq (s : ℝ) : HasDerivAt q (b.u (s • e) - D.bot b.u - q s ^ 2) s := by
    have hne := (hf s).ne'
    have h1 : HasDerivAt p ((b.u (s • e) - D.bot b.u) * f s) s := hode s
    have h2 : HasDerivAt f (p s) s := hder s
    convert h1.div h2 hne using 1
    unfold q
    field_simp

  have hinit : a ≤ q (-r) := by
    have hne := (hf (-r)).ne'
    have heq : p (-r) = Real.sqrt (b.c - D.bot b.u) * f (-r) := by
      refine tail_log_derivative f p (-r) _ (Real.sqrt_pos.mpr (sub_pos.mpr hbot))
        hder ?_ hfb hpb
      intro s hs'
      rw [Real.sq_sqrt (sub_nonneg.mpr hbot.le), ← ht s hs']
      exact hode s
    unfold q
    rw [heq, mul_div_cancel_right₀ _ hne]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hlog : 6/5 ≤ Real.log (f 1) - Real.log (f (-1)) := by
    refine riccati_gain q (fun s => Real.log (f s)) r a (D.bot b.u) hr ha hs hl hl' hinit ?_ ?_ ?_
    · intro x _
      exact ⟨_, hq x, by linarith [(b.box (x • e)).1]⟩
    · intro x hx
      have hx' : ‖x • e‖ ≤ 4 := by
        rw [norm_smul, he, mul_one, Real.norm_eq_abs]
        exact abs_le.mpr ⟨hx.1, hx.2.trans (by norm_num)⟩
      exact ⟨_, hq x, by rw [b.core _ hx']⟩
    · intro s _
      have h2 : HasDerivAt f (p s) s := hder s
      exact h2.log (hf s).ne'
  have hExp := Real.exp_le_exp.mpr (le_sub_iff_add_le.mp hlog)
  rw [Real.exp_add, Real.exp_log (hf _), Real.exp_log (hf _)] at hExp
  simpa [f] using hExp

theorem keep_win (D : Data E) (h : Basic D) (hl : LocalBound D) (e : E) (he : ‖e‖ = 1)
    (a : Stage E) (lim : GroundLimit D a.u) (hp : ∀ x, 0 < D.ground a.u x)
    (hgain : Real.exp (6/5) * D.ground a.u (-e) ≤ D.ground a.u e) (n : ℕ) :
    ∃ t : ℝ, (n : ℝ)+1 ≤ t ∧ ∀ᶠ S : ℝ in atTop, ∀ V : E → ℝ,
      Valid V → Box V → V ≤ a.u → Agree V a.u S → Wins D e V t := by
  obtain ⟨t, htn, ht⟩ := ((eventually_ge_atTop ((n : ℝ)+1)).and
    (pick_winning_time D e a.u lim (hp _) hgain)).exists
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) htn
  refine ⟨t, htn, ?_⟩
  filter_upwards [unperturbed_control D h hl a 1 t (1/10) zero_le_one ht0 (by norm_num)]
    with S hc
  intro V hv hb hm hsame
  have he' : ‖-e‖ ≤ 1 := by rw [norm_neg, he]
  have hctrl := hc V hv hb hsame (-e) (-e) he' he'
  rw [show (1:ℝ)+1/10 = 11/10 by norm_num] at hctrl
  exact (mul_le_mul_of_nonneg_left hctrl (Real.exp_pos 2).le).trans
    (ht.trans (h.anti V a.u hv a.valid hm e e t ht0))

end Heat
end

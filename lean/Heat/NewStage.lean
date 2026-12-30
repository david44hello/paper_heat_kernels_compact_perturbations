-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Geometry

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma well_norm_lower {e x : E} {L : ℝ} (he : ‖e‖ = 1)
    (hL : 0 ≤ L) (hx : ‖x - (6*L) • e‖ ≤ L) :
    5 * L ≤ ‖x‖ := by
  have ht := norm_sub_le x (x - (6 * L) • e)
  rw [sub_sub_cancel, norm_smul, he, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 6 * L)] at ht
  linarith

omit [FiniteDimensional ℝ E] in
private lemma scaled_jet_bound (p q f : E → ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f)
    (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (k : ℕ) (x : E)
    (bp : ‖iteratedFDeriv ℝ k p x‖ ≤ C)
    (bq : ‖iteratedFDeriv ℝ k q x‖ ≤ C)
    (bf : ‖iteratedFDeriv ℝ k f x‖ ≤ 2 * C) :
    ‖iteratedFDeriv ℝ k ((c / 2) • (p + q - f)) x‖ ≤ 3 * C * c := by
  have hpk : ContDiff ℝ k p := hp.of_le (by simp)
  have hqk : ContDiff ℝ k q := hq.of_le (by simp)
  have hfk : ContDiff ℝ k f := hf.of_le (by simp)
  have hpq : ContDiff ℝ k (p + q) := hpk.add hqk
  have hpqf : ContDiff ℝ k (p + q - f) := hpq.sub hfk
  have hadd :
      iteratedFDeriv ℝ k (p + q) x =
        iteratedFDeriv ℝ k p x + iteratedFDeriv ℝ k q x := by
    apply iteratedFDeriv_add_apply
    all_goals
      first
      | exact hpk.contDiffAt
      | exact hqk.contDiffAt

  have hsub :
      iteratedFDeriv ℝ k (p + q - f) x =
        iteratedFDeriv ℝ k (p + q) x - iteratedFDeriv ℝ k f x := by
    apply iteratedFDeriv_sub_apply
    all_goals
      first
      | exact hpq.contDiffAt
      | exact hfk.contDiffAt

  have hsmul :
      iteratedFDeriv ℝ k ((c / 2) • (p + q - f)) x =
        (c / 2) • iteratedFDeriv ℝ k (p + q - f) x := by
    change iteratedFDeriv ℝ k (fun y : E => (c / 2) • (p + q - f) y) x =
      (c / 2) • iteratedFDeriv ℝ k (p + q - f) x
    exact iteratedFDeriv_const_smul_apply' (𝕜 := ℝ)
      (f := p + q - f) (x := x) (i := k) (a := c / 2) hpqf.contDiffAt
  rw [hsmul, hsub, hadd, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hc)]
  calc
    _ ≤ (c / 2) * (C + C + 2 * C) := by
      refine mul_le_mul_of_nonneg_left ?_ (half_pos hc).le
      exact (norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add bp bq)) bf)
    _ = 2 * C * c := by ring
    _ ≤ 3 * C * c := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 3) hC) hc.le

omit [FiniteDimensional ℝ E] in
private lemma exterior_jet_bound (F : Cutoffs E) {e : E} {rad : Prop} {L : ℝ}
    (H : Hole F e rad L) (u : E → ℝ) (R c : ℝ)
    (hr : 1 ≤ R) (hc : 0 < c)
    (hu : ∀ y : E, R - 1 ≤ ‖y‖ →
      u y = (c / 2) * (1 + F.B 0 R y - H.f y))
    (k : ℕ) (x : E) (hx : R ≤ ‖x‖) :
    ‖iteratedFDeriv ℝ k u x‖ ≤ 3 * F.C k * c := by
  let r : ℝ := ‖x‖ + 1
  have hr' : 1 ≤ r := by
    dsimp only [r]
    linarith [norm_nonneg x]
  obtain ⟨hp, _, hpone, _, _, hpjets⟩ := F.props 0 r hr'
  obtain ⟨hq, _, _, _, _, hqjets⟩ := F.props 0 R hr
  have hxlo : R - 1 < ‖x‖ := by linarith
  have hxhi : ‖x‖ < r := by
    dsimp only [r]
    linarith
  have hn : Tendsto (fun y : E => ‖y‖) (𝓝 x) (𝓝 ‖x‖) :=
    continuous_norm.continuousAt
  have heq : u =ᶠ[𝓝 x] ((c / 2) • (F.B 0 r + F.B 0 R - H.f)) := by
    filter_upwards [hn.eventually (Ioo_mem_nhds hxlo hxhi)] with y hy
    have hy' : R - 1 < ‖y‖ ∧ ‖y‖ < r := hy
    have hp1 : F.B 0 r y = 1 :=
      hpone y (by simpa only [sub_zero] using hy'.2.le)
    change u y = (c / 2) * (F.B 0 r y + F.B 0 R y - H.f y)
    rw [hu y hy'.1.le, hp1]
  have hjet :
      iteratedFDeriv ℝ k u x =
        iteratedFDeriv ℝ k ((c / 2) • (F.B 0 r + F.B 0 R - H.f)) x := by
    exact (Filter.EventuallyEq.iteratedFDeriv ℝ heq k).eq_of_nhds
  rw [hjet]
  exact scaled_jet_bound (F.B 0 r) (F.B 0 R) H.f hp hq H.smooth
    c (F.C k) hc (by linarith [F.lower k]) k x
    (hpjets k x) (hqjets k x) (H.jets k x)

theorem new_stage (F : Cutoffs E) (a : Stage E) (e : E) (he : ‖e‖ = 1)
    (rad : Prop) (ha : SymmIf rad a.u) (R L : ℝ) (hr : 5 ≤ R) (hl : R ≤ L)
    (hflat : ∀ x : E, R-1 ≤ ‖x‖ → a.u x = a.c) (H : Hole F e rad L) :
    ∃ b : Stage E, SymmIf rad b.u ∧ Extends a b R (fun k => 3 * F.C k) ∧
      (∀ x, ‖x - (6*L) • e‖ ≤ L → b.u x = 0) ∧
      (¬rad → ∀ s : ℝ, s ≤ -(2*R) → b.u (s • e) = b.c) := by
  have hr1 : 1 ≤ R := by linarith
  have hL : 0 ≤ L := by linarith
  obtain ⟨hB, hBbox, hBone, hBzero, hBrad, _⟩ := F.props 0 R hr1
  let u : E → ℝ :=
    fun x => a.u x - (a.c / 2) * ((1 - F.B 0 R x) + H.f x)
  have hu : ContDiff ℝ ∞ u := by
    dsimp only [u]
    exact a.smooth.sub
      (contDiff_const.mul ((contDiff_const.sub hB).add H.smooth))
  have hsame : Agree u a.u R := by
    intro x hx
    have hb : F.B 0 R x = 1 :=
      hBone x (by simpa only [sub_zero] using hx)
    have hf : H.f x = 0 := H.near x (by linarith)
    simp [u, hb, hf]
  have hout : ∀ x : E, R - 1 ≤ ‖x‖ →
      u x = (a.c / 2) * (1 + F.B 0 R x - H.f x) := by
    intro x hx
    dsimp only [u]
    rw [hflat x hx]
    ring
  have hext : ∀ x : E, 2 * R ≤ ‖x‖ →
      u x = (a.c / 2) * (1 - H.f x) := by
    intro x hx
    have hb : F.B 0 R x = 0 :=
      hBzero x (by simpa only [sub_zero] using hx)
    rw [hout x (by linarith), hb, add_zero]
  have hmono : u ≤ a.u := by
    intro x
    have hpos : 0 ≤ (a.c / 2) * ((1 - F.B 0 R x) + H.f x) :=
      mul_nonneg (half_pos a.cp).le
        (add_nonneg (sub_nonneg.mpr (hBbox x).2) (H.box x).1)
    exact sub_le_self _ hpos
  have hbox : Box u := by
    intro x
    refine ⟨?_, (hmono x).trans (a.box x).2⟩
    rcases le_total ‖x‖ R with hx | hx
    · rw [hsame x hx]
      exact (a.box x).1
    · rw [hout x (by linarith)]
      exact mul_nonneg (half_pos a.cp).le
        (sub_nonneg.mpr ((H.box x).2.trans
          (le_add_of_nonneg_right (hBbox x).1)))
  have huFlat : Flat u (a.c / 2) := by
    refine ⟨16 * L, ?_⟩
    intro x hx
    rw [hext x (by linarith), H.far x hx, sub_zero, mul_one]
  have hcore : ∀ x : E, ‖x‖ ≤ 4 → u x = 1 := by
    intro x hx
    exact (hsame x (by linarith)).trans (a.core x hx)
  let b : Stage E :=
    ⟨u, a.c / 2, half_pos a.cp, huFlat, hcore, hbox, hu⟩
  refine ⟨b, ?_, ⟨rfl, hmono, hsame, ?_⟩, ?_, ?_⟩
  · intro hrad x y hxy
    change u x = u y
    dsimp only [u]
    rw [ha hrad x y hxy, hBrad rfl x y hxy, H.symm hrad x y hxy]
  · intro k x hx
    exact exterior_jet_bound F H u R a.c hr1 a.cp hout k x hx
  · intro x hx
    change u x = 0
    have hx' : 2 * R ≤ ‖x‖ := by
      linarith [well_norm_lower he hL hx]
    rw [hext x hx', H.well x hx, sub_self, mul_zero]
  · intro hn s hs
    change u (s • e) = a.c / 2
    have hs' : s ≤ 0 := by linarith
    have hx : 2 * R ≤ ‖s • e‖ := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonpos hs']
      linarith
    rw [hext (s • e) hx, H.back hn s hs', sub_zero, mul_one]

end Heat
end

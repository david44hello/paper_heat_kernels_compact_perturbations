-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure Cutoffs (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  B : E → ℝ → E → ℝ
  C : ℕ → ℝ
  lower : ∀ k, 1 ≤ C k
  props : ∀ (z : E) (r : ℝ), 1 ≤ r →
      ContDiff ℝ ∞ (B z r) ∧ Box (B z r) ∧
      (∀ x, ‖x-z‖ ≤ r → B z r x = 1) ∧
      (∀ x, 2*r ≤ ‖x-z‖ → B z r x = 0) ∧
      (z = 0 → Radial (B z r)) ∧
      ∀ k x, ‖iteratedFDeriv ℝ k (B z r) x‖ ≤ C k

structure Hole (F : Cutoffs E) (e : E) (rad : Prop) (L : ℝ) where
  f : E → ℝ
  smooth : ContDiff ℝ ∞ f
  box : Box f
  near : ∀ x, ‖x‖ ≤ 2*L → f x = 0
  far : ∀ x, 16*L ≤ ‖x‖ → f x = 0
  well : ∀ x, ‖x - (6*L) • e‖ ≤ L → f x = 1
  symm : SymmIf rad f
  back : ¬rad → ∀ s : ℝ, s ≤ 0 → f (s • e) = 0
  jets : ∀ k x, ‖iteratedFDeriv ℝ k f x‖ ≤ 2 * F.C k

omit [FiniteDimensional ℝ E] in
theorem make_hole (F : Cutoffs E) (e : E) (he : ‖e‖ = 1)
    (rad : Prop) (L : ℝ) (hL : 1 ≤ L) : Nonempty (Hole F e rad L) := by
  have hc : ‖(6 * L) • e‖ = 6 * L := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ 6 * L)]
  have hlo (x : E) : 6 * L ≤ ‖x - (6 * L) • e‖ + ‖x‖ := by
    have h := norm_add_le ((6 * L) • e - x) x
    rw [sub_add_cancel, hc, norm_sub_rev] at h
    exact h
  have hhi (x : E) : ‖x‖ ≤ ‖x - (6 * L) • e‖ + 6 * L := by
    have h := norm_add_le (x - (6 * L) • e) ((6 * L) • e)
    rw [sub_add_cancel, hc] at h
    exact h
  by_cases hr : rad
  · obtain ⟨hs8, hb8, hone8, hzero8, hrad8, hj8⟩ :=
      F.props 0 (8 * L) (by linarith)
    obtain ⟨hs2, hb2, hone2, hzero2, hrad2, hj2⟩ :=
      F.props 0 (2 * L) (by linarith)
    simp only [sub_zero] at hone8 hzero8 hone2 hzero2
    refine ⟨{
      f := fun x => F.B 0 (8 * L) x - F.B 0 (2 * L) x
      smooth := hs8.sub hs2
      box := ?_
      near := ?_
      far := ?_
      well := ?_
      symm := ?_
      back := fun hn => (hn hr).elim
      jets := ?_
    }⟩
    · intro x
      change F.B 0 (8 * L) x - F.B 0 (2 * L) x ∈ Icc (0 : ℝ) 1
      by_cases hx : ‖x‖ ≤ 4 * L
      · rw [hone8 x (by linarith)]
        exact ⟨sub_nonneg.mpr (hb2 x).2, sub_le_self _ (hb2 x).1⟩
      · rw [hzero2 x (by linarith), sub_zero]
        exact hb8 x
    · intro x hx
      rw [hone8 x (by linarith), hone2 x hx, sub_self]
    · intro x hx
      rw [hzero8 x (by linarith), hzero2 x (by linarith), sub_self]
    · intro x hx
      have hxlo : 5 * L ≤ ‖x‖ := by linarith [hlo x]
      have hxhi : ‖x‖ ≤ 7 * L := by linarith [hhi x]
      rw [hone8 x (by linarith), hzero2 x (by linarith), sub_zero]
    · intro _ x y hxy
      change F.B 0 (8 * L) x - F.B 0 (2 * L) x =
        F.B 0 (8 * L) y - F.B 0 (2 * L) y
      rw [hrad8 rfl x y hxy, hrad2 rfl x y hxy]
    · intro k x
      have hs8k : ContDiff ℝ k (F.B 0 (8 * L)) :=
        hs8.of_le (by simp)
      have hs2k : ContDiff ℝ k (F.B 0 (2 * L)) :=
        hs2.of_le (by simp)
      have hd :
          iteratedFDeriv ℝ k
              (fun y => F.B 0 (8 * L) y - F.B 0 (2 * L) y) x =
            iteratedFDeriv ℝ k (F.B 0 (8 * L)) x -
              iteratedFDeriv ℝ k (F.B 0 (2 * L)) x := by
        apply iteratedFDeriv_sub_apply
        all_goals
          first
          | exact hs8k.contDiffAt
          | exact hs2k.contDiffAt

      rw [hd]
      calc
        _ ≤ ‖iteratedFDeriv ℝ k (F.B 0 (8 * L)) x‖ +
            ‖iteratedFDeriv ℝ k (F.B 0 (2 * L)) x‖ := norm_sub_le _ _
        _ ≤ F.C k + F.C k := add_le_add (hj8 k x) (hj2 k x)
        _ = 2 * F.C k := (two_mul _).symm
  · obtain ⟨hs, hb, hone, hzero, _, hj⟩ :=
      F.props ((6 * L) • e) L hL
    refine ⟨{
      f := F.B ((6 * L) • e) L
      smooth := hs
      box := hb
      near := ?_
      far := ?_
      well := hone
      symm := fun h => (hr h).elim
      back := ?_
      jets := ?_
    }⟩
    · intro x hx
      apply hzero
      linarith [hlo x]
    · intro x hx
      apply hzero
      linarith [hhi x]
    · intro _ s hs'
      apply hzero
      rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs,
        abs_of_nonpos (by linarith : s - 6 * L ≤ 0)]
      linarith
    · intro k x
      linarith [hj k x, F.lower k]

end Heat
end

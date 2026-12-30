-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

/-- On the constant left tail only the square-integrable branch survives. -/
theorem tail_log_derivative (f p : ℝ → ℝ) (b κ : ℝ) (hk : 0 < κ)
    (hf : ∀ s : ℝ, HasDerivAt f (p s) s)
    (hp : ∀ s : ℝ, s ≤ b → HasDerivAt p (κ^2 * f s) s)
    (hfb : ∃ B : ℝ, ∀ s, |f s| ≤ B)
    (hpb : ∃ B : ℝ, ∀ s, |p s| ≤ B) :
    p b = κ * f b := by
  obtain ⟨Bf, hBf⟩ := hfb
  obtain ⟨Bp, hBp⟩ := hpb
  let g : ℝ → ℝ := fun s => Real.exp (κ * s) * (p s - κ * f s)
  have hg (s : ℝ) (hs : s ≤ b) : HasDerivAt g 0 s := by
    have hlin : HasDerivAt (fun t : ℝ => κ * t) κ s := by
      simpa using (hasDerivAt_id' s).const_mul κ
    have hsub : HasDerivAt (fun t : ℝ => p t - κ * f t)
        (κ^2 * f s - κ * p s) s := by
      exact (hp s hs).sub ((hf s).const_mul κ)
    convert hlin.exp.mul hsub using 1; ring
  have hcont : ContinuousOn g (Iic b) := by
    intro x hx
    exact (hg x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Iic b)) := by
    intro x hx
    have hx' : x ∈ Iic b := interior_subset hx
    exact (hg x hx').differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn g (Iic b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic b) hcont hdiff
    intro x hx
    have hx' : x ∈ Iic b := interior_subset hx
    exact le_of_eq (hg x hx').deriv.symm
  have hanti : AntitoneOn g (Iic b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic b) hcont hdiff
    intro x hx
    have hx' : x ∈ Iic b := interior_subset hx
    exact le_of_eq (hg x hx').deriv
  have hconst (x : ℝ) (hx : x ≤ b) : g x = g b := by
    have hb : b ∈ Iic b := mem_Iic.mpr le_rfl
    exact le_antisymm (hmono hx hb hx) (hanti hx hb hx)
  have hz : g b = 0 := by
    by_contra hne
    have hpos : 0 < |g b| := abs_pos.mpr hne
    let C : ℝ := Bp + κ * Bf
    let x : ℝ := min b (-(C / |g b|) / κ)
    have hxb : x ≤ b := min_le_left _ _
    have hmul : x * κ ≤ -(C / |g b|) :=
      (le_div_iff₀ hk).mp (min_le_right b (-(C / |g b|) / κ))
    have hlt : C / |g b| < Real.exp (-(κ * x)) := by
      linarith only [hmul, Real.add_one_le_exp (-(κ * x))]
    have hident : Real.exp (-(κ * x)) * g b = p x - κ * f x := by
      rw [← hconst x hxb]
      dsimp [g]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hbound : Real.exp (-(κ * x)) * |g b| ≤ C := by
      calc
        Real.exp (-(κ * x)) * |g b| =
            |Real.exp (-(κ * x)) * g b| := by
              symm
              rw [abs_mul, abs_of_pos (Real.exp_pos (-(κ * x)))]
        _ = |p x - κ * f x| := by rw [hident]
        _ ≤ |p x| + |-(κ * f x)| := by
              rw [sub_eq_add_neg]
              exact abs_add_le _ _
        _ ≤ C := by
              rw [abs_neg, abs_mul, abs_of_pos hk]
              exact add_le_add (hBp x)
                (mul_le_mul_of_nonneg_left (hBf x) hk.le)
    exact (not_lt_of_ge hbound) ((div_lt_iff₀ hpos).mp hlt)
  change Real.exp (κ * b) * (p b - κ * f b) = 0 at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne')

end Heat
end

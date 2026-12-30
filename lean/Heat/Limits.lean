-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def Wins (D : Data E) (e : E) (V : E → ℝ) (t : ℝ) : Prop :=
  Real.exp 2 * D.K V (-e) (-e) t ≤ D.K V e e t

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem alternate_limits (D : Data E) (e : E) (V : E → ℝ) (h : Basic D) (hv : Valid V)
    (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (hw : ∀ n, Wins D (if Even n then e else -e) V (t n)) : Oscillates D V e := by
  have hlarge (b : ℝ) : ∃ n : ℕ, ∀ m : ℕ, n ≤ m → b ≤ t m ∧ 0 < t m := by
    exact Filter.eventually_atTop.mp
      ((ht.eventually (eventually_ge_atTop b)).and
        (ht.eventually (eventually_gt_atTop (0 : ℝ))))
  constructor
  · intro a ha
    rw [Filter.frequently_atTop]
    intro b
    obtain ⟨n, hn⟩ := hlarge b
    obtain ⟨hb, hp⟩ := hn (2 * n) (by omega)
    refine ⟨t (2 * n), hb, ?_⟩
    have heven : Even (2 * n) := ⟨n, two_mul n⟩
    have hwin := hw (2 * n)
    rw [ite_eq_left heven] at hwin
    unfold Wins at hwin
    exact lt_of_lt_of_le ha
      ((le_div_iff₀ (h.positive V hv (-e) (-e) _ hp)).mpr hwin)
  · intro a ha
    rw [Filter.frequently_atTop]
    intro b
    obtain ⟨n, hn⟩ := hlarge b
    obtain ⟨hb, hp⟩ := hn (2 * n + 1) (by omega)
    refine ⟨t (2 * n + 1), hb, ?_⟩
    have hodd : ¬ Even (2 * n + 1) := by
      rintro ⟨k, hk⟩
      omega
    have hwin := hw (2 * n + 1)
    rw [ite_eq_right hodd] at hwin
    unfold Wins at hwin
    rw [neg_neg] at hwin
    refine lt_of_le_of_lt ?_ ha
    rw [Real.exp_neg, ← one_div,
      div_le_div_iff₀ (h.positive V hv (-e) (-e) _ hp) (Real.exp_pos 2),
      one_mul, mul_comm (D.K V e e _)]
    exact hwin

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem pick_winning_time (D : Data E) (e : E) (U : E → ℝ)
    (hg : GroundLimit D U) (hp : 0 < D.ground U (-e))
    (hbetter : Real.exp (6/5) * D.ground U (-e) ≤ D.ground U e) :
    ∀ᶠ t : ℝ in atTop, Real.exp 2 * ((11/10) * D.K U (-e) (-e) t) ≤ D.K U e e t := by
  have hdiag (x : E) :
      Tendsto (fun t : ℝ => Real.exp (D.bot U * t) * D.K U x x t)
        atTop (𝓝 (D.ground U x * D.ground U x)) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    filter_upwards [hg ε hε] with t ht
    rw [Real.dist_eq]
    exact ht x x
  have hconst : Real.exp 2 * (11 / 10) < Real.exp (6 / 5) * Real.exp (6 / 5) := by
    rw [← Real.exp_add, show (6 : ℝ) / 5 + 6 / 5 = 2 + 2 / 5 by norm_num,
      Real.exp_add]
    apply mul_lt_mul_of_pos_left _ (Real.exp_pos 2)
    exact lt_of_lt_of_le (by norm_num : (11 : ℝ) / 10 < 2 / 5 + 1)
      (Real.add_one_le_exp (2 / 5))
  have hlim :
      Real.exp 2 * (11 / 10) * (D.ground U (-e) * D.ground U (-e)) <
        D.ground U e * D.ground U e := by
    calc
      _ < Real.exp (6 / 5) * Real.exp (6 / 5) *
          (D.ground U (-e) * D.ground U (-e)) :=
        mul_lt_mul_of_pos_right hconst (mul_pos hp hp)
      _ = (Real.exp (6 / 5) * D.ground U (-e)) *
          (Real.exp (6 / 5) * D.ground U (-e)) := by ring
      _ ≤ _ := mul_self_le_mul_self (mul_pos (Real.exp_pos _) hp).le hbetter
  have hleft :
      Tendsto (fun t : ℝ => Real.exp 2 * (11 / 10) *
        (Real.exp (D.bot U * t) * D.K U (-e) (-e) t))
        atTop (𝓝 (Real.exp 2 * (11 / 10) *
          (D.ground U (-e) * D.ground U (-e)))) :=
    tendsto_const_nhds.mul (hdiag (-e))
  obtain ⟨c, hlc, hcr⟩ := exists_between hlim
  have hbelow : ∀ᶠ t : ℝ in atTop,
      Real.exp 2 * (11 / 10) *
        (Real.exp (D.bot U * t) * D.K U (-e) (-e) t) < c :=
    hleft (Iio_mem_nhds hlc)
  have habove : ∀ᶠ t : ℝ in atTop,
      c < Real.exp (D.bot U * t) * D.K U e e t :=
    (hdiag e) (Ioi_mem_nhds hcr)
  filter_upwards [hbelow, habove] with t ht₁ ht₂
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos (D.bot U * t))
  calc
    _ = Real.exp 2 * (11 / 10) *
        (Real.exp (D.bot U * t) * D.K U (-e) (-e) t) := by ring
    _ ≤ _ := le_of_lt (lt_trans ht₁ ht₂)

end Heat
end

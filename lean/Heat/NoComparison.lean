-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem rate_limits : (∀ s : ℝ, 0 < s → 0 < rate s) ∧
    Tendsto rate atTop (𝓝 0) ∧ Tendsto (fun s : ℝ => Real.exp (-rate s * s)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun s : ℝ => Real.sqrt (1 + s)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b ^ 2)] with s hs
    calc
      b ≤ |b| := le_abs_self b
      _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
      _ ≤ Real.sqrt (1 + s) := Real.sqrt_le_sqrt (by linarith)
  have hr : Tendsto rate atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  have hprod : Tendsto (fun s : ℝ => rate s * s) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hsqrt.eventually (eventually_ge_atTop (b + 1)),
      hr.eventually (Iio_mem_nhds zero_lt_one)] with s hs hsb hrb
    change b + 1 ≤ Real.sqrt (1 + s) at hsb
    change rate s < 1 at hrb
    have hpos : 0 < 1 + s := by linarith
    have hn : Real.sqrt (1 + s) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hid : rate s * (1 + s) = Real.sqrt (1 + s) := by
      calc
        rate s * (1 + s) = rate s * (Real.sqrt (1 + s)) ^ 2 := by
          rw [Real.sq_sqrt hpos.le]
        _ = Real.sqrt (1 + s) := by
          unfold rate
          rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    change b ≤ rate s * s
    linarith only [hsb, hrb, hid]
  refine ⟨?_, hr, ?_⟩
  · intro s hs
    unfold rate
    positivity
  · simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hprod

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem inequivalent_of_separation (D : Data E) (h : Basic D) (V : E → ℝ)
    (hv : Valid V) (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (hs : Separation D rate V t) (W : E → ℝ) (hw : Continuous W)
    (hcs : HasCompactSupport W) (hne : W ≠ 0) (hsign : 0 ≤ W ∨ W ≤ 0) :
    ¬ Comparable D V (V + W) := by
  rintro ⟨c, C, hc, hcomp⟩
  have hlim : Tendsto (fun n => Real.exp (-rate (t n) * t n)) atTop (𝓝 0) :=
    rate_limits.2.2.comp ht
  have hlimC : Tendsto (fun n => Real.exp (-rate (t n) * t n) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hlim.mul_const C
  suffices hf : ∀ᶠ _n : ℕ in atTop, False by
    obtain ⟨_, hbad⟩ := hf.exists
    exact hbad
  filter_upwards [ht.eventually (eventually_gt_atTop (0 : ℝ)),
    hs W hw hcs hne 1 zero_lt_one,
    hlim.eventually (Iio_mem_nhds hc),
    hlimC.eventually (Iio_mem_nhds zero_lt_one)] with n hn hsep hlt hltC
  change 0 < t n at hn
  change Real.exp (-rate (t n) * t n) < c at hlt
  change Real.exp (-rate (t n) * t n) * C < 1 at hltC
  have hk := h.positive V hv 0 0 (t n) hn
  have h0 : ‖(0 : E)‖ ≤ (1 : ℝ) := by simp
  obtain ⟨hpos, hneg⟩ := hsep 0 0 h0 h0
  obtain ⟨hl, hu⟩ := hcomp 0 0 (t n) hn
  rcases hsign with hp | hm
  · exact (not_lt_of_ge (hl.trans (hpos hp))) (mul_lt_mul_of_pos_right hlt hk)
  · have hle := (hneg hm).trans (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)
    rw [← mul_assoc] at hle
    have hlt' := mul_lt_mul_of_pos_right hltC hk
    rw [one_mul] at hlt'
    exact (not_lt_of_ge hle) hlt'

end Heat
end

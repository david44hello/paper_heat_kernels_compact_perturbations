-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Consequences
public import Heat.Rates

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem divergent_factor (f g r : ℕ → ℝ)
    (hpos : ∀ᶠ n in atTop, 0 < f n)
    (hlim : Tendsto r atTop (𝓝 0))
    (hsmall : ∀ᶠ n in atTop, f n ≤ r n * g n)
    (hg : ∀ᶠ n in atTop, 0 < g n) :
    Tendsto (fun n => g n / f n) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  set M : ℝ := max 1 b
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one (le_max_left 1 b)
  have hmul : Tendsto (fun n => r n * M) atTop (𝓝 0) := by
    simpa [zero_mul] using hlim.mul_const M
  have hr : ∀ᶠ n in atTop, r n * M < 1 :=
    hmul.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hpos, hg, hsmall, hr] with n hf hg' hsm hrn
  have h1 : M * f n ≤ (r n * M) * g n := by
    calc
      M * f n ≤ M * (r n * g n) := mul_le_mul_of_nonneg_left hsm hM_nonneg
      _ = (r n * M) * g n := by rw [← mul_assoc, mul_comm M (r n)]
  have h2 : (r n * M) * g n ≤ g n := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hrn.le hg'.le
  have h3 : b * f n ≤ M * f n :=
    mul_le_mul_of_nonneg_right (le_max_right 1 b) hf.le
  exact (le_div_iff₀ hf).mpr (le_trans h3 (le_trans h1 h2))

omit [FiniteDimensional ℝ E] in
theorem unbounded_change (D : Data E) (h : Basic D) (V : E → ℝ) (t : ℕ → ℝ)
    (hw : Witness D rate V t) (W : E → ℝ) (hc : Continuous W)
    (hcs : HasCompactSupport W) (hn : W ≠ 0) (x y : E) :
    (0 ≤ W → Tendsto (fun n => D.K V x y (t n) / D.K (V+W) x y (t n)) atTop atTop) ∧
    (W ≤ 0 → Tendsto (fun n => D.K (V+W) x y (t n) / D.K V x y (t n)) atTop atTop) := by
  obtain ⟨_, hs, hb, _, _, ht, ht', hsep⟩ := hw
  have hv := valid_box hs.continuous hb
  have hw' := valid_add hv (valid_compact hc hcs)
  have hu : ∀ᶠ n in atTop, 0 < D.K V x y (t n) :=
    Eventually.of_forall fun n => h.positive V hv x y (t n) (ht n)
  have hp : ∀ᶠ n in atTop, 0 < D.K (V+W) x y (t n) :=
    Eventually.of_forall fun n => h.positive (V+W) hw' x y (t n) (ht n)
  have hz : Tendsto (fun n => Real.exp (-rate (t n) * t n)) atTop (𝓝 0) :=
    rate_limits.2.2.comp ht'
  let R := 1 + ‖x‖ + ‖y‖
  have hr : 0 < R := by unfold R; positivity
  have h1 : ‖x‖ ≤ R := by unfold R; linarith [norm_nonneg y]
  have h2 : ‖y‖ ≤ R := by unfold R; linarith [norm_nonneg x]
  have he := hsep W hc hcs hn R hr
  constructor
  · intro hw0
    exact divergent_factor _ _ _ hp hz (he.mono fun n h' => (h' x y h1 h2).1 hw0) hu
  · intro hw0
    exact divergent_factor _ _ _ hu hz (he.mono fun n h' => (h' x y h1 h2).2 hw0) hp

/-- Pinchover, Corollary 6.1, applied at a fixed pair of points. -/
def LogAsymptotic (D : Data E) : Prop :=
  ∀ U, Valid U → ∀ x y, Tendsto (fun t => Real.log (D.K U x y t) / t) atTop (𝓝 (-D.bot U))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem optimal_order (D : Data E) (h : OrderLaws D) (hp : LogAsymptotic D)
    (U V : E → ℝ) (hu : Valid U) (hv : Valid V) (hu0 : D.bot U = 0) (hv0 : D.bot V = 0)
    (x y : E) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, Real.exp (-c*t) < D.K U x y t / D.K V x y t ∧
      D.K U x y t / D.K V x y t < Real.exp (c*t) := by
  refine ratio_below_exponential _ _ (h.positive U hu x y) (h.positive V hv x y) ?_ ?_ c hc
  · simpa [hu0] using hp U hu x y
  · simpa [hv0] using hp V hv x y

end Heat
end

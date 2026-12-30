-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem control_valid_add {U W : E → ℝ} (hu : Valid U) (hw : Valid W) :
    Valid (U + W) := by
  obtain ⟨hu', C, hC⟩ := hu
  obtain ⟨hw', A, hA⟩ := hw
  refine ⟨hu'.add hw', C + A, ?_⟩
  intro x
  exact (abs_add_le (U x) (W x)).trans (add_le_add (hC x) (hA x))

private theorem control_eventually (a M R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, R < S ∧ a / (2 * (S - R)^2) * M ≤ ε := by
  filter_upwards [eventually_ge_atTop (max 1 (a * M / ε) + R)] with S hS
  have hmax : max 1 (a * M / ε) ≤ S - R :=
    le_sub_iff_add_le.mpr hS
  have hone : (1 : ℝ) ≤ S - R := (le_max_left _ _).trans hmax
  have hpos : 0 < S - R := lt_of_lt_of_le zero_lt_one hone
  have hlarge : S - R ≤ 2 * (S - R)^2 := by
    nlinarith only [hone, sq_nonneg (S - R - 1)]
  have hbound : a * M / ε ≤ 2 * (S - R)^2 :=
    ((le_max_right _ _).trans hmax).trans hlarge
  refine ⟨sub_pos.mp hpos, ?_⟩
  have hden : 0 < 2 * (S - R)^2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden, mul_comm ε]
  exact (div_le_iff₀ hε).mp hbound

theorem fixed_time_control (D : Data E) (h : Basic D) (hlocal : LocalBound D)
    (U : E → ℝ) (hu : Valid U) (hbox : Box U) (W : E → ℝ) (hw : Valid W) (hw0 : 0 ≤ W)
    (R t δ : ℝ) (hr : 0 ≤ R) (ht : 0 < t) (hd : 0 < δ) :
    ∀ᶠ S : ℝ in atTop, ∀ V : E → ℝ, Valid V → Box V → Agree V U S →
      ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R →
        D.K (V+W) x y t ≤ (1+δ) * D.K (U+W) x y t := by
  have := FiniteDimensional.proper ℝ E
  have hzero : Valid (0 : E → ℝ) := by
    refine ⟨continuous_const, 0, ?_⟩
    intro x
    simp
  have huw : Valid (U + W) := control_valid_add hu hw
  have hu0 : 0 ≤ U := fun z => (hbox z).1
  have huw0 : 0 ≤ U + W := add_nonneg hu0 hw0
  let B := Metric.closedBall (0 : E) R
  have hB : IsCompact B := isCompact_closedBall (0 : E) R
  have hmem : ∀ x : E, ‖x‖ ≤ R → x ∈ B := by
    intro x hx
    simpa only [B, Metric.mem_closedBall, dist_zero_right] using hx
  have h0B : (0 : E) ∈ B := hmem 0 (by simpa using hr)
  have hne : (B ×ˢ B).Nonempty := ⟨(0, 0), h0B, h0B⟩
  have hc : IsCompact (B ×ˢ B) := hB.prod hB
  obtain ⟨p, _, hp⟩ :=
    hc.exists_isMinOn hne (h.continuous (U + W) huw t ht).continuousOn
  obtain ⟨q, _, hq⟩ :=
    hc.exists_isMaxOn hne (h.continuous 0 hzero t ht).continuousOn
  have hp0 : 0 < D.K (U + W) p.1 p.2 t :=
    h.positive (U + W) huw p.1 p.2 t ht
  filter_upwards [control_eventually ((Module.finrank ℝ E : ℝ) * t^2)
    (D.K 0 q.1 q.2 t) R (δ * D.K (U + W) p.1 p.2 t) (mul_pos hd hp0)] with S hS
  intro V hv hvbox hagree x y hx hy
  have hxy : (x, y) ∈ B ×ˢ B := ⟨hmem x hx, hmem y hy⟩
  have hmin : D.K (U + W) p.1 p.2 t ≤ D.K (U + W) x y t := hp hxy
  have hmax : D.K 0 x y t ≤ D.K 0 q.1 q.2 t := hq hxy
  have hvw : Valid (V + W) := control_valid_add hv hw
  have hv0 : 0 ≤ V := fun z => (hvbox z).1
  have hvw0 : 0 ≤ V + W := add_nonneg hv0 hw0
  have hdiff : ∀ z, |(V + W) z - (U + W) z| ≤ 1 := by
    intro z
    change |(V z + W z) - (U z + W z)| ≤ (1 : ℝ)
    apply abs_le.mpr
    constructor
    · linarith only [(hvbox z).1, (hbox z).2]
    · linarith only [(hvbox z).2, (hbox z).1]
  have heq : ∀ z, ‖z‖ < S → (V + W) z = (U + W) z := by
    intro z hz
    exact congrArg (fun a : ℝ => a + W z) (hagree z hz.le)
  have hloc := hlocal (V + W) (U + W) hvw huw hvw0 huw0 hdiff
    S R hS.1 heq x y hx hy t ht
  have hbound :
      D.K (V + W) x y t - D.K (U + W) x y t ≤ δ * D.K (U + W) x y t := by
    calc
      D.K (V + W) x y t - D.K (U + W) x y t
          ≤ |D.K (V + W) x y t - D.K (U + W) x y t| := le_abs_self _
      _ ≤ (Module.finrank ℝ E : ℝ) * t^2 / (2 * (S - R)^2) * D.K 0 x y t := hloc
      _ ≤ (Module.finrank ℝ E : ℝ) * t^2 / (2 * (S - R)^2) * D.K 0 q.1 q.2 t :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
      _ ≤ δ * D.K (U + W) p.1 p.2 t := hS.2
      _ ≤ δ * D.K (U + W) x y t := mul_le_mul_of_nonneg_left hmin hd.le
  linarith only [hbound]

end Heat
end

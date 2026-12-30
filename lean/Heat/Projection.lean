-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] {μ : Measure E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem matrix_bound (D : Data E) (A : Flow E μ) (fc : FunctionalCalculus D A)
    (U : E → ℝ) (hu : Valid U) (s : ℝ) (hs : 0 < s) (f g : Ltwo μ) :
    |Real.exp (D.bot U * s) * ⟪f, A.T U s g⟫| ≤ ‖f‖ * ‖g‖ := by
  calc
    _ = |⟪f, Real.exp (D.bot U * s) • A.T U s g⟫| := by
      rw [real_inner_smul_right]
    _ ≤ ‖f‖ * ‖Real.exp (D.bot U * s) • A.T U s g‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖f‖ * ‖g‖ :=
      mul_le_mul_of_nonneg_left (fc.contraction U hu s hs g) (norm_nonneg f)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem projection_bound (D : Data E) (A : Flow E μ) (fc : FunctionalCalculus D A)
    (U : E → ℝ) (hu : Valid U) (v : Ltwo μ) (hv : BottomMode D A U v)
    (hn : ‖v‖ = 1) (hsp : ∀ f, BottomMode D A U f → ∃ c : ℝ, f = c • v)
    (hi : Isolated (D.spec U) (D.bot U)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → ∀ f g : Ltwo μ,
      |Real.exp (D.bot U * s) * ⟪f, A.T U s g⟫ - ⟪f,v⟫ * ⟪g,v⟫| ≤
        ‖f‖ * ‖g‖ * Real.exp (-δ*s) := by
  obtain ⟨δ, hδ, hgap⟩ := hi
  refine ⟨δ, hδ, ?_⟩
  intro s hs f g
  let w := g - ⟪g,v⟫ • v
  have hw : ⟪w,v⟫ = 0 := by
    unfold w
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    ring
  have hwn : ‖w‖ ≤ ‖g‖ := by
    have hvg : ⟪v,g⟫ = ⟪g,v⟫ := real_inner_comm _ _
    have hsq : ‖w‖ ^ 2 = ‖g‖ ^ 2 - ⟪g,v⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq w]
      change ⟪w, g - ⟪g,v⟫ • v⟫ = ‖g‖ ^ 2 - ⟪g,v⟫ ^ 2
      rw [inner_sub_right, real_inner_smul_right, hw, mul_zero, sub_zero]
      unfold w
      rw [inner_sub_left, real_inner_smul_left, hvg, real_inner_self_eq_norm_sq]
      ring
    apply le_of_sq_le_sq _ (norm_nonneg g)
    rw [hsq]
    exact sub_le_self _ (sq_nonneg _)
  have hc := fc.complement U hu v hv hn hsp δ hδ hgap s hs w hw
  have hexp : Real.exp (D.bot U * s) * Real.exp (-D.bot U * s) = 1 := by
    rw [← Real.exp_add, show D.bot U * s + -D.bot U * s = 0 by ring,
      Real.exp_zero]
  have hproj :
      ⟪f, Real.exp (D.bot U * s) • A.T U s w⟫ =
        Real.exp (D.bot U * s) * ⟪f, A.T U s g⟫ - ⟪f,v⟫ * ⟪g,v⟫ := by
    unfold w
    rw [map_sub, map_smul, hv s hs, real_inner_smul_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right]
    calc
      _ = Real.exp (D.bot U * s) * ⟪f, A.T U s g⟫ -
          (Real.exp (D.bot U * s) * Real.exp (-D.bot U * s)) *
            (⟪f,v⟫ * ⟪g,v⟫) := by ring
      _ = _ := by rw [hexp, one_mul]
  rw [← hproj]
  calc
    _ ≤ ‖f‖ * ‖Real.exp (D.bot U * s) • A.T U s w‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖f‖ * (Real.exp (-δ*s) * ‖w‖) :=
      mul_le_mul_of_nonneg_left hc (norm_nonneg f)
    _ = ‖f‖ * ‖w‖ * Real.exp (-δ*s) := by ring
    _ ≤ ‖f‖ * ‖g‖ * Real.exp (-δ*s) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwn (norm_nonneg f))
        (Real.exp_pos _).le

end Heat
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def testTent (q : E) (r : ℝ) (x : E) : ℝ :=
  max 0 (r - dist x q)

private theorem testTent_properties (q : E) {r : ℝ} (hr : 0 < r) :
    Continuous (testTent q r) ∧ HasCompactSupport (testTent q r) ∧
      testTent q r ≠ 0 ∧ 0 ≤ testTent q r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold testTent
    fun_prop
  · refine HasCompactSupport.intro (isCompact_closedBall q r) ?_
    intro y hy
    have h : r < dist y q :=
      lt_of_not_ge (fun h => hy (Metric.mem_closedBall.mpr h))
    exact max_eq_left (sub_nonpos.mpr h.le)
  · intro h
    have hq : testTent q r q = 0 := congrFun h q
    rw [testTent, dist_self, sub_zero, max_eq_right hr.le] at hq
    exact hr.ne' hq
  · intro y
    exact le_max_left _ _

/-- A countable family of compactly supported continuous positive tests. -/
theorem countable_tests (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ w : ℕ → E → ℝ,
      (∀ j, Continuous (w j) ∧ HasCompactSupport (w j) ∧ w j ≠ 0 ∧ 0 ≤ w j) ∧
      ∀ W : E → ℝ, Continuous W → W ≠ 0 → 0 ≤ W → ∃ j, w j ≤ W := by
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq E
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by
    unfold r
    positivity
  refine ⟨fun j => testTent (q (Nat.unpair j).1) (r (Nat.unpair j).2), ?_, ?_⟩
  · intro j
    exact testTent_properties _ (hr _)
  · intro W hW hne hnonneg
    have hpos : ∃ x, 0 < W x := by
      by_contra! h
      exact hne (funext fun x => le_antisymm (h x) (hnonneg x))
    obtain ⟨x, hx⟩ := hpos
    have hopen : IsOpen {y : E | W x / 2 < W y} :=
      isOpen_lt continuous_const hW
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.isOpen_iff.mp hopen x (show W x / 2 < W x by linarith)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt
      (show 0 < min (W x / 2) (δ / 2) from
        lt_min (half_pos hx) (half_pos hδ))
    change r n < min (W x / 2) (δ / 2) at hn
    obtain ⟨hnW, hnδ⟩ := lt_min_iff.mp hn
    obtain ⟨y, ⟨i, rfl⟩, hi⟩ :=
      Metric.mem_closure_iff.mp (hq x) (r n) (hr n)
    have hi' : dist (q i) x < r n := by
      simpa only [dist_comm] using hi
    have hle : testTent (q i) (r n) ≤ W := by
      intro z
      change max 0 (r n - dist z (q i)) ≤ W z
      refine max_le (hnonneg z) ?_
      by_cases hz : dist z (q i) < r n
      · have hzx : dist z x < δ := by
          calc
            dist z x ≤ dist z (q i) + dist (q i) x :=
              dist_triangle _ _ _
            _ < r n + r n := add_lt_add hz hi'
            _ < δ := by linarith
        have hWz : W x / 2 < W z := hball (Metric.mem_ball.mpr hzx)
        exact (sub_le_self _ dist_nonneg).trans (hnW.trans hWz).le
      · exact (sub_nonpos.mpr (le_of_not_gt hz)).trans (hnonneg z)
    refine ⟨Nat.pair i n, ?_⟩
    simpa only [Nat.unpair_pair] using hle

end Heat
end

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Collapse

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

/-- Theorem 1.1 in dimension d ≥ 1, given the kernel, spectral and variational results
in AnalysisFacts. Every positive rate tending to zero has one smooth radial witness
(with values in [0, 1], all derivatives decaying at infinity, and V ≠ 0) and one sequence
of positive times tending to infinity such that, for every nonzero continuous compactly
supported perturbation W with W ≥ 0 or W ≤ 0 and every R > 0, the prescribed separation
holds on the ball ‖x‖, ‖y‖ ≤ R for all sufficiently large n (depending on W and R). -/
theorem simultaneous_separation
    {d : ℕ} [NeZero d] (D : Data (Space d)) (A : Flow (Space d) volume)
    (Q : Form (Space d) volume) (ess : (Space d → ℝ) → Set ℝ) (H : AnalysisFacts D A Q ess)
    (wRate : ℝ → ℝ) (_hpos : ∀ t > 0, 0 < wRate t) (hlim : Tendsto wRate atTop (𝓝 0)) :
    ∃ V t, Witness D wRate V t := by
  exact radial_construction D H.basic H.locality H.comparison (axis d) (axis_norm d) wRate hlim

/-- Corollary 1.2 in dimension d ≥ 1, given AnalysisFacts and the supersolution,
Green potential and spectral results in GreenFacts. Establishes existence of a witness
(V, t) at the rate (1 + t)^(-1/2) such that V is subcritical with spectrum [0, ∞),
equivalence fails for every nonzero multiplier of every smooth nonzero compactly
supported perturbation of one sign, spectral and subcriticality stability hold near zero,
every continuous nonnegative nonzero compact addition preserves those conclusions,
the larger-to-smaller kernel ratio diverges at every pair of points along t_n,
doubling fails at every point, and there exists a smooth nonnegative nonzero compactly
supported W such that V and V + W are subcritical with equal spectra and inequivalent
heat kernels. -/
theorem equal_spectra
    {d : ℕ} [NeZero d] (D : Data (Space d)) (A : Flow (Space d) volume)
    (Q : Form (Space d) volume) (ess : (Space d → ℝ) → Set ℝ) (H : AnalysisFacts D A Q ess)
    (lap : (Space d → ℝ) → (Space d → ℝ) → Prop) (green : GreenFacts D lap) :
    ∃ V t, Witness D rate V t ∧ Subcritical D V ∧ D.spec V = Ici 0 ∧ Corollary D V ∧
      (∀ W : Space d → ℝ, Continuous W → HasCompactSupport W → 0 ≤ W → W ≠ 0 →
        Subcritical D (V+W) ∧ D.spec (V+W) = Ici 0 ∧ ¬ Comparable D V (V+W)) ∧
      (∀ W : Space d → ℝ, Continuous W → HasCompactSupport W →
        ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ →
          Subcritical D (V+ε • W) ∧ D.spec (V+ε • W) = Ici 0) ∧
      (∀ W : Space d → ℝ, Continuous W → HasCompactSupport W → W ≠ 0 →
        ∀ x y : Space d,
        (0 ≤ W → Tendsto (fun n => D.K V x y (t n) / D.K (V+W) x y (t n)) atTop atTop) ∧
        (W ≤ 0 → Tendsto (fun n => D.K (V+W) x y (t n) / D.K V x y (t n)) atTop atTop)) ∧
      (∀ x, ¬ Doubling D V x) ∧
      ∃ W : Space d → ℝ, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ W ≠ 0 ∧ 0 ≤ W ∧
        Subcritical D (V+W) ∧ D.spec (V+W) = D.spec V ∧ ¬ Comparable D V (V+W) := by
  have p := criticality_of_green D lap green
  obtain ⟨V,t,hw,hs,hsp,hc,hdouble⟩ := counterexample H p (axis d) (axis_norm d)
  have hplus := positive_perturbations D H.basic p V t hw
  obtain ⟨W,hW,hcs,hn,hp⟩ := compact_test (Space d)
  obtain ⟨hs',hsp',hne⟩ := hplus W hW.continuous hcs hp hn
  exact ⟨V,t,hw,hs,hsp,hc,hplus,negative_perturbations D p V t hw hs,
    unbounded_change D H.basic V t hw,hdouble, W,hW,hcs,hn,hp,hs',hsp'.trans hsp.symm,hne⟩

/-- Theorem 1.3 in dimension n+1, given AnalysisFacts and eigenfunction regularity
on the line, the product laws for the transverse factor, and GreenFacts on
the line and product space. Two diagonal values have an oscillating ratio.
The smooth potential lies between zero and one and decays in dimension one. -/
theorem diagonal_oscillation
    {n : ℕ} (L : Data ℝ) (A : Flow ℝ volume) (Q : Form ℝ volume)
    (ess : (ℝ → ℝ) → Set ℝ) (H : AnalysisFacts L A Q ess) (ode : LineRegularity L A)
    (N : Data (Space n)) (D : Data (Space (n+1))) (pr : TensorLaw L N D)
    (lapL : (ℝ → ℝ) → (ℝ → ℝ) → Prop) (gL : GreenFacts L lapL)
    (lapD : (Space (n+1) → ℝ) → (Space (n+1) → ℝ) → Prop) (gD : GreenFacts D lapD) :
    Davies D (axis (n+1)) := by
  obtain ⟨v,hs,hb,hz,ho,hos⟩ := line_example H ode
  exact lift_line L D (free_product L N D pr) (criticality_of_green L lapL gL)
    (criticality_of_green D lapD gD) v hs hb hz ho hos

/-- Lemma 2.1 in dimension d ≥ 1. Given OrderLaws, the free Gaussian identities
and Duhamel's formula with integrability, the local bound holds for bounded
nonnegative continuous potentials agreeing on the larger ball and differing
everywhere by at most one. -/
theorem local_comparison
    {d : ℕ} [NeZero d] (D : Data (Space d)) (h : OrderLaws D)
    (gauss : GaussianFacts D volume) (du : Duhamel D volume) :
    LocalBound D := by
  exact local_bound D volume h gauss du

/-- Lemma 2.2 in dimension d ≥ 1, given AnalysisFacts. For bounded continuous
potentials U ≤ V with U ≠ V, equal to the same constant c outside compact sets,
if the spectral bottom of U is strictly below c then U has a simple positive normalized
ground state with globally uniform scaled heat kernel convergence, and strict spectral
separation gives an eventual exponential comparison on each fixed ball. -/
theorem ground_and_gap
    {d : ℕ} [NeZero d] (D : Data (Space d)) (A : Flow (Space d) volume)
    (Q : Form (Space d) volume) (ess : (Space d → ℝ) → Set ℝ) (H : AnalysisFacts D A Q ess)
    (U V : Space d → ℝ) (hu : Valid U) (hv : Valid V) (huv : U ≤ V) (hn : U ≠ V)
    (c : ℝ) (hf : Flat U c) (hf' : Flat V c) (hlt : D.bot U < c) :
    (SimpleState (regular D A) (observed D A) U ∧ GroundLimit (regular D A) U) ∧
      GapComparison D U V := by
  exact spectral_gap (regular D A) (observed D A) H.bounds H.spectral U V hu hv huv hn c hf hf' hlt

end Heat
end

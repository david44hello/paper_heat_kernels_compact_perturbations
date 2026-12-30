-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Valid (U : E → ℝ) : Prop := Continuous U ∧ ∃ C : ℝ, ∀ x, |U x| ≤ C

def Flat (U : E → ℝ) (c : ℝ) : Prop := ∃ r : ℝ, ∀ x, r ≤ ‖x‖ → U x = c

def Radial (U : E → ℝ) : Prop := ∀ x y, ‖x‖ = ‖y‖ → U x = U y

def Box (U : E → ℝ) : Prop := ∀ x, U x ∈ Icc (0 : ℝ) 1

def Decays (U : E → ℝ) : Prop :=
  Tendsto U (cocompact E) (𝓝 0) ∧
  ∀ k : ℕ, Tendsto (iteratedFDeriv ℝ k U) (cocompact E) (𝓝 0)

def BoundedJets (U : E → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k U x‖ ≤ C

def Agree (U V : E → ℝ) (r : ℝ) : Prop := ∀ x, ‖x‖ ≤ r → U x = V x

/-- A smooth finite stage with a positive constant exterior. -/
structure Stage (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  u : E → ℝ
  c : ℝ
  cp : 0 < c
  flat : Flat u c
  core : ∀ x, ‖x‖ ≤ 4 → u x = 1
  box : Box u
  smooth : ContDiff ℝ ∞ u

def SymmIf (rad : Prop) (U : E → ℝ) : Prop := rad → Radial U

structure Extends (a b : Stage E) (R : ℝ) (C : ℕ → ℝ) : Prop where
  half : b.c = a.c / 2
  mono : b.u ≤ a.u
  same : Agree b.u a.u R
  jets : ∀ k : ℕ, ∀ x, R ≤ ‖x‖ → ‖iteratedFDeriv ℝ k b.u x‖ ≤ C k * a.c

/-- The analytic quantities associated with the operator -Δ + U. -/
structure Data (E : Type) where
  K : (E → ℝ) → E → E → ℝ → ℝ
  spec : (E → ℝ) → Set ℝ
  ground : (E → ℝ) → E → ℝ

def Data.bot (D : Data E) (U : E → ℝ) : ℝ := sInf (D.spec U)

def Subcritical (D : Data E) (U : E → ℝ) : Prop :=
  0 ≤ D.bot U ∧ ∀ x y, x ≠ y → IntegrableOn (D.K U x y) (Ioi 0)

def Comparable (D : Data E) (U V : E → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ x y t, 0 < t →
    c * D.K U x y t ≤ D.K V x y t ∧ D.K V x y t ≤ C * D.K U x y t

def Separation (D : Data E) (wRate : ℝ → ℝ) (V : E → ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ W : E → ℝ, Continuous W → HasCompactSupport W → W ≠ 0 →
    ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R →
      (0 ≤ W → D.K (V + W) x y (t n) ≤ Real.exp (-wRate (t n) * t n) * D.K V x y (t n)) ∧
      (W ≤ 0 → D.K V x y (t n) ≤ Real.exp (-wRate (t n) * t n) * D.K (V + W) x y (t n))

def rate (t : ℝ) := (Real.sqrt (1+t))⁻¹

def Corollary (D : Data E) (V : E → ℝ) : Prop :=
  ∀ W : E → ℝ, ContDiff ℝ ∞ W → HasCompactSupport W → W ≠ 0 → (0 ≤ W ∨ W ≤ 0) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ →
      Subcritical D (V + ε • W) ∧ D.bot (V + ε • W) = 0 ∧ D.spec (V + ε • W) = Ici 0) ∧
    ∀ ε : ℝ, ε ≠ 0 → ¬ Comparable D V (V + ε • W)

/-- The two extended-real ratio bounds, expressed by frequent strict inequalities. -/
def Oscillates (D : Data E) (V : E → ℝ) (e : E) : Prop :=
  (∀ a : ℝ, a < Real.exp 2 → ∃ᶠ t in atTop,
    a < D.K V e e t / D.K V (-e) (-e) t) ∧
  (∀ a : ℝ, Real.exp (-2) < a → ∃ᶠ t in atTop,
    D.K V e e t / D.K V (-e) (-e) t < a)

def Davies (D : Data E) (e : E) : Prop :=
  ∃ V : E → ℝ, ContDiff ℝ ∞ V ∧ Box V ∧ BoundedJets V ∧
    Subcritical D V ∧ D.spec V = Ici 0 ∧ Oscillates D V e ∧
    (Module.finrank ℝ E = 1 → Tendsto V (cocompact E) (𝓝 0))

def LocalBound (D : Data E) : Prop :=
  ∀ U V : E → ℝ, Valid U → Valid V → 0 ≤ U → 0 ≤ V →
    (∀ z, |U z - V z| ≤ 1) → ∀ ρ R : ℝ, R < ρ → (∀ z, ‖z‖ < ρ → U z = V z) →
    ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ∀ t : ℝ, 0 < t →
      |D.K U x y t - D.K V x y t| ≤
        (Module.finrank ℝ E : ℝ) * t^2 / (2 * (ρ - R)^2) * D.K 0 x y t

def GroundLimit (D : Data E) (U : E → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ x y,
    |Real.exp (D.bot U * t) * D.K U x y t - D.ground U x * D.ground U y| < ε

def GapComparison (D : Data E) (U V : E → ℝ) : Prop :=
  D.bot U < D.bot V ∧ ∀ R : ℝ, ∀ᶠ t : ℝ in atTop, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
    D.K V x y t ≤ Real.exp (-(D.bot V - D.bot U) * t / 2) * D.K U x y t

structure Basic (D : Data E) : Prop where
  positive : ∀ U, Valid U → ∀ x y t, 0 < t → 0 < D.K U x y t
  continuous : ∀ U, Valid U → ∀ t, 0 < t →
    Continuous (fun p : E × E => D.K U p.1 p.2 t)
  anti : ∀ U V, Valid U → Valid V → U ≤ V → ∀ x y t, 0 < t → D.K V x y t ≤ D.K U x y t
  bottom_mono : ∀ U V, Valid U → Valid V → U ≤ V → D.bot U ≤ D.bot V
  bottom_nonneg : ∀ U, Valid U → 0 ≤ U → 0 ≤ D.bot U
  domain : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 1 ≤ L ∧ ∀ U, Valid U →
    ∀ z : E, (∀ x, ‖x-z‖ ≤ L → U x = 0) → D.bot U < ε

def GapLaw (D : Data E) : Prop :=
  ∀ U V : E → ℝ, Valid U → Valid V → U ≤ V → U ≠ V →
    ∀ c : ℝ, Flat U c → Flat V c → D.bot U < c → GapComparison D U V

def GroundLaw (D : Data E) : Prop :=
  ∀ U : E → ℝ, Valid U → ∀ c : ℝ, Flat U c → D.bot U < c →
    Continuous (D.ground U) ∧ (∀ x, 0 < D.ground U x) ∧ GroundLimit D U

/-- Normal density with variance 2t in each direction. -/
def normalDensity (d : ℕ) (t : ℝ) (x : E) : ℝ :=
  (Real.sqrt (4 * Real.pi * t))⁻¹ ^ d * Real.exp (-‖x‖^2 / (4*t))

def center (x y : E) (s t : ℝ) : E := ((t-s)/t) • x + (s/t) • y

section
variable [MeasurableSpace E] [BorelSpace E]

/-- Free kernel and the ordinary Gaussian moment formulas with respect to volume. -/
structure GaussianFacts (D : Data E) [MeasurableSpace E] [BorelSpace E] (μ : Measure E) : Prop where
  free : ∀ x y t, 0 < t → D.K 0 x y t = normalDensity (Module.finrank ℝ E) t (x-y)
  integrable : ∀ m : E, ∀ s : ℝ, 0 < s →
    Integrable (fun z => normalDensity (Module.finrank ℝ E) s (z-m)) μ
  square : ∀ m : E, ∀ s : ℝ, 0 < s →
    Integrable (fun z => ‖z-m‖^2 * normalDensity (Module.finrank ℝ E) s (z-m)) μ ∧
    (∫ z, ‖z-m‖^2 * normalDensity (Module.finrank ℝ E) s (z-m) ∂μ) =
      (Module.finrank ℝ E : ℝ) * (2*s)

def interaction (D : Data E) (U V : E → ℝ) (x y : E) (t s : ℝ) (z : E) :=
  (V z - U z) * (D.K U x z s * D.K V z y (t-s))

/-- Duhamel's identity for the difference of the two heat semigroups. -/
structure Duhamel (D : Data E) (μ : Measure E) : Prop where
  formula : ∀ U V, Valid U → Valid V → ∀ x y t, 0 < t →
    D.K U x y t - D.K V x y t =
      ∫ s in Ioo (0:ℝ) t, ∫ z, interaction D U V x y t s z ∂μ
  space : ∀ U V, Valid U → Valid V → ∀ x y t s, 0 < s → s < t →
    Integrable (interaction D U V x y t s) μ
  time : ∀ U V, Valid U → Valid V → ∀ x y t, 0 < t →
    IntegrableOn (fun s => ∫ z, interaction D U V x y t s z ∂μ) (Ioo (0:ℝ) t)

end

section
variable [MeasurableSpace E] [BorelSpace E]

abbrev Ltwo (μ : Measure E) := MeasureTheory.Lp ℝ 2 μ

/-- The heat semigroup and its half-time rows as real L² vectors. -/
structure Flow (E : Type) [MeasurableSpace E] (μ : Measure E) where
  T : (E → ℝ) → ℝ → Ltwo μ →L[ℝ] Ltwo μ
  row : (E → ℝ) → E → Ltwo μ
  state : (E → ℝ) → Ltwo μ

def BottomMode {μ : Measure E} (D : Data E) (A : Flow E μ) (U : E → ℝ) (f : Ltwo μ) : Prop :=
  ∀ t : ℝ, 0 < t → A.T U t f = Real.exp (-D.bot U * t) • f

/-- Simplicity is stated on the real L² eigenspace of the heat semigroup.
The pointwise function in the uniform limit represents the same normalized vector. -/
structure SimpleState {μ : Measure E} (D : Data E) (A : Flow E μ) (U : E → ℝ) : Prop where
  continuous : Continuous (D.ground U)
  positive : ∀ x, 0 < D.ground U x
  representative : (⇑(A.state U)) =ᵐ[μ] D.ground U
  normalized : ‖A.state U‖ = 1
  eigen : BottomMode D A U (A.state U)
  simple : ∀ f, BottomMode D A U f → ∃ c : ℝ, f = c • A.state U

/-- Matrix-element forms of the spectral theorem and rank-one spectral gap estimate. -/
structure FlowBounds {μ : Measure E} (D : Data E) (A : Flow E μ) : Prop where
  rows : ∀ U, Valid U → ∀ x, (⇑(A.row U x)) =ᵐ[μ] (fun y => D.K U x y (1/2))
  row_bound : ∀ U, Valid U → ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖A.row U x‖ ≤ M
  kernel : ∀ U, Valid U → ∀ x y t, 1 < t →
    D.K U x y t = ⟪A.row U x, A.T U (t-1) (A.row U y)⟫
  bound : ∀ U, Valid U → ∀ s : ℝ, 0 < s → ∀ f g : Ltwo μ,
    |Real.exp (D.bot U * s) * ⟪f, A.T U s g⟫| ≤ ‖f‖ * ‖g‖
  evaluation : ∀ U, Valid U → SimpleState D A U → ∀ x,
    ⟪A.row U x, A.state U⟫ = Real.exp (-D.bot U / 2) * D.ground U x
  gap : ∀ U c, Valid U → Flat U c → D.bot U < c → SimpleState D A U →
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → ∀ f g : Ltwo μ,
      |Real.exp (D.bot U * s) * ⟪f, A.T U s g⟫ -
        ⟪f, A.state U⟫ * ⟪g, A.state U⟫| ≤ ‖f‖ * ‖g‖ * Real.exp (-δ*s)

end

section
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- The usual bound-state theorem below the essential spectrum and the
Rayleigh inequality applied to a normalized bottom mode of a second operator. -/
structure SpectralFacts (D : Data E) (A : Flow E μ) : Prop where
  discrete : ∀ U c, Valid U → Flat U c → D.bot U < c → SimpleState D A U
  trial : ∀ U V, Valid U → Valid V → SimpleState D A V →
    Integrable (fun x => (V x - U x) * (D.ground V x)^2) μ ∧
    D.bot U ≤ D.bot V - ∫ x, (V x - U x) * (D.ground V x)^2 ∂μ

end

def Doubling (D : Data E) (V : E → ℝ) (x : E) : Prop :=
  ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, D.K V x x t ≤ C * D.K V x x (2*t)

/-- Standard criticality and spectral results for bounded continuous potentials. -/
structure Criticality (D : Data E) : Prop where
  positive_addition : ∀ U, Valid U → 0 ≤ U → U ≠ 0 → Subcritical D U
  compact_stability : ∀ U W, Valid U → Subcritical D U → Continuous W →
    HasCompactSupport W → ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ → Subcritical D (U + ε • W)
  spectrum_at_zero : ∀ U, Valid U → Tendsto U (cocompact E) (𝓝 0) →
    0 ≤ D.bot U → D.spec U = Ici 0

def Witness (D : Data E) (wRate : ℝ → ℝ) (V : E → ℝ) (t : ℕ → ℝ) : Prop :=
  Radial V ∧ ContDiff ℝ ∞ V ∧ Box V ∧ Decays V ∧ V ≠ 0 ∧
    (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧ Separation D wRate V t

/-- Intermediate record for the one-dimensional eigenfunction equation and boundedness
of the bound state and its first derivative (derived from AnalysisFacts and LineRegularity
in Heat/Representative.lean and Heat/BoundDerivative.lean). -/
structure LineFacts (D : Data ℝ) : Prop where
  ode : ∀ (U : ℝ → ℝ) (c : ℝ), Valid U → Flat U c → D.bot U < c →
    ∀ e : ℝ, ‖e‖ = 1 → ∃ p : ℝ → ℝ,
    (∀ s, HasDerivAt (fun x => D.ground U (x • e)) (p s) s) ∧
    (∀ s, HasDerivAt p ((U (s • e) - D.bot U) * D.ground U (s • e)) s) ∧
    (∃ B : ℝ, ∀ s : ℝ, |D.ground U (s • e)| ≤ B) ∧
    (∃ B : ℝ, ∀ s : ℝ, |p s| ≤ B)

section
variable {d : ℕ} [NeZero d]

def axis (d : ℕ) [NeZero d] : Space d := EuclideanSpace.single (0 : Fin d) 1

def coord (d : ℕ) [NeZero d] : Space d →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin d)

/-- Separation of variables for the product with the free Laplacian.
The transverse spectrum is {0} in dimension one and the positive half-line otherwise. -/
structure ProductFormula (L : Data ℝ) (D : Data (Space d)) : Prop where
  diagonal : ∀ v : ℝ → ℝ, Valid v → ∀ t : ℝ, 0 < t → ∃ p : ℝ, 0 < p ∧
    ∀ x, D.K (v ∘ coord d) x x t = L.K v (coord d x) (coord d x) t * p
  spectrum : ∀ v : ℝ → ℝ, Valid v →
    D.spec (v ∘ coord d) = {s | ∃ a ∈ L.spec v,
      ∃ b ∈ (if d = 1 then ({0} : Set ℝ) else Ici 0), a + b = s}

end

end Heat
end

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Heat kernel and spectral order for bounded continuous real potentials. -/
structure OrderLaws (D : Data E) : Prop where
  positive : ∀ U, Valid U → ∀ x y t, 0 < t → 0 < D.K U x y t
  continuous : ∀ U, Valid U → ∀ t, 0 < t →
    Continuous (fun p : E × E => D.K U p.1 p.2 t)
  anti : ∀ U V, Valid U → Valid V → U ≤ V → ∀ x y t, 0 < t → D.K V x y t ≤ D.K U x y t
  bottom_mono : ∀ U V, Valid U → Valid V → U ≤ V → D.bot U ≤ D.bot V
  bottom_nonneg : ∀ U, Valid U → 0 ≤ U → 0 ≤ D.bot U

/-- Criticality and spectral inputs for a parameter relation lap intended as the
distributional equation -Δu = g between continuous functions u and g. -/
structure GreenFacts (D : Data E) (lap : (E → ℝ) → (E → ℝ) → Prop) : Prop where
  constant : lap (fun _ => 1) 0
  alternative : ∀ U, Valid U → ∀ u g, Continuous u → Continuous g → lap u g → (∀ x, 0 < u x) →
    (∀ x, 0 ≤ g x + U x * u x) → ¬ Subcritical D U → ∀ x, g x + U x * u x = 0
  green : ∀ U, Valid U → Subcritical D U → ∀ φ : E → ℝ,
    Continuous φ → HasCompactSupport φ → 0 ≤ φ → φ ≠ 0 →
    ∃ u : E → ℝ, Continuous u ∧ (∀ x, 0 < u x) ∧ lap u (fun x => φ x - U x * u x)
  bounded_below : ∀ U, Valid U → BddBelow (D.spec U)
  essential : ∀ U, Valid U → Tendsto U (cocompact E) (𝓝 0) → Ici 0 ⊆ D.spec U

section
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- Admissible unit vectors for the Rayleigh principle and kinetic energy. -/
structure Form (E : Type) [MeasurableSpace E] (μ : Measure E) where
  admissible : Ltwo μ → Prop
  energy : Ltwo μ → ℝ

def potentialTerm (U : E → ℝ) (f : Ltwo μ) : ℝ := ∫ x, U x * (f x)^2 ∂μ

structure FormFacts (D : Data E) (Q : Form E μ) : Prop where
  rayleigh : ∀ U, Valid U → ∀ f, Q.admissible f → D.bot U ≤ Q.energy f + potentialTerm U f
  integrable : ∀ U, Valid U → ∀ f : Ltwo μ, Integrable (fun x => U x * (f x)^2) μ
  dirichlet : ∃ C : ℝ, 0 < C ∧ ∀ z : E, ∀ r : ℝ, 0 < r →
    ∃ f : Ltwo μ, Q.admissible f ∧ (∀ᵐ x ∂μ, r < ‖x-z‖ → f x = 0) ∧ Q.energy f ≤ C / r^2

def EigenEnergy (D : Data E) (A : Flow E μ) (Q : Form E μ) : Prop :=
  ∀ U, Valid U → ∀ f, BottomMode D A U f → ‖f‖ = 1 →
    Q.admissible f ∧ D.bot U = Q.energy f + potentialTerm U f

def kernelRow (D : Data E) (μ : Measure E) (U : E → ℝ) (t : ℝ) (x : E) : Ltwo μ := by
  classical
  let f : E → ℝ := fun y => D.K U x y t
  exact if h : MemLp f 2 μ then h.toLp f else 0

def asIntegral (D : Data E) (U : E → ℝ) (t : ℝ) (f : Ltwo μ) (x : E) :=
  ∫ y, D.K U x y t * f y ∂μ

/-- Kernel symmetry, convolution and the definition of the integral operator. -/
structure KernelFacts (D : Data E) (A : Flow E μ) : Prop where
  symm : ∀ U, Valid U → ∀ x y t, 0 < t → D.K U x y t = D.K U y x t
  compose : ∀ U, Valid U → ∀ x y t s, 0 < t → 0 < s →
    D.K U x y (t+s) = ∫ z, D.K U x z t * D.K U z y s ∂μ
  action : ∀ U, Valid U → ∀ t, 0 < t → ∀ f : Ltwo μ,
    (⇑(A.T U t f)) =ᵐ[μ] asIntegral D U t f
  domination : ∀ U, Valid U → ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 ≤ C ∧
    ∀ x y : E, D.K U x y t ≤ C * normalDensity (Module.finrank ℝ E) t (x-y)

def Isolated (S : Set ℝ) (a : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ S, s ≠ a → a + δ ≤ s

/-- The operator norm estimates of self-adjoint functional calculus, on
the full space and on the complement of a simple bottom eigenspace. -/
structure FunctionalCalculus (D : Data E) (A : Flow E μ) : Prop where
  contraction : ∀ U, Valid U → ∀ s : ℝ, 0 < s → ∀ f : Ltwo μ,
    ‖Real.exp (D.bot U * s) • A.T U s f‖ ≤ ‖f‖
  complement : ∀ U, Valid U → ∀ v : Ltwo μ, BottomMode D A U v → ‖v‖ = 1 →
    (∀ f, BottomMode D A U f → ∃ c : ℝ, f = c • v) →
    ∀ δ : ℝ, 0 < δ → (∀ x ∈ D.spec U, x ≠ D.bot U → D.bot U + δ ≤ x) →
    ∀ s : ℝ, 0 < s → ∀ g : Ltwo μ, ⟪g,v⟫ = 0 →
      ‖Real.exp (D.bot U * s) • A.T U s g‖ ≤ Real.exp (-δ*s) * ‖g‖

/-- The pointwise choice of a ground state by heat regularization. -/
def regular (D : Data E) (A : Flow E μ) : Data E where
  K := D.K
  spec := D.spec
  ground U x := Real.exp (D.bot U / 2) * ⟪kernelRow D μ U (1/2) x, A.state U⟫

def observed (D : Data E) (A : Flow E μ) : Flow E μ where
  T := A.T
  state := A.state
  row U := kernelRow D μ U (1/2)

/-- Essential-spectrum invariance and the isolated ground-state theorem on L².
No choice of a pointwise representative is required. -/
structure BoundStates (D : Data E) (A : Flow E μ) (ess : (E → ℝ) → Set ℝ) : Prop where
  essential : ∀ U c, Valid U → Tendsto U (cocompact E) (𝓝 c) → ess U = Ici c
  minimum : ∀ U, Valid U → D.bot U ∈ D.spec U
  isolated : ∀ U, Valid U → ∀ a, a ∈ D.spec U → a ∉ ess U →
    ∃ r : ℝ, 0 < r ∧ ∀ b ∈ D.spec U, b ≠ a → r ≤ |b-a|
  ground : ∀ U, Valid U → D.bot U ∈ D.spec U → D.bot U ∉ ess U →
    (∀ᵐ x ∂μ, 0 < A.state U x) ∧ ‖A.state U‖ = 1 ∧ BottomMode D A U (A.state U) ∧
      ∀ f, BottomMode D A U f → ∃ c : ℝ, f = c • A.state U
  semibounded : ∀ U, Valid U → BddBelow (D.spec U)

/-- The background results used for an individual dimension. -/
structure AnalysisFacts (D : Data E) (A : Flow E μ) (Q : Form E μ)
    (ess : (E → ℝ) → Set ℝ) : Prop where
  order : OrderLaws D
  free : GaussianFacts D μ
  duhamel : Duhamel D μ
  kernels : KernelFacts D A
  states : BoundStates D A ess
  calculus : FunctionalCalculus D A
  form : FormFacts D Q
  energy : EigenEnergy D A Q

end

/-- Classical ODE regularity of continuous representatives of one-dimensional eigenfunctions. -/
def LineRegularity (D : Data ℝ) (A : Flow ℝ volume) : Prop :=
  ∀ U, Valid U → ∀ v : ℝ → ℝ, Continuous v →
    ∀ f : Ltwo (volume : Measure ℝ), BottomMode D A U f → (⇑f) =ᵐ[volume] v →
    ∀ e : ℝ, ‖e‖ = 1 → ∃ p : ℝ → ℝ,
    (∀ s, HasDerivAt (fun x => v (x • e)) (p s) s) ∧
    ∀ s, HasDerivAt p ((U (s • e) - D.bot U) * v (s • e)) s

section
variable {n : ℕ}

/-- Orthogonal projection onto the last n coordinates. -/
def transverse (x : Space (n+1)) : Space n := WithLp.toLp 2 (fun i : Fin n => x i.succ)

def splitPotential (u : ℝ → ℝ) (w : Space n → ℝ) (x : Space (n+1)) : ℝ :=
  u (coord (n+1) x) + w (transverse x)

/-- Product semigroups and the spectral sum for the two semibounded factors. -/
structure TensorLaw (L : Data ℝ) (N : Data (Space n)) (D : Data (Space (n+1))) : Prop where
  kernel : ∀ u w, Valid u → Valid w → ∀ x y t, 0 < t →
    D.K (splitPotential u w) x y t =
      L.K u (coord (n+1) x) (coord (n+1) y) t * N.K w (transverse x) (transverse y) t
  spectrum : ∀ u w, Valid u → Valid w →
    D.spec (splitPotential u w) =
      {s | ∃ a ∈ L.spec u, ∃ b ∈ N.spec w, a+b=s}
  free : ∀ x y t, 0 < t → N.K 0 x y t = normalDensity n t (x-y)
  free_spectrum : N.spec 0 = if n = 0 then {0} else Ici 0

end

end Heat
end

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
    ∃ V t, Witness D wRate V t := by sorry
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
        Subcritical D (V+W) ∧ D.spec (V+W) = D.spec V ∧ ¬ Comparable D V (V+W) := by sorry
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
    Davies D (axis (n+1)) := by sorry
/-- Lemma 2.1 in dimension d ≥ 1. Given OrderLaws, the free Gaussian identities
and Duhamel's formula with integrability, the local bound holds for bounded
nonnegative continuous potentials agreeing on the larger ball and differing
everywhere by at most one. -/
theorem local_comparison
    {d : ℕ} [NeZero d] (D : Data (Space d)) (h : OrderLaws D)
    (gauss : GaussianFacts D volume) (du : Duhamel D volume) :
    LocalBound D := by sorry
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
      GapComparison D U V := by sorry
end Heat
end

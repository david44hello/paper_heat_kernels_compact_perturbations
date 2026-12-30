-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def CanAdvance (rad : Prop) (C : ℕ → ℝ) (P : ℕ → (E → ℝ) → ℝ → Prop) : Prop :=
  ∀ n : ℕ, ∀ a : Stage E, SymmIf rad a.u → ∀ R : ℝ, 5 ≤ R →
    (∀ x : E, R-1 ≤ ‖x‖ → a.u x = a.c) →
    ∃ (b : Stage E) (t S : ℝ), SymmIf rad b.u ∧ Extends a b R C ∧
      (n : ℝ) + 1 ≤ t ∧ R + 1 ≤ S ∧
      ∀ V : E → ℝ, Valid V → Box V → V ≤ b.u → Agree V b.u S → P n V t

private structure WellState (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (rad : Prop) where
  a : Stage E
  R : ℝ
  t : ℝ
  large : 5 ≤ R
  symm : SymmIf rad a.u
  exterior : ∀ x : E, R-1 ≤ ‖x‖ → a.u x = a.c

private structure WellChain {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (rad : Prop) (C : ℕ → ℝ)
    (P : ℕ → (E → ℝ) → ℝ → Prop) where
  a : ℕ → Stage E
  R : ℕ → ℝ
  t : ℕ → ℝ
  start : (a 0).c = 1
  first : R 0 = 5
  symm : ∀ n, SymmIf rad (a n).u
  step : ∀ n, Extends (a n) (a (n + 1)) (R n) C
  grow : ∀ n, R n + 1 ≤ R (n + 1)
  time : ∀ n : ℕ, (n : ℝ) + 1 ≤ t n
  pass : ∀ n, ∀ V : E → ℝ, Valid V → Box V → V ≤ (a (n + 1)).u →
    Agree V (a (n + 1)).u (R (n + 1)) → P n V (t n)

omit [FiniteDimensional ℝ E] in
private theorem makeWellChain (rad : Prop) (C : ℕ → ℝ)
    (P : ℕ → (E → ℝ) → ℝ → Prop) (h : CanAdvance rad C P) :
    Nonempty (WellChain rad C P) := by
  classical
  let a₀ : Stage E := {
    u := fun _ => 1
    c := 1
    cp := one_pos
    flat := ⟨0, fun _ _ => rfl⟩
    core := fun _ _ => rfl
    box := fun _ => ⟨zero_le_one, le_rfl⟩
    smooth := contDiff_const
  }
  let s₀ : WellState E rad := ⟨a₀, 5, 0, le_rfl, (fun _ _ _ _ => rfl), (fun _ _ => rfl)⟩
  have hstep : ∀ (n : ℕ) (s : WellState E rad), ∃ b : WellState E rad,
      Extends s.a b.a s.R C ∧ (n : ℝ) + 1 ≤ b.t ∧ s.R + 1 ≤ b.R ∧
      ∀ V : E → ℝ, Valid V → Box V → V ≤ b.a.u →
        Agree V b.a.u b.R → P n V b.t := by
    intro n s
    obtain ⟨b, t, S, hb, he, ht, hS, hp⟩ := h n s.a s.symm s.R s.large s.exterior
    obtain ⟨r, hr⟩ := b.flat
    let T := max S (r+1)
    have hST : S ≤ T := le_max_left _ _
    have hrT : r+1 ≤ T := le_max_right _ _
    have hlarge : 5 ≤ T := by linarith [s.large]
    have hf : ∀ x : E, T-1 ≤ ‖x‖ → b.u x = b.c := fun x hx => hr x (by linarith)
    exact ⟨⟨b, T, t, hlarge, hb, hf⟩, he, ht, hS.trans hST,
      fun V hv hvb hm hag => hp V hv hvb hm (fun x hx => hag x (hx.trans hST))⟩
  choose advance hadvance using hstep
  let path : ℕ → WellState E rad :=
    Nat.rec (motive := fun _ => WellState E rad) s₀ advance
  exact ⟨{
    a := fun n => (path n).a
    R := fun n => (path n).R
    t := fun n => (path (n + 1)).t
    start := rfl
    first := rfl
    symm := fun n => (path n).symm
    step := fun n => (hadvance n (path n)).1
    grow := fun n => (hadvance n (path n)).2.2.1
    time := fun (n : ℕ) => (hadvance n (path n)).2.1
    pass := fun n => (hadvance n (path n)).2.2.2
  }⟩

section

variable {rad : Prop} {C : ℕ → ℝ} {P : ℕ → (E → ℝ) → ℝ → Prop}

omit [FiniteDimensional ℝ E] in
private theorem wellRadiusMono (s : WellChain rad C P) :
    Monotone s.R := by
  apply monotone_nat_of_le_succ
  intro n
  linarith [s.grow n]

omit [FiniteDimensional ℝ E] in
private theorem wellRadiusLower (s : WellChain rad C P) (n : ℕ) :
    (n : ℝ) + 5 ≤ s.R n := by
  induction n with
  | zero => norm_num [s.first]
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith [s.grow n]

omit [FiniteDimensional ℝ E] in
private theorem wellCovers (s : WellChain rad C P) (x : E) :
    ∃ n : ℕ, ‖x‖ < s.R n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact ⟨n, by linarith [wellRadiusLower s n]⟩

omit [FiniteDimensional ℝ E] in
private theorem wellConstant (s : WellChain rad C P) (n : ℕ) :
    (s.a n).c = (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simpa using s.start
  | succ n ih =>
    rw [(s.step n).half, ih, pow_succ]
    ring

omit [FiniteDimensional ℝ E] in
private theorem wellConstantAnti (s : WellChain rad C P) :
    Antitone (fun n => (s.a n).c) := by
  apply antitone_nat_of_succ_le
  intro n
  change (s.a (n + 1)).c ≤ (s.a n).c
  rw [(s.step n).half]
  linarith [(s.a n).cp]

omit [FiniteDimensional ℝ E] in
private theorem wellFunctionAnti (s : WellChain rad C P) :
    Antitone (fun n => (s.a n).u) := by
  apply antitone_nat_of_succ_le
  intro n
  exact (s.step n).mono

omit [FiniteDimensional ℝ E] in
private theorem wellStable (s : WellChain rad C P) {n m : ℕ} (hnm : n ≤ m) :
    Agree (s.a m).u (s.a n).u (s.R n) := by
  intro x hx
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    exact ((s.step m).same x (hx.trans (wellRadiusMono s hm))).trans ih

private theorem wellGlue (s : WellChain rad C P) :
    ∃ V : E → ℝ, ∀ n, Agree V (s.a n).u (s.R n) := by
  classical
  have hex : ∀ x : E, ∃ y : ℝ, ∀ n : ℕ, ‖x‖ ≤ s.R n → y = (s.a n).u x := by
    intro x
    obtain ⟨m, hm⟩ := wellCovers s x
    refine ⟨(s.a m).u x, ?_⟩
    intro n hn
    rcases le_total n m with hnm | hmn
    · exact wellStable s hnm x hn
    · exact (wellStable s hmn x hm.le).symm
  choose V hV using hex
  exact ⟨V, fun n x hx => hV x n hx⟩

private theorem wellBelow (s : WellChain rad C P) (V : E → ℝ)
    (hV : ∀ n, Agree V (s.a n).u (s.R n)) (n : ℕ) :
    V ≤ (s.a n).u := by
  intro x
  obtain ⟨m, hm⟩ := wellCovers s x
  have hx : ‖x‖ ≤ s.R (max n m) :=
    hm.le.trans (wellRadiusMono s (le_max_right n m))
  rw [hV (max n m) x hx]
  exact wellFunctionAnti s (le_max_left n m) x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem wellAgreeNear {f g : E → ℝ} {R : ℝ} (h : Agree f g R)
    {x : E} (hx : ‖x‖ < R) :
    f =ᶠ[𝓝 x] g := by
  have hn : Tendsto (fun y : E => ‖y‖) (𝓝 x) (𝓝 ‖x‖) :=
    continuous_norm.continuousAt
  have he : ∀ᶠ y in 𝓝 x, ‖y‖ < R :=
    hn.eventually (show ∀ᶠ r in 𝓝 ‖x‖, r < R from Iio_mem_nhds hx)
  exact he.mono fun y hy => h y hy.le

omit [FiniteDimensional ℝ E] in
private theorem wellAgreeJet {f g : E → ℝ} {R : ℝ} (h : Agree f g R)
    {x : E} (hx : ‖x‖ < R) (k : ℕ) :
    iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k g x := by
  have he : iteratedFDeriv ℝ k f =ᶠ[𝓝 x] iteratedFDeriv ℝ k g := by
    apply Filter.EventuallyEq.iteratedFDeriv
    exact wellAgreeNear h hx
  exact he.eq_of_nhds

private theorem wellSmooth (s : WellChain rad C P) (V : E → ℝ)
    (hV : ∀ n, Agree V (s.a n).u (s.R n)) :
    ContDiff ℝ ∞ V := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨n, hn⟩ := wellCovers s x
  have hs : ContDiffAt ℝ ∞ (s.a n).u x := (s.a n).smooth.contDiffAt
  exact hs.congr_of_eventuallyEq (wellAgreeNear (hV n) hn)

private theorem wellBox (s : WellChain rad C P) (V : E → ℝ)
    (hV : ∀ n, Agree V (s.a n).u (s.R n)) :
    Box V := by
  intro x
  obtain ⟨n, hn⟩ := wellCovers s x
  rw [hV n x hn.le]
  exact (s.a n).box x

private theorem wellSymm (s : WellChain rad C P) (V : E → ℝ)
    (hV : ∀ n, Agree V (s.a n).u (s.R n)) :
    SymmIf rad V := by
  intro hr x y hxy
  obtain ⟨n, hn⟩ := wellCovers s x
  have hy : ‖y‖ ≤ s.R n := by
    rw [← hxy]
    exact hn.le
  rw [hV n x hn.le, hV n y hy]
  exact s.symm n hr x y hxy

omit [FiniteDimensional ℝ E] in
private theorem wellOrigin (s : WellChain rad C P) (V : E → ℝ)
    (hV : ∀ n, Agree V (s.a n).u (s.R n)) :
    V 0 = 1 := by
  have hz : ‖(0 : E)‖ ≤ s.R 0 := by
    rw [s.first, norm_zero]
    norm_num
  rw [hV 0 0 hz]
  exact (s.a 0).core 0 (by norm_num)

private theorem wellStageJets (s : WellChain rad C P) (hC : ∀ k, 0 ≤ C k)
    (k n : ℕ) (x : E) (hx : s.R n ≤ ‖x‖)
    (m : ℕ) (hm : n + 1 ≤ m) :
    ‖iteratedFDeriv ℝ k (s.a m).u x‖ ≤ C k * (s.a n).c := by
  induction m, hm using Nat.le_induction with
  | base =>
    exact (s.step n).jets k x hx
  | succ m hm ih =>
    by_cases hmx : s.R m ≤ ‖x‖
    · have hnm : n ≤ m := Nat.le_of_succ_le hm
      have hc : (s.a m).c ≤ (s.a n).c := wellConstantAnti s hnm
      exact ((s.step m).jets k x hmx).trans
        (mul_le_mul_of_nonneg_left hc (hC k))
    · rw [wellAgreeJet (s.step m).same (lt_of_not_ge hmx) k]
      exact ih

private theorem wellJets (s : WellChain rad C P) (hC : ∀ k, 0 ≤ C k)
    (V : E → ℝ) (hV : ∀ n, Agree V (s.a n).u (s.R n))
    (k n : ℕ) (x : E) (hx : s.R n ≤ ‖x‖) :
    ‖iteratedFDeriv ℝ k V x‖ ≤ C k * (s.a n).c := by
  obtain ⟨j, hj⟩ := wellCovers s x
  let m := max (n + 1) j
  have hxm : ‖x‖ < s.R m :=
    hj.trans_le (wellRadiusMono s (le_max_right (n + 1) j))
  rw [wellAgreeJet (hV m) hxm k]
  exact wellStageJets s hC k n x hx m (le_max_left (n + 1) j)

private theorem wellTendstoZero (s : WellChain rad C P)
    {F : Type*} [NormedAddCommGroup F] (f : E → F) (k : ℕ)
    (hb : ∀ n : ℕ, ∀ x : E, s.R n ≤ ‖x‖ → ‖f x‖ ≤ C k * (s.a n).c) :
    Tendsto f (cocompact E) (𝓝 0) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n : ℕ => C k * (1 / 2 : ℝ) ^ n)
      atTop (𝓝 (C k * 0)) :=
    tendsto_const_nhds.mul hp
  rw [mul_zero] at hlim
  have hnorm : Tendsto (fun x : E => ‖x‖) (cocompact E) atTop :=
    tendsto_norm_cocompact_atTop
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  have he : ∀ᶠ n : ℕ in atTop, C k * (1 / 2 : ℝ) ^ n < ε :=
    hlim.eventually (show ∀ᶠ r in 𝓝 (0 : ℝ), r < ε from Iio_mem_nhds hε)
  obtain ⟨n, hn⟩ := he.exists
  have hfar : ∀ᶠ x : E in cocompact E, s.R n ≤ ‖x‖ :=
    hnorm.eventually (eventually_ge_atTop (s.R n))
  filter_upwards [hfar] with x hx
  rw [dist_zero_right]
  have hbound := hb n x hx
  rw [wellConstant s n] at hbound
  exact lt_of_le_of_lt hbound hn

private theorem wellDecays (s : WellChain rad C P) (hC : ∀ k, 0 ≤ C k)
    (V : E → ℝ) (hV : ∀ n, Agree V (s.a n).u (s.R n)) :
    Decays V := by
  constructor
  · apply wellTendstoZero s V 0
    intro n x hx
    simpa only [norm_iteratedFDeriv_zero] using wellJets s hC V hV 0 n x hx
  · intro k
    exact wellTendstoZero s (iteratedFDeriv ℝ k V) k (wellJets s hC V hV k)

omit [FiniteDimensional ℝ E] in
private theorem wellTime (s : WellChain rad C P) :
    Tendsto s.t atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop n] with m hm
  have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ht : (m : ℝ) + 1 ≤ s.t m := s.time m
  exact hn.le.trans (hnm.trans ((le_add_of_nonneg_right zero_le_one).trans ht))

end

theorem infinite_wells (rad : Prop) (C : ℕ → ℝ) (P : ℕ → (E → ℝ) → ℝ → Prop)
    (hC : ∀ k, 0 ≤ C k) (h : CanAdvance rad C P) :
    ∃ (V : E → ℝ) (t : ℕ → ℝ), SymmIf rad V ∧ ContDiff ℝ ∞ V ∧ Box V ∧
      Decays V ∧ V 0 = 1 ∧ (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧ ∀ n, P n V (t n) := by
  obtain ⟨s⟩ := makeWellChain rad C P h
  obtain ⟨V, hV⟩ := wellGlue s
  have hs : ContDiff ℝ ∞ V := wellSmooth s V hV
  have hb : Box V := wellBox s V hV
  have hv : Valid V := by
    refine ⟨hs.continuous, 1, ?_⟩
    intro x
    rw [abs_of_nonneg (hb x).1]
    exact (hb x).2
  refine ⟨V, s.t, wellSymm s V hV, hs, hb, wellDecays s hC V hV,
    wellOrigin s V hV, fun n => lt_of_lt_of_le (by positivity) (s.time n), wellTime s, ?_⟩
  intro n
  exact s.pass n V hv hb (wellBelow s V hV (n + 1)) (hV (n + 1))

end Heat
end

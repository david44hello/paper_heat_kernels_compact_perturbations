-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Heat.Defs

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Heat

private theorem riccati_barrier {u : ℝ → ℝ} {A B : ℝ}
    (hA : 0 ≤ u A)
    (hd : ∀ x ∈ Icc A B, ∃ v : ℝ, HasDerivAt u v x ∧ (u x = 0 → 0 < v)) :
    ∀ x ∈ Icc A B, 0 ≤ u x := by
  intro y hy
  by_contra hneg
  have hyneg : u y < 0 := lt_of_not_ge hneg
  let S : Set ℝ := {x | x ∈ Icc A y ∧ 0 ≤ u x}
  have hclosed : IsClosed S := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro x hx
    change ∀ᶠ t in 𝓝 x, t ∉ S
    by_cases hxy : x ∈ Icc A y
    · have hn : u x < 0 := lt_of_not_ge (fun h => hx ⟨hxy, h⟩)
      obtain ⟨v, hv, _⟩ := hd x ⟨hxy.1, hxy.2.trans hy.2⟩
      have he : ∀ᶠ t in 𝓝 x, u t < 0 :=
        hv.continuousAt.tendsto.eventually (Iio_mem_nhds hn)
      filter_upwards [he] with t ht
      exact fun hts => (not_le.mpr ht) hts.2
    · have he : ∀ᶠ t in 𝓝 x, t ∉ Icc A y :=
        isClosed_Icc.isOpen_compl.mem_nhds hxy
      filter_upwards [he] with t ht
      exact fun hts => ht hts.1
  have hcompact : IsCompact S :=
    (isCompact_Icc : IsCompact (Icc A y)).of_isClosed_subset hclosed
      (fun _ hx => hx.1)
  have hne : S.Nonempty := ⟨A, ⟨le_rfl, hy.1⟩, hA⟩
  obtain ⟨z, hz, hmax⟩ := hcompact.exists_isMaxOn hne continuousOn_id
  have hzy : z < y := by
    refine lt_of_le_of_ne hz.1.2 ?_
    intro he
    have hzpos : 0 ≤ u z := hz.2
    rw [he] at hzpos
    exact (not_le.mpr hyneg) hzpos
  obtain ⟨v, hv, hvpos⟩ := hd z ⟨hz.1.1, hz.1.2.trans hy.2⟩
  have hgt : ∀ᶠ t in 𝓝[>] z, z < t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t in 𝓝[>] z, t < y :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hzy)
  have hright : ∀ᶠ t in 𝓝[>] z, 0 < u t := by
    rcases lt_or_eq_of_le hz.2 with hp | he
    · have hpos : ∀ᶠ t in 𝓝 z, 0 < u t :=
        hv.continuousAt.tendsto.eventually (Ioi_mem_nhds hp)
      exact hpos.filter_mono nhdsWithin_le_nhds
    · have hsub : 𝓝[>] z ≤ 𝓝[≠] z :=
        nhdsWithin_mono z (show Ioi z ⊆ ({z} : Set ℝ)ᶜ from
          fun _ ht => ne_of_gt ht)
      have hlim : Tendsto (slope u z) (𝓝[>] z) (𝓝 v) :=
        (hasDerivAt_iff_tendsto_slope.mp hv).mono_left hsub
      have hs : ∀ᶠ t in 𝓝[>] z, 0 < slope u z t :=
        hlim.eventually (Ioi_mem_nhds (hvpos he.symm))
      filter_upwards [hgt, hs] with t ht hst
      rw [slope_def_field, ← he, sub_zero] at hst
      have ht' := (lt_div_iff₀ (sub_pos.mpr ht)).mp hst
      simpa only [zero_mul] using ht'
  obtain ⟨w, hwz, hwy, hw⟩ := (hgt.and (hlt.and hright)).exists
  have hwS : w ∈ S := ⟨⟨hz.1.1.trans hwz.le, hwy.le⟩, hw.le⟩
  have hwle : w ≤ z := hmax hwS
  exact (not_le.mpr hwz) hwle

/-- A comparison for the logarithmic derivative of a positive ground state. -/
theorem riccati_gain (q f : ℝ → ℝ) (r a lam : ℝ)
    (hr : 5 ≤ r) (ha : 0 < a) (hsmall : a * (r + 1) ≤ 1 / 4)
    (hl : lam ≤ a ^ 2) (hl' : lam ≤ 1 / 4)
    (hstart : a ≤ q (-r))
    (hleft : ∀ x ∈ Icc (-r) (-4), ∃ v : ℝ, HasDerivAt q v x ∧ -lam - q x ^ 2 ≤ v)
    (hcore : ∀ x ∈ Icc (-4 : ℝ) 1, ∃ v : ℝ, HasDerivAt q v x ∧ 1 - lam - q x ^ 2 ≤ v)
    (hf : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt f (q x) x) :
    6 / 5 ≤ f 1 - f (-1) := by
  let L : ℝ → ℝ := fun x => a - 3 * a ^ 2 * (x + r)
  have hLpos : ∀ x ∈ Icc (-r) (-4), 0 ≤ L x := by
    intro x hx
    have hx' : x + r ≤ r + 1 := by linarith only [hx.2]
    have hs : a * (x + r) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hx' ha.le).trans hsmall
    dsimp [L]
    linarith only [ha, mul_le_mul_of_nonneg_left hs ha.le]
  have hL : ∀ x ∈ Icc (-r) (-4), 0 ≤ q x - L x := by
    apply riccati_barrier (u := fun x => q x - L x) (A := -r) (B := -4)
    · simpa [L] using (sub_nonneg.mpr hstart)
    · intro x hx
      obtain ⟨v, hv, hineq⟩ := hleft x hx
      have hLd : HasDerivAt L (0 - 3 * a ^ 2 * 1) x := by
        exact (hasDerivAt_const x a).sub
          (((hasDerivAt_id' x).add_const r).const_mul (3 * a ^ 2))
      refine ⟨v - (0 - 3 * a ^ 2 * 1), hv.sub hLd, ?_⟩
      intro he
      have heq : q x = L x := sub_eq_zero.mp he
      have hup : L x ≤ a := by
        dsimp [L]
        exact sub_le_self _ (mul_nonneg (by positivity) (by linarith only [hx.1]))
      have hsq : q x ^ 2 ≤ a ^ 2 := by
        rw [heq]
        exact pow_le_pow_left₀ (hLpos x hx) hup 2
      have ha2 : 0 < a ^ 2 := by positivity
      linarith only [hineq, hl, hsq, ha2]
  have hm4 : (-4 : ℝ) ∈ Icc (-r) (-4) := ⟨by linarith, le_rfl⟩
  have h4 : 0 ≤ q (-4) :=
    (hLpos (-4) hm4).trans (sub_nonneg.mp (hL (-4) hm4))
  have hmid : ∀ x ∈ Icc (-4 : ℝ) (-1), 0 ≤ q x - (x + 4) / 5 := by
    apply riccati_barrier (u := fun x => q x - (x + 4) / 5)
      (A := -4) (B := -1)
    · simpa using h4
    · intro x hx
      obtain ⟨v, hv, hineq⟩ := hcore x ⟨hx.1, by linarith only [hx.2]⟩
      have hMd : HasDerivAt (fun t : ℝ => (t + 4) / 5) (1 / 5) x :=
        ((hasDerivAt_id' x).add_const 4).div_const 5
      refine ⟨v - 1 / 5, hv.sub hMd, ?_⟩
      intro he
      have heq : q x = (x + 4) / 5 := sub_eq_zero.mp he
      have hlo : 0 ≤ q x := by linarith only [heq, hx.1]
      have hhi : q x ≤ 3 / 5 := by linarith only [heq, hx.2]
      have hsq : q x ^ 2 ≤ (3 / 5 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hlo hhi 2
      linarith only [hineq, hl', hsq]
  have hlast : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ q x - 3 / 5 := by
    apply riccati_barrier (u := fun x => q x - 3 / 5)
      (A := -1) (B := 1)
    · have h := hmid (-1) ⟨by norm_num, le_rfl⟩
      linarith only [h]
    · intro x hx
      obtain ⟨v, hv, hineq⟩ := hcore x ⟨by linarith only [hx.1], hx.2⟩
      refine ⟨v, hv.sub_const (3 / 5), ?_⟩
      intro he
      have heq : q x = 3 / 5 := sub_eq_zero.mp he
      rw [heq] at hineq
      linarith only [hineq, hl']
  let g : ℝ → ℝ := fun x => f x - (3 / 5) * x
  have hg : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt g (q x - 3 / 5) x := by
    intro x hx
    have hlin : HasDerivAt (fun t : ℝ => (3 / 5) * t) (3 / 5 * 1) x :=
      (hasDerivAt_id' x).const_mul (3 / 5)
    rw [mul_one] at hlin
    exact (hf x hx).sub hlin
  have hmono : MonotoneOn g (Icc (-1 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x hx
      exact (hg x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hg x (interior_subset hx)).deriv]
      exact hlast x (interior_subset hx)
  have h := hmono (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
    (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) (by norm_num)
  dsimp [g] at h
  linarith only [h]

end Heat
end

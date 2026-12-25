module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import DifferentialGeometry.Topology.Manifold.ChartDisk.Construction
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# A map of the half-plane onto the complement of a half-line

Let `s : ℝ → ℝ` be a smooth odd monotone function with `s(u) = 1` for `u ≥ 1`. The map
`P(u, τ) = (u s(u) - τ (1 - s(u)²), (1 + τ) s(u))` of `ℝ × (0, ∞)` is an open embedding in the
plane with `P(-u, τ) = (P₁(u, τ), -P₂(u, τ))`. It carries the half-plane onto the complement of a
strip that is bounded on the left, above and below. Applied to the radius of a disc `D` in a closed
manifold `M` and to the second coordinate, `P` describes a collar of the boundary of
`(M ∖ D) × [-1, 1]`.

* `TopComb.oddStep`: the function `s`;
* `TopComb.foldPlane`: the map `P`;
* `TopComb.isLocalDiffeomorphAt_foldPlane`, `TopComb.foldPlane_injOn`: it is an open embedding of
  the half-plane;
* `TopComb.exists_foldPlane_eq`: the image of `ℝ × (d, ∞)`;
* `TopComb.exists_foldPlane_bound`: the image of `ℝ × (T, ∞)` for large `T`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

open scoped Manifold ContDiff

namespace TopComb

/-- **A smooth odd step function**: `-1` for `u ≤ -1` and `1` for `u ≥ 1`. -/
def oddStep (u : ℝ) : ℝ := 2 * Real.smoothTransition ((u + 1) / 2) - 1

theorem contDiff_oddStep : ContDiff ℝ ∞ oddStep :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const

theorem oddStep_neg (u : ℝ) : oddStep (-u) = -oddStep u := by
  have h1 : (-u + 1) / 2 = 1 - (u + 1) / 2 := by ring
  have h2 : ∀ x, Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := fun x => by
    have h3 := (Real.smoothTransition.pos_denom x).ne'
    rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel, eq_sub_iff_add_eq,
      add_comm (expNegInvGlue (1 - x)), ← add_div, add_comm (expNegInvGlue (1 - x)), div_self h3]
  rw [oddStep, oddStep, h1, h2]
  ring

theorem oddStep_zero : oddStep 0 = 0 := by
  have h := oddStep_neg 0
  rw [neg_zero] at h
  linarith

theorem oddStep_of_one_le {u : ℝ} (hu : 1 ≤ u) : oddStep u = 1 := by
  rw [oddStep, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem monotone_oddStep : Monotone oddStep := fun u v h => by
  have h1 := Real.smoothTransition.monotone (show (u + 1) / 2 ≤ (v + 1) / 2 by linarith)
  unfold oddStep
  linarith

theorem oddStep_le_one (u : ℝ) : oddStep u ≤ 1 := by
  have := Real.smoothTransition.le_one ((u + 1) / 2)
  unfold oddStep
  linarith

theorem neg_one_le_oddStep (u : ℝ) : -1 ≤ oddStep u := by
  have := Real.smoothTransition.nonneg ((u + 1) / 2)
  unfold oddStep
  linarith

theorem oddStep_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ oddStep u :=
  oddStep_zero.symm.trans_le (monotone_oddStep hu)

theorem hasDerivAt_oddStep (u : ℝ) : ∃ d, 0 ≤ d ∧ (u = 0 → 0 < d) ∧ HasDerivAt oddStep d u := by
  have h1 : HasDerivAt (fun u : ℝ => (u + 1) / 2) (1 / 2) u :=
    ((hasDerivAt_id u).add_const 1).div_const 2
  have h2 := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) ((u + 1) / 2)
  have h3 := ((h2.hasDerivAt.comp u h1).const_mul 2).sub_const 1
  refine ⟨_, ?_, fun hu => ?_, h3⟩
  · have := Real.smoothTransition.monotone.deriv_nonneg (x := (u + 1) / 2)
    linarith
  · subst hu
    have := DifferentialGeometry.Topology.smoothTransition_deriv_pos
      (show (0 : ℝ) < (0 + 1) / 2 by norm_num) (by norm_num)
    linarith

theorem oddStep_pos {u : ℝ} (hu : 0 < u) : 0 < oddStep u := by
  refine (oddStep_nonneg hu.le).lt_of_ne fun h => ?_
  obtain ⟨d, -, hd, hd'⟩ := hasDerivAt_oddStep 0
  -- The function vanishes on `[0, u]`, so its derivative at `0` is `0`.
  have h1 : ∀ v ∈ Icc 0 u, oddStep v = 0 := fun v hv =>
    le_antisymm ((monotone_oddStep hv.2).trans_eq h.symm) (oddStep_nonneg hv.1)
  have h2 : HasDerivWithinAt oddStep 0 (Icc 0 u) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Icc 0 u) (0 : ℝ)).congr h1 oddStep_zero
  have h3 := (uniqueDiffOn_Icc hu 0 (left_mem_Icc.2 hu.le)).eq_deriv _ hd'.hasDerivWithinAt h2
  exact (hd rfl).ne' h3

theorem oddStep_eq_zero_iff {u : ℝ} : oddStep u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ oddStep_zero⟩
  rcases lt_trichotomy u 0 with h1 | h1 | h1
  · have := oddStep_pos (neg_pos.2 h1)
    rw [oddStep_neg] at this
    linarith
  · exact h1
  · exact absurd h (oddStep_pos h1).ne'

/-- **The map** `P(u, τ) = (u s(u) - τ (1 - s(u)²), (1 + τ) s(u))`. -/
def foldPlane (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * oddStep p.1 - p.2 * (1 - oddStep p.1 ^ 2), (1 + p.2) * oddStep p.1)

theorem foldPlane_neg (u τ : ℝ) :
    foldPlane (-u, τ) = ((foldPlane (u, τ)).1, -(foldPlane (u, τ)).2) := by
  simp only [foldPlane, oddStep_neg]
  exact Prod.ext (by ring) (by ring)

theorem foldPlane_of_one_le {u : ℝ} (hu : 1 ≤ u) (τ : ℝ) : foldPlane (u, τ) = (u, 1 + τ) := by
  simp only [foldPlane, oddStep_of_one_le hu]
  exact Prod.ext (by ring) (by ring)

theorem contDiff_foldPlane : ContDiff ℝ ∞ foldPlane := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => oddStep p.1 := contDiff_oddStep.comp contDiff_fst
  exact ((contDiff_fst.mul h1).sub (contDiff_snd.mul (contDiff_const.sub (h1.pow 2)))).prodMk
    ((contDiff_const.add contDiff_snd).mul h1)

/-- **The map `P` is a local diffeomorphism** at the points of the half-plane. -/
theorem isLocalDiffeomorphAt_foldPlane {p : ℝ × ℝ} (hp : 0 < p.2) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ foldPlane p := by
  obtain ⟨u, τ⟩ := p
  change 0 < τ at hp
  obtain ⟨d, hd0, hd1, hd⟩ := hasDerivAt_oddStep u
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ foldPlane := by
    have h := contDiff_foldPlane.contMDiff
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hc.contMDiffOn isOpen_univ
    (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp) ?_ rfl
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => oddStep p.1) (d • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (u, τ) :=
    HasDerivAt.comp_hasFDerivAt (f := (Prod.fst : ℝ × ℝ → ℝ)) (u, τ) hd hasFDerivAt_fst
  have h2 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (u, τ))).mul h1).sub
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := (u, τ))).mul ((h1.pow 2).const_sub 1))
  have h3 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (u, τ))).const_add 1).mul h1
  have h4 := mfderiv_eq_fderiv (𝕜 := ℝ) (f := foldPlane) (x := (u, τ))
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h4
  have h5 : fderiv ℝ foldPlane (u, τ) = _ := (h2.prodMk h3).fderiv
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hw' : (fderiv ℝ foldPlane (u, τ) : ℝ × ℝ → ℝ × ℝ) w = 0 :=
    (congrFun (congrArg DFunLike.coe h4) w).symm.trans hw
  rw [h5] at hw'
  obtain ⟨a, b⟩ := w
  set s := oddStep u with hs
  have e1 : u * (d * a) + s * a - (-(τ * (2 * s * (d * a))) + (1 - s ^ 2) * b) = 0 := by
    have := congrArg Prod.fst hw'
    simpa [smul_eq_mul, ← hs, -neg_mul, -mul_neg] using this
  have e2 : (1 + τ) * (d * a) + s * b = 0 := by
    have := congrArg Prod.snd hw'
    simpa [smul_eq_mul, ← hs] using this
  have hus : 0 ≤ u * s := by
    rcases le_total 0 u with h | h
    · exact mul_nonneg h (oddStep_nonneg h)
    · have := oddStep_nonneg (neg_nonneg.2 h)
      rw [oddStep_neg] at this
      nlinarith
  have hs1 : 0 ≤ 1 - s ^ 2 := by nlinarith [oddStep_le_one u, neg_one_le_oddStep u]
  have hJ : 0 < d * (u * s) + s ^ 2 + 2 * τ * s ^ 2 * d + (1 - s ^ 2) * ((1 + τ) * d) := by
    have p1 := mul_nonneg hd0 hus
    have p2 : 0 ≤ 2 * τ * s ^ 2 * d := by positivity
    have p3 : 0 ≤ (1 - s ^ 2) * ((1 + τ) * d) := by positivity
    by_cases h0 : u = 0
    · have h5 : s = 0 := by rw [hs, h0, oddStep_zero]
      have h6 := hd1 h0
      rw [h5]
      have : 0 < (1 + τ) * d := by positivity
      linarith
    · have : 0 < s ^ 2 := by
        have : s ≠ 0 := fun h => h0 (oddStep_eq_zero_iff.1 h)
        positivity
      linarith
  have ha : a = 0 := by
    have : a * (d * (u * s) + s ^ 2 + 2 * τ * s ^ 2 * d + (1 - s ^ 2) * ((1 + τ) * d)) = 0 := by
      linear_combination s * e1 + (1 - s ^ 2) * e2
    exact (mul_eq_zero.1 this).resolve_right hJ.ne'
  have hb : b = 0 := by
    subst ha
    linear_combination s * e2 - e1
  exact Prod.ext ha hb

theorem foldPlane_eq_aux {u u' τ τ' : ℝ} (hu : 0 ≤ u) (hu' : 0 ≤ u') (hτ : 0 < τ) (hτ' : 0 < τ')
    (h : foldPlane (u, τ) = foldPlane (u', τ')) (hs : oddStep u ≤ oddStep u') :
    u = u' ∧ τ = τ' := by
  have h1 : u * oddStep u - τ * (1 - oddStep u ^ 2) =
    u' * oddStep u' - τ' * (1 - oddStep u' ^ 2) := congrArg Prod.fst h
  have h2 : (1 + τ) * oddStep u = (1 + τ') * oddStep u' := congrArg Prod.snd h
  have h0 := oddStep_nonneg hu
  rcases h0.eq_or_lt with h3 | h3
  · rw [← h3, mul_zero] at h2
    have h4 : oddStep u' = 0 := (mul_eq_zero.1 h2.symm).resolve_left (by linarith)
    have h5 := oddStep_eq_zero_iff.1 h3.symm
    have h6 := oddStep_eq_zero_iff.1 h4
    subst h5 h6
    refine ⟨rfl, ?_⟩
    rw [oddStep_zero] at h1
    linarith
  · rcases hs.eq_or_lt with h4 | h4
    · rw [← h4] at h2 h1
      have h5 : τ = τ' := by linarith [mul_right_cancel₀ h3.ne' h2]
      subst h5
      exact ⟨mul_right_cancel₀ h3.ne' (by linarith), rfl⟩
    · exfalso
      have h5 : u < u' := lt_of_not_ge fun h => absurd (monotone_oddStep h) (not_le.2 h4)
      have h6 : τ' ≤ τ := by
        by_contra h7
        rw [not_le] at h7
        nlinarith
      have h7 := oddStep_le_one u'
      have h8 : 0 ≤ 1 - oddStep u' ^ 2 := by nlinarith
      have h9 : oddStep u ^ 2 ≤ oddStep u' ^ 2 := by nlinarith
      nlinarith [mul_le_mul h6 h8 (by linarith) hτ.le,
        mul_le_mul_of_nonneg_left (sub_le_sub_left h9 1) hτ.le]

theorem foldPlane_eq_of_nonneg {u u' τ τ' : ℝ} (hu : 0 ≤ u) (hu' : 0 ≤ u') (hτ : 0 < τ)
    (hτ' : 0 < τ') (h : foldPlane (u, τ) = foldPlane (u', τ')) : u = u' ∧ τ = τ' := by
  rcases le_total (oddStep u) (oddStep u') with hs | hs
  · exact foldPlane_eq_aux hu hu' hτ hτ' h hs
  · have h1 := foldPlane_eq_aux hu' hu hτ' hτ h.symm hs
    exact ⟨h1.1.symm, h1.2.symm⟩

/-- **The map `P` is injective** on the half-plane. -/
theorem foldPlane_injOn : InjOn foldPlane {p | 0 < p.2} := by
  rintro ⟨u, τ⟩ hτ ⟨u', τ'⟩ hτ' h
  change 0 < τ at hτ
  change 0 < τ' at hτ'
  have h2 : (1 + τ) * oddStep u = (1 + τ') * oddStep u' := congrArg Prod.snd h
  have hneg : foldPlane (-u, τ) = foldPlane (-u', τ') := by rw [foldPlane_neg, foldPlane_neg, h]
  have key : ∀ {v v' σ σ' : ℝ}, 0 < σ → 0 < σ' → 0 < v → v' < 0 →
      (1 + σ) * oddStep v ≠ (1 + σ') * oddStep v' := fun {v v' σ σ'} hσ hσ' hv hv' h3 => by
    have h4 := oddStep_pos hv
    have h5 := oddStep_pos (neg_pos.2 hv')
    rw [oddStep_neg] at h5
    nlinarith
  rcases le_or_gt 0 u with hu | hu <;> rcases le_or_gt 0 u' with hu' | hu'
  · obtain ⟨h3, h4⟩ := foldPlane_eq_of_nonneg hu hu' hτ hτ' h
    exact Prod.ext h3 h4
  · rcases hu.eq_or_lt with rfl | hu
    · rw [oddStep_zero, mul_zero] at h2
      exact absurd (oddStep_eq_zero_iff.1 ((mul_eq_zero.1 h2.symm).resolve_left (by linarith)))
        hu'.ne
    · exact absurd h2 (key hτ hτ' hu hu')
  · rcases hu'.eq_or_lt with rfl | hu'
    · rw [oddStep_zero, mul_zero] at h2
      exact absurd (oddStep_eq_zero_iff.1 ((mul_eq_zero.1 h2).resolve_left (by linarith))) hu.ne
    · exact absurd h2.symm (key hτ' hτ hu' hu)
  · obtain ⟨h3, h4⟩ := foldPlane_eq_of_nonneg (neg_nonneg.2 hu.le) (neg_nonneg.2 hu'.le) hτ hτ' hneg
    exact Prod.ext (neg_injective h3) h4

theorem exists_foldPlane_eq_of_pos {x h d : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hx : 1 + d < h ∨ x < -d) : ∃ u τ, d < τ ∧ foldPlane (u, τ) = (x, h) := by
  -- The first coordinate on the curve on which the second coordinate is `h`.
  let X : ℝ → ℝ := fun u => u * oddStep u - (h / oddStep u - 1) * (1 - oddStep u ^ 2)
  have hc : ContinuousOn X (Ioi 0) := by
    have h1 := contDiff_oddStep.continuous
    exact (continuousOn_id.mul h1.continuousOn).sub
      (((continuousOn_const.div h1.continuousOn fun u hu => (oddStep_pos hu).ne').sub
        continuousOn_const).mul (continuousOn_const.sub (h1.continuousOn.pow 2)))
  obtain ⟨a, ha0, ha1, ha⟩ : ∃ a, 0 < a ∧ a ≤ 1 ∧ X a ≤ x := by
    set m := max ((1 - x) * (4 / 3) + 1) 1 with hm
    have hm1 : 1 ≤ m := le_max_right _ _
    have hm2 : (1 - x) * (4 / 3) + 1 ≤ m := le_max_left _ _
    have hε : 0 < min (1 / 2) (h / m) := lt_min (by norm_num) (by positivity)
    have h1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), oddStep u < min (1 / 2) (h / m) :=
      nhdsWithin_le_nhds ((contDiff_oddStep.continuous.tendsto 0).eventually
        (gt_mem_nhds (by rwa [oddStep_zero])))
    obtain ⟨a, h2, h3, h4⟩ := (h1.and (Ioc_mem_nhdsGT (one_pos))).exists
    refine ⟨a, h3, h4, ?_⟩
    have h5 := oddStep_pos h3
    obtain ⟨h6, h7⟩ := lt_min_iff.1 h2
    have h8 : m ≤ h / oddStep a := by
      rw [le_div_iff₀ h5]
      rw [lt_div_iff₀ (by linarith)] at h7
      linarith
    have h9 : (3 : ℝ) / 4 ≤ 1 - oddStep a ^ 2 := by nlinarith
    have h10 : a * oddStep a ≤ 1 := by nlinarith [oddStep_le_one a]
    have h11 := mul_le_mul (sub_le_sub_right (hm2.trans h8) 1) h9 (by norm_num)
      (by linarith)
    change a * oddStep a - _ ≤ x
    linarith
  set b := max 1 x
  have hb1 : 1 ≤ b := le_max_left _ _
  have hb : x ≤ X b := by
    simp only [X, oddStep_of_one_le hb1]
    linarith [le_max_right 1 x]
  obtain ⟨u, hu, hux⟩ := intermediate_value_Icc (ha1.trans hb1)
    (hc.mono fun u hu => ha0.trans_le hu.1) ⟨ha, hb⟩
  have hu0 : 0 < u := ha0.trans_le hu.1
  have hs := oddStep_pos hu0
  have hs1 := oddStep_le_one u
  refine ⟨u, h / oddStep u - 1, ?_, Prod.ext hux ?_⟩
  · rcases hx with hx | hx
    · have : h ≤ h / oddStep u := by
        rw [le_div_iff₀ hs]
        nlinarith
      linarith
    · have h1 : u * oddStep u - (h / oddStep u - 1) * (1 - oddStep u ^ 2) = x := hux
      have h2 : 0 ≤ u * oddStep u := by positivity
      have h3 : 0 ≤ 1 - oddStep u ^ 2 := by nlinarith
      have h4 : 1 - oddStep u ^ 2 ≤ 1 := by nlinarith
      by_contra h5
      rw [not_lt] at h5
      nlinarith [mul_le_mul_of_nonneg_right h5 h3]
  · change (1 + (h / oddStep u - 1)) * oddStep u = h
    rw [add_sub_cancel, div_mul_cancel₀ _ hs.ne']

/-- **The image of `ℝ × (d, ∞)`** contains the points `(x, h)` with `|h| > 1 + d` or `x < -d`. -/
theorem exists_foldPlane_eq {x h d : ℝ} (hd : 0 < d) (hx : 1 + d < |h| ∨ x < -d) :
    ∃ u τ, d < τ ∧ foldPlane (u, τ) = (x, h) := by
  rcases lt_trichotomy h 0 with hh | hh | hh
  · rw [abs_of_neg hh] at hx
    obtain ⟨u, τ, h1, h2⟩ := exists_foldPlane_eq_of_pos hd (neg_pos.2 hh) hx
    exact ⟨-u, τ, h1, by rw [foldPlane_neg, h2, neg_neg]⟩
  · subst hh
    rw [abs_zero] at hx
    refine ⟨0, -x, by rcases hx with hx | hx <;> linarith, ?_⟩
    simp only [foldPlane, oddStep_zero]
    exact Prod.ext (by ring) (by ring)
  · rw [abs_of_pos hh] at hx
    exact exists_foldPlane_eq_of_pos hd hh hx

/-- **The image of `ℝ × (T, ∞)`** for large `T` is contained in the set of the points `(x, h)` with
`|h| ≥ H` or `x ≤ -L`. -/
theorem exists_foldPlane_bound (H L : ℝ) : ∃ T, 0 < T ∧ ∀ u τ, T < τ →
    H ≤ |(foldPlane (u, τ)).2| ∨ (foldPlane (u, τ)).1 ≤ -L := by
  refine ⟨max (max (2 * H) (2 * (L + 1))) 1, lt_max_of_lt_right one_pos, fun u τ hτ => ?_⟩
  obtain ⟨h1, h3⟩ := max_lt_iff.1 hτ
  obtain ⟨h1, h2⟩ := max_lt_iff.1 h1
  wlog hu : 0 ≤ u generalizing u
  · have := this (-u) (by linarith)
    rwa [foldPlane_neg, abs_neg] at this
  have hs := oddStep_nonneg hu
  have hs1 := oddStep_le_one u
  simp only [foldPlane]
  rw [abs_of_nonneg (mul_nonneg (by linarith) hs)]
  rcases le_total (1 / 2) (oddStep u) with h4 | h4
  · left
    nlinarith
  · right
    have hu1 : u ≤ 1 := by
      by_contra h5
      rw [oddStep_of_one_le (not_le.1 h5).le] at h4
      norm_num at h4
    have h5 : (3 : ℝ) / 4 ≤ 1 - oddStep u ^ 2 := by nlinarith
    have h6 : u * oddStep u ≤ 1 / 2 := by nlinarith
    have h7 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ τ)
    linarith

end TopComb

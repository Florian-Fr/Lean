module

public import TopComb.Unknot.PairNbhdStep
public import TopComb.Unknot.LocatedRefine
public import TopComb.Unknot.Staircase
public import TopComb.Unknot.GaugeChart

@[expose] public section

/-!
# C4: located collapses through centred charts

For points away from `∂D`. If every point of a compact polyhedron `X ⊆ D` has a standard chart of
`(P, D)` centred at it, then any collapse `X ↘ {x₀}` gives expansion invariance
`ExpansionInv P X {x₀} D` relative to `D` (given `S0PairStmt`).

## Route

* Each `x ∈ X` has a chart `eₓ : (crossBall, coordSub) ≅ (Uₓ, Uₓ ∩ D)` with `eₓ 0 = x`. Its inverse is
  piecewise affine on finitely many convex cells `Cₓ,ᵢ`, and a small convex box `Bₓ ∋ x` satisfies
  `Bₓ ∩ P ⊆ Uₓ ∩ eₓ(ℓ¹-ball of radius 1/4)`.
* Finitely many boxes cover `X`. `Collapses.collapsesIn` refines `X ↘ {x₀}` into affine prism
  collapses, each inside one `Bⱼ ∩ Cⱼ,ᵢ`.
* Each step is expansion invariant (`expansionInv_of_chart`). The steps compose
  (`ExpansionInv.trans`); the intermediate sets are compact polyhedra.

## Main results

* `TopComb.exists_convexPolyhedron_nhds_subset_ball`: convex polyhedral neighbourhood bases.
* `TopComb.ElemCollapseIn.isCompactPolyhedron`: a located prism step from a compact polyhedron
  leaves a compact polyhedron.
* `TopComb.expansionInv_of_centredCharts`.
-/

noncomputable section

open Set Filter Topology TauCeti

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Convex polyhedral neighbourhoods.** Every point has convex polyhedral neighbourhoods inside
any ball around it. -/
theorem exists_convexPolyhedron_nhds_subset_ball (x : E) {r : ℝ} (hr : 0 < r) :
    ∃ B : Set E, IsConvexPolyhedron B ∧ B ∈ 𝓝 x ∧ B ⊆ Metric.ball x r := by
  set d := Module.finrank ℝ E
  let T : E ≃L[ℝ] (Fin d → ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  obtain ⟨s, hs, hsr⟩ := Metric.continuousAt_iff.1 T.symm.continuous.continuousAt r hr
  refine ⟨T ⁻¹' Metric.closedBall (T x) (s / 2), ?_, ?_, ?_⟩
  · have hcell := (isCell_closedBall_zero (q := d) (s / 2)).1
    have : T ⁻¹' Metric.closedBall (T x) (s / 2) =
        (T.toLinearMap.toContinuousLinearMap.toContinuousAffineMap -
          ContinuousAffineMap.const ℝ E (T x)) ⁻¹' Metric.closedBall 0 (s / 2) := by
      ext y
      simp [Metric.mem_closedBall, dist_eq_norm]
    rw [this]
    exact hcell.preimage _
  · exact T.continuous.continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ (half_pos hs))
  · intro y hy
    have h1 : dist (T y) (T x) < s := lt_of_le_of_lt hy (half_lt_self hs)
    have := hsr h1
    simpa using this

/-- The kept part of a model prism is a compact polyhedron. -/
theorem isCompactPolyhedron_prismKept {k : ℕ} (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) :
    IsCompactPolyhedron (prismKept a b) := by
  have hP := isCompactPolyhedron_prism a b
  have hbot : IsConvexPolyhedron {p : (Fin (k + 1) → ℝ) × ℝ | p.2 = a p.1} := by
    have : {p : (Fin (k + 1) → ℝ) × ℝ | p.2 = a p.1} =
        {p | ((htFn : ((Fin (k + 1) → ℝ) × ℝ) →ᴬ[ℝ] ℝ) - baseFn a) p ≤ 0} ∩
          {p | (baseFn a - (htFn : ((Fin (k + 1) → ℝ) × ℝ) →ᴬ[ℝ] ℝ)) p ≤ 0} := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, ContinuousAffineMap.sub_apply, htFn_apply,
        baseFn_apply, sub_nonpos]
      constructor
      · intro h; exact ⟨h.le, h.ge⟩
      · intro h; exact le_antisymm h.1 h.2
    rw [this]
    exact (isConvexPolyhedron_setOf_le _).inter (isConvexPolyhedron_setOf_le _)
  have hwall : ∀ i : Fin (k + 1),
      IsConvexPolyhedron {p : (Fin (k + 1) → ℝ) × ℝ | p.1 i = 0} := fun i => by
    let f : ((Fin (k + 1) → ℝ) × ℝ) →ᴬ[ℝ] ℝ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ _ ℝ)).toContinuousAffineMap
    have : {p : (Fin (k + 1) → ℝ) × ℝ | p.1 i = 0} = {p | f p ≤ 0} ∩ {p | (-f) p ≤ 0} := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, ContinuousAffineMap.neg_apply, f,
        ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply,
        neg_nonpos]
      constructor
      · intro h; exact ⟨h.le, h.ge⟩
      · intro h; exact le_antisymm h.1 h.2
    rw [this]
    exact (isConvexPolyhedron_setOf_le _).inter (isConvexPolyhedron_setOf_le _)
  have : prismKept a b = (prism a b ∩ {p | p.2 = a p.1}) ∪
      ⋃ i : Fin (k + 1), prism a b ∩ {p | p.1 i = 0} := by
    ext p
    simp only [prismKept, mem_ofPred_eq, mem_union, mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨hp, h | ⟨i, hi⟩⟩
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨i, hp, hi⟩
    · rintro (⟨hp, h⟩ | ⟨i, hp, hi⟩)
      · exact ⟨hp, Or.inl h⟩
      · exact ⟨hp, Or.inr ⟨i, hi⟩⟩
  rw [this]
  exact (hP.inter_convexPolyhedron hbot).union
    (IsCompactPolyhedron.iUnion fun i => hP.inter_convexPolyhedron (hwall i))

/-- A located prism step from a compact polyhedron leaves a compact polyhedron. -/
theorem ElemCollapseIn.isCompactPolyhedron {J : Type*} {Δ : J → Set E} {X Y : Set E}
    (h : ElemCollapseIn (PrismIn Δ) X Y) (hX : IsCompactPolyhedron X) :
    IsCompactPolyhedron Y ∧ Y ⊆ X := by
  obtain ⟨C, K, -, hYc, hCY, hXeq, -, k, φ, a, b, -, -, hC, hK⟩ := h
  have hCp : IsCompactPolyhedron C := hC ▸ (isCompactPolyhedron_prism a b).image
    (isPLOn_continuousAffineMap ⟨φ, φ.continuous_of_finiteDimensional⟩ _)
  have hKp : IsCompactPolyhedron K := hK ▸ (isCompactPolyhedron_prismKept a b).image
    (isPLOn_continuousAffineMap ⟨φ, φ.continuous_of_finiteDimensional⟩ _)
  have hYeq : Y = closure (X \ C) ∪ K := by
    apply Subset.antisymm
    · intro y hy
      by_cases hyC : y ∈ C
      · exact Or.inr (hCY ▸ ⟨hyC, hy⟩)
      · exact Or.inl (subset_closure ⟨hXeq ▸ Or.inl hy, hyC⟩)
    · refine union_subset (closure_minimal (fun y hy => ?_) hYc) (hCY ▸ inter_subset_right)
      rcases (hXeq ▸ hy.1 : y ∈ Y ∪ C) with h' | h'
      · exact h'
      · exact absurd h' hy.2
  refine ⟨hYeq ▸ (hX.closure_sdiff hCp).union hKp, fun y hy => hXeq ▸ Or.inl hy⟩

/-- **Chart data at a point.** For a chart `e : crossBall ≅ U` centred at `x`, with `U` a
neighbourhood in `P` of the image of the open model ball, there are a convex polyhedral
neighbourhood `B` of `x` whose trace on `P` lies in `e(ℓ¹-ball of radius 1/4)`, and finitely many
convex cells covering `U` on which `e⁻¹` is affine. -/
theorem exists_chart_cells {q : ℕ} {P U : Set E} (e : PLEquiv (crossBall q) U) {x : E}
    (he0 : (e.toHomeomorph ⟨0, by simp [mem_crossBall, l1Norm_zero]⟩ : E) = x)
    (hopen : ∀ p : crossBall q, l1Norm (p : Fin q → ℝ) < 1 → U ∈ 𝓝[P] (e.toHomeomorph p : E)) :
    ∃ (B : Set E) (N : ℕ) (C : Fin N → Set E) (A : Fin N → E →ᴬ[ℝ] (Fin q → ℝ)),
      IsConvexPolyhedron B ∧ B ∈ 𝓝 x ∧ (∀ i, IsConvexPolyhedron (C i)) ∧ U ⊆ ⋃ i, C i ∧
      (∀ i, ∀ y : U, (y : E) ∈ C i → (e.toHomeomorph.symm y : Fin q → ℝ) = A i y) ∧
      ∀ y ∈ B ∩ P, ∃ z : crossBall q, l1Norm (z : Fin q → ℝ) ≤ 1 / 4 ∧
        (e.toHomeomorph z : E) = y := by
  obtain ⟨f, g, hf, hg, hfe, hge⟩ := e.exists_maps
  have hUc : IsCompact U := by
    have := (isCompact_crossBall q).image_of_continuousOn hf.continuousOn
    convert this using 1
    ext y
    constructor
    · intro hy
      refine ⟨e.toHomeomorph.symm ⟨y, hy⟩, (e.toHomeomorph.symm ⟨y, hy⟩).2, ?_⟩
      rw [hfe (e.toHomeomorph.symm ⟨y, hy⟩)]; simp
    · rintro ⟨p, hp, rfl⟩; rw [hfe ⟨p, hp⟩]; exact (e.toHomeomorph ⟨p, hp⟩).2
  have hpa := hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hUc
  obtain ⟨N, C, A, hCc, hcov, hEq⟩ := isPiecewiseAffineOn_iff.1 hpa
  have h0 : (0 : Fin q → ℝ) ∈ crossBall q := by simp [mem_crossBall, l1Norm_zero]
  have hxU : x ∈ U := he0 ▸ (e.toHomeomorph ⟨0, h0⟩).2
  have hgx : g x = 0 := by
    rw [hge ⟨x, hxU⟩]
    have : (⟨x, hxU⟩ : U) = e.toHomeomorph ⟨0, h0⟩ := Subtype.ext he0.symm
    rw [this]; simp
  have hUn : U ∈ 𝓝[P] x := by
    have := hopen ⟨0, h0⟩ (by simp [l1Norm_zero])
    rwa [he0] at this
  obtain ⟨V, hVo, hxV, hVU⟩ := mem_nhdsWithin.1 hUn
  -- continuity of `l1Norm ∘ g` within `U` at `x`
  have hcont : ContinuousWithinAt (fun y => l1Norm (g y)) U x :=
    (continuous_l1Norm.continuousAt).comp_continuousWithinAt (hg.continuousOn x hxU)
  obtain ⟨r, hr, hrg⟩ := Metric.continuousWithinAt_iff.1 hcont (1 / 4) (by norm_num)
  obtain ⟨r', hr', hr'V⟩ := Metric.isOpen_iff.1 hVo x hxV
  obtain ⟨B, hBc, hBn, hBsub⟩ := exists_convexPolyhedron_nhds_subset_ball x (lt_min hr hr')
  refine ⟨B, N, C, A, hBc, hBn, hCc, hcov, fun i y hy => ?_, fun y hy => ?_⟩
  · rw [← hge y]; exact hEq i ⟨y.2, hy⟩
  · have hyb := hBsub hy.1
    have hyU : y ∈ U := hVU ⟨hr'V (Metric.ball_subset_ball (min_le_right _ _) hyb), hy.2⟩
    have hd : dist (l1Norm (g y)) (l1Norm (g x)) < 1 / 4 :=
      hrg hyU (Metric.ball_subset_ball (min_le_left _ _) hyb)
    rw [hgx, l1Norm_zero, Real.dist_eq, sub_zero] at hd
    refine ⟨e.toHomeomorph.symm ⟨y, hyU⟩, ?_, by simp⟩
    rw [← hge ⟨y, hyU⟩]
    exact le_of_lt (lt_of_le_of_lt (le_abs_self _) hd)

/-- **Expansion invariance along a located collapse through centred charts.** If every point of a
compact polyhedron `X ⊆ D` has a standard chart of `(P, D)` centred at it (with the chart's open
part a neighbourhood in `P`), then a collapse `X ↘ {x₀}` gives `ExpansionInv P X {x₀} D`, given
`S0PairStmt`. -/
theorem expansionInv_of_centredCharts (hS0 : S0PairStmt) {q n : ℕ} {P D X : Set E} {x₀ : E}
    (hP : IsCompactPolyhedron P) (hD : IsCompactPolyhedron D) (hDP : D ⊆ P)
    (hX : IsCompactPolyhedron X) (hXD : X ⊆ D) (hcol : Collapses X {x₀})
    (hch : ∀ x ∈ X, ∃ (U : Set E) (e : PLEquiv (crossBall q) U), U ⊆ P ∧
      e.MapsPair (coordSub q n) D ∧
      (e.toHomeomorph ⟨0, by simp [mem_crossBall, l1Norm_zero]⟩ : E) = x ∧
      ∀ p : crossBall q, l1Norm (p : Fin q → ℝ) < 1 → U ∈ 𝓝[P] (e.toHomeomorph p : E)) :
    ExpansionInv P X {x₀} D := by
  classical
  have hch' : ∀ x : X, ∃ (U : Set E) (e : PLEquiv (crossBall q) U), U ⊆ P ∧
      e.MapsPair (coordSub q n) D ∧
      (e.toHomeomorph ⟨0, by simp [mem_crossBall, l1Norm_zero]⟩ : E) = x ∧
      ∀ p : crossBall q, l1Norm (p : Fin q → ℝ) < 1 → U ∈ 𝓝[P] (e.toHomeomorph p : E) :=
    fun x => hch x x.2
  choose U e hUP heD he0 hopen using hch'
  have hpd := fun x : X => exists_chart_cells (e x) (he0 x) (hopen x)
  choose B N C A hBc hBn hCc hcov hA hcore using hpd
  -- finitely many boxes cover `X`
  obtain ⟨t, ht⟩ := hX.isCompact.elim_finite_subcover (fun x : X => interior (B x))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2
      (hBn ⟨x, hx⟩)⟩)
  let Δ : (Σ j : t, Fin (N j)) → Set E := fun ji => B ji.1 ∩ C ji.1 ji.2
  have hΔ : ∀ ji, IsConvexPolyhedron (Δ ji) := fun ji => (hBc _).inter (hCc _ _)
  have hXP : X ⊆ P := hXD.trans hDP
  have hcovX : X ⊆ ⋃ ji, Δ ji := fun x hx => by
    obtain ⟨j, hjt, hxj⟩ := mem_iUnion₂.1 (ht hx)
    have hxB : x ∈ B j := interior_subset hxj
    obtain ⟨z, -, hz⟩ := hcore j x ⟨hxB, hXP hx⟩
    have hxU : x ∈ U j := by rw [← hz]; exact ((e j).toHomeomorph z).2
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov j hxU)
    exact mem_iUnion.2 ⟨⟨⟨j, hjt⟩, i⟩, hxB, hi⟩
  have hcolIn := hcol.collapsesIn Δ hΔ hcovX
  -- induction along the located chain
  have key : ∀ Z, CollapsesIn (PrismIn Δ) Z {x₀} → IsCompactPolyhedron Z → Z ⊆ X →
      ExpansionInv P Z {x₀} D := by
    intro Z hZ
    induction hZ using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ _ => ExpansionInv.refl hP hD hDP
    | @head Z Z' hstep _ ih =>
      intro hZp hZX
      obtain ⟨hZ'p, hZ'Z⟩ := hstep.isCompactPolyhedron hZp
      obtain ⟨Cc, K, -, hYc, hCY, hXeq, ⟨ji, hCΔ⟩, k, φ, a, b, had, hinj, hC, hK⟩ := hstep
      subst hC hK
      have hc : IsPrismCollapse Z Z' k φ a b := ⟨had, hinj, hYc, hXeq, hCY⟩
      have hCZ : φ '' prism a b ⊆ Z := fun y hy => hXeq ▸ Or.inr hy
      have hstepInv : ExpansionInv P Z Z' D :=
        expansionInv_of_chart hS0 hP hD hDP (e ji.1) (hUP _) (heD _) (hopen _) (A ji.1 ji.2)
          (hA ji.1 ji.2) hc ((hCZ.trans hZX).trans hXD)
          (hCΔ.trans inter_subset_right)
          (fun p hp => hcore ji.1 (φ p) ⟨(hCΔ ⟨p, hp, rfl⟩).1, hXP (hZX (hCZ ⟨p, hp, rfl⟩))⟩)
      exact ExpansionInv.trans hP hZ'p (hZ'Z.trans (hZX.trans hXP)) hstepInv
        (ih hZ'p (hZ'Z.trans hZX))
  exact key X hcolIn hX subset_rfl

end TopComb

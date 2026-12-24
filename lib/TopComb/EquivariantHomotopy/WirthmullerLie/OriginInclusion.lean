module

public import TopComb.EquivariantHomotopy.WirthmullerLie.CompactLieGroups
public import TopComb.EquivariantHomotopy.StableTheory.Wirthmuller
public import TopComb.EquivariantHomotopy.AdmissibleStable.Restriction

/-!
# The Wirthmüller isomorphism for finite groups

For a representation `L` of a group `H` and a pointed `H`-space `Y` the inclusion `{0} ⊂ L` defines
a pointed `H`-map `Y = S⁰ ∧ Y → S^L ∧ Y`, `y ↦ 0 ∧ y`. For the tangent representation `L` of `G/H`
this map relates the groups `ω₀ᴴ(X; Y)` and `ω₀ᴴ(X; S^L ∧ Y)`. If `G/H` is discrete, then `L = 0`,
the map is a homeomorphism, and the isomorphism `ω₀ᴴ(X; S^L ∧ Y) ≅ ω₀ᴳ(X; G₊ ∧_H Y)` for closed
subgroups of compact Lie groups becomes the isomorphism `TopComb.StableClasses.wirthmullerEquiv` for
finite groups (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(6.13) and (6.14),
pp. 148–149).

* `TopComb.originMap`: the map `Y → S^L ∧ Y`; it is natural in `Y`, and invariant under the
  reflection of `S^L`.
* `TopComb.StableClassesOver.bijective_mapHom_originMap`: the induced homomorphism
  `ω₀ᴴ(X; Y) → ω₀ᴴ(X; S^L ∧ Y)` is bijective if `L = 0`.
* `TopComb.subsingleton_quotientModelSpace`: the tangent space of `G/H` is `0` if `G` is discrete.
* `TopComb.StableClassesOver.discreteEquiv_wirthmullerCompactLie`: **the comparison for finite
  groups**.
-/

@[expose] public section

noncomputable section

open Set Topology Manifold Module TauCeti TauCeti.Lie

open scoped ContDiff Manifold

universe v

namespace TopComb

/-! ### The inclusion of the origin -/

section Origin

variable {H : Type*} [Group H] (L : Type*) [NormedAddCommGroup L] [DistribMulAction H L]
  {Y : Type*} [TopologicalSpace Y] [MulAction H Y] {y₀ : Y} (hy₀ : ∀ h : H, h • y₀ = y₀)

/-- **The inclusion of the origin** `Y → S^L ∧ Y`, `y ↦ 0 ∧ y`, for a representation `L`. For
`Y = S⁰` this is the inclusion `S⁰ → S^L` of the fixed points `0` and `∞`. -/
def originMap : PointedEquivariantMap H Y (RepSuspension H L hy₀) y₀ Smash.base :=
  ⟨⟨⟨fun y ↦ Smash.mk ((0 : L) : OnePoint L) y,
    Collapse.continuous_mk.comp (continuous_const.prodMk continuous_id)⟩, fun h y ↦
      congrArg (fun l : L ↦ (Smash.mk (l : OnePoint L) (h • y) : RepSuspension H L hy₀))
        (smul_zero h).symm⟩, Smash.mk_right _⟩

theorem originMap_apply (y : Y) :
    (originMap L hy₀).1 y = Smash.mk ((0 : L) : OnePoint L) y := rfl

/-- The inclusion of the origin is natural. -/
theorem originMap_comp {Y' : Type*} [TopologicalSpace Y'] [MulAction H Y'] {y₀' : Y'}
    (hy₀' : ∀ h : H, h • y₀' = y₀') (β : PointedEquivariantMap H Y Y' y₀ y₀') :
    (originMap L hy₀').comp β = (repSmashMap hy₀ hy₀' L β).comp (originMap L hy₀) := rfl

/-- The inclusion of the origin is invariant under the reflection of `S^L`. -/
theorem negSmash_comp_originMap [NormedSpace ℝ L] [FiniteDimensional ℝ L] :
    (negSmash hy₀ L).comp (originMap L hy₀) = originMap L hy₀ :=
  Subtype.ext (EquivariantMap.ext fun y ↦ (negSmash_mk hy₀ _ y).trans
    (congrArg (fun l : L ↦ (Smash.mk (l : OnePoint L) y : RepSuspension H L hy₀)) neg_zero))

/-- The inverse `S^L ∧ Y → Y`, `0 ∧ y ↦ y`, of the inclusion of the origin for `L = 0`. -/
def originInv [Subsingleton L] : PointedEquivariantMap H (RepSuspension H L hy₀) Y Smash.base y₀ :=
  Smash.desc _ _ hy₀ (fun l y ↦ l.elim y₀ fun _ ↦ y)
    (by
      have : Finite (OnePoint L) := inferInstanceAs (Finite (Option L))
      have : DiscreteTopology (OnePoint L) := inferInstance
      refine continuous_prod_of_discrete_left.2 fun l ↦ ?_
      cases l with
      | infty => exact continuous_const
      | coe l => exact continuous_id)
    (fun h l y ↦ by
      cases l with
      | infty => exact (hy₀ h).symm
      | coe l => rfl)
    (fun _ ↦ rfl) fun l ↦ by cases l <;> rfl

theorem originInv_comp_originMap [Subsingleton L] :
    (originInv L hy₀).comp (originMap L hy₀) = .id H y₀ := rfl

theorem originMap_comp_originInv [Subsingleton L] :
    (originMap L hy₀).comp (originInv L hy₀) = .id H Smash.base :=
  Smash.map_ext fun l y ↦ by
    cases l with
    | infty => exact (originMap L hy₀).2.trans (Smash.mk_left y).symm
    | coe l =>
      exact congrArg (fun l : L ↦ (Smash.mk (l : OnePoint L) y : RepSuspension H L hy₀))
        (Subsingleton.elim 0 l)

variable {L} in
/-- For `L = 0` the inclusion of the origin induces an isomorphism
`ω₀ᴴ(X; Y) ≅ ω₀ᴴ(X; S^L ∧ Y)`. -/
theorem StableClassesOver.bijective_mapHom_originMap [Subsingleton L] {ℬ : AdmissibleReps H}
    {X : Type*} [TopologicalSpace X] [MulAction H X] {x₀ : X} {hx₀ : ∀ h : H, h • x₀ = x₀} :
    Function.Bijective (mapHom (.id H x₀) (originMap L hy₀) :
      StableClassesOver ℬ hx₀ hy₀ →+ StableClassesOver ℬ hx₀ (suspBase L hy₀)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨mapHom (.id H x₀) (originInv L hy₀), fun z ↦ ?_,
    fun z ↦ ?_⟩
  · exact (mapHom_mapHom _ _ _ _ z).trans (DFunLike.congr_fun mapHom_id z)
  · refine (mapHom_mapHom _ _ _ _ z).trans ?_
    rw [originMap_comp_originInv]
    exact DFunLike.congr_fun mapHom_id z

end Origin

/-! ### The projection for discrete groups -/

/-- For `L = 0` the projection `G₊ ∧_H Y → S^L ∧ Y` of a local section is the map
`[g, y] ↦ g y` for `g ∈ H`, `[g, y] ↦ *` for `g ∉ H`. -/
theorem LocalSection.project_eq_of_subsingleton {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [IsTopologicalGroup G] {H : Subgroup G} [CompactSpace H] {L : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction H L]
    [SMulCommClass H ℝ L] [Subsingleton L] (s : LocalSection H L) {Y : Type*} [TopologicalSpace Y]
    [MulAction H Y] [ContinuousSMul H Y] {y₀ : Y} (hy₀ : ∀ h : H, h • y₀ = y₀) :
    s.project hy₀ = (originMap L hy₀).comp (inducedProjection hy₀) := by
  refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
  obtain ⟨⟨g, y⟩, rfl⟩ := PointedInduced.exists_mk_eq z
  by_cases hg : g ∈ H
  · have h1 := s.project_mk hy₀ (l := 0) (norm_zero.trans_le zero_le_one) ⟨g, hg⟩ y
    rw [s.map_zero, one_mul, ballExpand_zero] at h1
    exact h1.trans (congrArg (originMap L hy₀).1
      (inducedProjection_mk_of_mem hy₀ ⟨g, hg⟩ y).symm)
  · refine (s.project_of_forall_ne hy₀ (fun l h _ e ↦ hg ?_) y).trans ?_
    · have e' : g = s l * (h : G) := e
      rw [e', Subsingleton.elim l 0, s.map_zero, one_mul]
      exact h.2
    · exact (originMap L hy₀).2.symm.trans (congrArg (originMap L hy₀).1
        (inducedProjection_mk_of_notMem hy₀ hg y).symm)

/-! ### The tangent space for discrete groups -/

/-- The model space of a discrete manifold without boundary is `0`. -/
theorem subsingleton_of_discreteTopology {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M) [I.Boundaryless] {G : Type*}
    [TopologicalSpace G] [DiscreteTopology G] [ChartedSpace M G] (g : G) : Subsingleton E := by
  by_contra h
  have := not_subsingleton_iff_nontrivial.1 h
  have h1 : IsOpen (chartAt M g '' {g}) := (chartAt M g).isOpen_image_of_subset_source
    (isOpen_discrete _) (singleton_subset_iff.2 (mem_chart_source M g))
  have h2 : IsOpen (I '' (chartAt M g '' {g})) := I.toHomeomorph.isOpenMap _ h1
  rw [image_singleton, image_singleton] at h2
  exact not_isOpen_singleton _ h2

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M) [I.Boundaryless]
  {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G] [ChartedSpace M G]

/-- The tangent space of `G/H` is `0` for a discrete group `G`. -/
theorem subsingleton_quotientModelSpace [LieGroup I ∞ G] [T2Space G] (H : Subgroup G) :
    Subsingleton (Subgroup.QuotientModelSpace I H) := by
  have := subsingleton_of_discreteTopology I (1 : G)
  have h : finrank ℝ E - finrank ℝ (lieSubalgebraOfSubgroup (I := I) H).toSubmodule = 0 := by
    rw [finrank_zero_of_subsingleton, Nat.zero_sub]
  exact finrank_zero_iff.1 ((finrank_euclideanSpace_fin (𝕜 := ℝ)).trans h)

end Tangent

/-! ### The comparison -/

namespace StableClassesOver

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
  [ChartedSpace M G] [LieGroup I ∞ G] [T2Space G] [Finite G] {H : Subgroup G}
  {hH : IsClosed (H : Set G)} {L : Type*} [NormedAddCommGroup L]
  [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction H L] [SMulCommClass H ℝ L]
  {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H}
  {Y : Type*} [TopologicalSpace Y] [MulAction H Y] [ContinuousSMul H Y] {y₀ : Y}
  {hy₀ : ∀ h : H, h • y₀ = y₀} {X : Type*} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀}

/-- **The Wirthmüller isomorphism for finite groups.** For a finite group `G` the tangent
representation `L` of `G/H` is `0`, and under the identification
`ω₀ᴴ(X; Y) ≅ ω₀ᴴ(X; S^L ∧ Y)` the isomorphism `TopComb.StableClassesOver.wirthmullerCompactLie` is
the isomorphism `w : ω₀ᴴ(X; Y) ≅ ω₀ᴳ(X; G₊ ∧_H Y)` of `TopComb.StableClasses.wirthmullerEquiv`
(T. tom Dieck, *Transformation Groups*, II.(6.13) and (6.14), pp. 148–149). -/
theorem discreteEquiv_wirthmullerCompactLie (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
    (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l)
    (z : StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) hy₀) :
    discreteEquiv (wirthmullerCompactLie hL hθ (mapHom (.id H x₀) (originMap L hy₀) z) :
      StableClassesOver (AdmissibleReps.continuous G) hx₀ PointedInduced.smul_base) =
        StableClasses.wirthmullerEquiv (discreteEquiv z) := by
  have := subsingleton_quotientModelSpace I H
  have : Subsingleton L := θ.injective.subsingleton
  obtain ⟨s, hs, -⟩ := exists_isTangentSection hL hθ
  set u : StableClassesOver (AdmissibleReps.continuous G) hx₀
    (PointedInduced.smul_base (H := H) (x₀ := y₀)) :=
      wirthmullerCompactLie hL hθ (mapHom (.id H x₀) (originMap L hy₀) z) with hu
  -- the projection of `u` in `ω₀ᴴ(X; Y)`
  let r : StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀)
      (resFix H (PointedInduced.smul_base (H := H) (x₀ := y₀))) :=
    resHom H.subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (continuous_le_comap_subtype H) u
  have h1 : (mapHom (.id H x₀) (originMap L hy₀) (mapHom (.id H x₀) (inducedProjection hy₀) r :
      StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) hy₀) :
        StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (suspBase L hy₀)) =
          mapHom (.id H x₀) (originMap L hy₀) z := by
    refine (mapHom_mapHom _ _ _ _ r).trans ?_
    have h2 := projectHom_wirthmullerCompactLie hL hθ hs (hx₀ := hx₀)
      (mapHom (.id H x₀) (originMap L hy₀) z)
    refine Eq.trans ?_ (h2.trans ((mapHom_mapHom _ _ _ _ z).trans ?_))
    · change _ = mapHom (.id H x₀) (s.project hy₀) r
      rw [s.project_eq_of_subsingleton hy₀]
      rfl
    · rw [negSmash_comp_originMap]
      rfl
  have h3 := (bijective_mapHom_originMap (L := L) hy₀).1 h1
  refine (StableClasses.projectedEquiv (hx₀ := hx₀) (hy₀ := hy₀)).injective ?_
  refine Eq.trans ?_ ((StableClasses.projectedEquiv (hx₀ := hx₀)
    (hy₀ := hy₀)).apply_symm_apply _).symm
  rw [← h3]
  exact ((toStableClasses_mapHom _ _ r).trans (congrArg (StableClasses.mapHom (.id H x₀)
    (inducedProjection hy₀)) (toStableClasses_resHom H _ u))).symm

end StableClassesOver

end TopComb

module

public import TopComb.LieGroups.Finiteness.JordanCore
public import TauCeti.Geometry.Lie.Adjoint.Derivation
public import TauCeti.Topology.Algebra.Group.Connected
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Topology.Connected.TotallyDisconnected
import TopComb.LieGroups.Finiteness.SmallLogarithm
import TopComb.TransformationGroups.Representation
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.RepresentationTheory.InvariantForm
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Geometry.Lie.Subgroup.Commutative

/-!
# Jordan's theorem on finite subgroups of compact Lie groups

For all `d` and `c` there is a number `j` such that every compact Lie group `G` of dimension `d`
with at most `c` components has a Jordan family with bound `j`: for every finite subgroup `H` of `G`
an abelian normal subgroup `A H` of index less than `j`, with `A H ≤ A K` for `H ≤ K`
(`exists_forall_isJordanFamily_lieGroup`).

The proof does not use that there are only finitely many compact Lie groups of given dimension and
number of components. It applies the commutator argument of `TopComb.LieGroups.Finiteness.JordanCore`
to the adjoint representation of `G`, made orthogonal, and to the identity component `N = G₀`. Two
elements `g, h ∈ G₀` whose adjoint operators are near `1` and commute have the form `g = u exp X` and
`h = v exp Y` with `u, v` in the centre of `G₀` and `[X, Y] = 0`, since the small logarithms of the
adjoint operators are commuting inner derivations; hence `g` and `h` commute
(`exists_forall_commute_of_commute_Ad`). The meaning of "near" depends only on the dimension.

Reference: T. tom Dieck, *Transformation Groups* (1987), IV(6.4).
-/

@[expose] public section

open TauCeti.Lie Manifold Topology Module
open scoped ContDiff

namespace TopComb

/-! ### Components and the identity component -/

section Components

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The components of a topological group are the cosets of the identity component. -/
noncomputable def connectedComponentsEquivQuotient :
    ConnectedComponents G ≃ G ⧸ Subgroup.connectedComponentOfOne G := by
  refine Quotient.congr (Equiv.refl G) fun a b => ?_
  rw [QuotientGroup.leftRel_apply]
  change connectedComponent a = connectedComponent b ↔ a⁻¹ * b ∈ connectedComponent (1 : G)
  rw [connectedComponent_eq_iff_mem, connectedComponent_eq_iff_mem.symm]
  constructor
  · intro h
    have h1 : b ∈ connectedComponent a := h ▸ mem_connectedComponent
    have := (continuous_const_mul a⁻¹).mapsTo_connectedComponent a h1
    rwa [inv_mul_cancel] at this
  · intro h
    have := (continuous_const_mul a).mapsTo_connectedComponent 1 h
    simp only [mul_one, mul_inv_cancel_left] at this
    exact connectedComponent_eq this

/-- The index of the identity component is the number of components. -/
theorem index_connectedComponentOfOne :
    (Subgroup.connectedComponentOfOne G).index = Nat.card (ConnectedComponents G) :=
  (Nat.card_congr (connectedComponentsEquivQuotient G)).symm

end Components

section Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- **The adjoint representation in orthogonal coordinates.** For a compact Lie group `G` of
dimension `d` there are linear coordinates `e` on its Lie algebra with values in `ℝᵈ` in which all
operators `Ad g` are orthogonal. -/
theorem exists_orthogonal_adjoint_coordinates {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {MG : Type*} [TopologicalSpace MG]
    (I : ModelWithCorners ℝ E MG) (G : Type*) [TopologicalSpace G] [ChartedSpace MG G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [CompactSpace G] (hd : finrank ℝ E = d) :
    ∃ e : LeftInvariantDerivation I G ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ (g : G) (X Y : LeftInvariantDerivation I G),
        inner ℝ (e (Ad (I := I) g X)) (e (Ad (I := I) g Y)) = inner ℝ (e X) (e Y)) ∧
      ∀ X Y Z : LeftInvariantDerivation I G,
        inner ℝ (e ⁅X, Y⁆) (e Z) = -inner ℝ (e Y) (e ⁅X, Z⁆) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hL : finrank ℝ (LeftInvariantDerivation I G) = d := by
    rw [← hd]
    exact (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
      (I := I) (G := G)).toLinearEquiv.finrank_eq
  have h1 := ContRepresentation.exists_isUnitary_congr_euclideanSpace
    (continuousAdjointRepresentation (I := I) (G := G))
    (contMDiff_continuousAdjointRepresentation (I := I) (G := G)).continuous
  rw [hL] at h1
  obtain ⟨e, he⟩ := h1
  have hAd : ∀ (g : G) (X Y : LeftInvariantDerivation I G),
      inner ℝ (e (Ad (I := I) g X)) (e (Ad (I := I) g Y)) = inner ℝ (e X) (e Y) := fun g X Y => by
    have := he.inner_map_map g (e X) (e Y)
    simpa [ContinuousLinearEquiv.congr_apply] using this
  refine ⟨e, hAd, ?_⟩
  let B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G) :=
    LinearMap.mk₂ ℝ (fun X Y => inner ℝ (e X) (e Y))
      (fun X X' Y => by rw [map_add, inner_add_left])
      (fun c X Y => by rw [map_smul, inner_smul_left]; rfl)
      (fun X Y Y' => by rw [map_add, inner_add_right])
      (fun c X Y => by rw [map_smul, inner_smul_right]; rfl)
  have hB : TauCeti.Representation.IsInvariantForm
      (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation B := by
    refine TauCeti.Representation.isInvariantForm_iff_isIsometry.2 fun g =>
      TauCeti.BilinForm.isIsometry_iff.2 fun X Y => ?_
    change inner ℝ (e (continuousAdjointRepresentation (I := I) (G := G) g X))
      (e (continuousAdjointRepresentation (I := I) (G := G) g Y)) = inner ℝ (e X) (e Y)
    rw [continuousAdjointRepresentation_apply, continuousAdjointRepresentation_apply, hAd]
  exact fun X Y Z => lieInvariant_of_isInvariantForm hB X Y Z

/-- Elements of the identity component of a Lie group fix the centre of the Lie algebra. -/
theorem Ad_apply_eq_self_of_mem_connectedComponentOfOne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {MG : Type*} [TopologicalSpace MG]
    (I : ModelWithCorners ℝ E MG) {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [IsTopologicalGroup G] {g : G}
    (hg : g ∈ Subgroup.connectedComponentOfOne G) {Z : LeftInvariantDerivation I G}
    (hZ : ∀ X : LeftInvariantDerivation I G, ⁅X, Z⁆ = 0) : Ad (I := I) g Z = Z := by
  rw [← TauCeti.closure_range_lieExp_eq_connectedComponentOfOne (I := I)] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨X, rfl⟩ := hx
    exact Ad_lieExp_apply_eq_self_of_lie_eq_zero (hZ X)
  | one => rw [Ad_one]; rfl
  | mul x y _ _ hx hy =>
    rw [Ad_mul]
    change Ad (I := I) x (Ad (I := I) y Z) = Z
    rw [hy, hx]
  | inv x _ hx =>
    rw [Ad_inv]
    exact (LieEquiv.symm_apply_eq _).2 hx.symm

/-- **Commuting adjoint operators near the identity.** For every `d` there is `ε > 0` with the
following property. Let `G` be a compact Lie group of dimension `d`. There is a representation `ρ`
of `G` by orthogonal operators of `ℝᵈ` (the adjoint representation) such that two elements `g` and
`h` of the identity component with `‖ρ g - 1‖ < ε` and `‖ρ h - 1‖ < ε` commute if `ρ g` and `ρ h`
commute. -/
theorem exists_forall_commute_of_commute_Ad (d : ℕ) :
    ∃ ε > 0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
      (G : Type*) [TopologicalSpace G] [ChartedSpace MG G] [Group G]
      [LieGroup I ∞ G] [CompactSpace G], finrank ℝ E = d →
        ∃ ρ : G →* (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
          (∀ g, ‖ρ g‖ ≤ 1) ∧ ∀ g ∈ connectedComponent (1 : G), ∀ h ∈ connectedComponent (1 : G),
            ‖ρ g - 1‖ < ε → ‖ρ h - 1‖ < ε → Commute (ρ g) (ρ h) → Commute g h := by
  obtain ⟨ε, hε, key⟩ := exists_forall_commuting_generators (EuclideanSpace ℝ (Fin d))
  refine ⟨ε, hε, fun {E} _ _ _ {MG} _ I G _ _ _ _ _ hd => ?_⟩
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  obtain ⟨e, hAd, hinv⟩ := exists_orthogonal_adjoint_coordinates I G hd
  let ρ : G →* (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun g => e.conjContinuousAlgEquiv
        (Ad (I := I) g).toLinearEquiv.toContinuousLinearEquiv.toContinuousLinearMap
      map_one' := by
        ext1 v
        rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
        change e (Ad (I := I) (1 : G) (e.symm v)) = v
        rw [Ad_one]
        exact e.apply_symm_apply v
      map_mul' := fun g h => by
        ext1 v
        change e (Ad (I := I) (g * h) (e.symm v)) =
          e (Ad (I := I) g (e.symm (e (Ad (I := I) h (e.symm v)))))
        rw [Ad_mul, e.symm_apply_apply]
        rfl }
  have hρ : ∀ g v, ρ g v = e (Ad (I := I) g (e.symm v)) := fun g v => rfl
  have hinner : ∀ g v w, inner ℝ (ρ g v) (ρ g w) = inner ℝ v w := fun g v w => by
    rw [hρ, hρ, hAd, e.apply_symm_apply, e.apply_symm_apply]
  have hunit : ∀ g, ρ g ∈ unitary (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := by
    intro g
    have h1 : star (ρ g) * ρ g = 1 := by
      ext1 v
      refine ext_inner_right ℝ fun w => ?_
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left, hinner]
      rfl
    exact IsUnit.mem_unitary_of_star_mul_self ((Group.isUnit g).map ρ) h1
  let β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearMap.mk₂ ℝ (fun v w => e ⁅e.symm v, e.symm w⁆)
      (fun v v' w => by rw [map_add, add_lie, map_add])
      (fun c v w => by rw [map_smul, smul_lie, map_smul])
      (fun v w w' => by rw [map_add, lie_add, map_add])
      (fun c v w => by rw [map_smul, lie_smul, map_smul])).toContinuousBilinearMap
  have hβ : ∀ v w, β v w = e ⁅e.symm v, e.symm w⁆ := fun v w => rfl
  refine ⟨ρ, fun g => norm_le_one_of_mem_unitary (hunit g),
    fun g hg h hh hgε hhε hcomm => ?_⟩
  have hauto : ∀ g v w, ρ g (β v w) = β (ρ g v) (ρ g w) := fun g v w => by
    simp only [hρ, hβ, e.symm_apply_apply, LieEquiv.map_lie]
  have hcentre : ∀ g ∈ connectedComponent (1 : G), ∀ z, β z = 0 → ρ g z = z := fun g hg z hz => by
    have h1 : ∀ X : LeftInvariantDerivation I G, ⁅X, e.symm z⁆ = 0 := fun X => by
      have h2 : β z (e X) = 0 := by rw [hz]; rfl
      rw [hβ, e.symm_apply_apply, map_eq_zero_iff e e.injective] at h2
      rw [← lie_skew, h2, neg_zero]
    rw [hρ, Ad_apply_eq_self_of_mem_connectedComponentOfOne I hg h1, e.apply_symm_apply]
  obtain ⟨x, y, hx, hy, hxy⟩ := key β
    (fun v w => by rw [hβ, hβ, ← map_neg, lie_skew])
    (fun u v w => by
      simp only [hβ, e.symm_apply_apply]
      rw [← map_add, ← leibniz_lie])
    (fun u v w => by
      have := hinv (e.symm u) (e.symm v) (e.symm w)
      rwa [e.apply_symm_apply, e.apply_symm_apply] at this)
    (ρ g) (hunit g) (ρ h) (hunit h) hgε hhε (hauto g) (hauto h) (hcentre g hg) (hcentre h hh) hcomm
  -- `ρ (exp X) = exp (β (e X))`
  have hexp : ∀ X : LeftInvariantDerivation I G, ρ (lieExp X) = NormedSpace.exp (β (e X)) := by
    intro X
    have h1 := X.Ad_lieExp
    dsimp only at h1
    have h2 := congrArg e.conjContinuousAlgEquiv h1
    rw [NormedSpace.map_exp e.conjContinuousAlgEquiv e.conjContinuousAlgEquiv.continuous] at h2
    refine h2.trans (congrArg _ ?_)
    ext1 v
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, hβ, e.symm_apply_apply]
    rfl
  -- hence `g = u exp X` with `u` in the centre of the identity component
  have hfac : ∀ g ∈ connectedComponent (1 : G), ∀ x, NormedSpace.exp (β x) = ρ g →
      ∃ u ∈ Subgroup.centralizer (Subgroup.connectedComponentOfOne G : Set G),
        u ∈ connectedComponent (1 : G) ∧ g = u * lieExp (I := I) (e.symm x) := by
    intro g hg x hx
    have hE : lieExp (I := I) (e.symm x) ∈ Subgroup.connectedComponentOfOne G :=
      TauCeti.lieExp_mem_connectedComponent_one _
    refine ⟨g * (lieExp (I := I) (e.symm x))⁻¹, ?_,
      (Subgroup.connectedComponentOfOne G).mul_mem hg (Subgroup.inv_mem _ hE), by group⟩
    have h1 : ρ (g * (lieExp (I := I) (e.symm x))⁻¹) = 1 := by
      have h2 : ρ g = ρ (lieExp (I := I) (e.symm x)) := by
        rw [hexp, e.apply_symm_apply, hx]
      rw [map_mul, h2, ← map_mul, mul_inv_cancel, map_one]
    refine (mem_centralizer_iff_forall_Ad_apply_eq_self (I := I)
      Subgroup.isClosed_connectedComponentOfOne isPreconnected_connectedComponent _).2
      fun X _ => ?_
    have h3 : ρ (g * (lieExp (I := I) (e.symm x))⁻¹) (e X) = e X := by rw [h1]; rfl
    rw [hρ, e.symm_apply_apply] at h3
    exact e.injective h3
  obtain ⟨u, hu, hu0, rfl⟩ := hfac g hg x hx
  obtain ⟨v, hv, hv0, rfl⟩ := hfac h hh y hy
  have hX : lieExp (I := I) (e.symm x) ∈ connectedComponent (1 : G) :=
    TauCeti.lieExp_mem_connectedComponent_one _
  have hY : lieExp (I := I) (e.symm y) ∈ connectedComponent (1 : G) :=
    TauCeti.lieExp_mem_connectedComponent_one _
  have hlie : ⁅e.symm x, e.symm y⁆ = 0 := by
    rwa [hβ, map_eq_zero_iff e e.injective] at hxy
  have hu' : ∀ z ∈ connectedComponent (1 : G), Commute u z := fun z hz =>
    (Subgroup.mem_centralizer_iff.1 hu z hz).symm
  have hv' : ∀ z ∈ connectedComponent (1 : G), Commute v z := fun z hz =>
    (Subgroup.mem_centralizer_iff.1 hv z hz).symm
  exact ((hu' v hv0).mul_right (hu' _ hY)).mul_left
    ((hv' _ hX).symm.mul_right (commute_lieExp_of_lie_eq_zero hlie))

/-- **Jordan's theorem for compact Lie groups, uniformly in the dimension and the number of
components.** For every `d` there is a number `m` such that every compact Lie group `G` of dimension
`d` has a Jordan family with bound `c m`, where `c` is the number of components of `G`: every finite
subgroup `H` of `G` has an abelian normal subgroup `A H` of index less than `c m`, and the subgroups
`A H` are compatible with inclusions and with conjugation. -/
theorem exists_forall_isJordanFamily_lieGroup (d : ℕ) :
    ∃ m : ℕ, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
      (G : Type*) [TopologicalSpace G] [ChartedSpace MG G] [Group G]
      [LieGroup I ∞ G] [CompactSpace G], finrank ℝ E = d →
        ∃ A : Subgroup G → Subgroup G,
          IsJordanFamily A (Nat.card (ConnectedComponents G) * m) := by
  obtain ⟨ε, hε, h⟩ := exists_forall_commute_of_commute_Ad d
  have : ProperSpace (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    FiniteDimensional.proper ℝ _
  obtain ⟨m, hm⟩ := exists_forall_isJordanFamily
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (ε := min ε (1 / 8))
    (lt_min hε (by norm_num)) (min_le_right _ _)
  refine ⟨m, fun {E} _ _ _ {MG} _ I G _ _ _ _ _ hd => ?_⟩
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨ρ, hρ, hc⟩ := h I G hd
  have hopen : IsOpen (Subgroup.connectedComponentOfOne G : Set G) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    refine Filter.mem_of_superset (TauCeti.range_lieExp_mem_nhds_one (I := I) (G := G)) ?_
    rintro _ ⟨X, rfl⟩
    exact TauCeti.lieExp_mem_connectedComponent_one X
  have : (Subgroup.connectedComponentOfOne G).FiniteIndex :=
    by
    have := Subgroup.quotient_finite_of_isOpen _ hopen
    exact Subgroup.finiteIndex_of_finite_quotient
  refine ⟨_, (index_connectedComponentOfOne G) ▸ hm ρ hρ (Subgroup.connectedComponentOfOne G)
    fun g hg k hk hgε hkε => hc g hg k hk (hgε.trans_le (min_le_left _ _))
      (hkε.trans_le (min_le_left _ _))⟩

end Lie

end TopComb

module

public import TopComb.TransformationGroups.VectorBundleSum.FiniteType
public import TopComb.TransformationGroups.VectorBundleSum.NumerableInnerProduct

/-!
# Inverse bundles

A `G`-vector bundle `F` over `X` is inverse to the `G`-vector bundle `E` if `E ⊕ F` is isomorphic
to a trivial bundle `X × V`, `V` a finite-dimensional representation of `G` (T. tom Dieck,
*Transformation Groups*, p. 69).

* `hasInverse_iff_exists_representationMap`: for a compact group `G`, the bundle `E` has an inverse
  bundle if and only if there is a fibrewise injective equivariant map from `E` to a representation
  of `G`; the inverse bundle is the orthogonal complement of `E` in `X × V`.
* `IsNumerableFiniteType.hasInverse`: bundles which are numerable of finite type have an inverse
  bundle, one half of Proposition I.(9.7) of the book.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Function
open Bundle (TotalSpace)
open TopComb.TwistedProduct (HasLocalSection)

namespace TopComb

universe u v w t

/-! ### The space of a representation in a given universe -/

section LiftedRepresentation

variable {𝕜 : Type*} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {π : ContRepresentation 𝕜 G W}

/-- The space `W` of a continuous representation `π`, with the action of `G` given by `π`, as a
type in the universe `Type (max v _)`. -/
def LiftedRepresentation (_hπ : Continuous π) : Type _ :=
  ULift.{v} W

variable (hπ : Continuous π)

instance : NormedAddCommGroup (LiftedRepresentation.{v} hπ) :=
  inferInstanceAs (NormedAddCommGroup (ULift W))
instance : NormedSpace 𝕜 (LiftedRepresentation.{v} hπ) := inferInstanceAs (NormedSpace 𝕜 (ULift W))

/-- The identification of `LiftedRepresentation hπ` with `W`. -/
def LiftedRepresentation.equiv : LiftedRepresentation.{v} hπ ≃L[𝕜] W :=
  ContinuousLinearEquiv.ulift

instance [FiniteDimensional 𝕜 W] : FiniteDimensional 𝕜 (LiftedRepresentation.{v} hπ) :=
  .of_injective (LiftedRepresentation.equiv.{v} hπ).toLinearEquiv.toLinearMap
    (LiftedRepresentation.equiv.{v} hπ).injective

instance : DistribMulAction G (LiftedRepresentation.{v} hπ) where
  smul g x := (LiftedRepresentation.equiv hπ).symm (π g (LiftedRepresentation.equiv hπ x))
  one_smul x := (LiftedRepresentation.equiv hπ).injective <| by
    change π 1 (LiftedRepresentation.equiv hπ x) = _
    rw [map_one]
    rfl
  mul_smul g h x := (LiftedRepresentation.equiv hπ).injective <| by
    change π (g * h) (LiftedRepresentation.equiv hπ x) =
      π g (π h (LiftedRepresentation.equiv hπ x))
    rw [map_mul]
    rfl
  smul_zero g := (LiftedRepresentation.equiv hπ).injective (map_zero (π g))
  smul_add g x y := (LiftedRepresentation.equiv hπ).injective (map_add (π g) _ _)

theorem LiftedRepresentation.equiv_smul (g : G) (x : LiftedRepresentation.{v} hπ) :
    equiv hπ (g • x) = π g (equiv hπ x) :=
  rfl

instance : SMulCommClass G 𝕜 (LiftedRepresentation.{v} hπ) :=
  ⟨fun g a _ => (LiftedRepresentation.equiv hπ).injective (map_smul (π g) a _)⟩

instance : ContinuousSMul G (LiftedRepresentation.{v} hπ) :=
  ⟨(LiftedRepresentation.equiv hπ).symm.continuous.comp
    ((hπ.comp continuous_fst).clm_apply
      ((LiftedRepresentation.equiv hπ).continuous.comp continuous_snd))⟩

end LiftedRepresentation

namespace EquivariantVectorBundle

section Trivial

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G : Type t} [Group G]
  [TopologicalSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {V : Type v} [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V] [DistribMulAction G V]
  [SMulCommClass G 𝕜 V] [ContinuousSMul G V]

/-- The map `X × V → W`, `(x, v) ↦ L v`, for an equivariant linear map `L : V → W`. -/
def trivialRepresentationMap {W : Type*} [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] {ρ : ContRepresentation 𝕜 G W} (L : V →L[𝕜] W)
    (hL : ∀ (g : G) v, L (g • v) = ρ g (L v)) : (trivial 𝕜 G X V).RepresentationMap ρ where
  toFun e := L (trivialHomeomorph 𝕜 X V e).2
  continuous_toFun := L.continuous.comp
    (continuous_snd.comp (trivialHomeomorph 𝕜 X V).continuous)
  isLinearMap _ := (L : V →ₗ[𝕜] W).isLinear
  map_smul g _ := hL g _

/-- The morphism `E → X × V` defined by an equivariant map `T : E → V` which is linear on the
fibres. -/
def toTrivial {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} (T : E.Total → V)
    (hT : Continuous T) (h : ∀ x, IsLinearMap 𝕜 fun v : E.Fiber x => T ⟨x, v⟩)
    (hG : ∀ (g : G) e, T (g • e) = g • T e) : E ⟶ trivial 𝕜 G X V :=
  homMk (fun e => (trivialHomeomorph 𝕜 X V).symm (e.proj, T e))
    ((trivialHomeomorph 𝕜 X V).symm.continuous.comp (E.continuous_proj.prodMk hT))
    (fun x => ⟨(h x).mk' _, fun _ => rfl⟩)
    fun g e => (trivialHomeomorph 𝕜 X V).injective (Prod.ext (E.proj_smul g e) (hG g e))

theorem fiberMap_toTrivial {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} (T : E.Total → V)
    (hT : Continuous T) (h : ∀ x, IsLinearMap 𝕜 fun v : E.Fiber x => T ⟨x, v⟩)
    (hG : ∀ (g : G) e, T (g • e) = g • T e) (x : X) (v : E.Fiber x) :
    fiberMap (toTrivial T hT h hG) x v = T ⟨x, v⟩ :=
  TotalSpace.mk_injective (F := Unit) (E := (trivial 𝕜 G X V).Fiber) x
    (total_homMk (E := E) (F := trivial 𝕜 G X V) _ _ _ _ ⟨x, v⟩)

/-- **Inverse bundles**: the `G`-vector bundle `F` over `X` is inverse to `E` if the Whitney sum
`E ⊕ F` is isomorphic to a trivial bundle `X × V`, where `V` is a finite-dimensional representation
of `G` (tom Dieck, *Transformation Groups*, p. 69). -/
def IsInverse (E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) : Prop :=
  ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module 𝕜 V) (_ : TopologicalSpace V)
    (_ : IsTopologicalAddGroup V) (_ : ContinuousSMul 𝕜 V) (_ : T2Space V)
    (_ : FiniteDimensional 𝕜 V) (_ : DistribMulAction G V) (_ : SMulCommClass G 𝕜 V)
    (_ : ContinuousSMul G V), Nonempty (E.whitneySum F ≅ trivial 𝕜 G X V)

/-- The relation of being inverse bundles is symmetric. -/
theorem IsInverse.symm {E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} (h : E.IsInverse F) :
    F.IsInverse E := by
  obtain ⟨V, _, _, _, _, _, _, _, _, _, _, ⟨i⟩⟩ := h
  exact ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨whitneySumComm F E ≪≫ i⟩⟩

end Trivial

variable {G : Type t} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

section Complement

variable {𝕜 : Type} [RCLike 𝕜] {E : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G X} {W : Type}
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
  {π : ContRepresentation 𝕜 G W}

/-- The morphism `E → X × W` defined by a map from `E` to the representation `W`. -/
def RepresentationMap.toTrivial (T : E.RepresentationMap π) (hπ : Continuous π) :
    E ⟶ trivial 𝕜 G X (LiftedRepresentation.{v} hπ) :=
  EquivariantVectorBundle.toTrivial (fun e => (LiftedRepresentation.equiv hπ).symm (T.toFun e))
    ((LiftedRepresentation.equiv hπ).symm.continuous.comp T.continuous_toFun)
    (fun x => ((LiftedRepresentation.equiv hπ).symm.toLinearEquiv.toLinearMap ∘ₗ T.app x).isLinear)
    fun g e => (LiftedRepresentation.equiv hπ).injective (T.map_smul g e)

theorem RepresentationMap.fiberMap_toTrivial (T : E.RepresentationMap π) (hπ : Continuous π) (x : X)
    (v : E.Fiber x) :
    fiberMap (T.toTrivial hπ) x v = (LiftedRepresentation.equiv hπ).symm (T.app x v) :=
  EquivariantVectorBundle.fiberMap_toTrivial ..

theorem RepresentationMap.IsFibrewiseInjective.injective_fiberMap_toTrivial
    {T : E.RepresentationMap π} (hT : T.IsFibrewiseInjective) (hπ : Continuous π) (x : X) :
    Function.Injective (fiberMap (T.toTrivial hπ) x) := fun v v' h => by
  rw [T.fiberMap_toTrivial, T.fiberMap_toTrivial] at h
  exact hT x ((LiftedRepresentation.equiv hπ).symm.injective h)

/-- The projection of the trivial bundle `X × W` to the representation `W`. -/
def trivialProjection (hπ : Continuous π) :
    (trivial 𝕜 G X (LiftedRepresentation.{v} hπ)).RepresentationMap π :=
  trivialRepresentationMap (LiftedRepresentation.equiv hπ : LiftedRepresentation.{v} hπ →L[𝕜] W)
    fun _ _ => rfl

theorem isFibrewiseInjective_trivialProjection (hπ : Continuous π) :
    (trivialProjection.{u, v} (X := X) hπ).IsFibrewiseInjective := fun _ =>
  (LiftedRepresentation.equiv.{v} hπ).injective

/-- The invariant inner product of the trivial bundle `X × W` of a unitary representation. -/
def trivialInnerProduct (hπ : Continuous π) (hu : ContRepresentation.IsUnitary π) :
    (trivial 𝕜 G X (LiftedRepresentation.{v} hπ)).InvariantInnerProduct :=
  (isFibrewiseInjective_trivialProjection hπ).invariantInnerProduct hu

theorem trivialInnerProduct_inner (hπ : Continuous π) (hu : ContRepresentation.IsUnitary π) (x : X)
    (v w : LiftedRepresentation.{v} hπ) :
    (trivialInnerProduct (X := X) hπ hu).inner (x := x) v w =
      inner 𝕜 (LiftedRepresentation.equiv hπ v) (LiftedRepresentation.equiv hπ w) :=
  finsum_unique _

/-- **The complement of a bundle in a trivial bundle**: if `T : E → W` is a fibrewise injective map
to a unitary representation of `G`, then the orthogonal complement of `E` in `X × W` is an inverse
bundle of `E`. -/
theorem RepresentationMap.IsFibrewiseInjective.isInverse {T : E.RepresentationMap π}
    (hT : T.IsFibrewiseInjective) (hπ : Continuous π) (hu : ContRepresentation.IsUnitary π) :
    E.IsInverse ((trivialInnerProduct hπ hu).orthogonalComplement (T.toTrivial hπ)
      (hT.injective_fiberMap_toTrivial hπ)) :=
  ⟨LiftedRepresentation.{v} hπ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(trivialInnerProduct hπ hu).complementIso _ _⟩⟩

end Complement

section Compact

variable [IsTopologicalGroup G] [CompactSpace G]

/-- A bundle with an inverse bundle has a fibrewise injective map to a unitary representation. -/
theorem IsInverse.exists_representationMap {𝕜 : Type w} [RCLike 𝕜]
    {E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} (h : E.IsInverse F) :
    ∃ (n : ℕ) (π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n)))
      (T : E.RepresentationMap π), Continuous π ∧ ContRepresentation.IsUnitary π ∧
        T.IsFibrewiseInjective := by
  obtain ⟨V, _, _, _, _, _, _, _, _, _, _, ⟨i⟩⟩ := h
  obtain ⟨n, π, e, hπ, hu, he⟩ := exists_unitary_model (DistribMulAction.toModuleEnd 𝕜 V)
    fun ℓ v => ℓ.continuous_of_finiteDimensional.comp
      (continuous_id.smul continuous_const : Continuous fun g : G => g • v)
  let L : V →L[𝕜] EuclideanSpace 𝕜 (Fin n) := LinearMap.toContinuousLinearMap e.toLinearMap
  have hL : ∀ (g : G) v, L (g • v) = π g (L v) := he
  let j : E ⟶ trivial 𝕜 G X V := E.whitneySumInl F ≫ i.hom
  have hj : ∀ x, Function.Injective (fiberMap j x) := fun x v v' hvv => by
    rw [fiberMap_comp, fiberMap_comp] at hvv
    have h1 := (bijective_fiberMap_iff.2 (linearEquivAt_iso i x)).injective hvv
    rw [fiberMap_whitneySumInl, fiberMap_whitneySumInl] at h1
    exact congrArg Prod.fst h1
  refine ⟨n, π, (trivialRepresentationMap (X := X) L hL).compMap (total j) (continuous_total j)
    (f := id) (fun x => (Hom.toHom j).linearAt x) (total_smul j), hπ, hu, fun x v v' hvv => ?_⟩
  exact hj x (e.injective hvv)

/-- **Inverse bundles and maps to representations**: for a compact group `G`, a `G`-vector bundle
`E` has an inverse bundle if and only if there is a fibrewise injective equivariant map from `E` to
a unitary representation of `G`. -/
theorem exists_isInverse_iff_exists_representationMap {𝕜 : Type} [RCLike 𝕜]
    {E : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G X} :
    (∃ F, E.IsInverse F) ↔ ∃ (n : ℕ) (π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n)))
      (T : E.RepresentationMap π), Continuous π ∧ ContRepresentation.IsUnitary π ∧
        T.IsFibrewiseInjective := by
  constructor
  · rintro ⟨F, hF⟩
    exact hF.exists_representationMap
  · rintro ⟨n, π, T, hπ, hu, hT⟩
    exact ⟨_, hT.isInverse hπ hu⟩

variable [T2Space G]

/-- A bundle which is numerable of finite type has a fibrewise injective map to a unitary
representation of `G`. Here `G` is a compact group such that the maps `G → G/H`, `H` a closed
subgroup, have local sections; compact Lie groups have this property. -/
theorem IsNumerableFiniteType.exists_representationMap {𝕜 : Type w} [RCLike 𝕜]
    {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} (hE : E.IsNumerableFiniteType)
    (hG : ∀ H : Subgroup G, IsClosed (H : Set G) → HasLocalSection H) :
    ∃ (n : ℕ) (π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n)))
      (T : E.RepresentationMap π), Continuous π ∧ ContRepresentation.IsUnitary π ∧
        T.IsFibrewiseInjective := by
  obtain ⟨k, U, s, hU, hs, hinv, ht⟩ := hE
  obtain ⟨n, ρ, T, hρ, -, -, hinj⟩ :=
    exists_representationMaps_of_partition hG s hU hs hinv ht
  obtain ⟨m, π, e, hπ, hu, he⟩ := exists_unitary_model
    (RepresentationMap.piRep ρ).toRepresentation fun ℓ v =>
      ℓ.continuous_of_finiteDimensional.comp (continuous_pi fun j =>
        (hρ j).clm_apply continuous_const)
  refine ⟨m, π, (RepresentationMap.pi T).postcomp
    (LinearMap.toContinuousLinearMap e.toLinearMap) he, hπ, hu,
    RepresentationMap.IsFibrewiseInjective.postcomp (fun x v v' h => ?_) _ e.injective⟩
  refine sub_eq_zero.1 (hinj x _ fun j => ?_)
  rw [map_sub, sub_eq_zero]
  exact congrFun h j

/-- **Proposition I.(9.7)** of tom Dieck, *Transformation Groups*, one half: a bundle which is
numerable of finite type has an inverse bundle. Here `G` is a compact group such that the maps
`G → G/H`, `H` a closed subgroup, have local sections; compact Lie groups have this property. -/
theorem IsNumerableFiniteType.exists_isInverse {𝕜 : Type} [RCLike 𝕜]
    {E : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G X} (hE : E.IsNumerableFiniteType)
    (hG : ∀ H : Subgroup G, IsClosed (H : Set G) → HasLocalSection H) :
    ∃ F, E.IsInverse F :=
  exists_isInverse_iff_exists_representationMap.2 (hE.exists_representationMap hG)

end Compact

end EquivariantVectorBundle

end TopComb

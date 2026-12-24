module

public import TopComb.BurnsideRingLie.KTheoryLocalization.RepresentationBundles
public import TopComb.TransformationGroups.VectorBundle.Slices
public import TopComb.TransformationGroups.VectorBundleSum.InverseBundle
public import TopComb.TransformationGroups.SmoothBundles.PrincipalFrameBundle

/-!
# The fibres of an equivariant vector bundle

Let `E` be a complex `G`-vector bundle over a `G`-space `X`. The fibres of `E` and the maps
`E_x → E_{gx}` given by the elements of `G` form a functor from the action groupoid of `X` to the
category of finite-dimensional vector spaces (`EquivariantVectorBundle.fibreFamily`). For the bundle
`X × V` of a representation `V` this is the constant family (`fibreFamilyTrivial`), and a family of
linear maps `V → W` which is equivariant defines a continuous map `X × V → X × W` if and only if
the matrices of the linear maps are continuous functions on `X`
(`EquivariantVectorBundle.regular_iff_continuous`).

If `G` is a compact Lie group and `X` is a compact Hausdorff space, then every `G`-vector bundle
over `X` is a retract of a bundle `X × V`
(`EquivariantVectorBundle.exists_retract_of_compactLie`; G. Segal, *Equivariant K-theory*, Publ.
Math. IHES 34 (1968), Proposition 2.4; T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
Proposition I.(9.7)).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set Topology
open Bundle (TotalSpace)
open scoped Classical Manifold ContDiff

namespace TopComb

open BurnsideRing LinearBundle

universe u t

namespace EquivariantVectorBundle

/-! ### The projections of a Whitney sum -/

section Projections

universe v w

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G : Type t} [Group G]
  [TopologicalSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)

/-- The projection `E ⊕ F → E`, as a morphism. -/
def whitneySumFst : E.whitneySum F ⟶ E :=
  homMk (E.sumFst F) (E.continuous_sumFst F) (fun _ => ⟨LinearMap.fst 𝕜 _ _, fun _ => rfl⟩)
    (E.sumFst_smul F)

/-- The projection `E ⊕ F → F`, as a morphism. -/
def whitneySumSnd : E.whitneySum F ⟶ F :=
  homMk (E.sumSnd F) (E.continuous_sumSnd F) (fun _ => ⟨LinearMap.snd 𝕜 _ _, fun _ => rfl⟩)
    (E.sumSnd_smul F)

theorem fiberMap_whitneySumFst (x : X) (p : E.Fiber x × F.Fiber x) :
    fiberMap (E.whitneySumFst F) x p = p.1 :=
  TotalSpace.mk_injective (F := Unit) x
    (total_homMk (E := E.whitneySum F) (F := E) _ _ _ _ ⟨x, p⟩)

theorem fiberMap_whitneySumSnd (x : X) (p : E.Fiber x × F.Fiber x) :
    fiberMap (E.whitneySumSnd F) x p = p.2 :=
  TotalSpace.mk_injective (F := Unit) x
    (total_homMk (E := E.whitneySum F) (F := F) _ _ _ _ ⟨x, p⟩)

end Projections

/-! ### The family of the fibres -/

section Family

variable {G : Type t} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X]

/-- The linear map `E_x → E_y` given by an arrow `x → y` of the action groupoid, that is, by an
element `g ∈ G` with `g x = y`. -/
def fibreTransport (E : EquivariantVectorBundle.{u, 0, 0, t} ℂ G X) {x y : ActionCategory G X}
    (a : x ⟶ y) : E.Fiber x.back →ₗ[ℂ] E.Fiber y.back :=
  (E.linearEquivAt_smul_of_eq (g := (a.hom : G)) a.map_val).linearAt.choose

theorem mk_fibreTransport (E : EquivariantVectorBundle.{u, 0, 0, t} ℂ G X)
    {x y : ActionCategory G X} (a : x ⟶ y) (v : E.Fiber x.back) :
    (⟨y.back, E.fibreTransport a v⟩ : E.Total) = (a.hom : G) • (⟨x.back, v⟩ : E.Total) :=
  ((E.linearEquivAt_smul_of_eq (g := (a.hom : G)) a.map_val).linearAt.choose_spec v).symm

/-- **The family of the fibres** of an equivariant vector bundle, as a functor on the action
groupoid of the base. -/
def fibreFamily : EquivariantVectorBundle.{u, 0, 0, t} ℂ G X ⥤ DiscreteBundle ℂ G X where
  obj E :=
    { obj := fun x => FGModuleCat.of ℂ (E.Fiber x.back)
      map := fun a => FGModuleCat.ofHom (E.fibreTransport a)
      map_id := fun x => by
        ext v
        refine TotalSpace.mk_injective (F := Unit) x.back ?_
        exact (E.mk_fibreTransport (𝟙 x) v).trans (one_smul G _)
      map_comp := fun {x y z} a b => by
        ext v
        refine TotalSpace.mk_injective (F := Unit) z.back ?_
        refine (E.mk_fibreTransport (a ≫ b) v).trans ?_
        refine Eq.trans ?_ (E.mk_fibreTransport b (E.fibreTransport a v)).symm
        rw [E.mk_fibreTransport a v]
        exact mul_smul (b.hom : G) (a.hom : G) _ }
  map {E F} f :=
    { app := fun x => FGModuleCat.ofHom (fiberMap f x.back)
      naturality := fun x y a => by
        ext v
        refine TotalSpace.mk_injective (F := Unit) y.back ?_
        refine Eq.trans ?_ (F.mk_fibreTransport a (fiberMap f x.back v)).symm
        refine (congrArg (total f) (E.mk_fibreTransport a v)).trans ?_
        exact total_smul f _ _ }
  map_id E := by
    ext x v
    exact fiberMap_id x.back v
  map_comp f g := by
    ext x v
    exact fiberMap_comp f g x.back v

instance : (fibreFamily (G := G) (X := X)).Faithful where
  map_injective {E F f g} h := hom_ext_fiberMap fun x v => by
    have h1 := congrArg (fun a => a.app (ActionCategory.objEquiv G X x)) h
    exact congrArg (fun a => a.hom.hom v) h1

/-- **Morphisms from families of linear maps**: an equivariant family of linear maps `E_x → F_x`
which is continuous on the total space is a morphism of equivariant vector bundles. -/
def ofFamilyHom {E F : EquivariantVectorBundle.{u, 0, 0, t} ℂ G X}
    (φ : fibreFamily.obj E ⟶ fibreFamily.obj F)
    (h : Continuous fun e : E.Total => (⟨e.proj,
      ((φ.app (ActionCategory.objEquiv G X e.proj)).hom.hom : E.Fiber e.proj →ₗ[ℂ] F.Fiber e.proj)
        e.2⟩ : F.Total)) : E ⟶ F :=
  homMk _ h (fun x => ⟨(φ.app (ActionCategory.objEquiv G X x)).hom.hom, fun _ => rfl⟩) fun g e => by
    obtain ⟨x, v⟩ := e
    let a : ActionCategory.objEquiv G X x ⟶ ActionCategory.objEquiv G X (g • x) :=
      Functor.Elements.homMk g rfl
    have h1 := congrArg (fun f => f.hom.hom v) (φ.naturality a)
    let S : E.Total → F.Total := fun e => ⟨e.proj,
      ((φ.app (ActionCategory.objEquiv G X e.proj)).hom.hom : E.Fiber e.proj →ₗ[ℂ] F.Fiber e.proj)
        e.2⟩
    change S (g • ⟨x, v⟩) = g • S ⟨x, v⟩
    refine (congrArg S (E.mk_fibreTransport a v)).symm.trans ?_
    refine Eq.trans ?_ (F.mk_fibreTransport a _)
    exact congrArg (TotalSpace.mk (F := Unit) (g • x)) h1

theorem fibreFamily_map_ofFamilyHom {E F : EquivariantVectorBundle.{u, 0, 0, t} ℂ G X}
    (φ : fibreFamily.obj E ⟶ fibreFamily.obj F) (h) : fibreFamily.map (ofFamilyHom φ h) = φ := by
  ext x v
  refine TotalSpace.mk_injective (F := Unit) x.back ?_
  refine (total_mk (ofFamilyHom φ h) x.back v).symm.trans ?_
  exact total_homMk (E := E) (F := F) _ _ _ _ _

end Family

/-! ### Product bundles -/

section Trivial

variable {G : Type t} [Group G] [TopologicalSpace G]

section Rep

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V]

variable (G) in
/-- The representation of `G` on a space `V` with a linear action of `G`. -/
abbrev actionRep : FDRep ℂ G :=
  FDRep.of (DistribMulAction.toModuleEnd ℂ V : G →* (V →ₗ[ℂ] V))

theorem isContinuous_actionRep [ContinuousSMul G V] : FDRep.isContinuous ℂ G (actionRep G V) :=
  FDRep.isContinuous_iff.2 fun f v =>
    (LinearMap.continuous_of_finiteDimensional (show V →ₗ[ℂ] ℂ from f)).comp
      (continuous_id.smul continuous_const : Continuous fun g : G => g • (show V from v))

end Rep

variable {X : Type u} [TopologicalSpace X] [MulAction G X]
  (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]
  (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [DistribMulAction G W] [SMulCommClass G ℂ W] [ContinuousSMul G W]

variable (G X) in
/-- The family of the fibres of the product bundle `X × V` is the constant family `V`. -/
def fibreFamilyTrivial [ContinuousSMul G X] :
    fibreFamily.obj (trivial ℂ G X V) ≅ (fromPointBundle ℂ G X).obj (actionRep G V) :=
  NatIso.ofComponents (fun _ => Iso.refl (FGModuleCat.of ℂ V)) fun {x y} a => by
    ext v
    exact congrArg (fun e => (trivialHomeomorph ℂ X V (G := G) e).2)
      (mk_fibreTransport (trivial ℂ G X V) a v)

variable {V W}

omit [TopologicalSpace G] [ContinuousSMul G V] [ContinuousSMul G W] in
/-- **Continuity of families of linear maps**: the matrices of an equivariant family of linear maps
`V → W` are continuous on `X` if and only if the family is a continuous map `X × V → W`. -/
theorem regular_iff_continuous (φ : (fromPointBundle ℂ G X).obj (actionRep G V) ⟶
    (fromPointBundle ℂ G X).obj (actionRep G W)) :
    Regular φ ↔ Continuous fun p : X × V =>
      ((φ.app (ActionCategory.objEquiv G X p.1)).hom.hom p.2 : W) := by
  let A : X → V →L[ℂ] W := fun x =>
    LinearMap.toContinuousLinearMap (φ.app (ActionCategory.objEquiv G X x)).hom.hom
  have h1 : (Continuous fun p : X × V =>
      ((φ.app (ActionCategory.objEquiv G X p.1)).hom.hom p.2 : W)) ↔ Continuous A := by
    constructor
    · intro h
      exact continuous_clm_apply.2 fun v => h.comp (continuous_id.prodMk continuous_const)
    · intro h
      exact (h.comp continuous_fst).clm_apply continuous_snd
  rw [h1]
  constructor
  · intro h
    refine continuous_clm_apply.2 fun v => ?_
    let b := Module.finBasis ℂ W
    have h2 : ∀ x, A x v = ∑ i, b.repr (A x v) i • b i := fun x => (b.sum_repr _).symm
    have h3 : Continuous fun x => ∑ i, b.repr (A x v) i • b i := by
      refine continuous_finsetSum _ fun i _ => Continuous.smul ?_ continuous_const
      exact h
        { toFun := fun f => b.coord i ((f.hom.hom : V →ₗ[ℂ] W) v)
          map_add' := fun f g => (b.coord i).map_add _ _
          map_smul' := fun c f => (b.coord i).map_smul c _ }
    exact h3.congr fun x => (h2 x).symm
  · intro h l
    let L : (V →L[ℂ] W) →ₗ[ℂ] ℂ :=
      { toFun := fun f => l (FGModuleCat.ofHom f.toLinearMap)
        map_add' := fun f g => l.map_add (FGModuleCat.ofHom f.toLinearMap)
          (FGModuleCat.ofHom g.toLinearMap)
        map_smul' := fun c f => l.map_smul c (FGModuleCat.ofHom f.toLinearMap) }
    exact L.continuous_of_finiteDimensional.comp h

/-- A family of linear maps between product bundles is a morphism of equivariant vector bundles if
and only if its matrices are continuous. -/
theorem regular_iff_exists_map [ContinuousSMul G X]
    (φ : fibreFamily.obj (trivial ℂ G X V) ⟶ fibreFamily.obj (trivial ℂ G X W)) :
    Regular ((fibreFamilyTrivial G X V).inv ≫ φ ≫ (fibreFamilyTrivial G X W).hom) ↔
      ∃ f : trivial ℂ G X V ⟶ trivial ℂ G X W, fibreFamily.map f = φ := by
  rw [regular_iff_continuous]
  constructor
  · intro h
    refine ⟨ofFamilyHom φ ?_, fibreFamily_map_ofFamilyHom φ _⟩
    rw [(trivialHomeomorph ℂ X W (G := G)).isInducing.continuous_iff]
    exact (trivial ℂ G X V).continuous_proj.prodMk
      (h.comp (trivialHomeomorph ℂ X V (G := G)).continuous)
  · rintro ⟨f, rfl⟩
    exact continuous_snd.comp ((trivialHomeomorph ℂ X W (G := G)).continuous.comp
      ((continuous_total f).comp (trivialHomeomorph ℂ X V (G := G)).symm.continuous))

end Trivial

/-! ### Retracts of product bundles -/

section Retract

variable {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- An equivariant vector bundle with a fibrewise injective map to a unitary representation is a
retract of a product bundle. -/
theorem RepresentationMap.IsFibrewiseInjective.exists_retract
    {E : EquivariantVectorBundle.{u, 0, 0, t} ℂ G X} {n : ℕ}
    {π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin n))} {T : E.RepresentationMap π}
    (hT : T.IsFibrewiseInjective) (hπ : Continuous π) (hu : ContRepresentation.IsUnitary π) :
    ∃ (i : E ⟶ trivial ℂ G X (LiftedRepresentation.{0} hπ))
      (r : trivial ℂ G X (LiftedRepresentation.{0} hπ) ⟶ E), i ≫ r = 𝟙 E := by
  let F := (trivialInnerProduct (X := X) hπ hu).orthogonalComplement (T.toTrivial hπ)
    (hT.injective_fiberMap_toTrivial hπ)
  let e : E.whitneySum F ≅ trivial ℂ G X (LiftedRepresentation.{0} hπ) :=
    (trivialInnerProduct hπ hu).complementIso _ _
  refine ⟨E.whitneySumInl F ≫ e.hom, e.inv ≫ E.whitneySumFst F, ?_⟩
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  refine hom_ext_fiberMap fun x v => ?_
  rw [fiberMap_comp, fiberMap_whitneySumInl, fiberMap_whitneySumFst, fiberMap_id]

/-- **Equivariant vector bundles are retracts of product bundles** (G. Segal, *Equivariant
K-theory*, Proposition 2.4; compare tom Dieck, *Transformation Groups*, Proposition I.(9.7)): for a
compact Lie group `G`, every complex `G`-vector bundle over a compact Hausdorff `G`-space `X` is a
retract of `X × V` for a finite-dimensional continuous representation `V` of `G`. -/
theorem exists_retract_of_compactLie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [CompactSpace X] [T2Space X] (E : EquivariantVectorBundle.{u, 0, 0, t} ℂ G X) :
    ∃ (n : ℕ) (π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin n))) (hπ : Continuous π)
      (i : E ⟶ trivial ℂ G X (LiftedRepresentation.{0} hπ))
      (r : trivial ℂ G X (LiftedRepresentation.{0} hπ) ⟶ E), i ≫ r = 𝟙 E := by
  have : T2Space G := hG.1
  have h1 : E.IsLocallyTrivial := by
    obtain ⟨_, d, cs, hL⟩ := id hG
    let _ := cs
    have : LieGroup (𝓡 d) ∞ G := hL
    exact E.isLocallyTrivial_of_lieGroup (𝓡 d)
  obtain ⟨n, π, T, hπ, hu, hT⟩ := h1.isNumerableFiniteType.exists_representationMap
    (hasLocalSection_of_isFiniteDimRealLieGroup hG)
  exact ⟨n, π, hπ, hT.exists_retract hπ hu⟩

end Retract

end EquivariantVectorBundle

end TopComb

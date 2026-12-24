module

public import TopComb.BurnsideRingLie.KTheoryLocalization.VectorBundleEquivalence
public import TopComb.BurnsideRingLie.KTheoryLocalization.EquivariantK
public import TopComb.TransformationGroups.BundleGrothendieckGroup.FreeAction

/-!
# The group `K_G(X)` of equivariant vector bundles

Let `G` be a compact Lie group and `X` a compact Hausdorff `G`-space. The Grothendieck group
`KGroup ℂ G X` of the complex `G`-vector bundles over `X` is isomorphic to the additive group of the
ring `EquivariantK G X`, which is defined by the retracts of the product bundles `X × V`
(`EquivariantVectorBundle.kGroupEquiv`). The isomorphism sends the class of a bundle to the class of
the family of its fibres, and the class of `X × V` to the image of `[V] ∈ R(G)`
(`EquivariantVectorBundle.kGroupEquiv_trivial`).
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory Limits TauCeti Set Topology
open Algebra (GrothendieckAddGroup)
open scoped Classical

namespace TopComb

open BurnsideRing LinearBundle

universe u u' t

namespace EquivariantVectorBundle

variable {G : Type t} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [IsTopologicalGroup G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] [CompactSpace X] [T2Space X]

/-! ### Direct sums -/

section Sum

variable {E F D : EquivariantVectorBundle.{u, 0, 0, t} ℂ G X}

/-- The linear maps of the fibres of a morphism of the associated retracts. -/
def fibreApp (a : (toRepresentationBundle G X).obj E ⟶ (toRepresentationBundle G X).obj F)
    (x : X) : E.Fiber x →ₗ[ℂ] F.Fiber x :=
  (a.hom.val.app (ActionCategory.objEquiv G X x)).hom.hom

theorem fibreApp_ext {a b : (toRepresentationBundle G X).obj E ⟶
    (toRepresentationBundle G X).obj F} (h : ∀ x v, fibreApp a x v = fibreApp b x v) : a = b := by
  refine ObjectProperty.hom_ext _ (Subtype.ext (NatTrans.ext (funext fun x => ?_)))
  exact FGModuleCat.hom_ext (LinearMap.ext fun v => h x.back v)

theorem fibreApp_map (f : E ⟶ F) (x : X) :
    fibreApp ((toRepresentationBundle G X).map f) x = fiberMap f x := rfl

theorem fibreApp_add (a b : (toRepresentationBundle G X).obj E ⟶
    (toRepresentationBundle G X).obj F) (x : X) (v : E.Fiber x) :
    fibreApp (a + b) x v = fibreApp a x v + fibreApp b x v := rfl

theorem fibreApp_zero (x : X) (v : E.Fiber x) :
    fibreApp (0 : (toRepresentationBundle G X).obj E ⟶ (toRepresentationBundle G X).obj F) x v =
      0 := rfl

variable (E F) in
/-- The Whitney sum corresponds to the direct sum. -/
def toRepresentationBundleSum : (toRepresentationBundle G X).obj (E.whitneySum F) ≅
    (toRepresentationBundle G X).obj E ⊞ (toRepresentationBundle G X).obj F where
  hom := biprod.lift ((toRepresentationBundle G X).map (E.whitneySumFst F))
    ((toRepresentationBundle G X).map (E.whitneySumSnd F))
  inv := biprod.desc ((toRepresentationBundle G X).map (E.whitneySumInl F))
    ((toRepresentationBundle G X).map (E.whitneySumInr F))
  hom_inv_id := by
    rw [biprod.lift_desc, ← Functor.map_comp, ← Functor.map_comp]
    refine fibreApp_ext fun x v => ?_
    rw [fibreApp_add, fibreApp_map, fibreApp_map, fiberMap_comp, fiberMap_comp]
    rw [show fiberMap (E.whitneySumFst F) x v = v.1 from E.fiberMap_whitneySumFst F x v,
      show fiberMap (E.whitneySumSnd F) x v = v.2 from E.fiberMap_whitneySumSnd F x v]
    rw [fiberMap_whitneySumInl, fiberMap_whitneySumInr]
    refine (Prod.ext ?_ ?_ : ((v.1, 0) + (0, v.2) : E.Fiber x × F.Fiber x) = v)
    · exact add_zero _
    · exact zero_add _
  inv_hom_id := by
    refine biprod.hom_ext' _ _ (biprod.hom_ext _ _ ?_ ?_) (biprod.hom_ext _ _ ?_ ?_)
    all_goals
      simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd, biprod.inl_desc_assoc,
        biprod.inr_desc_assoc, Category.comp_id, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst,
        biprod.inr_snd, ← Functor.map_comp]
      refine fibreApp_ext fun x v => ?_
      rw [fibreApp_map, fiberMap_comp]
      simp only [fiberMap_whitneySumFst, fiberMap_whitneySumSnd, fiberMap_whitneySumInl,
        fiberMap_whitneySumInr]
      rfl

end Sum

/-! ### The isomorphism -/

/-- The class of the retract of a product bundle given by a `G`-vector bundle, on isomorphism
classes. -/
def classesToEquivariantK : IsoClasses.{u, 0, 0, t} ℂ G X →+ EquivariantK G X where
  toFun := Quotient.lift (fun E => SplitK0.of ((toRepresentationBundle G X).obj E))
    fun _ _ ⟨i⟩ => SplitK0.of_congr ((toRepresentationBundle G X).mapIso i)
  map_zero' := by
    refine SplitK0.of_eq_zero_of_isZero ((IsZero.iff_id_eq_zero _).2 ?_)
    exact fibreApp_ext fun _ v => (inferInstance : Subsingleton PUnit).elim (α := PUnit) v _
  map_add' := by
    rintro ⟨E⟩ ⟨F⟩
    exact (SplitK0.of_congr (toRepresentationBundleSum E F)).trans (SplitK0.of_biprod _ _)

theorem classesToEquivariantK_cls (E : EquivariantVectorBundle.{u, 0, 0, t} ℂ G X) :
    classesToEquivariantK E.cls = SplitK0.of ((toRepresentationBundle G X).obj E) := rfl

/-- The class in `KGroup ℂ G X` of a `G`-vector bundle isomorphic to a retract of a product bundle,
as an additive invariant. -/
def kGroupInvariant :
    SplitK0.AdditiveInvariant (RepresentationBundle G X) (KGroup.{u, 0, 0, t} ℂ G X) where
  obj B := GrothendieckAddGroup.of ((toRepresentationBundle G X).objPreimage B).cls
  map_iso B C i := congrArg _ (cls_eq_cls_iff.2 ⟨(toRepresentationBundle G X).preimageIso
    ((toRepresentationBundle G X).objObjPreimageIso B ≪≫ i ≪≫
      ((toRepresentationBundle G X).objObjPreimageIso C).symm)⟩)
  map_biprod B C := by
    rw [← map_add, ← cls_whitneySum]
    exact congrArg _ (cls_eq_cls_iff.2 ⟨(toRepresentationBundle G X).preimageIso
      ((toRepresentationBundle G X).objObjPreimageIso (B ⊞ C) ≪≫
        (biprod.mapIso ((toRepresentationBundle G X).objObjPreimageIso B)
          ((toRepresentationBundle G X).objObjPreimageIso C)).symm ≪≫
        (toRepresentationBundleSum _ _).symm)⟩)

variable (G X) in
/-- **The two forms of `K_G(X)`** (compare G. Segal, *Equivariant K-theory*, Section 2): for a
compact Lie group `G` and a compact Hausdorff `G`-space `X`, the Grothendieck group of the complex
`G`-vector bundles over `X` is isomorphic to the Grothendieck group of the retracts of the product
bundles `X × V`. -/
def kGroupEquiv : KGroup.{u, 0, 0, t} ℂ G X ≃+ EquivariantK G X :=
  AddMonoidHom.toAddEquiv (GrothendieckAddGroup.lift classesToEquivariantK)
    (SplitK0.lift kGroupInvariant)
    (by
      refine GrothendieckAddGroup.lift.symm.injective (AddMonoidHom.ext fun c => ?_)
      obtain ⟨E, rfl⟩ := cls_surjective c
      change SplitK0.lift kGroupInvariant (GrothendieckAddGroup.lift classesToEquivariantK
        (GrothendieckAddGroup.of E.cls)) = GrothendieckAddGroup.of E.cls
      rw [show GrothendieckAddGroup.lift classesToEquivariantK (GrothendieckAddGroup.of E.cls) =
        classesToEquivariantK E.cls from DFunLike.congr_fun
          (GrothendieckAddGroup.lift.symm_apply_apply classesToEquivariantK) E.cls,
        classesToEquivariantK_cls, SplitK0.lift_of]
      exact congrArg GrothendieckAddGroup.of (cls_eq_cls_iff.2
        ⟨(toRepresentationBundle G X).preimageIso
          ((toRepresentationBundle G X).objObjPreimageIso ((toRepresentationBundle G X).obj E))⟩))
    (by
      refine SplitK0.hom_ext fun B => ?_
      change GrothendieckAddGroup.lift classesToEquivariantK
        (SplitK0.lift kGroupInvariant (SplitK0.of B)) = SplitK0.of B
      rw [SplitK0.lift_of]
      refine (DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply
        classesToEquivariantK) _).trans ?_
      exact SplitK0.of_congr ((toRepresentationBundle G X).objObjPreimageIso B))

theorem kGroupEquiv_cls (E : EquivariantVectorBundle.{u, 0, 0, t} ℂ G X) :
    kGroupEquiv G X (GrothendieckAddGroup.of E.cls) =
      SplitK0.of ((toRepresentationBundle G X).obj E) :=
  DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply classesToEquivariantK) E.cls

/-! ### Product bundles -/

section Trivial

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]

variable (G) in
/-- The continuous representation on a space `V` with a continuous linear action of `G`. -/
abbrev contActionRep : ContFDRep ℂ G := ⟨actionRep G V, isContinuous_actionRep V⟩

variable (G X) in
/-- The object given by the vector bundle `X × V` is the product bundle of the representation
`V`. -/
def toRepresentationBundleTrivial : (toRepresentationBundle G X).obj (trivial ℂ G X V) ≅
    (representationBundle G X).obj (contActionRep G V) :=
  let P := Classical.arbitrary (trivial ℂ G X V).ChosenRetract
  let T := fibreFamilyTrivial G X V
  ObjectProperty.isoMk _
    { hom := ⟨T.hom, by
        have h := regular_familyProj_map P.proj (𝟙 (trivial ℂ G X V))
        rwa [CategoryTheory.Functor.map_id, Category.id_comp] at h⟩
      inv := ⟨T.inv, by
        have h := regular_map_familyIncl P.incl (𝟙 (trivial ℂ G X V))
        rwa [CategoryTheory.Functor.map_id, Category.id_comp] at h⟩
      hom_inv_id := Subtype.ext T.hom_inv_id
      inv_hom_id := Subtype.ext T.inv_hom_id }

/-- The class of the vector bundle `X × V` corresponds to the image of `[V] ∈ R(G)`. -/
theorem kGroupEquiv_trivial : kGroupEquiv G X (GrothendieckAddGroup.of (trivial ℂ G X V).cls) =
    representationBundleK G X (SplitK0.of (contActionRep G V)) := by
  rw [kGroupEquiv_cls, representationBundleK_of]
  exact SplitK0.of_congr (toRepresentationBundleTrivial G X V)

end Trivial

/-! ### Naturality -/

section Pullback

section Continuity

omit [IsTopologicalGroup G] [CompactSpace G] hG [CompactSpace X] [T2Space X]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]
  {E : EquivariantVectorBundle.{u, 0, 0, t} ℂ G X}

theorem continuous_familyIncl (i : E ⟶ trivial ℂ G X V) : Continuous fun e : E.Total =>
    (((familyIncl i).app (ActionCategory.objEquiv G X e.proj)).hom.hom e.2 : V) :=
  continuous_snd.comp ((trivialHomeomorph ℂ X V (G := G)).continuous.comp (continuous_total i))

theorem continuous_familyProj (r : trivial ℂ G X V ⟶ E) : Continuous fun p : X × V =>
    (⟨p.1, ((familyProj r).app (ActionCategory.objEquiv G X p.1)).hom.hom p.2⟩ : E.Total) :=
  (continuous_total r).comp (trivialHomeomorph ℂ X V (G := G)).symm.continuous

end Continuity

variable {Y : Type u'} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [CompactSpace Y] [T2Space Y] (f : X →[G] Y) (hf : Continuous f)
  (E : EquivariantVectorBundle.{u', 0, 0, t} ℂ G Y)

/-- The pull-back `f*E` of a `G`-vector bundle under a continuous equivariant map. -/
abbrev pullEquivariant : EquivariantVectorBundle.{u, 0, 0, t} ℂ G X :=
  E.pullback (.id G) continuous_id ⟨f, hf⟩ fun g x => f.map_smul g x

/-- The family of the fibres of `f*E` is the pull-back of the family of the fibres of `E`. -/
def fibreFamilyPull : fibreFamily.obj (pullEquivariant f hf E) ≅
    (pullBundle ℂ f).obj (fibreFamily.obj E) :=
  NatIso.ofComponents (fun x => Iso.refl (FGModuleCat.of ℂ (E.Fiber (f x.back)))) fun {x y} a => by
    ext v
    refine TotalSpace.mk_injective (F := Unit) (f y.back) ?_
    have h1 := (pullEquivariant f hf E).mk_fibreTransport a v
    have h2 := congrArg (E.pullbackTo (.id G) continuous_id ⟨f, hf⟩ fun g x => f.map_smul g x) h1
    rw [pullbackTo_smul] at h2
    exact h2.trans (E.mk_fibreTransport ((actionMap f).map a) v).symm

section Regular

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [DistribMulAction G W] [SMulCommClass G ℂ W] [ContinuousSMul G W]

variable {E} in
omit [IsTopologicalGroup G] [CompactSpace G] hG [CompactSpace X] [T2Space X] [CompactSpace Y]
  [T2Space Y] in
theorem regular_fibreFamilyPull_hom (r : trivial ℂ G X V ⟶ pullEquivariant f hf E)
    (i : E ⟶ trivial ℂ G Y W) :
    Regular (W := actionRep G W) (familyProj r ≫ (fibreFamilyPull f hf E).hom ≫
      (pullBundle ℂ f).map (familyIncl i)) := by
  have h1 := (E.continuous_pullbackTo (.id G) continuous_id ⟨f, hf⟩ fun g x => f.map_smul g x).comp
    (continuous_familyProj r)
  have h2 := (continuous_familyIncl i).comp h1
  exact (regular_iff_continuous _).2 h2

variable {E} in
omit [IsTopologicalGroup G] [CompactSpace G] hG [CompactSpace X] [T2Space X] [CompactSpace Y]
  [T2Space Y] in
theorem regular_fibreFamilyPull_inv (r : trivial ℂ G Y V ⟶ E)
    (i : pullEquivariant f hf E ⟶ trivial ℂ G X W) :
    Regular (V := actionRep G V) ((pullBundle ℂ f).map (familyProj r) ≫
      (fibreFamilyPull f hf E).inv ≫ familyIncl i) := by
  have h1 : Continuous fun p : X × V => (⟨p.1, ((familyProj r).app
      (ActionCategory.objEquiv G Y (f p.1))).hom.hom p.2⟩ : (pullEquivariant f hf E).Total) :=
    (continuous_pullback_iff continuous_id fun g x => f.map_smul g x).2
      ⟨continuous_fst, (continuous_familyProj r).comp
        ((hf.comp continuous_fst).prodMk continuous_snd)⟩
  have h2 := (continuous_familyIncl i).comp h1
  exact (regular_iff_continuous _).2 h2

end Regular

/-- The functor from `G`-vector bundles to retracts of product bundles commutes with
pull-backs. -/
def toRepresentationBundlePull : (toRepresentationBundle G X).obj (pullEquivariant f hf E) ≅
    (pullRepresentationBundle f hf).obj ((toRepresentationBundle G Y).obj E) :=
  let P := Classical.arbitrary (pullEquivariant f hf E).ChosenRetract
  let Q := Classical.arbitrary E.ChosenRetract
  let T := fibreFamilyPull f hf E
  ObjectProperty.isoMk _
    { hom := ⟨T.hom, regular_fibreFamilyPull_hom f hf P.proj Q.incl⟩
      inv := ⟨T.inv, regular_fibreFamilyPull_inv f hf Q.proj P.incl⟩
      hom_inv_id := Subtype.ext T.hom_inv_id
      inv_hom_id := Subtype.ext T.inv_hom_id }

/-- **Naturality**: the isomorphism `kGroupEquiv` commutes with the homomorphisms `f*` of continuous
equivariant maps `f : X → Y`. -/
theorem kGroupEquiv_pull (c : KGroup.{u', 0, 0, t} ℂ G Y) :
    kGroupEquiv G X (mapGroup (pullbackClasses ⟨f, hf⟩ fun g x => f.map_smul g x) c) =
      pullEquivariantK f hf (kGroupEquiv G Y c) := by
  suffices h : (kGroupEquiv G X).toAddMonoidHom.comp
      (mapGroup (pullbackClasses ⟨f, hf⟩ fun g x => f.map_smul g x)) =
      (pullEquivariantK f hf).toAddMonoidHom.comp (kGroupEquiv G Y).toAddMonoidHom from
    DFunLike.congr_fun h c
  refine groupHom_ext fun a => ?_
  obtain ⟨E, rfl⟩ := cls_surjective a
  change kGroupEquiv G X (mapGroup _ (GrothendieckAddGroup.of E.cls)) =
    pullEquivariantK f hf (kGroupEquiv G Y (GrothendieckAddGroup.of E.cls))
  rw [mapGroup_of, pullbackClasses_cls, kGroupEquiv_cls, kGroupEquiv_cls, pullEquivariantK_of]
  exact SplitK0.of_congr (toRepresentationBundlePull f hf E)

end Pullback

end EquivariantVectorBundle

end TopComb

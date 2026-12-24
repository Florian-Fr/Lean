module

public import TopComb.EquivariantHomotopy.CohomotopyModules.CohomotopyRing

/-!
# Equivariant theories as modules over the ring of the stable maps of spheres

Let `h` be a stable equivariant homology or cohomology theory for a finite group `G`, with groups
graded by a group `A`. The sum of the groups `h_a(X)` is a module over the graded ring
`CohomotopyRing G` of the stable maps `S^U → S^V`; for a cohomology theory it is a right module. An
element of degree `b ∈ R(G) × ℤ` changes the degrees by the image of `b` in `A`
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III §3, p. 193–194).

* `CohomotopyRing.ofSphereMap`: the element of a pointed `G`-map `f : S^V → S^W`.
* `StableHomologyTheory.cohomotopyModule`, `StableCohomologyTheory.cohomotopyModule`: the modules.
* `StableHomologyTheory.smul_ofDegree`, `StableCohomologyTheory.smul_ofDegree`: the degrees.
* `StableCohomologyTheory.smul_ofSphereMap`: the product with the element of a map `f` is the
  operator `StableCohomologyTheory.sphereOp` of `f`.
* `StableHomologyTheory.smul_ofSphereMap_stem`, `StableCohomologyTheory.smul_ofSphereMap_stem`: in
  degree `0` the product is that of the module structure over `ω₀ᴳ`.
* `CohomotopyRing.integralSubring`: the elements of integral degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

open scoped DirectSum

universe u v w

namespace TopComb

open PointedGSpace DegreePair

variable {G : Type u} [Group G]

/-! ### The elements of maps of representation spheres -/

section SphereMaps

variable {U V W : ComplexRep G}

/-- The homeomorphism `S^V ≅ S^{V ⊕ ℝ⁰}`. -/
def markSphere (V : ComplexRep G) :
    PointedEquivariantMap G (OnePoint V) (OnePoint (GradedRep.Space ⟨V, 0⟩)) ∞ ∞ :=
  ⟨⟨⟨OnePoint.map (repMarking V).iso,
    ((repMarking V).iso.toContinuousLinearEquiv.toHomeomorph.onePointCongr).continuous⟩,
    fun _ x ↦ by cases x <;> rfl⟩, rfl⟩

/-- The homeomorphism `S^{V ⊕ ℝ⁰} ≅ S^V`. -/
def unmarkSphere (V : ComplexRep G) :
    PointedEquivariantMap G (OnePoint (GradedRep.Space ⟨V, 0⟩)) (OnePoint V) ∞ ∞ :=
  ⟨⟨⟨OnePoint.map (repMarking V).iso.symm,
    ((repMarking V).iso.symm.toContinuousLinearEquiv.toHomeomorph.onePointCongr).continuous⟩,
    fun _ x ↦ by cases x <;> rfl⟩, rfl⟩

theorem unmarkSphere_markSphere (V : ComplexRep G) (x : OnePoint V) :
    (unmarkSphere V).1 ((markSphere V).1 x) = x := by cases x <;> rfl

/-- A pointed `G`-map `f : S^V → S^W` as a map of the spheres of `V ⊕ ℝ⁰` and `W ⊕ ℝ⁰`. -/
def SphereMap.marked (f : SphereMap V W) :
    PointedEquivariantMap G (OnePoint (GradedRep.Space ⟨V, 0⟩)) (OnePoint (GradedRep.Space ⟨W, 0⟩))
      ∞ ∞ := (markSphere W).comp (f.comp (unmarkSphere V))

/-- The stable map of a pointed `G`-map `f : S^V → S^W`. -/
def SphereMap.stable (f : SphereMap V W) : CohomotopyRing.Maps ((⟨V, 0⟩, ⟨W, 0⟩) : DegreePair G) :=
  StableClasses.classOfMap _ _
    (smashLeft onePoint_smul_infty onePoint_smul_infty (ZeroSphere.fix.{u} G) f.marked)

theorem SphereMap.stable_comp (k : SphereMap V W) (f : SphereMap U V) :
    SphereMap.stable (k.comp f) = StableClasses.compose k.stable f.stable := by
  refine Eq.trans ?_ ((StableClasses.classOfMap_compose _ _).trans
    (StableClasses.map_classOfMap _ _ _ _ _)).symm
  refine congrArg (StableClasses.classOfMap _ _) (Smash.map_ext fun x y ↦ ?_)
  refine congrArg (fun z ↦ (Smash.mk ((markSphere W).1 (k.1 z)) y :
    RepSuspension G (GradedRep.Space ⟨W, 0⟩) (ZeroSphere.fix.{u} G))) ?_
  exact (unmarkSphere_markSphere V _).symm

/-- Homotopic maps have the same stable class. -/
theorem SphereMap.stable_congr {f f' : SphereMap V W} (h : PointedEquivariantHomotopic f f') :
    SphereMap.stable f = SphereMap.stable f' := by
  have h1 : PointedEquivariantHomotopic f.marked f'.marked :=
    (PointedEquivariantHomotopic.refl _).comp (h.comp (.refl _))
  have h2 := smashLeft_homotopic onePoint_smul_infty onePoint_smul_infty (ZeroSphere.fix.{u} G) h1
  exact congrArg stableClass (Quotient.sound (repSmashMap_homotopic h2))

variable [Finite G]

/-- **The element of the ring of a pointed `G`-map** `f : S^V → S^W`, of degree `V - W`. -/
def CohomotopyRing.ofSphereMap (f : SphereMap V W) : CohomotopyRing G :=
  ofPair (⟨V, 0⟩, ⟨W, 0⟩) f.stable

/-- The element of a composite of maps of spheres is the product of the elements. -/
theorem CohomotopyRing.ofSphereMap_comp (k : SphereMap V W) (f : SphereMap U V) :
    ofSphereMap (k.comp f) = ofSphereMap k * ofSphereMap f :=
  (congrArg _ (SphereMap.stable_comp k f)).trans (ofPair_mul _ _).symm

end SphereMaps

namespace SuspensionFunctor

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  {hC : IsTransferStable C} {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] {F : C.FullSubcategory ⥤ 𝒟}
  (S : SuspensionFunctor hC F) (hF : IsHalfExact F)

/-- **The action of the element of a map `f : S^V → S^W`** is the map induced by
`f ∧ id : S^V ∧ X → S^W ∧ X`, under the suspension isomorphisms. -/
theorem action_ofSphereMap {V W : ComplexRep G} (f : SphereMap V W) (X : C.FullSubcategory) :
    S.action hF X (CohomotopyRing.ofSphereMap f) ≫ S.rep W X =
      S.rep V X ≫ F.map (StableCohomologyTheory.sphereMapHom hC.suspension f X) := by
  rw [← cancel_mono (F.map (hC.repRelabelHom W X))]
  refine Eq.trans ?_ ((S.op_classOfMap (P := (⟨V, 0⟩, ⟨W, 0⟩)) f.marked X).trans ?_)
  · rw [CohomotopyRing.ofSphereMap, action_ofPair, sph_zero, Category.assoc]
    rfl
  · rw [sph_zero, Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp]
    refine congrArg (S.rep V X ≫ F.map ·) (ObjectProperty.hom_ext _ (smash_ext fun v x ↦ ?_))
    exact congrArg (fun z ↦ (Smash.mk ((markSphere W).1 (f.1 z)) x :
      RepSuspension G (GradedRep.Space ⟨W, 0⟩) X.obj.smul_pt)) (unmarkSphere_markSphere V v)

end SuspensionFunctor

theorem comp_hom_eq_hom_comp {𝒟 : Type*} [Category 𝒟] {A A' B B' : 𝒟} (e : A ≅ B) (e' : A' ≅ B')
    {k : A' ⟶ A} {m : B' ⟶ B} (h : e'.inv ≫ k = m ≫ e.inv) : k ≫ e.hom = e'.hom ≫ m := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-! ### Theories -/

section Theories

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  (hC : IsTransferStable C) {A : Type v} [AddCommGroup A] [DecidableEq A]

namespace StableHomologyTheory

variable (T : StableHomologyTheory.{u, u, w} C A)

/-- The homomorphism `R(G) × ℤ → A` of the degrees. -/
def degreeHom : repRing ℂ G × ℤ →+ A := T.ρ.coprod T.ι

/-- The action of the ring of the stable maps of spheres on `⨁ h_a(X)`. -/
def cohomotopyAction (X : C.FullSubcategory) :
    CohomotopyRing G →+* AddMonoid.End (T.Total X) where
  toFun x := ((T.totalSuspension hC).action (T.totalFunctor_isHalfExact hC.point) X x).hom
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add]; rfl
  map_one' := by rw [SuspensionFunctor.action_one]; rfl
  map_mul' x y := by rw [SuspensionFunctor.action_mul]; rfl

/-- **The sum of the groups `h_a(X)` is a module over the graded ring of the stable maps of
spheres**, for each stable equivariant homology theory `h`. -/
@[implicit_reducible]
def cohomotopyModule (X : C.FullSubcategory) : Module (CohomotopyRing G) (T.Total X) :=
  Module.compHom _ (T.cohomotopyAction hC X)

/-- The induced maps are linear. -/
theorem push_smul {X Y : C.FullSubcategory} (f : X ⟶ Y) (r : CohomotopyRing G) (x : T.Total X) :
    letI := T.cohomotopyModule hC X
    letI := T.cohomotopyModule hC Y
    T.push f (r • x) = r • T.push f x :=
  congrArg (fun k ↦ k.hom x)
    ((T.totalSuspension hC).action_naturality (T.totalFunctor_isHalfExact hC.point) f r)

/-- The suspension isomorphisms of the complex representations are linear. -/
theorem susp_smul (V : ComplexRep G) (X : C.FullSubcategory) (r : CohomotopyRing G)
    (x : T.Total X) :
    letI := T.cohomotopyModule hC X
    letI := T.cohomotopyModule hC (hC.suspension.obj V X)
    T.susp hC.suspension V X (r • x) = r • T.susp hC.suspension V X x :=
  congrArg (fun k ↦ k.hom x)
    ((T.totalSuspension hC).action_rep (T.totalFunctor_isHalfExact hC.point) V X r).symm

/-- **The product with the element of a map `f : S^V → S^W`** corresponds under the suspension
isomorphisms to the map induced by `f ∧ id`. -/
theorem susp_smul_ofSphereMap {V W : ComplexRep G} (f : SphereMap V W) (X : C.FullSubcategory)
    (x : T.Total X) :
    letI := T.cohomotopyModule hC X
    T.susp hC.suspension W X (CohomotopyRing.ofSphereMap f • x) =
      T.push (StableCohomologyTheory.sphereMapHom hC.suspension f X) (T.susp hC.suspension V X x) :=
  congrArg (fun k ↦ k.hom x)
    ((T.totalSuspension hC).action_ofSphereMap (T.totalFunctor_isHalfExact hC.point) f X)

/-- **In degree `0`** the product with the element of a map `f : S^V → S^V` is that of the module
structure over `ω₀ᴳ`. -/
theorem smul_ofSphereMap_stem {V : ComplexRep G} (f : SphereMap V V) (X : C.FullSubcategory) (a : A)
    (x : (T.h a).obj X) :
    letI := T.cohomotopyModule hC X
    letI := T.stemModule hC a X
    (CohomotopyRing.ofSphereMap f • .of (fun a ↦ (T.h a).obj X) a x : T.Total X) =
      .of (fun a ↦ (T.h a).obj X) a ((stemClass f : StableStem G) • x) := by
  refine T.susp_injective hC.suspension V X ((T.susp_smul_ofSphereMap hC f X _).trans ?_)
  rw [susp_of, susp_of, push_of]
  exact congrArg _ (T.stem_smul_stemClass hC a X V f x).symm

end StableHomologyTheory

namespace StableCohomologyTheory

variable (T : StableCohomologyTheory.{u, u, w} C A)

/-- The homomorphism `R(G) × ℤ → A` of the degrees. -/
def degreeHom : repRing ℂ G × ℤ →+ A := T.ρ.coprod T.ι

/-- The action of the ring of the stable maps of spheres on `⨁ h^a(X)`, from the right. -/
def cohomotopyAction (X : C.FullSubcategory) :
    (CohomotopyRing G)ᵐᵒᵖ →+* AddMonoid.End (T.Total X) where
  toFun x := ((T.totalSuspension hC).action (T.totalFunctor_isHalfExact hC.point) X
    x.unop).unop.hom
  map_zero' := by rw [MulOpposite.unop_zero, map_zero]; rfl
  map_add' x y := by rw [MulOpposite.unop_add, map_add]; rfl
  map_one' := by rw [MulOpposite.unop_one, SuspensionFunctor.action_one]; rfl
  map_mul' x y := by rw [MulOpposite.unop_mul, SuspensionFunctor.action_mul]; rfl

/-- **The sum of the groups `h^a(X)` is a right module over the graded ring of the stable maps of
spheres**, for each stable equivariant cohomology theory `h`. -/
@[implicit_reducible]
def cohomotopyModule (X : C.FullSubcategory) : Module (CohomotopyRing G)ᵐᵒᵖ (T.Total X) :=
  Module.compHom _ (T.cohomotopyAction hC X)

/-- The induced maps are linear. -/
theorem res_smul {X Y : C.FullSubcategory} (f : X ⟶ Y) (r : (CohomotopyRing G)ᵐᵒᵖ)
    (y : T.Total Y) :
    letI := T.cohomotopyModule hC X
    letI := T.cohomotopyModule hC Y
    T.res f (r • y) = r • T.res f y :=
  congrArg (fun k ↦ k.unop.hom y) ((T.totalSuspension hC).action_naturality
    (T.totalFunctor_isHalfExact hC.point) f r.unop).symm

/-- **The product with the element of a map `f : S^V → S^W`** corresponds under the suspension
isomorphisms to the map induced by `f ∧ id`. -/
theorem susp_smul_ofSphereMap {V W : ComplexRep G} (f : SphereMap V W) (X : C.FullSubcategory)
    (x : T.Total X) :
    letI := T.cohomotopyModule hC X
    T.susp hC.suspension V X (MulOpposite.op (CohomotopyRing.ofSphereMap f) • x) =
      T.res (sphereMapHom hC.suspension f X) (T.susp hC.suspension W X x) := by
  let k : AddCommGrpCat.of (T.Total X) ⟶ AddCommGrpCat.of (T.Total X) :=
    ((T.totalSuspension hC).action (T.totalFunctor_isHalfExact hC.point) X
      (CohomotopyRing.ofSphereMap f)).unop
  have h1 : (T.suspIso hC W X).inv ≫ k = AddCommGrpCat.ofHom
      (T.res (sphereMapHom hC.suspension f X)) ≫ (T.suspIso hC V X).inv :=
    congrArg Quiver.Hom.unop ((T.totalSuspension hC).action_ofSphereMap
      (T.totalFunctor_isHalfExact hC.point) f X)
  exact congrArg (fun k ↦ k.hom x) (comp_hom_eq_hom_comp _ _ h1)

/-- **The product with the element of a map `f : S^V → S^W` is the operator of `f`.** -/
theorem smul_ofSphereMap {V W : ComplexRep G} (f : SphereMap V W) (X : C.FullSubcategory)
    (x : T.Total X) :
    letI := T.cohomotopyModule hC X
    MulOpposite.op (CohomotopyRing.ofSphereMap f) • x = T.sphereOp hC.suspension f X x :=
  T.susp_injective hC.suspension V X ((T.susp_smul_ofSphereMap hC f X x).trans
    (T.susp_sphereOp hC.suspension f X x).symm)

/-- **The multiplication with the Euler class of `V`** is the product with the element of the
inclusion `S⁰ → S^V`. -/
theorem smul_eq_euler {V : ComplexRep G} (f : SphereMap (.zero G) V)
    (hf : f.1 ((0 : ComplexRep.zero G) : OnePoint (ComplexRep.zero G)) = ((0 : V) : OnePoint V))
    (X : C.FullSubcategory)
    (x : T.Total X) :
    letI := T.cohomotopyModule hC X
    MulOpposite.op (CohomotopyRing.ofSphereMap f) • x = T.euler hC.suspension V X x :=
  (T.smul_ofSphereMap hC f X x).trans (T.sphereOp_eq_euler hC.suspension f hf X x)

/-- The suspension isomorphisms of the complex representations are linear. -/
theorem susp_smul (V : ComplexRep G) (X : C.FullSubcategory) (r : (CohomotopyRing G)ᵐᵒᵖ)
    (x : T.Total X) :
    letI := T.cohomotopyModule hC X
    letI := T.cohomotopyModule hC (hC.suspension.obj V X)
    T.susp hC.suspension V X (r • x) = r • T.susp hC.suspension V X x := by
  let a : AddCommGrpCat.of (T.Total X) ⟶ AddCommGrpCat.of (T.Total X) :=
    ((T.totalSuspension hC).action (T.totalFunctor_isHalfExact hC.point) X r.unop).unop
  let b : AddCommGrpCat.of (T.Total (hC.suspension.obj V X)) ⟶
      AddCommGrpCat.of (T.Total (hC.suspension.obj V X)) :=
    ((T.totalSuspension hC).action (T.totalFunctor_isHalfExact hC.point)
      (hC.suspension.obj V X) r.unop).unop
  have h1 : (T.suspIso hC V X).inv ≫ a = b ≫ (T.suspIso hC V X).inv :=
    (congrArg Quiver.Hom.unop ((T.totalSuspension hC).action_rep
      (T.totalFunctor_isHalfExact hC.point) V X r.unop)).symm
  exact congrArg (fun k ↦ k.hom x) (comp_hom_eq_hom_comp _ _ h1)

/-- **In degree `0`** the product with the element of a map `f : S^V → S^V` is that of the module
structure over `ω₀ᴳ`. -/
theorem smul_ofSphereMap_stem {V : ComplexRep G} (f : SphereMap V V) (X : C.FullSubcategory) (a : A)
    (x : (T.h a).obj (.op X)) :
    letI := T.cohomotopyModule hC X
    letI := T.stemModule hC a X
    (MulOpposite.op (CohomotopyRing.ofSphereMap f) •
      .of (fun a ↦ (T.h a).obj (.op X)) a x : T.Total X) =
        .of (fun a ↦ (T.h a).obj (.op X)) a ((stemClass f : StableStem G) • x) := by
  refine T.susp_injective hC.suspension V X ((T.susp_smul_ofSphereMap hC f X _).trans ?_)
  rw [susp_of, susp_of, res_of]
  exact congrArg _ (T.stem_smul_stemClass hC a X V f x).symm

end StableCohomologyTheory

end Theories

end TopComb

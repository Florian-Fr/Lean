module

public import TopComb.EquivariantHomotopy.LocalizationLie.GysinCollapse
public import TopComb.EquivariantHomotopy.LocalizationLie.EulerActions
public import TopComb.EquivariantHomotopy.StableTheories.StableExtension

/-!
# The Gysin sequence in stable equivariant cohomology of compact groups

Let `h` be a stable equivariant cohomology theory over a class `𝒜` of complex representations of a
compact group `G`.

* `StableCohomologyTheoryOver.exact_map_cone`, `exact_coneToLine`, `exact_lineMap`: for a pointed
  `G`-map `f : X → Y` the sequence
  `h^a(S¹ ∧ Y) → h^a(S¹ ∧ X) → h^a(C(f)) → h^a(Y) → h^a(X)` is exact.
* `StableCohomologyTheoryOver.gysinBoundary`: for a continuous representation `V ∈ 𝒜` with unit
  sphere `S(V)` the homomorphism `δ : h^{a+V}(S(V)⁺ ∧ X) → h^{a+1}(X)`, and the **Gysin sequence**
  `h^a(X) → h^{a+V}(X) → h^{a+V}(S(V)⁺ ∧ X) → h^{a+1}(X) → h^{a+1+V}(X)`, where the first and the
  last map are the multiplications with the Euler class of `V` (`exact_euler_sphere`,
  `exact_sphere_gysinBoundary`, `exact_gysinBoundary_euler`).
* `StableCohomologyTheoryOver.gysin`: the **Gysin homomorphism**
  `h^b(S(V)⁺ ∧ X) → h^{b+W}(S(U)⁺ ∧ X)` for `U ≅ W ⊕ V`, that is the composite of the suspension
  isomorphism with the map induced by the collapse `S(U)⁺ ∧ X → S^W ∧ S(V)⁺ ∧ X`. The Gysin
  homomorphisms form maps of Gysin sequences (`gysin_sphereRes`, `gysinBoundary_gysin`).

See T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III.(3.12), p. 195.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set unitInterval

universe u v w

namespace TopComb

open PointedGSpace OrbitSphereCofibre AdmissibleReps

namespace StableCohomologyTheoryOver

variable {G : Type u} [Group G] [TopologicalSpace G] {𝒜 : AdmissibleReps G}
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  (T : StableCohomologyTheoryOver.{u, u, w} 𝒜 C A)

/-! ### The exact sequence of a mapping cone -/

section Cone

omit [TopologicalSpace G] in
/-- Functoriality: `(g f)^* = f^* g^*`. -/
theorem map_op_comp_apply (a : A) {X Y Z : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z)
    (z : (T.h a).obj (.op Z)) :
    (T.h a).map (f ≫ g).op z = (T.h a).map f.op ((T.h a).map g.op z) := by
  rw [op_comp, (T.h a).map_comp]
  rfl

omit [TopologicalSpace G] in
/-- The identity induces the identity. -/
theorem map_op_id_apply (a : A) (X : C.FullSubcategory) (x : (T.h a).obj (.op X)) :
    (T.h a).map (𝟙 X).op x = x := by
  rw [op_id, (T.h a).map_id]
  rfl

omit [TopologicalSpace G] in
/-- Homotopic morphisms induce the same homomorphism. -/
theorem map_op_congr (a : A) {X Y : C.FullSubcategory} {f g : X ⟶ Y}
    (h : Homotopic f.hom g.hom) (y : (T.h a).obj (.op Y)) :
    (T.h a).map f.op y = (T.h a).map g.op y := by
  rw [T.homotopy_invariance a f g h]

omit [TopologicalSpace G] in
/-- Homotopy equivalences induce isomorphisms. -/
theorem bijective_map_op_of_homotopic (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : Homotopic (f ≫ g).hom (𝟙 X.obj)) (h' : Homotopic (g ≫ f).hom (𝟙 Y.obj)) :
    Function.Bijective ((T.h a).map f.op) := by
  refine Function.bijective_iff_has_inverse.2 ⟨(T.h a).map g.op, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [← map_op_comp_apply, T.map_op_congr a (g := 𝟙 Y) h', map_op_id_apply]
  · rw [← map_op_comp_apply, T.map_op_congr a (g := 𝟙 X) h, map_op_id_apply]

variable (hC : IsFamilyStable C) (a : A)

include hC in
/-- A constant morphism induces the zero homomorphism. -/
theorem map_op_apply_eq_zero {X Y : C.FullSubcategory} {f : X ⟶ Y}
    (h : Homotopic f.hom (constHom X.obj Y.obj)) (y : (T.h a).obj (.op Y)) :
    (T.h a).map f.op y = 0 := by
  rw [T.map_eq_zero_of_homotopic_const hC.point a f h]
  rfl

variable {X Y : C.FullSubcategory} (f : X ⟶ Y)

/-- The map `Y → C(f)` as a morphism of `C`. -/
abbrev inclCone : Y ⟶ hC.coneObj f := ObjectProperty.homMk (coneIncl f.hom)

/-- The map `C(f) → S¹ ∧ X` as a morphism of `C`. -/
abbrev collapseCone : hC.coneObj f ⟶ hC.lineObj X := ObjectProperty.homMk (coneToLine f.hom)

/-- The map `S¹ ∧ f` as a morphism of `C`. -/
abbrev lineMap : hC.lineObj X ⟶ hC.lineObj Y :=
  ObjectProperty.homMk ((suspension (TrivialRep G 1)).map f.hom)

/-- **Exactness of `h^a(C(f)) → h^a(Y) → h^a(X)`.** -/
theorem exact_map_cone :
    Function.Exact ((T.h a).map (inclCone hC f).op) ((T.h a).map f.op) :=
  T.exact a f (hC.cone f.hom X.property Y.property)

/-- **Exactness of `h^a(S¹ ∧ X) → h^a(C(f)) → h^a(Y)`.** -/
theorem exact_coneToLine :
    Function.Exact ((T.h a).map (collapseCone hC f).op) ((T.h a).map (inclCone hC f).op) := by
  intro z
  constructor
  · intro hz
    obtain ⟨y, rfl⟩ := (T.exact_map_cone hC a (inclCone hC f) z).1 hz
    let l : hC.lineObj X ⟶ hC.coneObj (inclCone hC f) := ObjectProperty.homMk (lineToCone f.hom)
    refine ⟨(T.h a).map l.op y, ?_⟩
    rw [← map_op_comp_apply]
    exact (T.map_op_congr a (f := inclCone hC (inclCone hC f)) (g := collapseCone hC f ≫ l)
      (coneToLine_comp_lineToCone f.hom) y).symm
  · rintro ⟨y, rfl⟩
    rw [← map_op_comp_apply]
    exact T.map_op_apply_eq_zero hC a (.of_eq (coneIncl_comp_coneToLine f.hom)) y

/-- **Exactness of `h^a(S¹ ∧ Y) → h^a(S¹ ∧ X) → h^a(C(f))`.** -/
theorem exact_lineMap :
    Function.Exact ((T.h a).map (lineMap hC f).op) ((T.h a).map (collapseCone hC f).op) := by
  intro z
  constructor
  · intro hz
    obtain ⟨y, rfl⟩ := (T.exact_map_cone hC a (collapseCone hC f) z).1 hz
    let l : hC.lineObj Y ⟶ hC.coneObj (collapseCone hC f) :=
      ObjectProperty.homMk (lineToCollapseCone f.hom)
    refine ⟨(T.h a).map l.op y, ?_⟩
    rw [← map_op_comp_apply]
    exact (T.map_op_congr a (f := inclCone hC (collapseCone hC f)) (g := lineMap hC f ≫ l)
      (suspension_comp_lineToCollapseCone f.hom) y).symm
  · rintro ⟨y, rfl⟩
    rw [← map_op_comp_apply]
    refine T.map_op_apply_eq_zero hC a (Homotopic.trans (.of_eq ?_) (homotopic_mk
      (f₀ := MappingCone.coneShift X.obj.smul_pt Y.obj.smul_pt (map f.hom) 0)
      (fun p ↦ (MappingCone.coneShift X.obj.smul_pt Y.obj.smul_pt (map f.hom) p.1).1 p.2)
      (MappingCone.continuous_coneShift _ _ _) (fun _ ↦ rfl)
      (fun z ↦ congrArg (fun k ↦ k.1 z)
        (MappingCone.coneShift_one X.obj.smul_pt Y.obj.smul_pt (map f.hom)))
      (fun t g z ↦ (MappingCone.coneShift _ _ _ t).1.map_smul g z)
      fun t ↦ (MappingCone.coneShift _ _ _ t).2)) y
    exact (MappingCone.coneShift_zero X.obj.smul_pt Y.obj.smul_pt (map f.hom)).symm

end Cone

/-! ### The suspension isomorphism `σ` on the sums of the groups -/

section Line

variable [DecidableEq A] (hC : IsFamilyStable C)

/-- The suspension isomorphism `σ : ⨁ h^a(X) → ⨁ h^a(S¹ ∧ X)`. -/
def lineSusp (X : C.FullSubcategory) : T.Total X →+ T.Total (hC.lineObj X) :=
  shiftHom (· + T.ι 1) fun a ↦ (T.σ a X (hC.line _ X.property)).hom

/-- The suspension isomorphism on the summand of degree `a`. -/
theorem lineSusp_of (X : C.FullSubcategory) (a : A) (x : (T.h a).obj (.op X)) :
    T.lineSusp hC X (.of _ a x) = .of (fun a ↦ (T.h a).obj (.op (hC.lineObj X))) _
      (T.σ a X (hC.line _ X.property) x) := shiftHom_of _ _ _ _

/-- The suspension isomorphism is natural. -/
theorem lineSusp_naturality {X Y : C.FullSubcategory} (f : X ⟶ Y) (y) :
    T.lineSusp hC X (T.res f y) = T.res (lineMap hC f) (T.lineSusp hC Y y) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.lineSusp hC X).comp (T.res f))
    (g := (T.res (lineMap hC f)).comp (T.lineSusp hC Y)) fun a y ↦ ?_) y
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, res_of, lineSusp_of, lineSusp_of, res_of]
  exact congrArg _ (ConcreteCategory.congr_hom (T.σ_naturality a f _ _) y)

/-- The two suspension isomorphisms commute up to the exchange `S¹ ∧ S^V ∧ X → S^V ∧ S¹ ∧ X`. -/
theorem lineSusp_susp {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) (x) :
    T.lineSusp hC (hC.suspension.obj V X) (T.susp hC.suspension hV X x) =
      T.res (ObjectProperty.homMk (suspensionTwist V X.obj))
        (T.susp hC.suspension hV (hC.lineObj X) (T.lineSusp hC X x)) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext
    (f := (T.lineSusp hC (hC.suspension.obj V X)).comp (T.susp hC.suspension hV X))
    (g := (T.res (ObjectProperty.homMk (suspensionTwist V X.obj))).comp
      ((T.susp hC.suspension hV _).comp (T.lineSusp hC X))) fun a x ↦ ?_) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, susp_of,
    lineSusp_of, lineSusp_of, susp_of, res_of]
  have h := ConcreteCategory.congr_hom (T.σRep_twist V hV a X (hC.line _ X.property)
    (hC.suspension.obj V (hC.lineObj X)).property (hC.suspension.obj V X).property
    (hC.line _ (hC.suspension.obj V X).property)) x
  refine Eq.trans (congrArg _ h.symm) ?_
  exact of_eqToHom_app T.h (add_right_comm _ _ _) _ _ _

end Line

/-! ### The Gysin sequence -/

section Gysin

variable [CompactSpace G] (hC : IsFamilyStable C)

/-- The space `S(V)⁺ ∧ X` as an object of `C`. -/
abbrev sphereObj (V : ComplexRep G) [ContinuousSMul G V] (X : C.FullSubcategory) :
    C.FullSubcategory :=
  hC.halfObj V.OrbitSphere X

/-- The projection `S(V)⁺ ∧ X → X` as a morphism of `C`. -/
abbrev sphereProj (V : ComplexRep G) [ContinuousSMul G V] (X : C.FullSubcategory) : sphereObj hC V X
    ⟶ X :=
  ObjectProperty.homMk (proj V X.obj)

/-- The map `S(V)⁺ ∧ f` as a morphism of `C`. -/
abbrev sphereMap (V : ComplexRep G) [ContinuousSMul G V] {X Y : C.FullSubcategory} (f : X ⟶ Y) :
    sphereObj hC V X ⟶ sphereObj hC V Y :=
  ObjectProperty.homMk (RelSmash.map (𝟙 (GTopPair.ofSpace V.OrbitSphere)) f.hom)

/-- The map `S^V ∧ X → S¹ ∧ S(V)⁺ ∧ X` as a morphism of `C`. -/
abbrev boundaryHom (V : ComplexRep G) [ContinuousSMul G V] (X : C.FullSubcategory) :
    hC.suspension.obj V X ⟶ hC.lineObj (sphereObj hC V X) :=
  ObjectProperty.homMk (boundary V X.obj)

section Exact

variable (V : ComplexRep G) [ContinuousSMul G V] (X : C.FullSubcategory) (a : A)

/-- The homotopy equivalence `S^V ∧ X → C(S(V)⁺ ∧ X → X)` induces isomorphisms. -/
theorem bijective_map_toCone : Function.Bijective ((T.h a).map (Quiver.Hom.op
    (ObjectProperty.homMk (toCone V X.obj) :
      hC.suspension.obj V X ⟶ hC.coneObj (sphereProj hC V X)))) :=
  T.bijective_map_op_of_homotopic a _ (ObjectProperty.homMk (ofCone V X.obj))
    toCone_comp_ofCone ofCone_comp_toCone

/-- **Exactness of `h^a(S^V ∧ X) → h^a(X) → h^a(S(V)⁺ ∧ X)`.** -/
theorem exact_zeroHom_sphereProj : Function.Exact ((T.h a).map (zeroHom hC.suspension V X).op)
    ((T.h a).map (sphereProj hC V X).op) := fun x ↦ by
  refine (T.exact_map_cone hC a (sphereProj hC V X) x).trans ?_
  have h : ∀ y, (T.h a).map (inclCone hC (sphereProj hC V X)).op y =
      (T.h a).map (zeroHom hC.suspension V X).op ((T.h a).map (Quiver.Hom.op
        (ObjectProperty.homMk (toCone V X.obj) :
          hC.suspension.obj V X ⟶ hC.coneObj (sphereProj hC V X))) y) := fun y ↦ by
    rw [← map_op_comp_apply]
    exact congrArg (fun k : X ⟶ hC.coneObj (sphereProj hC V X) ↦ (T.h a).map k.op y)
      (ObjectProperty.hom_ext _ zeroSection_comp_toCone.symm)
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (h y).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := (T.bijective_map_toCone hC V X a).2 z
    exact ⟨y, h y⟩

/-- **Exactness of `h^a(S¹ ∧ S(V)⁺ ∧ X) → h^a(S^V ∧ X) → h^a(X)`.** -/
theorem exact_boundary_zeroHom : Function.Exact ((T.h a).map (boundaryHom hC V X).op)
    ((T.h a).map (zeroHom hC.suspension V X).op) := fun z ↦ by
  let k : hC.suspension.obj V X ⟶ hC.coneObj (sphereProj hC V X) :=
    ObjectProperty.homMk (toCone V X.obj)
  have hk := T.bijective_map_toCone hC V X a
  obtain ⟨y, rfl⟩ := hk.2 z
  have h : (T.h a).map (zeroHom hC.suspension V X).op ((T.h a).map k.op y) =
      (T.h a).map (inclCone hC (sphereProj hC V X)).op y := by
    rw [← map_op_comp_apply]
    exact congrArg (fun k : X ⟶ hC.coneObj (sphereProj hC V X) ↦ (T.h a).map k.op y)
      (ObjectProperty.hom_ext _ zeroSection_comp_toCone)
  have h' : ∀ w, (T.h a).map (boundaryHom hC V X).op w =
      (T.h a).map k.op ((T.h a).map (collapseCone hC (sphereProj hC V X)).op w) := fun w ↦ by
    rw [← map_op_comp_apply]
    rfl
  refine (iff_of_eq (congrArg (· = 0) h)).trans
    ((T.exact_coneToLine hC a (sphereProj hC V X) y).trans ⟨?_, ?_⟩)
  · rintro ⟨w, rfl⟩
    exact ⟨w, h' w⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, hk.1 ((h' w).symm.trans hw)⟩

/-- **Exactness of `h^a(S¹ ∧ X) → h^a(S¹ ∧ S(V)⁺ ∧ X) → h^a(S^V ∧ X)`.** -/
theorem exact_lineMap_boundary : Function.Exact ((T.h a).map (lineMap hC (sphereProj hC V X)).op)
    ((T.h a).map (boundaryHom hC V X).op) := fun w ↦ by
  refine Iff.trans ?_ (T.exact_lineMap hC a (sphereProj hC V X) w)
  let k : hC.suspension.obj V X ⟶ hC.coneObj (sphereProj hC V X) :=
    ObjectProperty.homMk (toCone V X.obj)
  have h' : (T.h a).map (boundaryHom hC V X).op w =
      (T.h a).map k.op ((T.h a).map (collapseCone hC (sphereProj hC V X)).op w) := by
    rw [← map_op_comp_apply]
    rfl
  rw [h']
  exact map_eq_zero_iff ((T.h a).map k.op).hom (T.bijective_map_toCone hC V X a).1

end Exact

variable {V : ComplexRep G} [ContinuousSMul G V] (hV : V ∈ 𝒜) (X : C.FullSubcategory) (a : A)

/-- **The homomorphism `δ : h^{a+V}(S(V)⁺ ∧ X) → h^{a+1}(X)`** of the Gysin sequence. It is
characterized by `σ^V(δ(x)) = q^*(σ(x))`, where `q : S^V ∧ X → S¹ ∧ S(V)⁺ ∧ X`; see
`susp_gysinBoundary`. -/
def gysinBoundary : (T.h (a + T.ρ (classOf hV))).obj (.op (sphereObj hC V X)) →+
    (T.h (a + T.ι 1)).obj (.op X) :=
  have := T.isIso_σRep V hV (a + T.ι 1) X (hC.suspension.obj V X).property
  (T.σ _ (sphereObj hC V X) (hC.line _ (sphereObj hC V X).property) ≫
    (T.h _).map (boundaryHom hC V X).op ≫ (eqToHom (congrArg T.h (add_right_comm _ _ _))).app _ ≫
      inv (T.σRep V hV (a + T.ι 1) X (hC.suspension.obj V X).property)).hom

/-- The characterization of `δ`: `σ^V(δ(x)) = q^*(σ(x))`. -/
theorem gysinBoundary_comp_σRep (x : (T.h (a + T.ρ (classOf hV))).obj (.op (sphereObj hC V X))) :
    T.σRep V hV (a + T.ι 1) X (hC.suspension.obj V X).property (T.gysinBoundary hC hV X a x) =
      (eqToHom (congrArg T.h (add_right_comm _ _ _))).app _ ((T.h _).map (boundaryHom hC V X).op
        (T.σ _ (sphereObj hC V X) (hC.line _ (sphereObj hC V X).property) x)) := by
  have := T.isIso_σRep V hV (a + T.ι 1) X (hC.suspension.obj V X).property
  have h : (T.σ _ (sphereObj hC V X) (hC.line _ (sphereObj hC V X).property) ≫
      (T.h _).map (boundaryHom hC V X).op ≫
        (eqToHom (congrArg T.h (add_right_comm a (T.ρ (classOf hV)) (T.ι 1)))).app _ ≫
          inv (T.σRep V hV (a + T.ι 1) X (hC.suspension.obj V X).property)) ≫
        T.σRep V hV (a + T.ι 1) X (hC.suspension.obj V X).property =
      T.σ _ (sphereObj hC V X) (hC.line _ (sphereObj hC V X).property) ≫
        (T.h _).map (boundaryHom hC V X).op ≫
          (eqToHom (congrArg T.h (add_right_comm _ _ _))).app _ := by
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact ConcreteCategory.congr_hom h x

/-- **Exactness of `h^{a+V}(X) → h^{a+V}(S(V)⁺ ∧ X) → h^{a+1}(X)`.** -/
theorem exact_sphere_gysinBoundary :
    Function.Exact ((T.h (a + T.ρ (classOf hV))).map (sphereProj hC V X).op)
      (T.gysinBoundary hC hV X a) := fun x ↦ by
  have h1 := T.isIso_σRep V hV (a + T.ι 1) X (hC.suspension.obj V X).property
  have h2 := T.isIso_σ (a + T.ρ (classOf hV)) (sphereObj hC V X)
    (hC.line _ (sphereObj hC V X).property)
  have h3 := T.isIso_σ (a + T.ρ (classOf hV)) X (hC.line _ X.property)
  have hb1 := ConcreteCategory.bijective_of_isIso
    (T.σRep V hV (a + T.ι 1) X (hC.suspension.obj V X).property)
  have hb2 := ConcreteCategory.bijective_of_isIso (T.σ (a + T.ρ (classOf hV)) (sphereObj hC V X)
    (hC.line _ (sphereObj hC V X).property))
  have hb3 := ConcreteCategory.bijective_of_isIso (T.σ (a + T.ρ (classOf hV)) X
    (hC.line _ X.property))
  have hb4 := ConcreteCategory.bijective_of_isIso ((eqToHom (congrArg T.h
    (add_right_comm a (T.ρ (classOf hV)) (T.ι 1)))).app (.op (hC.suspension.obj V X)))
  have hn : ∀ y, T.σ _ (sphereObj hC V X) (hC.line _ (sphereObj hC V X).property)
      ((T.h _).map (sphereProj hC V X).op y) = (T.h _).map (lineMap hC (sphereProj hC V X)).op
        (T.σ (a + T.ρ (classOf hV)) X (hC.line _ X.property) y) := fun y ↦
    ConcreteCategory.congr_hom (T.σ_naturality _ (sphereProj hC V X) _ _) y
  have h4 : T.gysinBoundary hC hV X a x = 0 ↔ (T.h _).map (boundaryHom hC V X).op
      (T.σ _ (sphereObj hC V X) (hC.line _ (sphereObj hC V X).property) x) = 0 := by
    refine (map_eq_zero_iff (T.σRep V hV (a + T.ι 1) X (hC.suspension.obj V X).property).hom
      hb1.1).symm.trans ?_
    refine (iff_of_eq (congrArg (· = 0) (T.gysinBoundary_comp_σRep hC hV X a x))).trans ?_
    exact map_eq_zero_iff ((eqToHom (congrArg T.h
      (add_right_comm a (T.ρ (classOf hV)) (T.ι 1)))).app (.op (hC.suspension.obj V X))).hom hb4.1
  refine h4.trans ((T.exact_lineMap_boundary hC V X _ _).trans ⟨?_, ?_⟩)
  · rintro ⟨w, hw⟩
    obtain ⟨y, rfl⟩ := hb3.2 w
    exact ⟨y, hb2.1 ((hn y).trans hw)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, (hn y).symm⟩

/-- **Exactness of `h^{a+V}(S(V)⁺ ∧ X) → h^{a+1}(X) → h^{a+1+V}(X)`**, where the second map is the
multiplication with the Euler class of `V`. -/
theorem exact_gysinBoundary_euler : Function.Exact (T.gysinBoundary hC hV X a)
    (T.eulerMap hC.suspension hV (a + T.ι 1) X) := fun y ↦ by
  have h1 := T.isIso_σRep V hV (a + T.ι 1) X (hC.suspension.obj V X).property
  have h2 := T.isIso_σ (a + T.ρ (classOf hV)) (sphereObj hC V X)
    (hC.line _ (sphereObj hC V X).property)
  have hb1 := ConcreteCategory.bijective_of_isIso
    (T.σRep V hV (a + T.ι 1) X (hC.suspension.obj V X).property)
  have hb2 := ConcreteCategory.bijective_of_isIso (T.σ (a + T.ρ (classOf hV)) (sphereObj hC V X)
    (hC.line _ (sphereObj hC V X).property))
  have hn : ∀ {b b' : A} (e : b = b') (w : (T.h b).obj (.op (hC.lineObj (sphereObj hC V X)))),
      (eqToHom (congrArg T.h e)).app _ ((T.h b).map (boundaryHom hC V X).op w) =
        (T.h b').map (boundaryHom hC V X).op ((eqToHom (congrArg T.h e)).app _ w) := by
    rintro b _ rfl w
    rfl
  have he := add_right_comm a (T.ρ (classOf hV)) (T.ι 1)
  have hb4 := ConcreteCategory.bijective_of_isIso
    ((eqToHom (congrArg T.h he)).app (.op (hC.lineObj (sphereObj hC V X))))
  refine (T.exact_boundary_zeroHom hC V X _
    (T.σRep V hV (a + T.ι 1) X (hC.suspension.obj V X).property y)).trans ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := hb4.2 w
    obtain ⟨x, rfl⟩ := hb2.2 w
    exact ⟨x, hb1.1 ((T.gysinBoundary_comp_σRep hC hV X a x).trans ((hn he _).trans hw))⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ((T.gysinBoundary_comp_σRep hC hV X a x).trans (hn he _)).symm⟩

/-- **Exactness of `h^a(X) → h^{a+V}(X) → h^{a+V}(S(V)⁺ ∧ X)`**, where the first map is the
multiplication with the Euler class of `V`. -/
theorem exact_euler_sphere : Function.Exact (T.eulerMap hC.suspension hV a X)
    ((T.h (a + T.ρ (classOf hV))).map (sphereProj hC V X).op) := fun y ↦ by
  have h1 := T.isIso_σRep V hV a X (hC.suspension.obj V X).property
  have hb1 := ConcreteCategory.bijective_of_isIso
    (T.σRep V hV a X (hC.suspension.obj V X).property)
  refine (T.exact_zeroHom_sphereProj hC V X _ y).trans ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨x, rfl⟩ := hb1.2 w
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩

/-! ### The Gysin homomorphisms -/

section Total

variable [DecidableEq A] {X}

/-- The equation `σ^V(δ(x)) = q^*(σ(x))`. -/
theorem susp_gysinBoundary (x : (T.h (a + T.ρ (classOf hV))).obj (.op (sphereObj hC V X))) :
    T.susp hC.suspension hV X (.of (fun a ↦ (T.h a).obj (.op X)) _ (T.gysinBoundary hC hV X a x)) =
      T.res (boundaryHom hC V X) (T.lineSusp hC (sphereObj hC V X)
        (.of (fun a ↦ (T.h a).obj (.op (sphereObj hC V X))) _ x)) := by
  rw [susp_of, lineSusp_of, res_of, gysinBoundary_comp_σRep]
  exact of_eqToHom_app T.h (add_right_comm _ _ _) _ _ _

variable {W U : ComplexRep G} [ContinuousSMul G W] [ContinuousSMul G U] (hW : W ∈ 𝒜)
  (φ : (W × V) ≃ₗ[ℂ] U) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)

/-- The collapse map `S(U)⁺ ∧ X → S^W ∧ S(V)⁺ ∧ X` as a morphism of `C`. -/
abbrev collapseHom (X : C.FullSubcategory) :
    sphereObj hC U X ⟶ hC.suspension.obj W (sphereObj hC V X) :=
  ObjectProperty.homMk (collapse X.obj hφ)

/-- **The Gysin homomorphism `⨁ h^b(S(V)⁺ ∧ X) → ⨁ h^b(S(U)⁺ ∧ X)`** for `U ≅ W ⊕ V`. It raises the
degree by `W`. -/
def gysin (X : C.FullSubcategory) : T.Total (sphereObj hC V X) →+ T.Total (sphereObj hC U X) :=
  (T.res (collapseHom hC φ hφ X)).comp (T.susp hC.suspension hW (sphereObj hC V X))

/-- The definition of the Gysin homomorphism. -/
theorem gysin_apply (x : T.Total (sphereObj hC V X)) : T.gysin hC hW φ hφ X x =
    T.res (collapseHom hC φ hφ X) (T.susp hC.suspension hW (sphereObj hC V X) x) := rfl

/-- The Gysin homomorphisms in a degree. -/
def gysinMap (b : A) (X : C.FullSubcategory) : (T.h b).obj (.op (sphereObj hC V X)) →+
    (T.h (b + T.ρ (classOf hW))).obj (.op (sphereObj hC U X)) :=
  (T.σRep W hW b (sphereObj hC V X) (hC.suspension.obj W (sphereObj hC V X)).property ≫
    (T.h _).map (collapseHom hC φ hφ X).op).hom

/-- The Gysin homomorphism on the summand of degree `b`. -/
theorem gysin_of (b : A) (x : (T.h b).obj (.op (sphereObj hC V X))) :
    T.gysin hC hW φ hφ X (.of (fun a ↦ (T.h a).obj (.op (sphereObj hC V X))) b x) =
      .of (fun a ↦ (T.h a).obj (.op (sphereObj hC U X))) _ (T.gysinMap hC hW φ hφ b X x) := by
  rw [gysin_apply, susp_of, res_of]
  rfl

/-- The Gysin homomorphisms are natural in `X`. -/
theorem gysin_naturality {Y : C.FullSubcategory} (f : X ⟶ Y) (y : T.Total (sphereObj hC V Y)) :
    T.gysin hC hW φ hφ X (T.res (sphereMap hC V f) y) =
      T.res (sphereMap hC U f) (T.gysin hC hW φ hφ Y y) := by
  rw [gysin_apply, gysin_apply, susp_naturality, ← res_comp, ← res_comp]
  exact congrArg (fun k : sphereObj hC U X ⟶ hC.suspension.obj W (sphereObj hC V Y) ↦
    T.res k (T.susp hC.suspension hW (sphereObj hC V Y) y))
      (ObjectProperty.hom_ext _ (collapse_naturality hφ f.hom).symm)

/-- **The Gysin homomorphism is compatible with the maps `h^b(X) → h^b(S(V)⁺ ∧ X)`**: the image of
`p_V^*(x)` is `p_U^*(e(W) x)`. -/
theorem gysin_sphereRes (x : T.Total X) : T.gysin hC hW φ hφ X (T.res (sphereProj hC V X) x) =
    T.res (sphereProj hC U X) (T.euler hC.suspension hW X x) := by
  rw [gysin_apply, susp_naturality, euler_apply, ← res_comp, ← res_comp]
  exact DFunLike.congr_fun (T.res_congr (f := collapseHom hC φ hφ X ≫
    suspHom hC.suspension W (sphereProj hC V X))
      (g := sphereProj hC U X ≫ zeroHom hC.suspension W X)
      (collapse_comp_proj hφ)) _

/-- **The Gysin homomorphism is compatible with the boundary homomorphisms `δ`**, on the level of
the suspension isomorphisms. -/
theorem res_boundaryHom_gysin (hU : U ∈ 𝒜) (x : T.Total (sphereObj hC V X)) (y : T.Total X)
    (h : T.susp hC.suspension hV X y =
      T.res (boundaryHom hC V X) (T.lineSusp hC (sphereObj hC V X) x)) :
    T.susp hC.suspension hU X y =
      T.res (boundaryHom hC U X) (T.lineSusp hC (sphereObj hC U X) (T.gysin hC hW φ hφ X x)) := by
  refine T.res_injective (sumHom hC.suspension φ hφ X) ?_
  have h1 : T.res (sumHom hC.suspension φ hφ X) (T.susp hC.suspension hU X y) =
      T.susp hC.suspension hW _ (T.susp hC.suspension hV X y) := by
    rw [← prodHom_comp_congrHom, res_comp, T.susp_congr hC.suspension (prod_mem hW hV) hU φ hφ,
      susp_prod]
  rw [h1, h, susp_naturality, gysin_apply, lineSusp_naturality, lineSusp_susp, ← res_comp,
    ← res_comp, ← res_comp]
  exact DFunLike.congr_fun (T.res_congr (f := suspHom hC.suspension W (boundaryHom hC V X))
    (g := sumHom hC.suspension φ hφ X ≫ boundaryHom hC U X ≫ lineMap hC (collapseHom hC φ hφ X) ≫
      ObjectProperty.homMk (suspensionTwist W (sphereObj hC V X).obj))
        (boundary_comp_collapse φ hφ)) _

/-- **The Gysin homomorphism is compatible with the boundary homomorphisms**: if `x'` in
`h^{a+U}(S(U)⁺ ∧ X)` is the image of `x` in `h^{a+V}(S(V)⁺ ∧ X)`, then `δ_U(x') = δ_V(x)`. -/
theorem gysinBoundary_gysin (hU : U ∈ 𝒜) (x : (T.h (a + T.ρ (classOf hV))).obj
    (.op (sphereObj hC V X)))
    (x' : (T.h (a + T.ρ (classOf hU))).obj (.op (sphereObj hC U X)))
    (h : DirectSum.of (fun a ↦ (T.h a).obj (.op (sphereObj hC U X))) _ x' =
      T.gysin hC hW φ hφ X (.of (fun a ↦ (T.h a).obj (.op (sphereObj hC V X))) _ x)) :
    T.gysinBoundary hC hU X a x' = T.gysinBoundary hC hV X a x := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op X)) _
    (T.susp_injective hC.suspension hU X ?_)
  rw [susp_gysinBoundary, h]
  exact (T.res_boundaryHom_gysin hC hV hW φ hφ hU _ _ (T.susp_gysinBoundary hC hV a x)).symm

/-- The homomorphism `δ` is natural in `X`. -/
theorem gysinBoundary_naturality {Y : C.FullSubcategory} (f : X ⟶ Y)
    (y : (T.h (a + T.ρ (classOf hV))).obj (.op (sphereObj hC V Y))) :
    T.gysinBoundary hC hV X a ((T.h _).map (sphereMap hC V f).op y) =
      (T.h _).map f.op (T.gysinBoundary hC hV Y a y) := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op X)) _
    (T.susp_injective hC.suspension hV X ?_)
  rw [susp_gysinBoundary, ← res_of, ← res_of, lineSusp_naturality, susp_naturality,
    susp_gysinBoundary, ← res_comp, ← res_comp]
  exact congrArg (fun k : hC.suspension.obj V X ⟶ hC.lineObj (sphereObj hC V Y) ↦ T.res k _)
    (ObjectProperty.hom_ext _ (boundary_naturality V f.hom).symm)

end Total

end Gysin

end StableCohomologyTheoryOver

end TopComb

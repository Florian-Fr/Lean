module

public import TopComb.EquivariantHomotopy.StableTheories.SetSmash
public import TopComb.EquivariantHomotopy.StableTheories.StableExtension
public import TopComb.EquivariantHomotopy.StableStemSplitting.MapClasses
public import TopComb.EquivariantHomotopy.StableStemSplitting.StemModule
public import Mathlib.Algebra.Module.PUnit

/-!
# Stable equivariant theories as modules over the Burnside ring

Let `ω₀ᴳ` be the ring of stable equivariant self-maps of spheres, `G` a finite group.

* `StableExtension.onStable_add`: the map `ω₀ᴳ(X; Y) → Hom(F(X), F(Y))` of an extension of a half
  exact functor `F` to stable maps is additive.
* `StableExtension.stemMap`: the endomorphism of `F(X)` given by an element of `ω₀ᴳ`. For the class
  of `f : S^V → S^V` it is the value of the extension on `f ∧ id : S^V ∧ X → S^V ∧ X`.
* `StableHomologyTheory.stemModule`, `StableCohomologyTheory.stemModule`: **the groups of a stable
  equivariant (co-)homology theory are modules over `ω₀ᴳ`**. The induced maps are linear.

This is the second part of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(8.13),
Exercise 9, p. 160.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set

open scoped OnePoint

universe u v w

namespace TopComb

open PointedGSpace

/-! ### The map `ω₀ᴳ(X; Y) → Hom(F(X), F(Y))` -/

namespace StableExtension

section Functorial

variable {G : Type v} [Group G] {C : ObjectProperty (PointedGSpace.{u} G)}
  {hC : IsSuspensionStable C} {𝒟 : Type*} [Category 𝒟] {F : C.FullSubcategory ⥤ 𝒟}
  (E : StableExtension hC F)

/-- The map `ω₀ᴳ(X; Y) → Hom(F(X), F(Y))` is natural in `X` and `Y`. -/
theorem onStable_map {X X' Y Y' : C.FullSubcategory} (f : X' ⟶ X) (g : Y ⟶ Y')
    (z : StableClasses X.obj.smul_pt Y.obj.smul_pt) :
    E.onStable X' Y' (StableClasses.map (map f.hom) (map g.hom) z) =
      F.map f ≫ E.onStable X Y z ≫ F.map g := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  rw [StableClasses.map_stableClass]
  induction c using Quotient.inductionOn with
  | h k =>
    let k' : hC.obj M.rep X ⟶ hC.obj M.rep Y := ObjectProperty.homMk k
    refine (E.onStable_mk M.rep (suspHom hC M.rep f ≫ k' ≫ suspHom hC M.rep g)).trans ?_
    rw [E.act_comp, E.act_comp, E.act_suspHom, E.act_suspHom]
    exact congrArg (fun z ↦ F.map f ≫ z ≫ F.map g) (E.onStable_mk M.rep k').symm

/-- The value on the class of a map `X → Y`. -/
theorem onStable_classOfMap {X Y : C.FullSubcategory} (f : X ⟶ Y) :
    E.onStable X Y (StableClasses.classOfMap X.obj.smul_pt Y.obj.smul_pt (map f.hom)) =
      F.map f := by
  let V : ComplexRep G := ⟨TrivialLine G⟩
  exact (E.onStable_mk V (suspHom hC V f)).trans (E.act_suspHom V f)

end Functorial

section TwoPoints

variable {G : Type u} [Group G]

/-- The set with two elements and trivial action. -/
def TwoPoints (_ : Type u) : Type u := ULift.{u} Bool

instance : Finite (TwoPoints G) := inferInstanceAs (Finite (ULift Bool))

instance : MulAction G (TwoPoints G) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The inclusion of a point in the set with two elements. -/
def pointIncl (G : Type u) [Group G] (b : Bool) : PUnit.{u + 1} →[G] TwoPoints G :=
  ⟨fun _ ↦ ⟨b⟩, fun _ _ ↦ rfl⟩

theorem pointIncl_injective (b : Bool) : Function.Injective (pointIncl G b) := fun _ _ _ ↦ rfl

theorem isCompl_range_pointIncl :
    IsCompl (range (pointIncl G true)) (range (pointIncl G false)) := by
  refine ⟨disjoint_iff_forall_ne.2 ?_, codisjoint_iff.2 (eq_univ_of_forall ?_)⟩
  · rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ h
    exact Bool.noConfusion (congrArg ULift.down h)
  · rintro ⟨_ | _⟩
    · exact Or.inr ⟨PUnit.unit, rfl⟩
    · exact Or.inl ⟨PUnit.unit, rfl⟩

end TwoPoints

section Additive

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsTransferStable C) {𝒟 : Type*} [Category 𝒟]
  [Preadditive 𝒟] {F : C.FullSubcategory ⥤ 𝒟} (E : StableExtension hC.suspension F)

/-- **The map `ω₀ᴳ(X; Y) → Hom(F(X), F(Y))` is additive** for each half exact homotopy functor
`F`. -/
theorem onStable_add (hF : IsHalfExact F) {X Y : C.FullSubcategory}
    (z w : StableClasses X.obj.smul_pt Y.obj.smul_pt) :
    E.onStable X Y (z + w) = E.onStable X Y z + E.onStable X Y w := by
  let Z := hC.obj (TwoPoints G) Y
  let j : Bool → (Y ⟶ Z) := fun b ↦
    ObjectProperty.homMk (SetSmash.point (pointIncl G b PUnit.unit) (fun _ ↦ rfl) Y.obj)
  let r : Bool → (Z ⟶ Z) := fun b ↦ hC.projHom (pointIncl_injective b) Y ≫
    hC.mapHom (pointIncl G b) Y
  let k : Z ⟶ Y := ObjectProperty.homMk (SetSmash.fold (TwoPoints G) Y.obj)
  have hr : F.map (r true) + F.map (r false) = 𝟙 _ :=
    hF.map_proj_add_map_proj hC (pointIncl_injective true) (pointIncl_injective false)
      isCompl_range_pointIncl Y
  have hjk : ∀ b, j b ≫ k = 𝟙 Y := fun b ↦
    ObjectProperty.hom_ext _
      (SetSmash.point_comp_fold (pointIncl G b PUnit.unit) (fun _ ↦ rfl) Y.obj)
  have h1 : ∀ b, j b ≫ r b = j b := fun b ↦ ObjectProperty.hom_ext _ (hom_ext_apply fun y ↦
    congrArg (map (SetSmash.map (pointIncl G b) Y.obj)).1
      (SetSmash.proj_mk_apply (pointIncl_injective b) PUnit.unit y))
  have h0 : ∀ b b', b' ≠ b → (j b ≫ r b').hom = constHom _ _ := fun b b' h ↦
    hom_ext_apply fun y ↦ (congrArg (map (SetSmash.map (pointIncl G b') Y.obj)).1
      (SetSmash.proj_mk_of_forall_ne (pointIncl_injective b')
        (fun _ hs ↦ h (congrArg ULift.down hs)) y)).trans
          (map (SetSmash.map (pointIncl G b') Y.obj)).2
  let i := PointedEquivariantMap.id G X.obj.pt
  let Φ : StableClasses X.obj.smul_pt Z.obj.smul_pt :=
    StableClasses.map i (map (j true).hom) z + StableClasses.map i (map (j false).hom) w
  -- composition with a map of `2⁺ ∧ Y`
  have hc : ∀ {Y₁ Y₂ : C.FullSubcategory} (g : Y₁ ⟶ Y₂)
      (z : StableClasses X.obj.smul_pt Y₁.obj.smul_pt),
      E.onStable X Y₂ (StableClasses.map i (map g.hom) z) = E.onStable X Y₁ z ≫ F.map g :=
    fun g z ↦ (E.onStable_map (𝟙 X) g z).trans (by rw [F.map_id, Category.id_comp])
  have hΦk : StableClasses.map i (map k.hom) Φ = z + w := by
    have h2 : ∀ b (z : StableClasses X.obj.smul_pt Y.obj.smul_pt),
        StableClasses.map i (map k.hom) (StableClasses.map i (map (j b).hom) z :
          StableClasses X.obj.smul_pt Z.obj.smul_pt) = z := fun b z ↦
      (StableClasses.map_map _ _ _ _ z).trans ((congrArg
        (fun g : Y ⟶ Y ↦ StableClasses.map i (map g.hom) z) (hjk b)).trans
          (StableClasses.map_id z))
    rw [StableClasses.map_add, h2 true, h2 false]
  have h3 : ∀ b (z : StableClasses X.obj.smul_pt Y.obj.smul_pt),
      (StableClasses.map i (map (r b).hom) (StableClasses.map i (map (j b).hom) z :
        StableClasses X.obj.smul_pt Z.obj.smul_pt) : StableClasses X.obj.smul_pt Z.obj.smul_pt) =
          StableClasses.map i (map (j b).hom) z := fun b z ↦
    (StableClasses.map_map _ _ _ _ z).trans (congrArg
      (fun g : Y ⟶ Z ↦ StableClasses.map i (map g.hom) z) (h1 b))
  have h4 : ∀ b b', b' ≠ b → ∀ (z : StableClasses X.obj.smul_pt Y.obj.smul_pt),
      (StableClasses.map i (map (r b').hom) (StableClasses.map i (map (j b).hom) z :
        StableClasses X.obj.smul_pt Z.obj.smul_pt) : StableClasses X.obj.smul_pt Z.obj.smul_pt) =
          0 := fun b b' h z ↦
    (StableClasses.map_map _ _ _ _ z).trans ((congrArg
      (fun g : Y.obj ⟶ Z.obj ↦ StableClasses.map i (map g) z) (h0 b b' h)).trans
        (StableClasses.map_const_right _ z))
  have hT : E.onStable X Z Φ ≫ F.map (r true) = E.onStable X Y z ≫ F.map (j true) := by
    rw [← hc, StableClasses.map_add, h3, h4 false true (by decide), add_zero, hc]
  have hB : E.onStable X Z Φ ≫ F.map (r false) = E.onStable X Y w ≫ F.map (j false) := by
    rw [← hc, StableClasses.map_add, h3, h4 true false (by decide), zero_add, hc]
  rw [← hΦk, hc, ← Category.comp_id (E.onStable X Z Φ), ← hr, Preadditive.comp_add, hT, hB,
    Preadditive.add_comp, Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp, hjk, hjk,
    F.map_id, Category.comp_id, Category.comp_id]

end Additive

/-! ### The action of `ω₀ᴳ` -/

section Stem

variable {G : Type v} [Group G] {C : ObjectProperty (PointedGSpace.{u} G)}
  {hC : IsSuspensionStable C} {𝒟 : Type*} [Category 𝒟] {F : C.FullSubcategory ⥤ 𝒟}
  (E : StableExtension hC F)

/-- The map `f ∧ id : S^V ∧ X → S^V ∧ X` of a pointed `G`-map `f : S^V → S^V`. -/
def smashHom (hC : IsSuspensionStable C) (V : ComplexRep G) (f : SphereSelfMap G V)
    (X : C.FullSubcategory) : hC.obj V X ⟶ hC.obj V X :=
  ObjectProperty.homMk (sphereSmashSpace X.obj.smul_pt f)

/-- **The endomorphism of `F(X)`** given by an element of `ω₀ᴳ`. -/
def stemMap (X : C.FullSubcategory) (a : StableStem G) : F.obj X ⟶ F.obj X :=
  E.onStable X X (StableClasses.stemSMul a
    (StableClasses.classOfMap X.obj.smul_pt X.obj.smul_pt (.id G X.obj.pt)))

/-- For `f : S^V → S^V` the endomorphism of `F(X)` is given by `f ∧ id : S^V ∧ X → S^V ∧ X`. -/
theorem stemMap_stemClass (X : C.FullSubcategory) (V : ComplexRep G) (f : SphereSelfMap G V) :
    E.stemMap X (stemClass f) = E.act V (smashHom hC V f X) := by
  rw [stemMap, ← StableClasses.stableClass_mk_repSmashMap (V := V),
    stemSMul_stableClass]
  refine Eq.trans (congrArg (fun g ↦ E.onStable X X (stableClass (V := V)
    (PointedEquivariantHomotopyClasses.mk g))) ?_) (E.onStable_mk V (smashHom hC V f X))
  exact Smash.map_ext fun _ _ ↦ rfl

/-- The product of a stable class with an element of `ω₀ᴳ`. -/
theorem onStable_stemSMul {X Y : C.FullSubcategory} (a : StableStem G)
    (z : StableClasses X.obj.smul_pt Y.obj.smul_pt) :
    E.onStable X Y (StableClasses.stemSMul a z) = E.onStable X Y z ≫ E.stemMap Y a := by
  obtain ⟨M, f, -, c, -, rfl, -, rfl, -⟩ :=
    exists_common_stemClass_stableClass a a z z
  let V : ComplexRep G := ⟨TrivialLine G × M.Space⟩
  rw [stemSMul_stableClass, E.stemMap_stemClass Y V f]
  induction c using Quotient.inductionOn with
  | h k =>
    let k' : hC.obj V X ⟶ hC.obj V Y := ObjectProperty.homMk k
    refine (E.onStable_mk V (k' ≫ smashHom hC V f Y)).trans ?_
    rw [E.act_comp]
    exact congrArg (· ≫ _) (E.onStable_mk V k').symm

/-- The product of a stable class with an element of `ω₀ᴳ`, on the other side. -/
theorem onStable_stemSMul' {X Y : C.FullSubcategory} (a : StableStem G)
    (z : StableClasses X.obj.smul_pt Y.obj.smul_pt) :
    E.onStable X Y (StableClasses.stemSMul a z) = E.stemMap X a ≫ E.onStable X Y z := by
  obtain ⟨M, f, -, c, -, rfl, -, rfl, -⟩ :=
    exists_common_stemClass_stableClass a a z z
  let V : ComplexRep G := ⟨TrivialLine G × M.Space⟩
  rw [stemSMul_stableClass', E.stemMap_stemClass X V f]
  induction c using Quotient.inductionOn with
  | h k =>
    let k' : hC.obj V X ⟶ hC.obj V Y := ObjectProperty.homMk k
    refine (E.onStable_mk V (smashHom hC V f X ≫ k')).trans ?_
    rw [E.act_comp]
    exact congrArg (_ ≫ ·) (E.onStable_mk V k').symm

theorem stemMap_one (X : C.FullSubcategory) : E.stemMap X 1 = 𝟙 _ := by
  rw [stemMap, StableClasses.one_stemSMul]
  exact (E.onStable_classOfMap (𝟙 X)).trans (F.map_id X)

theorem stemMap_mul (X : C.FullSubcategory) (a b : StableStem G) :
    E.stemMap X (a * b) = E.stemMap X b ≫ E.stemMap X a := by
  rw [stemMap, StableClasses.mul_stemSMul, E.onStable_stemSMul]
  rfl

/-- The endomorphisms given by `ω₀ᴳ` commute with the maps induced by stable maps. -/
theorem stemMap_naturality {X Y : C.FullSubcategory} (a : StableStem G)
    (z : StableClasses X.obj.smul_pt Y.obj.smul_pt) :
    E.stemMap X a ≫ E.onStable X Y z = E.onStable X Y z ≫ E.stemMap Y a :=
  (E.onStable_stemSMul' a z).symm.trans (E.onStable_stemSMul a z)

/-- The endomorphisms given by `ω₀ᴳ` commute with induced maps. -/
theorem stemMap_comp_map {X Y : C.FullSubcategory} (a : StableStem G) (f : X ⟶ Y) :
    E.stemMap X a ≫ F.map f = F.map f ≫ E.stemMap Y a := by
  rw [← E.onStable_classOfMap f]
  exact E.stemMap_naturality a _

end Stem

section StemAdditive

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsTransferStable C) {𝒟 : Type*} [Category 𝒟]
  [Preadditive 𝒟] {F : C.FullSubcategory ⥤ 𝒟} (E : StableExtension hC.suspension F)

theorem stemMap_add (hF : IsHalfExact F) (X : C.FullSubcategory) (a b : StableStem G) :
    E.stemMap X (a + b) = E.stemMap X a + E.stemMap X b := by
  rw [stemMap, StableClasses.add_stemSMul, E.onStable_add hC hF]
  rfl

end StemAdditive

end StableExtension

/-! ### The module structures -/

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsTransferStable C) {A : Type*}
  [AddCommGroup A]

namespace StableHomologyTheory

variable (T : StableHomologyTheory.{u, u, w} C A)

/-- **The groups of a stable equivariant homology theory as modules over `ω₀ᴳ`** (T. tom Dieck,
*Transformation Groups*, II.(8.13), Exercise 9, p. 160). The class of `f : S^V → S^V` acts by the
map which `f ∧ id : S^V ∧ X → S^V ∧ X` induces under `h_a(X) ≅ h_{a+V}(S^V ∧ X)`, see
`stem_smul_stemClass`. -/
@[implicit_reducible]
def stemModule (a : A) (X : C.FullSubcategory) : Module (StableStem G) ((T.h a).obj X) where
  smul s x := (T.extension hC.suspension a).stemMap X s x
  one_smul x := congrArg (fun f ↦ f.hom x) ((T.extension hC.suspension a).stemMap_one X)
  mul_smul s t x := congrArg (fun f ↦ f.hom x) ((T.extension hC.suspension a).stemMap_mul X s t)
  smul_zero s := map_zero ((T.extension hC.suspension a).stemMap X s).hom
  smul_add s := map_add ((T.extension hC.suspension a).stemMap X s).hom
  add_smul s t x := congrArg (fun f ↦ f.hom x)
    ((T.extension hC.suspension a).stemMap_add hC (T.isHalfExact hC.point a) X s t)
  zero_smul x := by
    have h := (T.extension hC.suspension a).stemMap_add hC (T.isHalfExact hC.point a) X 0 0
    rw [add_zero, left_eq_add] at h
    exact congrArg (fun f ↦ f.hom x) h

/-- The product with the class of `f : S^V → S^V`, after suspension by `S^V`, is the map induced by
`f ∧ id : S^V ∧ X → S^V ∧ X`. -/
theorem stem_smul_stemClass (a : A) (X : C.FullSubcategory) (V : ComplexRep G)
    (f : SphereSelfMap G V) (x : (T.h a).obj X) :
    letI := T.stemModule hC a X
    T.σRep V a X (hC.suspension.obj V X).property (stemClass f • x) =
      (T.h (a + T.ρ V.repClass)).map (StableExtension.smashHom hC.suspension V f X)
        (T.σRep V a X (hC.suspension.obj V X).property x) := by
  have := T.isIso_σRep V a X (hC.suspension.obj V X).property
  have h := (T.extension hC.suspension a).stemMap_stemClass X V f
  have h1 : (T.extension hC.suspension a).stemMap X (stemClass f) ≫
      T.σRep V a X (hC.suspension.obj V X).property =
        T.σRep V a X (hC.suspension.obj V X).property ≫
          (T.h (a + T.ρ V.repClass)).map (StableExtension.smashHom hC.suspension V f X) := by
    rw [h, ← IsIso.eq_comp_inv, Category.assoc]
    rfl
  exact congrArg (fun f ↦ f.hom x) h1

/-- The induced maps are linear over `ω₀ᴳ`. -/
theorem map_stem_smul (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) (s : StableStem G)
    (x : (T.h a).obj X) :
    letI := T.stemModule hC a X
    letI := T.stemModule hC a Y
    (T.h a).map f (s • x) = s • (T.h a).map f x :=
  congrArg (fun f ↦ f.hom x) ((T.extension hC.suspension a).stemMap_comp_map s f)

end StableHomologyTheory

namespace StableCohomologyTheory

variable (T : StableCohomologyTheory.{u, u, w} C A)

/-- **The groups of a stable equivariant cohomology theory as modules over `ω₀ᴳ`** (T. tom Dieck,
*Transformation Groups*, II.(8.13), Exercise 9, p. 160). The class of `f : S^V → S^V` acts by the
map which `f ∧ id : S^V ∧ X → S^V ∧ X` induces under `h^a(X) ≅ h^{a+V}(S^V ∧ X)`, see
`stem_smul_stemClass`. -/
@[implicit_reducible]
def stemModule (a : A) (X : C.FullSubcategory) : Module (StableStem G) ((T.h a).obj (.op X)) where
  smul s x := ((T.extension hC.suspension a).stemMap X s).unop x
  one_smul x := congrArg (fun f ↦ f.unop.hom x) ((T.extension hC.suspension a).stemMap_one X)
  mul_smul s t x := (congrArg (fun s ↦ ((T.extension hC.suspension a).stemMap X s).unop x)
    (mul_comm s t)).trans (congrArg (fun f ↦ f.unop.hom x)
      ((T.extension hC.suspension a).stemMap_mul X t s))
  smul_zero s := map_zero ((T.extension hC.suspension a).stemMap X s).unop.hom
  smul_add s := map_add ((T.extension hC.suspension a).stemMap X s).unop.hom
  add_smul s t x := congrArg (fun f ↦ f.unop.hom x)
    ((T.extension hC.suspension a).stemMap_add hC (T.isHalfExact hC.point a) X s t)
  zero_smul x := by
    have h := (T.extension hC.suspension a).stemMap_add hC (T.isHalfExact hC.point a) X 0 0
    rw [add_zero, left_eq_add] at h
    exact congrArg (fun f ↦ f.unop.hom x) h

/-- The product with the class of `f : S^V → S^V`, after suspension by `S^V`, is the map induced by
`f ∧ id : S^V ∧ X → S^V ∧ X`. -/
theorem stem_smul_stemClass (a : A) (X : C.FullSubcategory) (V : ComplexRep G)
    (f : SphereSelfMap G V) (x : (T.h a).obj (.op X)) :
    letI := T.stemModule hC a X
    T.σRep V a X (hC.suspension.obj V X).property (stemClass f • x) =
      (T.h (a + T.ρ V.repClass)).map (StableExtension.smashHom hC.suspension V f X).op
        (T.σRep V a X (hC.suspension.obj V X).property x) := by
  have := T.isIso_σRep V a X (hC.suspension.obj V X).property
  have h := (T.extension hC.suspension a).stemMap_stemClass X V f
  have h1 : ((T.extension hC.suspension a).stemMap X (stemClass f)).unop ≫
      T.σRep V a X (hC.suspension.obj V X).property =
        T.σRep V a X (hC.suspension.obj V X).property ≫
          (T.h (a + T.ρ V.repClass)).map (StableExtension.smashHom hC.suspension V f X).op := by
    rw [h, ← IsIso.eq_comp_inv, Category.assoc]
    rfl
  exact congrArg (fun f ↦ f.hom x) h1

/-- The induced maps are linear over `ω₀ᴳ`. -/
theorem map_stem_smul (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) (s : StableStem G)
    (y : (T.h a).obj (.op Y)) :
    letI := T.stemModule hC a X
    letI := T.stemModule hC a Y
    (T.h a).map f.op (s • y) = s • (T.h a).map f.op y :=
  (congrArg (fun f ↦ f.unop.hom y) ((T.extension hC.suspension a).stemMap_comp_map s f)).symm

end StableCohomologyTheory

end TopComb

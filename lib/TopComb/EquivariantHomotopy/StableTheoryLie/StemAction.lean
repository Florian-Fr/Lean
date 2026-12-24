module

public import TopComb.EquivariantHomotopy.StableStemLie.BurnsideIso
public import TopComb.EquivariantHomotopy.StableTheoryLie.StableExtension

/-!
# Stable theories over a class of representations as modules over `ω₀ᴳ`

Let `𝒜` be a class of complex representations of a group `G`, and let `ω₀ᴳ` be the ring of stable
self-maps of `S⁰` over `𝒜` (`TopComb.StableStemOver`).

* `TopComb.StableExtensionOver.stemMap`: the endomorphism of `F(X)` given by an element of `ω₀ᴳ`.
  For the class of `f : S^V → S^V` it is the value of the extension on `f ∧ id : S^V ∧ X → S^V ∧ X`.
* `TopComb.StableHomologyTheoryOver.stemModule`, `TopComb.StableCohomologyTheoryOver.stemModule`:
  **the groups of a stable equivariant (co-)homology theory over `𝒜` are modules over `ω₀ᴳ`**. The
  maps induced by stable maps, in particular by pointed `G`-maps, and the natural transformations of
  theories are linear.
* `TopComb.StableHomologyTheoryOver.burnsideModule`,
  `TopComb.StableCohomologyTheoryOver.burnsideModule`: for a compact Lie group `G` and the class of
  the continuous representations the groups are modules over the Burnside ring `A(G) ≅ ω₀ᴳ`.

This is the second part of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(8.13),
Exercise 9, p. 160, for compact Lie groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

universe u v w

namespace TopComb

open PointedGSpace ComplexRep AdmissibleReps StableClassesOver

/-! ### The action of `ω₀ᴳ` -/

namespace StableExtensionOver

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}
  {𝒟 : Type*} [Category 𝒟] {F : C.FullSubcategory ⥤ 𝒟} (E : StableExtensionOver 𝒜 F)

/-- **The endomorphism of `F(X)`** given by an element of `ω₀ᴳ`. -/
def stemMap (X : C.FullSubcategory) (s : StableStemOver 𝒜) : F.obj X ⟶ F.obj X :=
  E.onStable X X (stemHom 𝒜 X.obj.smul_pt s)

/-- For `f : S^V → S^V` the endomorphism of `F(X)` is given by `f ∧ id : S^V ∧ X → S^V ∧ X`. -/
theorem stemMap_stemClassOver (X : C.FullSubcategory) {V : ComplexRep G} (hV : V ∈ 𝒜)
    (f : SphereSelfMap G V) :
    E.stemMap X (stemClassOver hV f) = E.act V hV (sphereSmashSpace X.obj.smul_pt f) :=
  (congrArg (E.onStable X X) (stemHom_stemClassOver hV f)).trans
    (E.onStable_stableClassOver hV _)

theorem stemMap_one (X : C.FullSubcategory) : E.stemMap X 1 = 𝟙 _ :=
  (congrArg (E.onStable X X) (map_one (stemHom 𝒜 X.obj.smul_pt))).trans
    ((E.onStable_ofMap (𝟙 X)).trans (F.map_id X))

theorem stemMap_mul (X : C.FullSubcategory) (s t : StableStemOver 𝒜) :
    E.stemMap X (s * t) = E.stemMap X t ≫ E.stemMap X s :=
  (congrArg (E.onStable X X) (map_mul (stemHom 𝒜 X.obj.smul_pt) s t)).trans (E.onStable_comp _ _)

/-- The endomorphisms given by `ω₀ᴳ` commute with the maps induced by stable maps. -/
theorem stemMap_naturality {X Y : C.FullSubcategory} (s : StableStemOver 𝒜)
    (z : StableClassesOver 𝒜 X.obj.smul_pt Y.obj.smul_pt) :
    E.stemMap X s ≫ E.onStable X Y z = E.onStable X Y z ≫ E.stemMap Y s := by
  rw [stemMap, stemMap, ← onStable_comp, ← onStable_comp, stemHom_comp]

/-- The endomorphisms given by `ω₀ᴳ` commute with induced maps. -/
theorem stemMap_comp_map {X Y : C.FullSubcategory} (s : StableStemOver 𝒜) (f : X ⟶ Y) :
    E.stemMap X s ≫ F.map f = F.map f ≫ E.stemMap Y s := by
  rw [← E.onStable_ofMap f]
  exact E.stemMap_naturality s _

theorem stemMap_add [Preadditive 𝒟] (hC : IsActionStable 𝒜 C) (hF : IsHalfExact F)
    (X : C.FullSubcategory) (s t : StableStemOver 𝒜) :
    E.stemMap X (s + t) = E.stemMap X s + E.stemMap X t :=
  (congrArg (E.onStable X X) (map_add (stemHom 𝒜 X.obj.smul_pt) s t)).trans
    (E.onStable_add hC hF _ _)

theorem stemMap_zero [Preadditive 𝒟] (hC : IsActionStable 𝒜 C) (hF : IsHalfExact F)
    (X : C.FullSubcategory) : E.stemMap X 0 = 0 := by
  have h := E.stemMap_add hC hF X 0 0
  rwa [add_zero, left_eq_add] at h

end StableExtensionOver

/-! ### The module structures -/

section Modules

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}
  (hC : IsActionStable 𝒜 C) {A : Type*} [AddCommGroup A]

/-- The map `f ∧ id : S^V ∧ X → S^V ∧ X` of a pointed `G`-map `f : S^V → S^V`, as a morphism of the
class `C`. -/
def smashSpaceHom {V : ComplexRep G} (f : SphereSelfMap G V) (X : C.FullSubcategory)
    (hX : C ((suspension V).obj X.obj)) :
    (⟨_, hX⟩ : C.FullSubcategory) ⟶ ⟨_, hX⟩ :=
  ObjectProperty.homMk (X := (⟨(suspension V).obj X.obj, hX⟩ : C.FullSubcategory))
    (Y := ⟨(suspension V).obj X.obj, hX⟩) (sphereSmashSpace X.obj.smul_pt f)

namespace StableHomologyTheoryOver

variable (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A)

/-- **The groups of a stable equivariant homology theory as modules over `ω₀ᴳ`** (T. tom Dieck,
*Transformation Groups*, II.(8.13), Exercise 9, p. 160), over a class of representations. The class
of `f : S^V → S^V` acts by the map which `f ∧ id : S^V ∧ X → S^V ∧ X` induces under
`h_a(X) ≅ h_{a+V}(S^V ∧ X)`, see `TopComb.StableHomologyTheoryOver.stem_smul_stemClassOver`. -/
@[implicit_reducible]
def stemModule (a : A) (X : C.FullSubcategory) : Module (StableStemOver 𝒜) ((T.h a).obj X) where
  smul s x := (T.extension hC.suspension a).stemMap X s x
  one_smul x := congrArg (fun f ↦ f.hom x) ((T.extension hC.suspension a).stemMap_one X)
  mul_smul s t x := congrArg (fun f ↦ f.hom x) ((T.extension hC.suspension a).stemMap_mul X s t)
  smul_zero s := map_zero ((T.extension hC.suspension a).stemMap X s).hom
  smul_add s := map_add ((T.extension hC.suspension a).stemMap X s).hom
  add_smul s t x := congrArg (fun f ↦ f.hom x)
    ((T.extension hC.suspension a).stemMap_add hC (T.isHalfExact hC.point a) X s t)
  zero_smul x := congrArg (fun f ↦ f.hom x)
    ((T.extension hC.suspension a).stemMap_zero hC (T.isHalfExact hC.point a) X)

/-- The product with the class of `f : S^V → S^V`, after suspension by `S^V`, is the map induced by
`f ∧ id : S^V ∧ X → S^V ∧ X`. -/
theorem stem_smul_stemClassOver (a : A) (X : C.FullSubcategory) {V : ComplexRep G} (hV : V ∈ 𝒜)
    (f : SphereSelfMap G V) (x : (T.h a).obj X) :
    letI := T.stemModule hC a X
    T.σRep V hV a X (hC.suspension V hV _ X.property) (stemClassOver hV f • x) =
      (T.h (a + T.ρ (classOf hV))).map (smashSpaceHom f X _)
        (T.σRep V hV a X (hC.suspension V hV _ X.property) x) := by
  have := T.isIso_σRep V hV a X (hC.suspension V hV _ X.property)
  have h := (T.extension hC.suspension a).stemMap_stemClassOver X hV f
  have h1 : (T.extension hC.suspension a).stemMap X (stemClassOver hV f) ≫
      T.σRep V hV a X (hC.suspension V hV _ X.property) =
        T.σRep V hV a X (hC.suspension V hV _ X.property) ≫ (T.h (a + T.ρ (classOf hV))).map
          (smashSpaceHom f X _) := by
    rw [h, ← IsIso.eq_comp_inv, Category.assoc]
    rfl
  exact congrArg (fun f ↦ f.hom x) h1

/-- **The maps `h_a(X) → h_a(Y)` which are induced by stable maps are linear** over `ω₀ᴳ`. -/
theorem onStable_stem_smul (a : A) {X Y : C.FullSubcategory}
    (z : StableClassesOver 𝒜 X.obj.smul_pt Y.obj.smul_pt) (s : StableStemOver 𝒜)
    (x : (T.h a).obj X) :
    letI := T.stemModule hC a X
    letI := T.stemModule hC a Y
    (T.extension hC.suspension a).onStable X Y z (s • x) =
      s • (T.extension hC.suspension a).onStable X Y z x :=
  congrArg (fun f ↦ f.hom x) ((T.extension hC.suspension a).stemMap_naturality s z)

/-- The induced maps are linear over `ω₀ᴳ`. -/
theorem map_stem_smul (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) (s : StableStemOver 𝒜)
    (x : (T.h a).obj X) :
    letI := T.stemModule hC a X
    letI := T.stemModule hC a Y
    (T.h a).map f (s • x) = s • (T.h a).map f x :=
  congrArg (fun f ↦ f.hom x) ((T.extension hC.suspension a).stemMap_comp_map s f)

variable {T}

/-- **Natural transformations of stable homology theories commute with the maps which are induced by
stable maps.** -/
theorem Transformation.comp_onStable {S : StableHomologyTheoryOver.{u, v, w} 𝒜 C A}
    {hρ : S.ρ = T.ρ} {hι : S.ι = T.ι} (t : Transformation S T hρ hι)
    (hC : IsSuspensionStableOver 𝒜 C) (a : A) {X Y : C.FullSubcategory}
    (z : StableClassesOver 𝒜 X.obj.smul_pt Y.obj.smul_pt) :
    (S.extension hC a).onStable X Y z ≫ (t.t a).app Y =
      (t.t a).app X ≫ (T.extension hC a).onStable X Y z := by
  induction z using stableClassOver_induction with | _ V hV c
  rw [StableExtensionOver.onStable_stableClassOver, StableExtensionOver.onStable_stableClassOver]
  induction c using Quotient.inductionOn with
  | h f =>
    have := S.isIso_σRep V hV a Y (hC V hV _ Y.property)
    have := T.isIso_σRep V hV a Y (hC V hV _ Y.property)
    change (S.σRep V hV a X _ ≫ (S.h _).map _ ≫ inv (S.σRep V hV a Y _)) ≫ (t.t a).app Y =
      (t.t a).app X ≫ T.σRep V hV a X _ ≫ (T.h _).map _ ≫ inv (T.σRep V hV a Y _)
    have h1 := t.σRep_comm V hV a X (hC V hV _ X.property)
    have h2 := t.σRep_comm V hV a Y (hC V hV _ Y.property)
    have h3 : T.h (a + T.ρ (classOf hV)) = T.h (a + S.ρ (classOf hV)) := by rw [hρ]
    rw [← cancel_mono (T.σRep V hV a Y (hC V hV _ Y.property)),
      ← cancel_mono ((eqToHom h3).app _)]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rw [← h2, IsIso.inv_hom_id_assoc, NatTrans.naturality, reassoc_of% h1]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    exact ((eqToHom h3).naturality _).symm

/-- **Natural transformations of stable homology theories are linear** over `ω₀ᴳ`. -/
theorem Transformation.map_stem_smul {S : StableHomologyTheoryOver.{u, v, w} 𝒜 C A}
    {hρ : S.ρ = T.ρ} {hι : S.ι = T.ι} (t : Transformation S T hρ hι) (a : A)
    (X : C.FullSubcategory) (s : StableStemOver 𝒜) (x : (S.h a).obj X) :
    letI := S.stemModule hC a X
    letI := T.stemModule hC a X
    (t.t a).app X (s • x) = s • (t.t a).app X x :=
  congrArg (fun f ↦ f.hom x) (t.comp_onStable hC.suspension a (stemHom 𝒜 X.obj.smul_pt s))

end StableHomologyTheoryOver

namespace StableCohomologyTheoryOver

variable (T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A)

/-- **The groups of a stable equivariant cohomology theory as modules over `ω₀ᴳ`** (T. tom Dieck,
*Transformation Groups*, II.(8.13), Exercise 9, p. 160), over a class of representations. The class
of `f : S^V → S^V` acts by the map which `f ∧ id : S^V ∧ X → S^V ∧ X` induces under
`h^a(X) ≅ h^{a+V}(S^V ∧ X)`, see `TopComb.StableCohomologyTheoryOver.stem_smul_stemClassOver`. -/
@[implicit_reducible]
def stemModule (a : A) (X : C.FullSubcategory) :
    Module (StableStemOver 𝒜) ((T.h a).obj (.op X)) where
  smul s x := ((T.extension hC.suspension a).stemMap X s).unop x
  one_smul x := congrArg (fun f ↦ f.unop.hom x) ((T.extension hC.suspension a).stemMap_one X)
  mul_smul s t x := congrArg (fun f ↦ f.unop.hom x)
    ((congrArg _ (mul_comm s t)).trans ((T.extension hC.suspension a).stemMap_mul X t s))
  smul_zero s := map_zero ((T.extension hC.suspension a).stemMap X s).unop.hom
  smul_add s := map_add ((T.extension hC.suspension a).stemMap X s).unop.hom
  add_smul s t x := congrArg (fun f ↦ f.unop.hom x)
    ((T.extension hC.suspension a).stemMap_add hC (T.isHalfExact hC.point a) X s t)
  zero_smul x := congrArg (fun f ↦ f.unop.hom x)
    ((T.extension hC.suspension a).stemMap_zero hC (T.isHalfExact hC.point a) X)

/-- The product with the class of `f : S^V → S^V`, after suspension by `S^V`, is the map induced by
`f ∧ id : S^V ∧ X → S^V ∧ X`. -/
theorem stem_smul_stemClassOver (a : A) (X : C.FullSubcategory) {V : ComplexRep G} (hV : V ∈ 𝒜)
    (f : SphereSelfMap G V) (x : (T.h a).obj (.op X)) :
    letI := T.stemModule hC a X
    T.σRep V hV a X (hC.suspension V hV _ X.property) (stemClassOver hV f • x) =
      (T.h (a + T.ρ (classOf hV))).map (smashSpaceHom f X _).op
        (T.σRep V hV a X (hC.suspension V hV _ X.property) x) := by
  have := T.isIso_σRep V hV a X (hC.suspension V hV _ X.property)
  have h := congrArg Quiver.Hom.unop
    ((T.extension hC.suspension a).stemMap_stemClassOver X hV f)
  have h1 : ((T.extension hC.suspension a).stemMap X (stemClassOver hV f)).unop ≫
      T.σRep V hV a X (hC.suspension V hV _ X.property) =
        T.σRep V hV a X (hC.suspension V hV _ X.property) ≫ (T.h (a + T.ρ (classOf hV))).map
          (smashSpaceHom f X _).op := by
    rw [h, ← IsIso.eq_comp_inv, Category.assoc]
    rfl
  exact congrArg (fun f ↦ f.hom x) h1

/-- **The maps `h^a(Y) → h^a(X)` which are induced by stable maps are linear** over `ω₀ᴳ`. -/
theorem onStable_stem_smul (a : A) {X Y : C.FullSubcategory}
    (z : StableClassesOver 𝒜 X.obj.smul_pt Y.obj.smul_pt) (s : StableStemOver 𝒜)
    (y : (T.h a).obj (.op Y)) :
    letI := T.stemModule hC a X
    letI := T.stemModule hC a Y
    let φ : (T.h a).obj (.op Y) ⟶ (T.h a).obj (.op X) :=
      ((T.extension hC.suspension a).onStable X Y z).unop
    φ (s • y) = s • φ y :=
  (congrArg (fun f ↦ f.unop.hom y) ((T.extension hC.suspension a).stemMap_naturality s z)).symm

/-- The induced maps are linear over `ω₀ᴳ`. -/
theorem map_stem_smul (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) (s : StableStemOver 𝒜)
    (y : (T.h a).obj (.op Y)) :
    letI := T.stemModule hC a X
    letI := T.stemModule hC a Y
    (T.h a).map f.op (s • y) = s • (T.h a).map f.op y :=
  (congrArg (fun f ↦ f.unop.hom y) ((T.extension hC.suspension a).stemMap_comp_map s f)).symm

variable {T}

/-- **Natural transformations of stable cohomology theories commute with the maps which are induced
by stable maps.** -/
theorem Transformation.comp_onStable {S : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A}
    {hρ : S.ρ = T.ρ} {hι : S.ι = T.ι} (t : Transformation S T hρ hι)
    (hC : IsSuspensionStableOver 𝒜 C) (a : A) {X Y : C.FullSubcategory}
    (z : StableClassesOver 𝒜 X.obj.smul_pt Y.obj.smul_pt) :
    ((S.extension hC a).onStable X Y z).unop ≫ (t.t a).app (.op X) =
      (t.t a).app (.op Y) ≫ ((T.extension hC a).onStable X Y z).unop := by
  induction z using stableClassOver_induction with | _ V hV c
  rw [StableExtensionOver.onStable_stableClassOver, StableExtensionOver.onStable_stableClassOver]
  induction c using Quotient.inductionOn with
  | h f =>
    have := S.isIso_σRep V hV a X (hC V hV _ X.property)
    have := T.isIso_σRep V hV a X (hC V hV _ X.property)
    change (S.σRep V hV a Y _ ≫ (S.h _).map _ ≫ inv (S.σRep V hV a X _)) ≫ (t.t a).app (.op X) =
      (t.t a).app (.op Y) ≫ T.σRep V hV a Y _ ≫ (T.h _).map _ ≫ inv (T.σRep V hV a X _)
    have h1 := t.σRep_comm V hV a X (hC V hV _ X.property)
    have h2 := t.σRep_comm V hV a Y (hC V hV _ Y.property)
    have h3 : T.h (a + T.ρ (classOf hV)) = T.h (a + S.ρ (classOf hV)) := by rw [hρ]
    rw [← cancel_mono (T.σRep V hV a X (hC V hV _ X.property)),
      ← cancel_mono ((eqToHom h3).app _)]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rw [← h1, IsIso.inv_hom_id_assoc, NatTrans.naturality, reassoc_of% h2]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    exact ((eqToHom h3).naturality _).symm

/-- **Natural transformations of stable cohomology theories are linear** over `ω₀ᴳ`. -/
theorem Transformation.map_stem_smul {S : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A}
    {hρ : S.ρ = T.ρ} {hι : S.ι = T.ι} (t : Transformation S T hρ hι) (a : A)
    (X : C.FullSubcategory) (s : StableStemOver 𝒜) (x : (S.h a).obj (.op X)) :
    letI := S.stemModule hC a X
    letI := T.stemModule hC a X
    (t.t a).app (.op X) (s • x) = s • (t.t a).app (.op X) x :=
  congrArg (fun f ↦ f.hom x) (t.comp_onStable hC.suspension a (stemHom 𝒜 X.obj.smul_pt s))

end StableCohomologyTheoryOver

end Modules

/-! ### Compact Lie groups: modules over the Burnside ring -/

section Burnside

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsActionStable (AdmissibleReps.continuous G) C)
  {A : Type*} [AddCommGroup A]

namespace StableHomologyTheoryOver

variable (T : StableHomologyTheoryOver.{u, 0, w} (AdmissibleReps.continuous G) C A)

/-- **The groups of a stable equivariant homology theory of a compact Lie group `G` are modules
over the Burnside ring `A(G)`** (T. tom Dieck, *Transformation Groups*, II.(8.13), Exercise 9,
p. 160): the element `x ∈ A(G)` acts as `I_G(x) ∈ ω₀ᴳ`. -/
@[implicit_reducible]
def burnsideModule (a : A) (X : C.FullSubcategory) : Module (LieBurnsideRing G) ((T.h a).obj X) :=
  letI := T.stemModule hC a X
  Module.compHom _ (burnsideStemEquivLie G).toRingHom

/-- The class `[Y] ∈ A(G)` of a compact `G`-ENR `Y` acts as its index `I(Y) ∈ ω₀ᴳ`. -/
theorem ofGENR_smul (a : A) (X : C.FullSubcategory) (Y : CompactGENR G) (x : (T.h a).obj X) :
    letI := T.burnsideModule hC a X
    letI := T.stemModule hC a X
    LieBurnsideRing.ofGENR Y • x = stemIndexLie Y.isGENR • x :=
  congrArg (fun s ↦ (T.extension hC.suspension a).stemMap X s x) (burnsideStemEquivLie_ofGENR Y)

/-- The induced maps are linear over the Burnside ring. -/
theorem map_burnside_smul (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) (b : LieBurnsideRing G)
    (x : (T.h a).obj X) :
    letI := T.burnsideModule hC a X
    letI := T.burnsideModule hC a Y
    (T.h a).map f (b • x) = b • (T.h a).map f x :=
  T.map_stem_smul hC a f (burnsideStemEquivLie G b) x

variable {T} in
/-- Natural transformations are linear over the Burnside ring. -/
theorem Transformation.map_burnside_smul
    {S : StableHomologyTheoryOver.{u, 0, w} (AdmissibleReps.continuous G) C A}
    {hρ : S.ρ = T.ρ} {hι : S.ι = T.ι} (t : Transformation S T hρ hι) (a : A)
    (X : C.FullSubcategory) (b : LieBurnsideRing G) (x : (S.h a).obj X) :
    letI := S.burnsideModule hC a X
    letI := T.burnsideModule hC a X
    (t.t a).app X (b • x) = b • (t.t a).app X x :=
  t.map_stem_smul hC a X (burnsideStemEquivLie G b) x

end StableHomologyTheoryOver

namespace StableCohomologyTheoryOver

variable (T : StableCohomologyTheoryOver.{u, 0, w} (AdmissibleReps.continuous G) C A)

/-- **The groups of a stable equivariant cohomology theory of a compact Lie group `G` are modules
over the Burnside ring `A(G)`** (T. tom Dieck, *Transformation Groups*, II.(8.13), Exercise 9,
p. 160): the element `x ∈ A(G)` acts as `I_G(x) ∈ ω₀ᴳ`. -/
@[implicit_reducible]
def burnsideModule (a : A) (X : C.FullSubcategory) :
    Module (LieBurnsideRing G) ((T.h a).obj (.op X)) :=
  letI := T.stemModule hC a X
  Module.compHom _ (burnsideStemEquivLie G).toRingHom

/-- The class `[Y] ∈ A(G)` of a compact `G`-ENR `Y` acts as its index `I(Y) ∈ ω₀ᴳ`. -/
theorem ofGENR_smul (a : A) (X : C.FullSubcategory) (Y : CompactGENR G)
    (x : (T.h a).obj (.op X)) :
    letI := T.burnsideModule hC a X
    letI := T.stemModule hC a X
    LieBurnsideRing.ofGENR Y • x = stemIndexLie Y.isGENR • x :=
  congrArg (fun s ↦ ((T.extension hC.suspension a).stemMap X s).unop x)
    (burnsideStemEquivLie_ofGENR Y)

/-- The induced maps are linear over the Burnside ring. -/
theorem map_burnside_smul (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) (b : LieBurnsideRing G)
    (y : (T.h a).obj (.op Y)) :
    letI := T.burnsideModule hC a X
    letI := T.burnsideModule hC a Y
    (T.h a).map f.op (b • y) = b • (T.h a).map f.op y :=
  T.map_stem_smul hC a f (burnsideStemEquivLie G b) y

variable {T} in
/-- Natural transformations are linear over the Burnside ring. -/
theorem Transformation.map_burnside_smul
    {S : StableCohomologyTheoryOver.{u, 0, w} (AdmissibleReps.continuous G) C A}
    {hρ : S.ρ = T.ρ} {hι : S.ι = T.ι} (t : Transformation S T hρ hι) (a : A)
    (X : C.FullSubcategory) (b : LieBurnsideRing G) (x : (S.h a).obj (.op X)) :
    letI := S.burnsideModule hC a X
    letI := T.burnsideModule hC a X
    (t.t a).app (.op X) (b • x) = b • (t.t a).app (.op X) x :=
  t.map_stem_smul hC a X (burnsideStemEquivLie G b) x

end StableCohomologyTheoryOver

end Burnside

end TopComb

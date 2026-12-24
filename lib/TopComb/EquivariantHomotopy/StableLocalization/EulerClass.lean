module

public import TopComb.EquivariantHomotopy.StableLocalization.CohomologyTheory
public import TopComb.EquivariantHomotopy.StableLocalization.TotalGroups

/-!
# Multiplication by Euler classes in stable equivariant theories

Let `h^*` be a stable equivariant cohomology theory and `V` a complex representation. Multiplication
by the Euler class of `V` is the composite `e(V) : h^a(X) → h^{a+V}(S^V ∧ X) → h^{a+V}(X)` of the
suspension isomorphism with the map induced by the zero section `X → S^V ∧ X`
(`TopComb.StableCohomologyTheory.eulerMap`). For a homology theory it is the composite
`e(V) : h_a(X) → h_a(S^V ∧ X) ≅ h_{a-V}(X)` (`TopComb.StableHomologyTheory.eulerMap`). See T. tom
Dieck, *Transformation Groups*, de Gruyter, 1987, p. 194. The operators are studied on the sums
`⨁ h^a(X)` and `⨁ h_a(X)`, as `TopComb.StableCohomologyTheory.euler` and
`TopComb.StableHomologyTheory.euler`. In both cases:

* `euler_naturality`: `e(V)` is a natural transformation;
* `euler_prod`: `e(U ⊕ V) = e(U) e(V)`;
* `euler_congr`: `e(V)` depends only on the isomorphism class of `V`;
* `euler_zero`: `e(0)` is the identity;
* `eulerMap_addBasepoint_eq_zero`: **III.(3.10)**, if there is a `G`-map `Y → V ∖ {0}`, then `e(V)`
  is zero on `Y⁺`.

It follows that the monoid of isomorphism classes of complex representations acts on the sum of the
groups `h^a(X)` (`eulerAction`), which is used to define the localization.

The class `C` of pointed `G`-spaces on which the theory is defined is assumed to be closed under the
suspensions with complex representations (`TopComb.IsSuspensionStable`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set
open scoped DirectSum

universe u v w

namespace TopComb

open PointedGSpace

variable {G : Type v} [Group G]

namespace PointedGSpace

variable {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsSuspensionStable C)

/-- The zero section `X → S^V ∧ X` as a morphism in the full subcategory `C`. -/
def zeroHom (V : ComplexRep G) (X : C.FullSubcategory) : X ⟶ hC.obj V X :=
  ObjectProperty.homMk (zeroSection V X.obj)

/-- The suspension `S^V ∧ f` as a morphism in the full subcategory `C`. -/
def suspHom (V : ComplexRep G) {X Y : C.FullSubcategory} (f : X ⟶ Y) : hC.obj V X ⟶ hC.obj V Y :=
  ObjectProperty.homMk ((suspension V).map f.hom)

/-- The homeomorphism `S^U ∧ S^V ∧ X ≅ S^{U ⊕ V} ∧ X` as a morphism in the full subcategory `C`. -/
def prodHom (U V : ComplexRep G) (X : C.FullSubcategory) :
    hC.obj U (hC.obj V X) ⟶ hC.obj (U.prod V) X :=
  ObjectProperty.homMk (suspensionProd U V X.obj)

/-- The homeomorphism `S^U ∧ X ≅ S^V ∧ X` of an isomorphism `U ≅ V` as a morphism in the full
subcategory `C`. -/
def congrHom {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V) (he : ∀ (g : G) u, e (g • u) = g • e u)
    (X : C.FullSubcategory) : hC.obj U X ⟶ hC.obj V X :=
  ObjectProperty.homMk (suspensionCongr e he X.obj)

theorem zeroHom_naturality (V : ComplexRep G) {X Y : C.FullSubcategory} (f : X ⟶ Y) :
    f ≫ zeroHom hC V Y = zeroHom hC V X ≫ suspHom hC V f :=
  ObjectProperty.hom_ext _ (zeroSection_naturality V f.hom)

theorem zeroHom_prod (U V : ComplexRep G) (X : C.FullSubcategory) :
    zeroHom hC V X ≫ zeroHom hC U _ ≫ prodHom hC U V X = zeroHom hC (U.prod V) X :=
  ObjectProperty.hom_ext _ (zeroSection_prod U V X.obj)

theorem zeroHom_congr {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V)
    (he : ∀ (g : G) u, e (g • u) = g • e u) (X : C.FullSubcategory) :
    zeroHom hC U X ≫ congrHom hC e he X = zeroHom hC V X :=
  ObjectProperty.hom_ext _ (zeroSection_congr e he X.obj)

instance isIso_zeroHom_zero (X : C.FullSubcategory) : IsIso (zeroHom hC (.zero G) X) :=
  ⟨⟨ObjectProperty.homMk (zeroSphereProj X.obj),
    ObjectProperty.hom_ext _ (zeroSection_comp_zeroSphereProj X.obj),
    ObjectProperty.hom_ext _ (zeroSphereProj_comp_zeroSection X.obj)⟩⟩

end PointedGSpace

variable [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]

theorem add_injective (d : A) : Function.Injective fun a : A ↦ a + d := add_left_injective d

/-! ### Cohomology -/

namespace StableCohomologyTheory

variable (T : StableCohomologyTheory.{u, v, w} C A)

/-- A morphism homotopic to a constant one induces the zero map. -/
theorem map_eq_zero_of_homotopic_const (hP : ContainsPoints C) (a : A) {X Y : C.FullSubcategory}
    (f : X ⟶ Y) (hf : Homotopic f.hom (constHom X.obj Y.obj)) : (T.h a).map f.op = 0 := by
  let P : C.FullSubcategory := ⟨point G, hP _ inferInstance⟩
  have h1 : ∀ x : (T.h a).obj (.op P), x = 0 := by
    have : Subsingleton (cone (𝟙 P : P ⟶ P).hom) :=
      subsingleton_cone (X := point G) (Y := point G) _
    have hQ : C (cone (𝟙 P : P ⟶ P).hom) := hP _ this
    have h2 := T.exact a (𝟙 P) hQ
    let i : P ⟶ ⟨_, hQ⟩ := ObjectProperty.homMk (coneIncl (𝟙 P : P ⟶ P).hom)
    let j : (⟨_, hQ⟩ : C.FullSubcategory) ⟶ P := ObjectProperty.homMk (constHom _ _)
    have hij : i ≫ j = 𝟙 P := ObjectProperty.hom_ext _
      (Subtype.ext (EquivariantMap.ext fun _ ↦ Subsingleton.elim (α := point.{u} G) _ _))
    intro x
    have h3 : (T.h a).map i.op ((T.h a).map j.op x) = x := by
      rw [← ConcreteCategory.comp_apply, ← (T.h a).map_comp, ← op_comp, hij, op_id, (T.h a).map_id]
      rfl
    have h4 := (h2 x).2 ⟨_, h3⟩
    rw [op_id, (T.h a).map_id] at h4
    exact h4
  let p : X ⟶ P := ObjectProperty.homMk (constHom _ _)
  let q : P ⟶ Y := ObjectProperty.homMk (constHom _ _)
  have h2 : (T.h a).map f.op = (T.h a).map (p ≫ q).op := T.homotopy_invariance a _ _ hf
  rw [h2, op_comp, (T.h a).map_comp]
  ext x
  exact (congrArg ((T.h a).map p.op) (h1 _)).trans (map_zero ((T.h a).map p.op).hom)

variable (hC : IsSuspensionStable C)

/-- **Multiplication by the Euler class of `V` in a stable cohomology theory** (T. tom Dieck,
*Transformation Groups*, p. 194): the composite `h^a(X) ≅ h^{a+V}(S^V ∧ X) → h^{a+V}(X)` of the
suspension isomorphism and the map induced by the zero section `X → S^V ∧ X`. -/
def eulerMap (V : ComplexRep G) (a : A) (X : C.FullSubcategory) :
    (T.h a).obj (.op X) ⟶ (T.h (a + T.ρ V.repClass)).obj (.op X) :=
  T.σRep V a X (hC.obj V X).property ≫ (T.h _).map (zeroHom hC V X).op

/-- The Euler maps are natural transformations. -/
theorem eulerMap_naturality (V : ComplexRep G) (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) :
    (T.h a).map f.op ≫ T.eulerMap hC V a X = T.eulerMap hC V a Y ≫ (T.h _).map f.op := by
  rw [eulerMap, eulerMap, ← Category.assoc, T.σRep_naturality V a f (hC.obj V X).property
    (hC.obj V Y).property, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← op_comp, ← op_comp, zeroHom_naturality]
  rfl

/-- **III.(3.10)** (T. tom Dieck, *Transformation Groups*, p. 194) for stable cohomology theories:
if there is a `G`-map `Y → V ∖ {0}`, then multiplication by the Euler class of `V` is zero on
`h^*(Y⁺)`. -/
theorem eulerMap_addBasepoint_eq_zero (hP : ContainsPoints C) (V : ComplexRep G) (a : A)
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] (hY : C (addBasepoint Y))
    (u : EquivariantMap G Y V)
    (hu : ∀ y, u y ≠ 0) : T.eulerMap hC V a ⟨_, hY⟩ = 0 := by
  rw [eulerMap, T.map_eq_zero_of_homotopic_const hP _ _ (zeroSection_homotopic_const V u hu),
    Limits.comp_zero]

variable [DecidableEq A]

/-- The sum of the groups `h^a(X)`. -/
abbrev Total (X : C.FullSubcategory) : Type _ := ⨁ a, (T.h a).obj (.op X)

/-- The map `f^* : ⨁ h^a(Y) → ⨁ h^a(X)`. -/
def res {X Y : C.FullSubcategory} (f : X ⟶ Y) : T.Total Y →+ T.Total X := mapHom T.h f.op

theorem res_comp {X Y Z : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    T.res (f ≫ g) x = T.res f (T.res g x) := mapHom_comp T.h g.op f.op x

theorem res_id (X : C.FullSubcategory) (x) : T.res (𝟙 X) x = x := mapHom_id T.h _ x

theorem res_congr {X Y : C.FullSubcategory} {f g : X ⟶ Y} (h : Homotopic f.hom g.hom) :
    T.res f = T.res g := mapHom_congr T.h fun a ↦ T.homotopy_invariance a f g h

theorem res_injective {X Y : C.FullSubcategory} (f : X ⟶ Y) [IsIso f] :
    Function.Injective (T.res f) :=
  Function.LeftInverse.injective (g := T.res (inv f)) fun x ↦ by
    rw [← res_comp, IsIso.inv_hom_id, res_id]

/-- The suspension isomorphism `σ^V : ⨁ h^a(X) → ⨁ h^a(S^V ∧ X)`. -/
def susp (V : ComplexRep G) (X : C.FullSubcategory) : T.Total X →+ T.Total (hC.obj V X) :=
  shiftHom (· + T.ρ V.repClass) fun a ↦ (T.σRep V a X (hC.obj V X).property).hom

theorem susp_of (V : ComplexRep G) (X : C.FullSubcategory) (a : A) (x : (T.h a).obj (.op X)) :
    T.susp hC V X (.of _ a x) = .of (fun a ↦ (T.h a).obj (.op (hC.obj V X))) _
      (T.σRep V a X (hC.obj V X).property x) := shiftHom_of _ _ _ _

theorem res_of {X Y : C.FullSubcategory} (f : X ⟶ Y) (a : A) (x : (T.h a).obj (.op Y)) :
    T.res f (.of _ a x) = .of (fun a ↦ (T.h a).obj (.op X)) a ((T.h a).map f.op x) :=
  mapHom_of T.h f.op a x

/-- The map `f^*` preserves the degrees. -/
theorem exists_res_of {X Y : C.FullSubcategory} (f : X ⟶ Y) (a : A) (x : (T.h a).obj (.op Y)) :
    ∃ y, T.res f (.of _ a x) = .of (fun a ↦ (T.h a).obj (.op X)) a y := ⟨_, T.res_of f a x⟩

theorem susp_injective (V : ComplexRep G) (X : C.FullSubcategory) :
    Function.Injective (T.susp hC V X) :=
  shiftHom_injective (add_injective _) _ fun a ↦ by
    have := T.isIso_σRep V a X (hC.obj V X).property
    exact (ConcreteCategory.bijective_of_isIso (T.σRep V a X (hC.obj V X).property)).1

theorem susp_naturality (V : ComplexRep G) {X Y : C.FullSubcategory} (f : X ⟶ Y) (y) :
    T.susp hC V X (T.res f y) = T.res (suspHom hC V f) (T.susp hC V Y y) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.susp hC V X).comp (T.res f))
    (g := (T.res (suspHom hC V f)).comp (T.susp hC V Y)) fun a y ↦ ?_) y
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, res_of, susp_of, susp_of, res_of]
  exact congrArg _ (ConcreteCategory.congr_hom (T.σRep_naturality V a f _ _) y)

theorem susp_prod (U V : ComplexRep G) (X : C.FullSubcategory) (x) :
    T.susp hC U _ (T.susp hC V X x) = T.res (prodHom hC U V X) (T.susp hC (U.prod V) X x) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.susp hC U _).comp (T.susp hC V X))
    (g := (T.res (prodHom hC U V X)).comp (T.susp hC (U.prod V) X)) fun a x ↦ ?_) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, susp_of, susp_of, susp_of, res_of]
  have h := ConcreteCategory.congr_hom (T.σRep_prod U V a X (hC.obj V X).property
    (hC.obj U (hC.obj V X)).property (hC.obj (U.prod V) X).property) x
  refine Eq.trans ?_ (congrArg _ h)
  exact (of_eqToHom_app T.h (by rw [ComplexRep.repClass_prod, map_add, add_right_comm, add_assoc])
    _ _ _).symm

theorem susp_congr {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V) (he : ∀ (g : G) u, e (g • u) = g • e u)
    (X : C.FullSubcategory) (x) :
    T.res (congrHom hC e he X) (T.susp hC V X x) = T.susp hC U X x := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.res (congrHom hC e he X)).comp
    (T.susp hC V X)) (g := T.susp hC U X) fun a x ↦ ?_) x
  rw [AddMonoidHom.comp_apply, susp_of, susp_of, res_of]
  have h := ConcreteCategory.congr_hom (T.σRep_congr e he a X (hC.obj U X).property
    (hC.obj V X).property) x
  refine Eq.trans ?_ (congrArg _ h)
  exact (of_eqToHom_app T.h (by rw [ComplexRep.repClass_congr e he]) _ _ _).symm

/-- **Multiplication by the Euler class of `V`** on the sum of the groups `h^a(X)`. -/
def euler (V : ComplexRep G) (X : C.FullSubcategory) : AddMonoid.End (T.Total X) :=
  (T.res (zeroHom hC V X)).comp (T.susp hC V X)

theorem euler_apply (V : ComplexRep G) (X : C.FullSubcategory) (x) :
    T.euler hC V X x = T.res (zeroHom hC V X) (T.susp hC V X x) := rfl

theorem euler_of (V : ComplexRep G) (X : C.FullSubcategory) (a : A) (x : (T.h a).obj (.op X)) :
    T.euler hC V X (.of _ a x) = .of (fun a ↦ (T.h a).obj (.op X)) _ (T.eulerMap hC V a X x) := by
  rw [euler_apply, susp_of, res_of]
  rfl

/-- The Euler maps are natural. -/
theorem euler_naturality (V : ComplexRep G) {X Y : C.FullSubcategory} (f : X ⟶ Y) (y) :
    T.euler hC V X (T.res f y) = T.res f (T.euler hC V Y y) := by
  rw [euler_apply, euler_apply, susp_naturality, ← res_comp, ← res_comp, zeroHom_naturality]

/-- **The Euler map depends only on the isomorphism class of the representation.** -/
theorem euler_congr {U V : ComplexRep G} (h : U.IsIsomorphic V) (X : C.FullSubcategory) :
    T.euler hC U X = T.euler hC V X := by
  obtain ⟨e, he⟩ := h
  refine AddMonoid.End.ext _ fun x ↦ ?_
  rw [euler_apply, euler_apply, ← T.susp_congr hC e he, ← res_comp, zeroHom_congr]

/-- **The Euler maps are multiplicative**: `e(U ⊕ V) = e(U) e(V)`. -/
theorem euler_prod (U V : ComplexRep G) (X : C.FullSubcategory) :
    T.euler hC (U.prod V) X = T.euler hC U X * T.euler hC V X := by
  refine AddMonoid.End.ext _ fun x ↦ ?_
  change _ = T.euler hC U X (T.euler hC V X x)
  rw [T.euler_apply hC V, euler_naturality, euler_apply, euler_apply, susp_prod, ← res_comp,
    ← res_comp, Category.assoc, zeroHom_prod]

/-- The Euler map of the representation `0` is the identity. -/
theorem euler_zero (X : C.FullSubcategory) : T.euler hC (.zero G) X = 1 := by
  refine AddMonoid.End.ext _ fun x ↦ ?_
  have h : Function.Injective (T.euler hC (.zero G) X) :=
    (T.res_injective (zeroHom hC (.zero G) X)).comp (T.susp_injective hC (.zero G) X)
  refine h ?_
  change _ = T.euler hC (.zero G) X x
  refine (DFunLike.congr_fun (T.euler_prod hC (.zero G) (.zero G) X) x).symm.trans ?_
  rw [T.euler_congr hC (ComplexRep.isIsomorphic_zero_prod _)]

/-- **The action of the monoid of isomorphism classes of representations by Euler classes** on the
cohomology groups of `X`. The class of `V` raises the degree by `ρ(V)`. -/
def eulerAction (X : C.FullSubcategory) :
    GradedMonoidAction (ComplexRepClass G) fun a ↦ (T.h a).obj (.op X) :=
  .ofRep (fun V ↦ T.euler hC V X) (fun _ _ h ↦ T.euler_congr hC h X)
    (fun U V ↦ T.euler_prod hC U V X) (T.euler_zero hC X) (T.ρ.comp ComplexRepClass.toRepRing)
    fun V a x ↦ ⟨_, T.euler_of hC V X a x⟩

theorem eulerAction_op (X : C.FullSubcategory) (V : ComplexRep G) (x) :
    (T.eulerAction hC X).op (.mk V) x = T.euler hC V X x := rfl

theorem eulerAction_deg (X : C.FullSubcategory) (n : ComplexRepClass G) :
    (T.eulerAction hC X).deg n = T.ρ n.toRepRing := rfl

theorem res_op {X Y : C.FullSubcategory} (f : X ⟶ Y) (n : ComplexRepClass G) (y) :
    T.res f ((T.eulerAction hC Y).op n y) = (T.eulerAction hC X).op n (T.res f y) := by
  induction n using ComplexRepClass.induction with | _ V
  exact (T.euler_naturality hC V f y).symm

end StableCohomologyTheory

/-! ### Homology -/

namespace StableHomologyTheory

variable (T : StableHomologyTheory.{u, v, w} C A)

/-- A morphism homotopic to a constant one induces the zero map. -/
theorem map_eq_zero_of_homotopic_const (hP : ContainsPoints C) (a : A) {X Y : C.FullSubcategory}
    (f : X ⟶ Y) (hf : Homotopic f.hom (constHom X.obj Y.obj)) : (T.h a).map f = 0 := by
  let P : C.FullSubcategory := ⟨point G, hP _ inferInstance⟩
  have h1 : ∀ x : (T.h a).obj P, x = 0 := by
    have : Subsingleton (cone (𝟙 P : P ⟶ P).hom) :=
      subsingleton_cone (X := point G) (Y := point G) _
    have hQ : C (cone (𝟙 P : P ⟶ P).hom) := hP _ this
    have h2 := T.exact a (𝟙 P) hQ
    let i : P ⟶ ⟨_, hQ⟩ := ObjectProperty.homMk (coneIncl (𝟙 P : P ⟶ P).hom)
    let j : (⟨_, hQ⟩ : C.FullSubcategory) ⟶ P := ObjectProperty.homMk (constHom _ _)
    have hij : i ≫ j = 𝟙 P := ObjectProperty.hom_ext _
      (Subtype.ext (EquivariantMap.ext fun _ ↦ Subsingleton.elim (α := point.{u} G) _ _))
    intro x
    have h3 : (T.h a).map i x = 0 := (h2 x).2 ⟨x, by rw [(T.h a).map_id]; rfl⟩
    have h4 : (T.h a).map j ((T.h a).map i x) = x := by
      rw [← ConcreteCategory.comp_apply, ← (T.h a).map_comp, hij, (T.h a).map_id]
      rfl
    rw [← h4, h3]
    exact map_zero ((T.h a).map j).hom
  let p : X ⟶ P := ObjectProperty.homMk (constHom _ _)
  let q : P ⟶ Y := ObjectProperty.homMk (constHom _ _)
  have h2 : (T.h a).map f = (T.h a).map (p ≫ q) := T.homotopy_invariance a _ _ hf
  rw [h2, (T.h a).map_comp]
  ext x
  exact (congrArg ((T.h a).map q) (h1 _)).trans (map_zero ((T.h a).map q).hom)

variable (hC : IsSuspensionStable C)

/-- **Multiplication by the Euler class of `V` in a stable homology theory** (T. tom Dieck,
*Transformation Groups*, p. 194): the composite `h_a(X) → h_a(S^V ∧ X) ≅ h_{a-V}(X)` of the map
induced by the zero section `X → S^V ∧ X` and the inverse of the suspension isomorphism. -/
def eulerMap (V : ComplexRep G) (a : A) (X : C.FullSubcategory) :
    (T.h a).obj X ⟶ (T.h (a - T.ρ V.repClass)).obj X :=
  have := T.isIso_σRep V (a - T.ρ V.repClass) X (hC.obj V X).property
  (T.h a).map (zeroHom hC V X) ≫ (eqToHom (congrArg T.h (sub_add_cancel _ _).symm)).app _ ≫
    inv (T.σRep V (a - T.ρ V.repClass) X (hC.obj V X).property)

theorem eulerMap_comp_σRep (V : ComplexRep G) (a : A) (X : C.FullSubcategory) :
    T.eulerMap hC V a X ≫ T.σRep V (a - T.ρ V.repClass) X (hC.obj V X).property =
      (T.h a).map (zeroHom hC V X) ≫
        (eqToHom (congrArg T.h (sub_add_cancel _ _).symm)).app _ := by
  have := T.isIso_σRep V (a - T.ρ V.repClass) X (hC.obj V X).property
  rw [eulerMap, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The Euler maps are natural transformations. -/
theorem eulerMap_naturality (V : ComplexRep G) (a : A) {X Y : C.FullSubcategory} (f : X ⟶ Y) :
    (T.h a).map f ≫ T.eulerMap hC V a Y = T.eulerMap hC V a X ≫ (T.h _).map f := by
  have := T.isIso_σRep V (a - T.ρ V.repClass) Y (hC.obj V Y).property
  rw [← cancel_mono (T.σRep V (a - T.ρ V.repClass) Y (hC.obj V Y).property), Category.assoc,
    eulerMap_comp_σRep, Category.assoc, T.σRep_naturality V _ f (hC.obj V X).property
    (hC.obj V Y).property, ← Category.assoc, ← Category.assoc, eulerMap_comp_σRep,
    ← Functor.map_comp, zeroHom_naturality, Functor.map_comp, Category.assoc, Category.assoc,
    NatTrans.naturality]
  rfl

/-- **III.(3.10)** (T. tom Dieck, *Transformation Groups*, p. 194) for stable homology theories: if
there is a `G`-map `Y → V ∖ {0}`, then multiplication by the Euler class of `V` is zero on
`h_*(Y⁺)`. -/
theorem eulerMap_addBasepoint_eq_zero (hP : ContainsPoints C) (V : ComplexRep G) (a : A)
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] (hY : C (addBasepoint Y))
    (u : EquivariantMap G Y V)
    (hu : ∀ y, u y ≠ 0) : T.eulerMap hC V a ⟨_, hY⟩ = 0 := by
  rw [eulerMap, T.map_eq_zero_of_homotopic_const hP _ _ (zeroSection_homotopic_const V u hu),
    Limits.zero_comp]

variable [DecidableEq A]

/-- The sum of the groups `h_a(X)`. -/
abbrev Total (X : C.FullSubcategory) : Type _ := ⨁ a, (T.h a).obj X

/-- The map `f_* : ⨁ h_a(X) → ⨁ h_a(Y)`. -/
def push {X Y : C.FullSubcategory} (f : X ⟶ Y) : T.Total X →+ T.Total Y := mapHom T.h f

theorem push_comp {X Y Z : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    T.push (f ≫ g) x = T.push g (T.push f x) := mapHom_comp T.h f g x

theorem push_id (X : C.FullSubcategory) (x) : T.push (𝟙 X) x = x := mapHom_id T.h _ x

theorem push_congr {X Y : C.FullSubcategory} {f g : X ⟶ Y} (h : Homotopic f.hom g.hom) :
    T.push f = T.push g := mapHom_congr T.h fun a ↦ T.homotopy_invariance a f g h

theorem push_injective {X Y : C.FullSubcategory} (f : X ⟶ Y) [IsIso f] :
    Function.Injective (T.push f) :=
  Function.LeftInverse.injective (g := T.push (inv f)) fun x ↦ by
    rw [← push_comp, IsIso.hom_inv_id, push_id]

theorem push_of {X Y : C.FullSubcategory} (f : X ⟶ Y) (a : A) (x : (T.h a).obj X) :
    T.push f (.of _ a x) = .of (fun a ↦ (T.h a).obj Y) a ((T.h a).map f x) :=
  mapHom_of T.h f a x

/-- The map `f_*` preserves the degrees. -/
theorem exists_push_of {X Y : C.FullSubcategory} (f : X ⟶ Y) (a : A) (x : (T.h a).obj X) :
    ∃ y, T.push f (.of _ a x) = .of (fun a ↦ (T.h a).obj Y) a y := ⟨_, T.push_of f a x⟩

/-- The suspension isomorphism `σ^V : ⨁ h_a(X) → ⨁ h_a(S^V ∧ X)`. -/
def susp (V : ComplexRep G) (X : C.FullSubcategory) : T.Total X →+ T.Total (hC.obj V X) :=
  shiftHom (· + T.ρ V.repClass) fun a ↦ (T.σRep V a X (hC.obj V X).property).hom

theorem susp_of (V : ComplexRep G) (X : C.FullSubcategory) (a : A) (x : (T.h a).obj X) :
    T.susp hC V X (.of _ a x) = .of (fun a ↦ (T.h a).obj (hC.obj V X)) _
      (T.σRep V a X (hC.obj V X).property x) := shiftHom_of _ _ _ _

theorem susp_injective (V : ComplexRep G) (X : C.FullSubcategory) :
    Function.Injective (T.susp hC V X) :=
  shiftHom_injective (add_injective _) _ fun a ↦ by
    have := T.isIso_σRep V a X (hC.obj V X).property
    exact (ConcreteCategory.bijective_of_isIso (T.σRep V a X (hC.obj V X).property)).1

theorem susp_naturality (V : ComplexRep G) {X Y : C.FullSubcategory} (f : X ⟶ Y) (x) :
    T.susp hC V Y (T.push f x) = T.push (suspHom hC V f) (T.susp hC V X x) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.susp hC V Y).comp (T.push f))
    (g := (T.push (suspHom hC V f)).comp (T.susp hC V X)) fun a x ↦ ?_) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, push_of, susp_of, susp_of, push_of]
  exact congrArg _ (ConcreteCategory.congr_hom (T.σRep_naturality V a f _ _) x)

theorem susp_prod (U V : ComplexRep G) (X : C.FullSubcategory) (x) :
    T.push (prodHom hC U V X) (T.susp hC U _ (T.susp hC V X x)) = T.susp hC (U.prod V) X x := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.push (prodHom hC U V X)).comp
    ((T.susp hC U _).comp (T.susp hC V X))) (g := T.susp hC (U.prod V) X) fun a x ↦ ?_) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, susp_of, susp_of, susp_of, push_of]
  have h := ConcreteCategory.congr_hom (T.σRep_prod U V a X (hC.obj V X).property
    (hC.obj U (hC.obj V X)).property (hC.obj (U.prod V) X).property) x
  refine Eq.trans ?_ (congrArg _ h)
  exact (of_eqToHom_app T.h (by rw [ComplexRep.repClass_prod, map_add, add_right_comm, add_assoc])
    _ _ _).symm

theorem susp_congr {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V) (he : ∀ (g : G) u, e (g • u) = g • e u)
    (X : C.FullSubcategory) (x) :
    T.push (congrHom hC e he X) (T.susp hC U X x) = T.susp hC V X x := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.push (congrHom hC e he X)).comp
    (T.susp hC U X)) (g := T.susp hC V X) fun a x ↦ ?_) x
  rw [AddMonoidHom.comp_apply, susp_of, susp_of, push_of]
  have h := ConcreteCategory.congr_hom (T.σRep_congr e he a X (hC.obj U X).property
    (hC.obj V X).property) x
  refine Eq.trans ?_ (congrArg _ h)
  exact (of_eqToHom_app T.h (by rw [ComplexRep.repClass_congr e he]) _ _ _).symm

/-- **Multiplication by the Euler class of `V`** on the sum of the groups `h_a(X)`. -/
def euler (V : ComplexRep G) (X : C.FullSubcategory) : AddMonoid.End (T.Total X) :=
  shiftHom (· - T.ρ V.repClass) fun a ↦ (T.eulerMap hC V a X).hom

theorem euler_of (V : ComplexRep G) (X : C.FullSubcategory) (a : A) (x : (T.h a).obj X) :
    T.euler hC V X (.of _ a x) = .of (fun a ↦ (T.h a).obj X) _ (T.eulerMap hC V a X x) :=
  shiftHom_of _ _ _ _

/-- The Euler map is characterized by the equation `σ^V e(V) = s^V_*`, where `s^V : X → S^V ∧ X` is
the zero section. -/
theorem susp_euler (V : ComplexRep G) (X : C.FullSubcategory) (x) :
    T.susp hC V X (T.euler hC V X x) = T.push (zeroHom hC V X) x := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.susp hC V X).comp (T.euler hC V X))
    (g := T.push (zeroHom hC V X)) fun a x ↦ ?_) x
  change T.susp hC V X (T.euler hC V X (.of _ a x)) = _
  rw [euler_of, susp_of, push_of]
  refine (congrArg _ (ConcreteCategory.congr_hom (T.eulerMap_comp_σRep hC V a X) x)).trans ?_
  exact of_eqToHom_app T.h (sub_add_cancel _ _).symm _ _ _

/-- The Euler maps are natural. -/
theorem euler_naturality (V : ComplexRep G) {X Y : C.FullSubcategory} (f : X ⟶ Y) (x) :
    T.euler hC V Y (T.push f x) = T.push f (T.euler hC V X x) := by
  refine T.susp_injective hC V Y ?_
  rw [susp_euler, susp_naturality, susp_euler, ← push_comp, ← push_comp, zeroHom_naturality]

/-- **The Euler map depends only on the isomorphism class of the representation.** -/
theorem euler_congr {U V : ComplexRep G} (h : U.IsIsomorphic V) (X : C.FullSubcategory) :
    T.euler hC U X = T.euler hC V X := by
  obtain ⟨e, he⟩ := h
  refine AddMonoid.End.ext _ fun x ↦ T.susp_injective hC V X ?_
  rw [susp_euler, ← T.susp_congr hC e he, susp_euler, ← push_comp, zeroHom_congr]

theorem euler_prod' (U V : ComplexRep G) (X : C.FullSubcategory) :
    T.euler hC (U.prod V) X = T.euler hC V X * T.euler hC U X := by
  refine AddMonoid.End.ext _ fun x ↦ T.susp_injective hC (U.prod V) X ?_
  change _ = T.susp hC (U.prod V) X (T.euler hC V X (T.euler hC U X x))
  rw [susp_euler, ← T.susp_prod hC U V, susp_euler, susp_naturality,
    susp_euler, ← push_comp, ← push_comp, ← Category.assoc, ← zeroHom_naturality, Category.assoc,
    zeroHom_prod]

/-- **The Euler maps are multiplicative**: `e(U ⊕ V) = e(U) e(V)`. -/
theorem euler_prod (U V : ComplexRep G) (X : C.FullSubcategory) :
    T.euler hC (U.prod V) X = T.euler hC U X * T.euler hC V X := by
  rw [T.euler_congr hC (ComplexRep.isIsomorphic_prod_comm U V), euler_prod']

/-- The Euler map of the representation `0` is the identity. -/
theorem euler_zero (X : C.FullSubcategory) : T.euler hC (.zero G) X = 1 := by
  refine AddMonoid.End.ext _ fun x ↦ ?_
  have h : Function.Injective (T.euler hC (.zero G) X) := by
    refine Function.Injective.of_comp (f := T.susp hC (.zero G) X) ?_
    have h1 : T.susp hC (.zero G) X ∘ T.euler hC (.zero G) X = T.push (zeroHom hC (.zero G) X) :=
      funext (T.susp_euler hC _ X)
    rw [h1]
    exact T.push_injective _
  refine h ?_
  change _ = T.euler hC (.zero G) X x
  refine (DFunLike.congr_fun (T.euler_prod hC (.zero G) (.zero G) X) x).symm.trans ?_
  rw [T.euler_congr hC (ComplexRep.isIsomorphic_zero_prod _)]

/-- **The action of the monoid of isomorphism classes of representations by Euler classes** on the
homology groups of `X`. The class of `V` lowers the degree by `ρ(V)`. -/
def eulerAction (X : C.FullSubcategory) :
    GradedMonoidAction (ComplexRepClass G) fun a ↦ (T.h a).obj X :=
  .ofRep (fun V ↦ T.euler hC V X) (fun _ _ h ↦ T.euler_congr hC h X)
    (fun U V ↦ T.euler_prod hC U V X) (T.euler_zero hC X) (-T.ρ.comp ComplexRepClass.toRepRing)
    fun V a x ↦ ⟨(eqToHom (congrArg T.h (sub_eq_add_neg _ _))).app X (T.eulerMap hC V a X x),
      (T.euler_of hC V X a x).trans (of_eqToHom_app T.h (sub_eq_add_neg _ _) _ _ _).symm⟩

theorem eulerAction_op (X : C.FullSubcategory) (V : ComplexRep G) (x) :
    (T.eulerAction hC X).op (.mk V) x = T.euler hC V X x := rfl

theorem eulerAction_deg (X : C.FullSubcategory) (n : ComplexRepClass G) :
    (T.eulerAction hC X).deg n = -T.ρ n.toRepRing := rfl

theorem push_op {X Y : C.FullSubcategory} (f : X ⟶ Y) (n : ComplexRepClass G) (x) :
    T.push f ((T.eulerAction hC X).op n x) = (T.eulerAction hC Y).op n (T.push f x) := by
  induction n using ComplexRepClass.induction with | _ V
  exact (T.euler_naturality hC V f x).symm

end StableHomologyTheory

end TopComb

module

public import TopComb.EquivariantHomotopy.StableLocalization.EulerClass
public import TopComb.EquivariantHomotopy.StableTheoryLie.Additivity

/-!
# Multiplication by Euler classes in theories over a class of representations

Let `𝒜` be a class of complex representations of a group `G`, for instance the class of the
continuous representations of a compact Lie group, and let `h^*` be a stable equivariant cohomology
theory with suspension isomorphisms for the representations of `𝒜`. Multiplication by the Euler
class of `V ∈ 𝒜` is the composite `e(V) : h^a(X) → h^{a+V}(S^V ∧ X) → h^{a+V}(X)` of the suspension
isomorphism with the map induced by the zero section `X → S^V ∧ X`
(`TopComb.StableCohomologyTheoryOver.eulerMap`). For a homology theory it is the composite
`e(V) : h_a(X) → h_a(S^V ∧ X) ≅ h_{a-V}(X)` (`TopComb.StableHomologyTheoryOver.eulerMap`). See T.
tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 194. In both cases:

* `euler_naturality`, `euler_prod`, `euler_congr`, `euler_zero`: `e(V)` is a natural
  transformation, `e(U ⊕ V) = e(U) e(V)`, `e(V)` depends only on the isomorphism class of `V`, and
  `e(0)` is the identity;
* `eulerMap_addBasepoint_eq_zero`: **III.(3.10)**, if there is a `G`-map `Y → V ∖ {0}`, then `e(V)`
  is zero on `Y⁺`;
* `eulerAction`: the action of the monoid of the isomorphism classes of the representations of `𝒜`
  on the sum of the groups `h^a(X)`.

The group `G` is arbitrary. For a finite group and the class of all representations these are the
operators of `TopComb.EquivariantHomotopy.StableLocalization.EulerClass`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set
open scoped DirectSum

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps

variable {G : Type v} [Group G]

/-! ### Actions of the monoid of the representations of a class -/

namespace AdmissibleReps

variable {𝒜 : AdmissibleReps G} {U V : ComplexRep G}

/-- The isomorphism class of a representation of `𝒜` as an element of the monoid of these
classes. -/
def classMk (hV : V ∈ 𝒜) : 𝒜.toAddSubmonoid := ⟨ComplexRepClass.mk V, hV⟩

/-- Each element of the monoid is the class of a representation which belongs to `𝒜`. -/
theorem exists_classMk_eq (n : 𝒜.toAddSubmonoid) :
    ∃ (V : ComplexRep G) (hV : V ∈ 𝒜), classMk hV = n := by
  obtain ⟨n, hn⟩ := n
  induction n using ComplexRepClass.induction with | _ V
  exact ⟨V, hn, rfl⟩

/-- A representation in the isomorphism class `n`. -/
def rep (n : 𝒜.toAddSubmonoid) : ComplexRep G := (exists_classMk_eq n).choose

/-- The chosen representation belongs to `𝒜`. -/
theorem rep_mem (n : 𝒜.toAddSubmonoid) : rep n ∈ 𝒜 := (exists_classMk_eq n).choose_spec.choose

/-- The class of the chosen representation in the class `n` is `n`. -/
theorem classMk_rep (n : 𝒜.toAddSubmonoid) : classMk (rep_mem n) = n :=
  (exists_classMk_eq n).choose_spec.choose_spec

/-- The chosen representation in the class of `V` is isomorphic to `V`. -/
theorem rep_classMk (hV : V ∈ 𝒜) : (rep (classMk hV)).IsIsomorphic V :=
  ComplexRepClass.mk_eq_mk_iff.1 (congrArg Subtype.val (classMk_rep (classMk hV)))

/-- The chosen representation in the class `m + n` is isomorphic to the direct sum. -/
theorem rep_add (m n : 𝒜.toAddSubmonoid) : (rep (m + n)).IsIsomorphic ((rep m).prod (rep n)) := by
  refine ComplexRepClass.mk_eq_mk_iff.1 ((congrArg Subtype.val (classMk_rep (m + n))).trans ?_)
  exact congrArg₂ (· + ·) (congrArg Subtype.val (classMk_rep m)).symm
    (congrArg Subtype.val (classMk_rep n)).symm

/-- The chosen representation in the class `0` is isomorphic to `0`. -/
theorem rep_zero : (rep (0 : 𝒜.toAddSubmonoid)).IsIsomorphic (.zero G) := rep_classMk zero_mem

variable (𝒜) in
/-- The homomorphism from the monoid of isomorphism classes to the Grothendieck group. -/
def classHom : 𝒜.toAddSubmonoid →+ 𝒜.RepGroup where
  toFun n := classOf (rep_mem n)
  map_zero' := (classOf_congr rep_zero _ zero_mem).trans (classOf_zero _)
  map_add' m n := (classOf_congr (rep_add m n) _ (prod_mem (rep_mem m) (rep_mem n))).trans
    (classOf_prod _ _ _)

/-- The homomorphism maps the class of `V` to the element of the Grothendieck group given by `V`. -/
@[simp]
theorem classHom_classMk (hV : V ∈ 𝒜) : classHom 𝒜 (classMk hV) = classOf hV :=
  classOf_congr (rep_classMk hV) _ _

end AdmissibleReps

/-- **The action of the monoid of the isomorphism classes of a class `𝒜` of representations** on
`⨁ M_a` given by operators `E(V)`, `V ∈ 𝒜`, of degree `δ(V)` with `E(U ⊕ V) = E(U) E(V)` and
`E(0) = 1`, which depend only on the isomorphism class of `V`. -/
def GradedMonoidAction.ofRepOver (𝒜 : AdmissibleReps G) {A : Type*} [AddCommGroup A]
    [DecidableEq A] {M : A → Type*} [∀ a, AddCommGroup (M a)]
    (E : ∀ V : ComplexRep G, V ∈ 𝒜 → AddMonoid.End (⨁ a, M a))
    (hcongr : ∀ U V (hU : U ∈ 𝒜) (hV : V ∈ 𝒜), U.IsIsomorphic V → E U hU = E V hV)
    (hprod : ∀ U V (hU : U ∈ 𝒜) (hV : V ∈ 𝒜), E (U.prod V) (prod_mem hU hV) = E U hU * E V hV)
    (hzero : E (.zero G) zero_mem = 1) (δ : 𝒜.toAddSubmonoid →+ A)
    {ε : ∀ V : ComplexRep G, V ∈ 𝒜 → A} (hε : ∀ V hV, δ (classMk hV) = ε V hV)
    (hδ : ∀ V (hV : V ∈ 𝒜) a x, ∃ y : M (a + ε V hV), E V hV (.of M a x) = .of M _ y) :
    GradedMonoidAction 𝒜.toAddSubmonoid M where
  deg := δ
  act :=
    { toFun n := E _ (rep_mem n.toAdd)
      map_one' := (hcongr _ _ _ _ rep_zero).trans hzero
      map_mul' m n := (hcongr _ _ _ _ (rep_add m.toAdd n.toAdd)).trans (hprod _ _ _ _) }
  homogeneous n a x := by
    have h := hδ _ (rep_mem n) a x
    rwa [← hε, classMk_rep] at h

/-- The class of `V` acts by the operator `E(V)`. -/
theorem GradedMonoidAction.ofRepOver_op {𝒜 : AdmissibleReps G} {A : Type*} [AddCommGroup A]
    [DecidableEq A] {M : A → Type*} [∀ a, AddCommGroup (M a)]
    (E : ∀ V : ComplexRep G, V ∈ 𝒜 → AddMonoid.End (⨁ a, M a)) (hcongr) (hprod) (hzero)
    (δ : 𝒜.toAddSubmonoid →+ A)
    {ε : ∀ V : ComplexRep G, V ∈ 𝒜 → A} (hε)
    (hδ : ∀ V (hV : V ∈ 𝒜) a x, ∃ y : M (a + ε V hV), E V hV (.of M a x) = .of M _ y)
    {V : ComplexRep G} (hV : V ∈ 𝒜) (x) :
    (GradedMonoidAction.ofRepOver 𝒜 E hcongr hprod hzero δ hε hδ).op (classMk hV) x = E V hV x :=
  DFunLike.congr_fun (hcongr _ _ (rep_mem _) hV (rep_classMk hV)) x

variable {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*}
  [AddCommGroup A]

/-! ### Cohomology -/

namespace StableCohomologyTheoryOver

variable (T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A)

variable (hC : IsSuspensionStable C)

/-- **Multiplication by the Euler class of `V` in a stable cohomology theory** (T. tom Dieck,
*Transformation Groups*, p. 194): the composite `h^a(X) ≅ h^{a+V}(S^V ∧ X) → h^{a+V}(X)` of the
suspension isomorphism and the map induced by the zero section `X → S^V ∧ X`. -/
def eulerMap {V : ComplexRep G} (hV : V ∈ 𝒜) (a : A) (X : C.FullSubcategory) :
    (T.h a).obj (.op X) ⟶ (T.h (a + T.ρ (classOf hV))).obj (.op X) :=
  T.σRep V hV a X (hC.obj V X).property ≫ (T.h _).map (zeroHom hC V X).op

/-- The Euler maps are natural transformations. -/
theorem eulerMap_naturality {V : ComplexRep G} (hV : V ∈ 𝒜) (a : A) {X Y : C.FullSubcategory}
    (f : X ⟶ Y) :
    (T.h a).map f.op ≫ T.eulerMap hC hV a X = T.eulerMap hC hV a Y ≫ (T.h _).map f.op := by
  rw [eulerMap, eulerMap, ← Category.assoc, T.σRep_naturality V hV a f (hC.obj V X).property
    (hC.obj V Y).property, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← op_comp, ← op_comp, zeroHom_naturality]
  rfl

/-- **III.(3.10)** (T. tom Dieck, *Transformation Groups*, p. 194) for stable cohomology theories:
if there is a `G`-map `Y → V ∖ {0}`, then multiplication by the Euler class of `V` is zero on
`h^*(Y⁺)`. -/
theorem eulerMap_addBasepoint_eq_zero (hP : ContainsPoints C) {V : ComplexRep G}
    (hV : V ∈ 𝒜) (a : A)
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] (hY : C (addBasepoint Y))
    (u : EquivariantMap G Y V)
    (hu : ∀ y, u y ≠ 0) : T.eulerMap hC hV a ⟨_, hY⟩ = 0 := by
  rw [eulerMap, T.map_eq_zero_of_homotopic_const hP _ _ (zeroSection_homotopic_const V u hu),
    Limits.comp_zero]

variable [DecidableEq A]

/-- The sum of the groups `h^a(X)`. -/
abbrev Total (X : C.FullSubcategory) : Type _ := ⨁ a, (T.h a).obj (.op X)

/-- The map `f^* : ⨁ h^a(Y) → ⨁ h^a(X)`. -/
def res {X Y : C.FullSubcategory} (f : X ⟶ Y) : T.Total Y →+ T.Total X := mapHom T.h f.op

/-- Functoriality: `(g f)^* = f^* g^*`. -/
theorem res_comp {X Y Z : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    T.res (f ≫ g) x = T.res f (T.res g x) := mapHom_comp T.h g.op f.op x

/-- The identity induces the identity. -/
theorem res_id (X : C.FullSubcategory) (x) : T.res (𝟙 X) x = x := mapHom_id T.h _ x

/-- Homotopic morphisms induce the same homomorphism. -/
theorem res_congr {X Y : C.FullSubcategory} {f g : X ⟶ Y} (h : Homotopic f.hom g.hom) :
    T.res f = T.res g := mapHom_congr T.h fun a ↦ T.homotopy_invariance a f g h

/-- An isomorphism induces an injective homomorphism. -/
theorem res_injective {X Y : C.FullSubcategory} (f : X ⟶ Y) [IsIso f] :
    Function.Injective (T.res f) :=
  Function.LeftInverse.injective (g := T.res (inv f)) fun x ↦ by
    rw [← res_comp, IsIso.inv_hom_id, res_id]

/-- The suspension isomorphism `σ^V : ⨁ h^a(X) → ⨁ h^a(S^V ∧ X)`. -/
def susp {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) : T.Total X →+ T.Total
    (hC.obj V X) :=
  shiftHom (· + T.ρ (classOf hV)) fun a ↦ (T.σRep V hV a X (hC.obj V X).property).hom

/-- The suspension isomorphism on the summand of degree `a`. -/
theorem susp_of {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) (a : A) (x : (T.h a).obj
    (.op X)) :
    T.susp hC hV X (.of _ a x) = .of (fun a ↦ (T.h a).obj (.op (hC.obj V X))) _
      (T.σRep V hV a X (hC.obj V X).property x) := shiftHom_of _ _ _ _

/-- The map `f^*` on the summand of degree `a`. -/
theorem res_of {X Y : C.FullSubcategory} (f : X ⟶ Y) (a : A) (x : (T.h a).obj (.op Y)) :
    T.res f (.of _ a x) = .of (fun a ↦ (T.h a).obj (.op X)) a ((T.h a).map f.op x) :=
  mapHom_of T.h f.op a x

/-- The map `f^*` preserves the degrees. -/
theorem exists_res_of {X Y : C.FullSubcategory} (f : X ⟶ Y) (a : A) (x : (T.h a).obj (.op Y)) :
    ∃ y, T.res f (.of _ a x) = .of (fun a ↦ (T.h a).obj (.op X)) a y := ⟨_, T.res_of f a x⟩

/-- The suspension homomorphism `σ^V` is injective. -/
theorem susp_injective {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) :
    Function.Injective (T.susp hC hV X) :=
  shiftHom_injective (add_injective _) _ fun a ↦ by
    have := T.isIso_σRep V hV a X (hC.obj V X).property
    exact (ConcreteCategory.bijective_of_isIso (T.σRep V hV a X (hC.obj V X).property)).1

/-- The suspension homomorphism `σ^V` is natural. -/
theorem susp_naturality {V : ComplexRep G} (hV : V ∈ 𝒜) {X Y : C.FullSubcategory} (f : X ⟶ Y) (y) :
    T.susp hC hV X (T.res f y) = T.res (suspHom hC V f) (T.susp hC hV Y y) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.susp hC hV X).comp (T.res f))
    (g := (T.res (suspHom hC V f)).comp (T.susp hC hV Y)) fun a y ↦ ?_) y
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, res_of, susp_of, susp_of, res_of]
  exact congrArg _ (ConcreteCategory.congr_hom (T.σRep_naturality V hV a f _ _) y)

/-- The suspension homomorphisms are compatible with direct sums of representations. -/
theorem susp_prod {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (X : C.FullSubcategory) (x) :
    T.susp hC hU _ (T.susp hC hV X x) = T.res (prodHom hC U V X) (T.susp hC (prod_mem hU hV) X x) :=
      by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.susp hC hU _).comp (T.susp hC hV X))
    (g := (T.res (prodHom hC U V X)).comp (T.susp hC (prod_mem hU hV) X)) fun a x ↦ ?_) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, susp_of, susp_of, susp_of, res_of]
  have h := ConcreteCategory.congr_hom (T.σRep_prod U V hU hV a X (hC.obj V X).property
    (hC.obj U (hC.obj V X)).property (hC.obj (U.prod V) X).property) x
  refine Eq.trans ?_ (congrArg _ h)
  exact (of_eqToHom_app T.h (by rw [classOf_prod hU hV (prod_mem hU hV), map_add, add_right_comm,
    add_assoc])
    _ _ _).symm

/-- The suspension homomorphisms are compatible with isomorphisms of representations. -/
theorem susp_congr {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (e : U ≃ₗ[ℂ] V) (he : ∀ (g : G) u,
    e (g • u) = g • e u)
    (X : C.FullSubcategory) (x) :
    T.res (congrHom hC e he X) (T.susp hC hV X x) = T.susp hC hU X x := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.res (congrHom hC e he X)).comp
    (T.susp hC hV X)) (g := T.susp hC hU X) fun a x ↦ ?_) x
  rw [AddMonoidHom.comp_apply, susp_of, susp_of, res_of]
  have h := ConcreteCategory.congr_hom (T.σRep_congr e he hU hV a X (hC.obj U X).property
    (hC.obj V X).property) x
  refine Eq.trans ?_ (congrArg _ h)
  exact (of_eqToHom_app T.h (by rw [classOf_congr ⟨e, he⟩ hU hV]) _ _ _).symm

/-- **Multiplication by the Euler class of `V`** on the sum of the groups `h^a(X)`. -/
def euler {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) : AddMonoid.End (T.Total X) :=
  (T.res (zeroHom hC V X)).comp (T.susp hC hV X)

/-- Multiplication by the Euler class is the suspension isomorphism followed by the map induced
by the zero section. -/
theorem euler_apply {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) (x) :
    T.euler hC hV X x = T.res (zeroHom hC V X) (T.susp hC hV X x) := rfl

/-- Multiplication by the Euler class on the summand of degree `a`. -/
theorem euler_of {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) (a : A) (x : (T.h a).obj
    (.op X)) :
    T.euler hC hV X (.of _ a x) = .of (fun a ↦ (T.h a).obj (.op X)) _ (T.eulerMap hC hV a X x) := by
  rw [euler_apply, susp_of, res_of]
  rfl

/-- The Euler maps are natural. -/
theorem euler_naturality {V : ComplexRep G} (hV : V ∈ 𝒜) {X Y : C.FullSubcategory} (f : X ⟶ Y) (y) :
    T.euler hC hV X (T.res f y) = T.res f (T.euler hC hV Y y) := by
  rw [euler_apply, euler_apply, susp_naturality, ← res_comp, ← res_comp, zeroHom_naturality]

/-- **The Euler map depends only on the isomorphism class of the representation.** -/
theorem euler_congr {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (h : U.IsIsomorphic V)
    (X : C.FullSubcategory) :
    T.euler hC hU X = T.euler hC hV X := by
  obtain ⟨e, he⟩ := h
  refine AddMonoid.End.ext _ fun x ↦ ?_
  rw [euler_apply, euler_apply, ← T.susp_congr hC hU hV e he, ← res_comp, zeroHom_congr]

/-- **The Euler maps are multiplicative**: `e(U ⊕ V) = e(U) e(V)`. -/
theorem euler_prod {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (X : C.FullSubcategory) :
    T.euler hC (prod_mem hU hV) X = T.euler hC hU X * T.euler hC hV X := by
  refine AddMonoid.End.ext _ fun x ↦ ?_
  change _ = T.euler hC hU X (T.euler hC hV X x)
  rw [T.euler_apply hC hV, euler_naturality, euler_apply, euler_apply, susp_prod, ← res_comp,
    ← res_comp, Category.assoc, zeroHom_prod]

/-- The Euler map of the representation `0` is the identity. -/
theorem euler_zero (X : C.FullSubcategory) : T.euler hC zero_mem X = 1 := by
  refine AddMonoid.End.ext _ fun x ↦ ?_
  have h : Function.Injective (T.euler hC zero_mem X) :=
    (T.res_injective (zeroHom hC (.zero G) X)).comp (T.susp_injective hC zero_mem X)
  refine h ?_
  change _ = T.euler hC zero_mem X x
  refine (DFunLike.congr_fun (T.euler_prod hC zero_mem zero_mem X) x).symm.trans ?_
  rw [T.euler_congr hC (prod_mem zero_mem zero_mem) zero_mem
    (ComplexRep.isIsomorphic_zero_prod _)]

/-- **The action of the monoid of isomorphism classes of representations by Euler classes** on the
cohomology groups of `X`. The class of `V` raises the degree by `ρ(V)`. -/
def eulerAction (X : C.FullSubcategory) :
    GradedMonoidAction 𝒜.toAddSubmonoid fun a ↦ (T.h a).obj (.op X) :=
  .ofRepOver 𝒜 (fun _ hV ↦ T.euler hC hV X) (fun _ _ hU hV h ↦ T.euler_congr hC hU hV h X)
    (fun _ _ hU hV ↦ T.euler_prod hC hU hV X) (T.euler_zero hC X) (T.ρ.comp (classHom 𝒜))
    (ε := fun _ hV ↦ T.ρ (classOf hV)) (fun _ hV ↦ congrArg T.ρ (classHom_classMk hV))
    fun _ hV a x ↦ ⟨_, T.euler_of hC hV X a x⟩

/-- The class of `V` acts by multiplication with the Euler class of `V`. -/
theorem eulerAction_op (X : C.FullSubcategory) {V : ComplexRep G} (hV : V ∈ 𝒜) (x) :
    (T.eulerAction hC X).op (classMk hV) x = T.euler hC hV X x :=
  GradedMonoidAction.ofRepOver_op _ _ _ _ _ _ _ hV x

/-- The degree of the operator given by a class of representations. -/
theorem eulerAction_deg (X : C.FullSubcategory) (n : 𝒜.toAddSubmonoid) :
    (T.eulerAction hC X).deg n = T.ρ (classHom 𝒜 n) := rfl

/-- Induced homomorphisms commute with the action by Euler classes. -/
theorem res_op {X Y : C.FullSubcategory} (f : X ⟶ Y) (n : 𝒜.toAddSubmonoid) (y) :
    T.res f ((T.eulerAction hC Y).op n y) = (T.eulerAction hC X).op n (T.res f y) := by
  obtain ⟨V, hV, rfl⟩ := exists_classMk_eq n
  rw [eulerAction_op, eulerAction_op, euler_naturality]

end StableCohomologyTheoryOver

/-! ### Homology -/

namespace StableHomologyTheoryOver

variable (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A)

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
def eulerMap {V : ComplexRep G} (hV : V ∈ 𝒜) (a : A) (X : C.FullSubcategory) :
    (T.h a).obj X ⟶ (T.h (a - T.ρ (classOf hV))).obj X :=
  have := T.isIso_σRep V hV (a - T.ρ (classOf hV)) X (hC.obj V X).property
  (T.h a).map (zeroHom hC V X) ≫ (eqToHom (congrArg T.h (sub_add_cancel _ _).symm)).app _ ≫
    inv (T.σRep V hV (a - T.ρ (classOf hV)) X (hC.obj V X).property)

/-- The Euler map followed by the suspension isomorphism `σ^V` is the map induced by the zero
section. -/
theorem eulerMap_comp_σRep {V : ComplexRep G} (hV : V ∈ 𝒜) (a : A) (X : C.FullSubcategory) :
    T.eulerMap hC hV a X ≫ T.σRep V hV (a - T.ρ (classOf hV)) X (hC.obj V X).property =
      (T.h a).map (zeroHom hC V X) ≫
        (eqToHom (congrArg T.h (sub_add_cancel _ _).symm)).app _ := by
  have := T.isIso_σRep V hV (a - T.ρ (classOf hV)) X (hC.obj V X).property
  rw [eulerMap, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The Euler maps are natural transformations. -/
theorem eulerMap_naturality {V : ComplexRep G} (hV : V ∈ 𝒜) (a : A) {X Y : C.FullSubcategory}
    (f : X ⟶ Y) :
    (T.h a).map f ≫ T.eulerMap hC hV a Y = T.eulerMap hC hV a X ≫ (T.h _).map f := by
  have := T.isIso_σRep V hV (a - T.ρ (classOf hV)) Y (hC.obj V Y).property
  rw [← cancel_mono (T.σRep V hV (a - T.ρ (classOf hV)) Y (hC.obj V Y).property), Category.assoc,
    eulerMap_comp_σRep, Category.assoc, T.σRep_naturality V hV _ f (hC.obj V X).property
    (hC.obj V Y).property, ← Category.assoc, ← Category.assoc, eulerMap_comp_σRep,
    ← Functor.map_comp, zeroHom_naturality, Functor.map_comp, Category.assoc, Category.assoc,
    NatTrans.naturality]
  rfl

/-- **III.(3.10)** (T. tom Dieck, *Transformation Groups*, p. 194) for stable homology theories: if
there is a `G`-map `Y → V ∖ {0}`, then multiplication by the Euler class of `V` is zero on
`h_*(Y⁺)`. -/
theorem eulerMap_addBasepoint_eq_zero (hP : ContainsPoints C) {V : ComplexRep G}
    (hV : V ∈ 𝒜) (a : A)
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] (hY : C (addBasepoint Y))
    (u : EquivariantMap G Y V)
    (hu : ∀ y, u y ≠ 0) : T.eulerMap hC hV a ⟨_, hY⟩ = 0 := by
  rw [eulerMap, T.map_eq_zero_of_homotopic_const hP _ _ (zeroSection_homotopic_const V u hu),
    Limits.zero_comp]

variable [DecidableEq A]

/-- The sum of the groups `h_a(X)`. -/
abbrev Total (X : C.FullSubcategory) : Type _ := ⨁ a, (T.h a).obj X

/-- The map `f_* : ⨁ h_a(X) → ⨁ h_a(Y)`. -/
def push {X Y : C.FullSubcategory} (f : X ⟶ Y) : T.Total X →+ T.Total Y := mapHom T.h f

/-- Functoriality: `(g f)_* = g_* f_*`. -/
theorem push_comp {X Y Z : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    T.push (f ≫ g) x = T.push g (T.push f x) := mapHom_comp T.h f g x

/-- The identity induces the identity. -/
theorem push_id (X : C.FullSubcategory) (x) : T.push (𝟙 X) x = x := mapHom_id T.h _ x

/-- Homotopic morphisms induce the same homomorphism. -/
theorem push_congr {X Y : C.FullSubcategory} {f g : X ⟶ Y} (h : Homotopic f.hom g.hom) :
    T.push f = T.push g := mapHom_congr T.h fun a ↦ T.homotopy_invariance a f g h

/-- An isomorphism induces an injective homomorphism. -/
theorem push_injective {X Y : C.FullSubcategory} (f : X ⟶ Y) [IsIso f] :
    Function.Injective (T.push f) :=
  Function.LeftInverse.injective (g := T.push (inv f)) fun x ↦ by
    rw [← push_comp, IsIso.hom_inv_id, push_id]

/-- The map `f_*` on the summand of degree `a`. -/
theorem push_of {X Y : C.FullSubcategory} (f : X ⟶ Y) (a : A) (x : (T.h a).obj X) :
    T.push f (.of _ a x) = .of (fun a ↦ (T.h a).obj Y) a ((T.h a).map f x) :=
  mapHom_of T.h f a x

/-- The map `f_*` preserves the degrees. -/
theorem exists_push_of {X Y : C.FullSubcategory} (f : X ⟶ Y) (a : A) (x : (T.h a).obj X) :
    ∃ y, T.push f (.of _ a x) = .of (fun a ↦ (T.h a).obj Y) a y := ⟨_, T.push_of f a x⟩

/-- The suspension isomorphism `σ^V : ⨁ h_a(X) → ⨁ h_a(S^V ∧ X)`. -/
def susp {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) : T.Total X →+ T.Total
    (hC.obj V X) :=
  shiftHom (· + T.ρ (classOf hV)) fun a ↦ (T.σRep V hV a X (hC.obj V X).property).hom

/-- The suspension isomorphism on the summand of degree `a`. -/
theorem susp_of {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) (a : A) (x : (T.h a).obj X)
    :
    T.susp hC hV X (.of _ a x) = .of (fun a ↦ (T.h a).obj (hC.obj V X)) _
      (T.σRep V hV a X (hC.obj V X).property x) := shiftHom_of _ _ _ _

/-- The suspension homomorphism `σ^V` is injective. -/
theorem susp_injective {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) :
    Function.Injective (T.susp hC hV X) :=
  shiftHom_injective (add_injective _) _ fun a ↦ by
    have := T.isIso_σRep V hV a X (hC.obj V X).property
    exact (ConcreteCategory.bijective_of_isIso (T.σRep V hV a X (hC.obj V X).property)).1

/-- The suspension homomorphism `σ^V` is natural. -/
theorem susp_naturality {V : ComplexRep G} (hV : V ∈ 𝒜) {X Y : C.FullSubcategory} (f : X ⟶ Y) (x) :
    T.susp hC hV Y (T.push f x) = T.push (suspHom hC V f) (T.susp hC hV X x) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.susp hC hV Y).comp (T.push f))
    (g := (T.push (suspHom hC V f)).comp (T.susp hC hV X)) fun a x ↦ ?_) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, push_of, susp_of, susp_of, push_of]
  exact congrArg _ (ConcreteCategory.congr_hom (T.σRep_naturality V hV a f _ _) x)

/-- The suspension homomorphisms are compatible with direct sums of representations. -/
theorem susp_prod {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (X : C.FullSubcategory) (x) :
    T.push (prodHom hC U V X) (T.susp hC hU _ (T.susp hC hV X x)) = T.susp hC (prod_mem hU hV) X
      x := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.push (prodHom hC U V X)).comp
    ((T.susp hC hU _).comp (T.susp hC hV X))) (g := T.susp hC (prod_mem hU hV) X) fun a x ↦ ?_) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, susp_of, susp_of, susp_of, push_of]
  have h := ConcreteCategory.congr_hom (T.σRep_prod U V hU hV a X (hC.obj V X).property
    (hC.obj U (hC.obj V X)).property (hC.obj (U.prod V) X).property) x
  refine Eq.trans ?_ (congrArg _ h)
  exact (of_eqToHom_app T.h (by rw [classOf_prod hU hV (prod_mem hU hV), map_add, add_right_comm,
    add_assoc])
    _ _ _).symm

/-- The suspension homomorphisms are compatible with isomorphisms of representations. -/
theorem susp_congr {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (e : U ≃ₗ[ℂ] V) (he : ∀ (g : G) u,
    e (g • u) = g • e u)
    (X : C.FullSubcategory) (x) :
    T.push (congrHom hC e he X) (T.susp hC hU X x) = T.susp hC hV X x := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.push (congrHom hC e he X)).comp
    (T.susp hC hU X)) (g := T.susp hC hV X) fun a x ↦ ?_) x
  rw [AddMonoidHom.comp_apply, susp_of, susp_of, push_of]
  have h := ConcreteCategory.congr_hom (T.σRep_congr e he hU hV a X (hC.obj U X).property
    (hC.obj V X).property) x
  refine Eq.trans ?_ (congrArg _ h)
  exact (of_eqToHom_app T.h (by rw [classOf_congr ⟨e, he⟩ hU hV]) _ _ _).symm

/-- **Multiplication by the Euler class of `V`** on the sum of the groups `h_a(X)`. -/
def euler {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) : AddMonoid.End (T.Total X) :=
  shiftHom (· - T.ρ (classOf hV)) fun a ↦ (T.eulerMap hC hV a X).hom

/-- Multiplication by the Euler class on the summand of degree `a`. -/
theorem euler_of {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) (a : A) (x : (T.h a).obj X)
    :
    T.euler hC hV X (.of _ a x) = .of (fun a ↦ (T.h a).obj X) _ (T.eulerMap hC hV a X x) :=
  shiftHom_of _ _ _ _

/-- The Euler map is characterized by the equation `σ^V e(V) = s^V_*`, where `s^V : X → S^V ∧ X` is
the zero section. -/
theorem susp_euler {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) (x) :
    T.susp hC hV X (T.euler hC hV X x) = T.push (zeroHom hC V X) x := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.susp hC hV X).comp (T.euler hC hV X))
    (g := T.push (zeroHom hC V X)) fun a x ↦ ?_) x
  change T.susp hC hV X (T.euler hC hV X (.of _ a x)) = _
  rw [euler_of, susp_of, push_of]
  refine (congrArg _ (ConcreteCategory.congr_hom (T.eulerMap_comp_σRep hC hV a X) x)).trans ?_
  exact of_eqToHom_app T.h (sub_add_cancel _ _).symm _ _ _

/-- The Euler maps are natural. -/
theorem euler_naturality {V : ComplexRep G} (hV : V ∈ 𝒜) {X Y : C.FullSubcategory} (f : X ⟶ Y) (x) :
    T.euler hC hV Y (T.push f x) = T.push f (T.euler hC hV X x) := by
  refine T.susp_injective hC hV Y ?_
  rw [susp_euler, susp_naturality, susp_euler, ← push_comp, ← push_comp, zeroHom_naturality]

/-- **The Euler map depends only on the isomorphism class of the representation.** -/
theorem euler_congr {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (h : U.IsIsomorphic V)
    (X : C.FullSubcategory) :
    T.euler hC hU X = T.euler hC hV X := by
  obtain ⟨e, he⟩ := h
  refine AddMonoid.End.ext _ fun x ↦ T.susp_injective hC hV X ?_
  rw [susp_euler, ← T.susp_congr hC hU hV e he, susp_euler, ← push_comp, zeroHom_congr]

/-- The Euler map of a direct sum as the composite in the other order. -/
theorem euler_prod' {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (X : C.FullSubcategory) :
    T.euler hC (prod_mem hU hV) X = T.euler hC hV X * T.euler hC hU X := by
  refine AddMonoid.End.ext _ fun x ↦ T.susp_injective hC (prod_mem hU hV) X ?_
  change _ = T.susp hC (prod_mem hU hV) X (T.euler hC hV X (T.euler hC hU X x))
  rw [susp_euler, ← T.susp_prod hC hU hV, susp_euler, susp_naturality,
    susp_euler, ← push_comp, ← push_comp, ← Category.assoc, ← zeroHom_naturality, Category.assoc,
    zeroHom_prod]

/-- **The Euler maps are multiplicative**: `e(U ⊕ V) = e(U) e(V)`. -/
theorem euler_prod {U V : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (X : C.FullSubcategory) :
    T.euler hC (prod_mem hU hV) X = T.euler hC hU X * T.euler hC hV X := by
  rw [T.euler_congr hC (prod_mem hU hV) (prod_mem hV hU)
    (ComplexRep.isIsomorphic_prod_comm U V), euler_prod']

/-- The Euler map of the representation `0` is the identity. -/
theorem euler_zero (X : C.FullSubcategory) : T.euler hC zero_mem X = 1 := by
  refine AddMonoid.End.ext _ fun x ↦ ?_
  have h : Function.Injective (T.euler hC zero_mem X) := by
    refine Function.Injective.of_comp (f := T.susp hC zero_mem X) ?_
    have h1 : T.susp hC zero_mem X ∘ T.euler hC zero_mem X = T.push (zeroHom hC (.zero G) X) :=
      funext (T.susp_euler hC _ X)
    rw [h1]
    exact T.push_injective _
  refine h ?_
  change _ = T.euler hC zero_mem X x
  refine (DFunLike.congr_fun (T.euler_prod hC zero_mem zero_mem X) x).symm.trans ?_
  rw [T.euler_congr hC (prod_mem zero_mem zero_mem) zero_mem
    (ComplexRep.isIsomorphic_zero_prod _)]

/-- **The action of the monoid of isomorphism classes of representations by Euler classes** on the
homology groups of `X`. The class of `V` lowers the degree by `ρ(V)`. -/
def eulerAction (X : C.FullSubcategory) :
    GradedMonoidAction 𝒜.toAddSubmonoid fun a ↦ (T.h a).obj X :=
  .ofRepOver 𝒜 (fun _ hV ↦ T.euler hC hV X) (fun _ _ hU hV h ↦ T.euler_congr hC hU hV h X)
    (fun _ _ hU hV ↦ T.euler_prod hC hU hV X) (T.euler_zero hC X) (-T.ρ.comp (classHom 𝒜))
    (ε := fun _ hV ↦ -T.ρ (classOf hV)) (fun _ hV ↦ congrArg (-T.ρ ·) (classHom_classMk hV))
    fun _ hV a x ↦ ⟨(eqToHom (congrArg T.h (sub_eq_add_neg _ _))).app X (T.eulerMap hC hV a X x),
      (T.euler_of hC hV X a x).trans (of_eqToHom_app T.h (sub_eq_add_neg _ _) _ _ _).symm⟩

/-- The class of `V` acts by multiplication with the Euler class of `V`. -/
theorem eulerAction_op (X : C.FullSubcategory) {V : ComplexRep G} (hV : V ∈ 𝒜) (x) :
    (T.eulerAction hC X).op (classMk hV) x = T.euler hC hV X x :=
  GradedMonoidAction.ofRepOver_op _ _ _ _ _ _ _ hV x

/-- The degree of the operator given by a class of representations. -/
theorem eulerAction_deg (X : C.FullSubcategory) (n : 𝒜.toAddSubmonoid) :
    (T.eulerAction hC X).deg n = -T.ρ (classHom 𝒜 n) := rfl

/-- Induced homomorphisms commute with the action by Euler classes. -/
theorem push_op {X Y : C.FullSubcategory} (f : X ⟶ Y) (n : 𝒜.toAddSubmonoid) (x) :
    T.push f ((T.eulerAction hC X).op n x) = (T.eulerAction hC Y).op n (T.push f x) := by
  obtain ⟨V, hV, rfl⟩ := exists_classMk_eq n
  rw [eulerAction_op, eulerAction_op, euler_naturality]

end StableHomologyTheoryOver

end TopComb

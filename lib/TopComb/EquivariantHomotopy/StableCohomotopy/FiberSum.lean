module

public import TopComb.EquivariantHomotopy.StableTheory.HomologyTheories
public import Mathlib.Algebra.DirectSum.Module

/-!
# Sums of graded functors over the fibres of a homomorphism of the gradings

Let `F_a : D → Ab`, `a ∈ A`, be functors and `π : A → B` a map. `TopComb.fiberFunctor F π b` is the
functor `X ↦ ⨁_{π(a) = b} F_a(X)`. A family of homomorphisms `F_a(X) → F_{s(a)}(Y)` with
`π(s(a)) = t(π(a))` defines homomorphisms `⨁_{π(a) = b} F_a(X) → ⨁_{π(a) = t(b)} F_a(Y)`
(`TopComb.fiberShift`). This is used to change the grading of a stable equivariant theory.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped DirectSum Classical

universe w t

namespace TopComb

variable {D : Type*} [Category D] {A : Type t} {B : Type*}
  (F : A → D ⥤ AddCommGrpCat.{max w t}) (π : A → B)

/-- **The functor** `X ↦ ⨁_{π(a) = b} F_a(X)`. -/
def fiberFunctor (b : B) : D ⥤ AddCommGrpCat.{max w t} where
  obj X := .of (⨁ a : {a // π a = b}, (F a).obj X)
  map f := AddCommGrpCat.ofHom (DirectSum.map fun a : {a // π a = b} ↦ ((F a).map f).hom)
  map_id X := AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun a x ↦ by
    rw [AddCommGrpCat.hom_ofHom, DirectSum.map_of, (F a).map_id]
    rfl)
  map_comp f g := (congrArg AddCommGrpCat.ofHom ((congrArg DirectSum.map
    (funext fun a : {a // π a = b} ↦ congrArg AddCommGrpCat.Hom.hom ((F a).map_comp f g))).trans
      (DirectSum.map_comp _ _))).trans (AddCommGrpCat.ofHom_comp _ _)

variable {F π}

/-- The element of `⨁_{π(a) = b} F_a(X)` given by an element of a summand. -/
def fiberOf {b : B} {X : D} (a : A) (h : π a = b) (x : (F a).obj X) :
    (fiberFunctor F π b).obj X :=
  DirectSum.of (fun a : {a // π a = b} ↦ (F a).obj X) ⟨a, h⟩ x

theorem fiberFunctor_map_fiberOf {b : B} {X Y : D} (f : X ⟶ Y) (a : A) (h : π a = b)
    (x : (F a).obj X) : (fiberFunctor F π b).map f (fiberOf a h x) = fiberOf a h ((F a).map f x) :=
  DirectSum.map_of _ _ _

/-- Homomorphisms which agree on the summands are equal. -/
theorem fiberFunctor_hom_ext {b : B} {X : D} {M : AddCommGrpCat.{max w t}}
    {f g : (fiberFunctor F π b).obj X ⟶ M}
    (h : ∀ a (ha : π a = b) x, f (fiberOf a ha x) = g (fiberOf a ha x)) : f = g :=
  AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun a x ↦ h a.1 a.2 x)

theorem fiberOf_eqToHom {b : B} {X : D} {a a' : A} (e : a = a') (h : π a = b) (h' : π a' = b)
    (e' : F a = F a') (x : (F a).obj X) :
    fiberOf (π := π) a' h' ((eqToHom e').app X x) = fiberOf a h x := by
  subst e
  rfl

theorem eqToHom_fiberOf {b b' : B} {X : D} (e : b = b') (a : A) (h : π a = b)
    (x : (F a).obj X) : (eqToHom (congrArg (fiberFunctor F π) e)).app X (fiberOf a h x) =
      fiberOf a (h.trans e) x := by
  subst e
  rfl

/-- **Exactness of the sums**. -/
theorem fiberFunctor_exact {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ∀ a, Function.Exact ((F a).map f) ((F a).map g)) (b : B) :
    Function.Exact ((fiberFunctor F π b).map f) ((fiberFunctor F π b).map g) := by
  intro y
  constructor
  · intro hy
    have h1 : ∀ a : {a // π a = b}, ∃ x, (F a).map f x = DirectSum.component ℤ _ _ a y := by
      intro a
      refine (h a.1 _).1 ?_
      exact (DirectSum.map_apply (fun a : {a // π a = b} ↦ ((F a).map g).hom) a y).symm.trans
        (congrArg (fun z : ⨁ a : {a // π a = b}, (F a).obj Z ↦ z a) hy)
    choose x hx using h1
    refine ⟨DirectSum.mk (fun a : {a // π a = b} ↦ (F a).obj X)
      (DFinsupp.support (β := fun a : {a // π a = b} ↦ (F a).obj Y) y) fun a ↦ x a, ?_⟩
    refine DFinsupp.ext fun a ↦ ?_
    refine (DirectSum.map_apply (fun a : {a // π a = b} ↦ ((F a).map f).hom) a _).trans ?_
    by_cases ha : a ∈ DFinsupp.support (β := fun a : {a // π a = b} ↦ (F a).obj Y) y
    · rw [DirectSum.mk_apply_of_mem ha]
      exact hx a
    · rw [DirectSum.mk_apply_of_notMem ha, map_zero]
      exact (DFinsupp.notMem_support_iff.1 ha).symm
  · rintro ⟨x, rfl⟩
    have h1 : (fiberFunctor F π b).map f ≫ (fiberFunctor F π b).map g =
        AddCommGrpCat.ofHom 0 := fiberFunctor_hom_ext fun a ha x ↦ by
      refine (congrArg _ (fiberFunctor_map_fiberOf f a ha x)).trans
        ((fiberFunctor_map_fiberOf g a ha _).trans ?_)
      rw [(h a).apply_apply_eq_zero]
      exact map_zero _
    exact ConcreteCategory.congr_hom h1 x

/-! ### Shifts of the degree -/

section Shift

variable {X Y : D} {s : A → A} {b b' : B} (hs : ∀ a, π a = b → π (s a) = b')
  (φ : ∀ a, (F a).obj X ⟶ (F (s a)).obj Y)

/-- The homomorphism `⨁_{π(a) = b} F_a(X) → ⨁_{π(a) = b'} F_a(Y)` given by homomorphisms
`F_a(X) → F_{s(a)}(Y)`. -/
def fiberShift : (fiberFunctor F π b).obj X ⟶ (fiberFunctor F π b').obj Y :=
  AddCommGrpCat.ofHom (DirectSum.toAddMonoid fun a : {a // π a = b} ↦
    (DirectSum.of (fun a : {a // π a = b'} ↦ (F a).obj Y) ⟨s a, hs a.1 a.2⟩).comp (φ a).hom)

theorem fiberShift_fiberOf (a : A) (h : π a = b) (x : (F a).obj X) :
    fiberShift hs φ (fiberOf a h x) = fiberOf (s a) (hs a h) (φ a x) :=
  DirectSum.toAddMonoid_of _ _ _

/-- The shift is an isomorphism, if all maps `F_a(X) → F_{s(a)}(Y)` are isomorphisms and `s` is a
bijection of the fibres. -/
theorem isIso_fiberShift [∀ a, IsIso (φ a)] (hinj : Function.Injective s)
    (hsurj : ∀ a, π a = b' → ∃ a', π a' = b ∧ s a' = a) : IsIso (fiberShift hs φ) := by
  let e : {a // π a = b} ≃ {a // π a = b'} := .ofBijective (fun a ↦ ⟨s a, hs a.1 a.2⟩)
    ⟨fun a a' h ↦ Subtype.ext (hinj (congrArg Subtype.val h)), fun a ↦ by
      obtain ⟨a', h, h'⟩ := hsurj a.1 a.2
      exact ⟨⟨a', h⟩, Subtype.ext h'⟩⟩
  let ψ : (fiberFunctor F π b').obj Y ⟶ (fiberFunctor F π b).obj X :=
    AddCommGrpCat.ofHom (DirectSum.toAddMonoid fun a : {a // π a = b'} ↦
      (DirectSum.of (fun a : {a // π a = b} ↦ (F a).obj X) (e.symm a)).comp
        ((eqToHom (by
          have h1 : a.1 = s (e.symm a).1 := congrArg Subtype.val (e.apply_symm_apply a).symm
          rw [← h1]) : (F a).obj Y ⟶ (F (s (e.symm a).1)).obj Y) ≫ inv (φ (e.symm a).1)).hom)
  have hψ : ∀ (a : {a // π a = b}) (x : (F a).obj X),
      ψ (fiberOf (e a).1 (e a).2 (φ a.1 x)) = fiberOf a.1 a.2 x := by
    intro a x
    refine (DirectSum.toAddMonoid_of _ _ _).trans ?_
    have h2 : ∀ (c : {a // π a = b}) (hc : c = a) (hc' : (F (e a).1).obj Y = (F (s c.1)).obj Y),
        DirectSum.of (fun a : {a // π a = b} ↦ (F a).obj X) c
          ((eqToHom hc' ≫ inv (φ c.1)) (φ a.1 x)) = fiberOf a.1 a.2 x := by
      rintro c rfl hc'
      refine congrArg _ ?_
      change (φ c.1 ≫ eqToHom hc' ≫ inv (φ c.1)) x = x
      rw [eqToHom_refl, Category.id_comp, IsIso.hom_inv_id]
      rfl
    exact h2 _ (e.symm_apply_apply a) _
  refine ⟨ψ, fiberFunctor_hom_ext fun a ha x ↦ ?_, fiberFunctor_hom_ext fun a ha y ↦ ?_⟩
  · refine (congrArg ψ (fiberShift_fiberOf hs φ a ha x)).trans ?_
    exact hψ ⟨a, ha⟩ x
  · obtain ⟨a, h, rfl⟩ := hsurj a ha
    obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (φ a)).2 y
    refine (congrArg (fiberShift hs φ) (hψ ⟨a, h⟩ x)).trans ?_
    exact fiberShift_fiberOf hs φ a h x

theorem fiberShift_naturality {X' Y' : D} (f : X ⟶ X') (g : Y ⟶ Y')
    (φ' : ∀ a, (F a).obj X' ⟶ (F (s a)).obj Y')
    (h : ∀ a, (F a).map f ≫ φ' a = φ a ≫ (F (s a)).map g) :
    (fiberFunctor F π b).map f ≫ fiberShift hs φ' =
      fiberShift hs φ ≫ (fiberFunctor F π b').map g :=
  fiberFunctor_hom_ext fun a ha x ↦ by
    refine (congrArg (fiberShift hs φ') (fiberFunctor_map_fiberOf f a ha x)).trans ?_
    refine (fiberShift_fiberOf hs φ' a ha _).trans ?_
    refine Eq.trans ?_ (congrArg ((fiberFunctor F π b').map g)
      (fiberShift_fiberOf hs φ a ha x)).symm
    refine Eq.trans ?_ (fiberFunctor_map_fiberOf g _ _ _).symm
    exact congrArg _ (ConcreteCategory.congr_hom (h a) x)

theorem fiberShift_comp {Z : D} {s' : A → A} {b'' : B} (hs' : ∀ a, π a = b' → π (s' a) = b'')
    (ψ : ∀ a, (F a).obj Y ⟶ (F (s' a)).obj Z) :
    fiberShift hs φ ≫ fiberShift hs' ψ =
      fiberShift (s := fun a ↦ s' (s a)) (fun a h ↦ hs' _ (hs a h)) fun a ↦ φ a ≫ ψ (s a) :=
  fiberFunctor_hom_ext fun a ha x ↦
    (congrArg (fiberShift hs' ψ) (fiberShift_fiberOf hs φ a ha x)).trans
      ((fiberShift_fiberOf hs' ψ _ _ _).trans (fiberShift_fiberOf (s := fun a ↦ s' (s a))
        (fun a h ↦ hs' _ (hs a h)) (fun a ↦ φ a ≫ ψ (s a)) a ha x).symm)

theorem fiberShift_map {Z : D} (g : Y ⟶ Z) :
    fiberShift hs φ ≫ (fiberFunctor F π b').map g = fiberShift hs fun a ↦ φ a ≫ (F _).map g :=
  fiberFunctor_hom_ext fun a ha x ↦
    (congrArg ((fiberFunctor F π b').map g) (fiberShift_fiberOf hs φ a ha x)).trans
      ((fiberFunctor_map_fiberOf g _ _ _).trans
        (fiberShift_fiberOf hs (fun a ↦ φ a ≫ (F (s a)).map g) a ha x).symm)

theorem fiberShift_eqToHom {b'' : B} (e : b' = b'')
    (e' : fiberFunctor F π b' = fiberFunctor F π b'') :
    fiberShift hs φ ≫ (eqToHom e').app Y = fiberShift (fun a h ↦ (hs a h).trans e) φ := by
  subst e
  rw [eqToHom_refl, NatTrans.id_app, Category.comp_id]

theorem fiberShift_congr {s' : A → A} (h : ∀ a, s a = s' a)
    (hs' : ∀ a, π a = b → π (s' a) = b') (ψ : ∀ a, (F a).obj X ⟶ (F (s' a)).obj Y)
    (hψ : ∀ a, φ a ≫ (eqToHom (congrArg F (h a))).app Y = ψ a) :
    fiberShift hs φ = fiberShift hs' ψ := by
  obtain rfl : s = s' := funext h
  refine congrArg (fiberShift hs) (funext fun a ↦ ?_)
  rw [← hψ a, eqToHom_refl, NatTrans.id_app, Category.comp_id]

end Shift

end TopComb

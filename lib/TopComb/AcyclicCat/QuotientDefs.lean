module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import TopComb.AcyclicCat.Nerve

/-!
# Quotients of categories by group actions

An action of a group `G` on a category `C` is a homomorphism `ρ : G →* End (Cat.of C)`. This is the
same as a homomorphism to the automorphism group (`TopComb.actionEquivAut`) and as a functor from
the one-object category of `G` that sends the object to `C`.

The quotient `C/G` is constructed explicitly, as `TopComb.AcyclicCat.QuotientCat ρ`. Its objects are
the orbits of the objects of `C`. Its morphisms are the classes of the morphisms of `C` for the
least equivalence relation `TopComb.AcyclicCat.OrbitHomRel` that identifies `f` with `g f` for all
`g` in `G` and is compatible with composition. This relation is the transitive closure of the
relation that two morphisms have decompositions of the same length whose corresponding factors lie
in the same orbits (`TopComb.AcyclicCat.orbitHomRel_iff_transGen`).

## Main statements

* `TopComb.AcyclicCat.existsUnique_quotientDesc`: the universal property of `C/G` among all
  categories, for functors that are invariant under `G`;
* `TopComb.AcyclicCat.isColimitQuotientCocone`: `C/G` is the colimit of the action in the category
  of categories, and `isColimitQuotientCoconeAC` the same in the category of acyclic categories;
* `TopComb.AcyclicCat.isAcyclicCat_quotientCat_iff`: for an acyclic category `C` the quotient is
  acyclic if and only if there is no arrow between two different objects of an orbit. This holds if
  `C` has finitely many objects or `G` is finite (`HasAntichainOrbits.of_finite_objects`,
  `HasAntichainOrbits.of_finite_group`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Sections 14.2 and 14.3.4.
-/

@[expose] public section

open CategoryTheory

universe w v u v' u'

namespace TopComb

/-- An action of a group on an object `X` of a category by endomorphisms is the same as an action by
automorphisms. -/
def actionEquivAut {G : Type w} [Group G] {A : Type u} [Category.{v} A] (X : A) :
    (G →* End X) ≃ (G →* Aut X) where
  toFun ρ := (Aut.unitsEndEquivAut X).toMonoidHom.comp ρ.toHomUnits
  invFun ρ := (Units.coeHom (End X)).comp ((Aut.unitsEndEquivAut X).symm.toMonoidHom.comp ρ)
  left_inv ρ := by
    ext g
    simp
  right_inv ρ := by
    refine MonoidHom.ext fun g => ?_
    refine (MulEquiv.eq_symm_apply (Aut.unitsEndEquivAut X)).1 (Units.ext ?_)
    simp

namespace AcyclicCat

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {G : Type w} [Group G]

/-! ### Actions on objects and on arrows -/

section Action

variable (ρ : G →* End (Cat.of C))

/-- The functor `C ⥤ C` by which an element `g` of the group acts. -/
abbrev act (g : G) : C ⥤ C := (ρ g).asHom.toFunctor

/-- The unit of the group acts as the identity functor. -/
theorem act_one : act ρ 1 = 𝟭 C := by
  rw [act, map_one]
  rfl

/-- A product acts as the composition of the functors. -/
theorem act_mul (g h : G) : act ρ (g * h) = act ρ h ⋙ act ρ g := by
  rw [act, map_mul]
  rfl

/-- The functor of `g` followed by the functor of `g⁻¹` is the identity. -/
theorem act_comp_inv (g : G) : act ρ g ⋙ act ρ g⁻¹ = 𝟭 C := by
  rw [← act_mul, inv_mul_cancel, act_one]

/-- The functor of `g⁻¹` followed by the functor of `g` is the identity. -/
theorem act_inv_comp (g : G) : act ρ g⁻¹ ⋙ act ρ g = 𝟭 C := by
  rw [← act_mul, mul_inv_cancel, act_one]

/-- The action on functors to `C`, for example on chains of arrows. -/
@[instance_reducible]
def functorMulAction (K : Type u') [Category.{v'} K] : MulAction G (K ⥤ C) where
  smul g s := s ⋙ act ρ g
  one_smul s := by
    change s ⋙ act ρ 1 = s
    rw [act_one]
    rfl
  mul_smul g h s := by
    change s ⋙ act ρ (g * h) = (s ⋙ act ρ h) ⋙ act ρ g
    rw [act_mul]
    rfl

/-- The action on the objects. -/
@[instance_reducible]
def objMulAction : MulAction G C where
  smul g x := (act ρ g).obj x
  one_smul x := by
    change (act ρ 1).obj x = x
    rw [act_one]
    rfl
  mul_smul g h x := by
    change (act ρ (g * h)).obj x = (act ρ g).obj ((act ρ h).obj x)
    rw [act_mul]
    rfl

/-- The action on the arrows. -/
def actArrow (g : G) (a : Arrow C) : Arrow C := (act ρ g).mapArrow.obj a

/-- The action on the arrow given by a morphism. -/
@[simp]
theorem actArrow_mk (g : G) {x y : C} (f : x ⟶ y) :
    actArrow ρ g (Arrow.mk f) = Arrow.mk ((act ρ g).map f) := rfl

/-- The source of the image of an arrow. -/
@[simp]
theorem actArrow_left (g : G) (a : Arrow C) : (actArrow ρ g a).left = (act ρ g).obj a.left := rfl

/-- The target of the image of an arrow. -/
@[simp]
theorem actArrow_right (g : G) (a : Arrow C) : (actArrow ρ g a).right = (act ρ g).obj a.right := rfl

/-- The unit of the group fixes all arrows. -/
@[simp]
theorem actArrow_one (a : Arrow C) : actArrow ρ 1 a = a := by
  rw [actArrow, act_one]
  rfl

/-- The action of a product on arrows. -/
theorem actArrow_mul (g h : G) (a : Arrow C) :
    actArrow ρ (g * h) a = actArrow ρ g (actArrow ρ h a) := by
  rw [actArrow, act_mul]
  rfl

/-- The action of `g⁻¹` on arrows is inverse to the action of `g`. -/
@[simp]
theorem actArrow_inv_actArrow (g : G) (a : Arrow C) : actArrow ρ g⁻¹ (actArrow ρ g a) = a := by
  rw [← actArrow_mul, inv_mul_cancel, actArrow_one]

/-- The action of `g` on arrows is inverse to the action of `g⁻¹`. -/
@[simp]
theorem actArrow_actArrow_inv (g : G) (a : Arrow C) : actArrow ρ g (actArrow ρ g⁻¹ a) = a := by
  rw [← actArrow_mul, mul_inv_cancel, actArrow_one]

/-- The action on the arrows, as an action of the group on a set. -/
@[instance_reducible]
def arrowMulAction : MulAction G (Arrow C) where
  smul g a := actArrow ρ g a
  one_smul := actArrow_one ρ
  mul_smul := actArrow_mul ρ

/-- The identity of an object is mapped to the identity of its image. -/
theorem actArrow_id (g : G) (x : C) :
    actArrow ρ g (Arrow.mk (𝟙 x)) = Arrow.mk (𝟙 ((act ρ g).obj x)) := by
  rw [actArrow_mk, CategoryTheory.Functor.map_id]

/-- The unit of the group fixes all objects. -/
@[simp]
theorem act_one_obj (x : C) : (act ρ 1).obj x = x := (objMulAction ρ).one_smul x

/-- The action of a product on objects. -/
theorem act_mul_obj (g h : G) (x : C) :
    (act ρ (g * h)).obj x = (act ρ g).obj ((act ρ h).obj x) := (objMulAction ρ).mul_smul g h x

/-- The action of `g⁻¹` on objects is inverse to the action of `g`. -/
@[simp]
theorem act_inv_act_obj (g : G) (x : C) : (act ρ g⁻¹).obj ((act ρ g).obj x) = x := by
  rw [← act_mul_obj, inv_mul_cancel, act_one_obj]

/-- The action of `g` on objects is inverse to the action of `g⁻¹`. -/
@[simp]
theorem act_act_inv_obj (g : G) (x : C) : (act ρ g).obj ((act ρ g⁻¹).obj x) = x := by
  rw [← act_mul_obj, mul_inv_cancel, act_one_obj]

/-- Group elements act injectively on objects. -/
theorem act_obj_injective (g : G) : Function.Injective (act ρ g).obj :=
  Function.LeftInverse.injective (act_inv_act_obj ρ g)

/-- Group elements act injectively on arrows. -/
theorem actArrow_injective (g : G) : Function.Injective (actArrow ρ g) :=
  Function.LeftInverse.injective (actArrow_inv_actArrow ρ g)

/-- Two objects lie in the same orbit. -/
def SameObjOrbit (x y : C) : Prop := ∃ g : G, (act ρ g).obj x = y

/-- Two arrows lie in the same orbit. -/
def SameArrowOrbit (a b : Arrow C) : Prop := ∃ g : G, actArrow ρ g a = b

variable {ρ}

/-- Every object lies in its own orbit. -/
theorem SameObjOrbit.refl (x : C) : SameObjOrbit ρ x x := ⟨1, act_one_obj ρ x⟩

/-- Lying in the same orbit is a symmetric relation on objects. -/
theorem SameObjOrbit.symm {x y : C} : SameObjOrbit ρ x y → SameObjOrbit ρ y x := by
  rintro ⟨g, rfl⟩
  exact ⟨g⁻¹, act_inv_act_obj ρ g x⟩

/-- Lying in the same orbit is a transitive relation on objects. -/
theorem SameObjOrbit.trans {x y z : C} : SameObjOrbit ρ x y → SameObjOrbit ρ y z →
    SameObjOrbit ρ x z := by
  rintro ⟨g, rfl⟩ ⟨h, rfl⟩
  exact ⟨h * g, act_mul_obj ρ h g x⟩

/-- Every arrow lies in its own orbit. -/
theorem SameArrowOrbit.refl (a : Arrow C) : SameArrowOrbit ρ a a := ⟨1, actArrow_one ρ a⟩

/-- Lying in the same orbit is a symmetric relation on arrows. -/
theorem SameArrowOrbit.symm {a b : Arrow C} : SameArrowOrbit ρ a b → SameArrowOrbit ρ b a := by
  rintro ⟨g, rfl⟩
  exact ⟨g⁻¹, actArrow_inv_actArrow ρ g a⟩

/-- Lying in the same orbit is a transitive relation on arrows. -/
theorem SameArrowOrbit.trans {a b c : Arrow C} : SameArrowOrbit ρ a b → SameArrowOrbit ρ b c →
    SameArrowOrbit ρ a c := by
  rintro ⟨g, rfl⟩ ⟨h, rfl⟩
  exact ⟨h * g, actArrow_mul ρ h g a⟩

/-- The sources of arrows in the same orbit lie in the same orbit. -/
theorem SameArrowOrbit.left {a b : Arrow C} : SameArrowOrbit ρ a b →
    SameObjOrbit ρ a.left b.left := by
  rintro ⟨g, rfl⟩
  exact ⟨g, rfl⟩

/-- The targets of arrows in the same orbit lie in the same orbit. -/
theorem SameArrowOrbit.right {a b : Arrow C} : SameArrowOrbit ρ a b →
    SameObjOrbit ρ a.right b.right := by
  rintro ⟨g, rfl⟩
  exact ⟨g, rfl⟩

/-- Identities lie in the same orbit if and only if the objects do. -/
theorem sameArrowOrbit_id_iff {x y : C} :
    SameArrowOrbit ρ (Arrow.mk (𝟙 x)) (Arrow.mk (𝟙 y)) ↔ SameObjOrbit ρ x y := by
  refine ⟨fun h => h.left, ?_⟩
  rintro ⟨g, rfl⟩
  exact ⟨g, actArrow_id ρ g x⟩

end Action

/-! ### The congruence generated by the action -/

section Relation

variable (ρ : G →* End (Cat.of C))

/-- **The congruence generated by a group action**: the least equivalence relation on the morphisms
of `C`, with arbitrary sources and targets, such that `f` is related to `g f` for all `g` in the
group, and `f ≫ k` is related to `f' ≫ k'` if `f` is related to `f'` and `k` to `k'`. -/
inductive OrbitHomRel : ∀ {a b a' b' : C}, (a ⟶ b) → (a' ⟶ b') → Prop
  /-- A morphism is related to its images under the group. -/
  | smul (g : G) {a b : C} (f : a ⟶ b) : OrbitHomRel f ((act ρ g).map f)
  /-- The relation is symmetric. -/
  | symm {a b a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'} : OrbitHomRel f f' → OrbitHomRel f' f
  /-- The relation is transitive. -/
  | trans {a b a' b' a'' b'' : C} {f : a ⟶ b} {f' : a' ⟶ b'} {f'' : a'' ⟶ b''} :
      OrbitHomRel f f' → OrbitHomRel f' f'' → OrbitHomRel f f''
  /-- The relation is compatible with composition. -/
  | comp {a b c a' b' c' : C} {f : a ⟶ b} {k : b ⟶ c} {f' : a' ⟶ b'} {k' : b' ⟶ c'} :
      OrbitHomRel f f' → OrbitHomRel k k' → OrbitHomRel (f ≫ k) (f' ≫ k')

variable {ρ}

/-- Every morphism is related to itself. -/
theorem OrbitHomRel.refl {a b : C} (f : a ⟶ b) : OrbitHomRel ρ f f :=
  (OrbitHomRel.smul 1 f).trans (OrbitHomRel.smul 1 f).symm

/-- Equal arrows are related. -/
theorem OrbitHomRel.of_eq {a b a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'}
    (h : Arrow.mk f = Arrow.mk f') : OrbitHomRel ρ f f' := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  exact h ▸ OrbitHomRel.refl f

/-- Arrows in the same orbit are related. -/
theorem SameArrowOrbit.homRel {a b a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'}
    (h : SameArrowOrbit ρ (Arrow.mk f) (Arrow.mk f')) : OrbitHomRel ρ f f' := by
  obtain ⟨g, hg⟩ := h
  exact (OrbitHomRel.smul g f).trans (.of_eq hg)

/-- Related morphisms have sources in the same orbit. -/
theorem OrbitHomRel.left {a b a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'} (h : OrbitHomRel ρ f f') :
    SameObjOrbit ρ a a' := by
  induction h with
  | smul g f => exact ⟨g, rfl⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih _ => exact ih

/-- Related morphisms have targets in the same orbit. -/
theorem OrbitHomRel.right {a b a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'} (h : OrbitHomRel ρ f f') :
    SameObjOrbit ρ b b' := by
  induction h with
  | smul g f => exact ⟨g, rfl⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ _ ih => exact ih

/-- Composition with a canonical arrow between equal objects in the middle. -/
theorem OrbitHomRel.comp_eqToHom {a b c d a' b' c' d' : C} {f : a ⟶ b} {k : c ⟶ d} {f' : a' ⟶ b'}
    {k' : c' ⟶ d'} (h : b = c) (h' : b' = c') (hf : OrbitHomRel ρ f f') (hk : OrbitHomRel ρ k k') :
    OrbitHomRel ρ (f ≫ eqToHom h ≫ k) (f' ≫ eqToHom h' ≫ k') := by
  subst h h'
  simpa using hf.comp hk

/-- The images of related morphisms under an invariant functor agree. -/
theorem OrbitHomRel.map_eq {F : C ⥤ D} (hF : ∀ g, act ρ g ⋙ F = F) {a b a' b' : C} {f : a ⟶ b}
    {f' : a' ⟶ b'} (h : OrbitHomRel ρ f f') : Arrow.mk (F.map f) = Arrow.mk (F.map f') := by
  have key {x y z x' y' z' : D} {p : x ⟶ y} {q : y ⟶ z} {p' : x' ⟶ y'} {q' : y' ⟶ z'}
      (h : Arrow.mk p = Arrow.mk p') (h' : Arrow.mk q = Arrow.mk q') :
      Arrow.mk (p ≫ q) = Arrow.mk (p' ≫ q') := by
    obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
    obtain ⟨_, rfl, h'⟩ := (Arrow.mk_eq_mk_iff _ _).1 h'
    simp_all
  induction h with
  | smul g f => exact (congrArg (fun H : C ⥤ D => Arrow.mk (H.map f)) (hF g)).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih ih' =>
    rw [F.map_comp, F.map_comp]
    exact key ih ih'

end Relation

/-! ### The quotient category -/

section QuotientCat

variable (ρ : G →* End (Cat.of C))

/-- The equivalence relation on the objects whose classes are the orbits. -/
@[instance_reducible]
def objSetoid : Setoid C where
  r := SameObjOrbit ρ
  iseqv := ⟨.refl, .symm, .trans⟩

/-- **The quotient `C/G` of a category by a group action**: the objects are the orbits of
the objects. -/
def QuotientCat : Type u := Quotient (objSetoid ρ)

namespace QuotientCat

variable {ρ}

/-- The orbit of an object, as an object of `C/G`. -/
def mk (ρ : G →* End (Cat.of C)) (x : C) : QuotientCat ρ := Quotient.mk (objSetoid ρ) x

/-- Two objects have the same class if and only if they lie in the same orbit. -/
theorem mk_eq_mk_iff {x y : C} : mk ρ x = mk ρ y ↔ SameObjOrbit ρ x y :=
  Quotient.eq (r := objSetoid ρ)

/-- Every object of the quotient is the class of an object. -/
theorem mk_surjective : Function.Surjective (mk ρ) := Quotient.mk_surjective

/-- The class of `g x` is the class of `x`. -/
@[simp]
theorem mk_act (g : G) (x : C) : mk ρ ((act ρ g).obj x) = mk ρ x :=
  (mk_eq_mk_iff.2 ⟨g, rfl⟩).symm

/-- A morphism of `C` whose source lies in the orbit `x` and whose target lies in the orbit `y`. -/
structure PreHom (x y : QuotientCat ρ) where
  /-- The source. -/
  src : C
  /-- The target. -/
  tgt : C
  /-- The morphism. -/
  hom : src ⟶ tgt
  /-- The source lies in the given orbit. -/
  src_eq : mk ρ src = x
  /-- The target lies in the given orbit. -/
  tgt_eq : mk ρ tgt = y

/-- The congruence, as an equivalence relation on the morphisms between two orbits. -/
@[instance_reducible]
def preHomSetoid (x y : QuotientCat ρ) : Setoid (PreHom x y) where
  r p q := OrbitHomRel ρ p.hom q.hom
  iseqv := ⟨fun p => .refl p.hom, .symm, .trans⟩

/-- **The morphisms of `C/G`** from the orbit `x` to the orbit `y`: the classes of the morphisms
of `C` from an object of `x` to an object of `y`. -/
def Hom (x y : QuotientCat ρ) : Type (max u v) := Quotient (preHomSetoid x y)

/-- The representatives of two composable morphisms are composable after moving the second one. -/
theorem PreHom.exists_act {x y z : QuotientCat ρ} (p : PreHom x y) (q : PreHom y z) :
    ∃ g : G, (act ρ g).obj q.src = p.tgt :=
  mk_eq_mk_iff.1 (q.src_eq.trans p.tgt_eq.symm)

/-- The composition of representatives: the second one is moved by a group element such that the
composition in `C` is defined. -/
noncomputable def PreHom.comp {x y z : QuotientCat ρ} (p : PreHom x y) (q : PreHom y z) :
    PreHom x z where
  src := p.src
  tgt := (act ρ (p.exists_act q).choose).obj q.tgt
  hom := p.hom ≫ eqToHom (p.exists_act q).choose_spec.symm ≫
    (act ρ (p.exists_act q).choose).map q.hom
  src_eq := p.src_eq
  tgt_eq := (mk_act _ _).trans q.tgt_eq

/-- The composition of representatives is related to every composition of related morphisms. -/
theorem PreHom.comp_rel {x y z : QuotientCat ρ} (p : PreHom x y) (q : PreHom y z) {a b c : C}
    {f : a ⟶ b} {k : b ⟶ c} (hf : OrbitHomRel ρ p.hom f) (hk : OrbitHomRel ρ q.hom k) :
    OrbitHomRel ρ (p.comp q).hom (f ≫ k) := by
  have h := OrbitHomRel.comp_eqToHom (p.exists_act q).choose_spec.symm rfl hf
    ((OrbitHomRel.smul (p.exists_act q).choose q.hom).symm.trans hk)
  rwa [eqToHom_refl, Category.id_comp] at h

/-- The second of two morphisms of `C/G` with a common object has a representative that can be
composed with a given representative of the first one. -/
theorem PreHom.exists_rel {y z : QuotientCat ρ} (q : PreHom y z) {b : C}
    (h : QuotientCat.mk ρ b = y) :
    ∃ (c : C) (k : b ⟶ c), OrbitHomRel ρ q.hom k ∧ QuotientCat.mk ρ c = z := by
  obtain ⟨g, hg⟩ := mk_eq_mk_iff.1 (q.src_eq.trans h.symm)
  refine ⟨(act ρ g).obj q.tgt, eqToHom hg.symm ≫ (act ρ g).map q.hom, ?_,
    (mk_act _ _).trans q.tgt_eq⟩
  exact (OrbitHomRel.smul g q.hom).trans (.of_eq (Arrow.arrow_mk_eqToHom_comp _ _).symm)

noncomputable instance : Category.{max u v} (QuotientCat ρ) where
  Hom := Hom
  id x := Quotient.mk (preHomSetoid x x)
    ⟨Quotient.out x, Quotient.out x, 𝟙 _, Quotient.out_eq x, Quotient.out_eq x⟩
  comp := Quotient.map₂ PreHom.comp fun p p' hp q q' hq => by
    exact OrbitHomRel.comp_eqToHom _ _ hp
      ((OrbitHomRel.smul _ _).symm.trans (hq.trans (OrbitHomRel.smul _ _)))
  id_comp {x _} f := by
    induction f using Quotient.ind with | _ p
    refine Quotient.sound (s := preHomSetoid _ _) ?_
    have h := sameArrowOrbit_id_iff.2 (mk_eq_mk_iff.1 ((Quotient.out_eq x).trans p.src_eq.symm))
    exact (PreHom.comp_rel _ _ h.homRel (.refl p.hom)).trans (.of_eq (by rw [Category.id_comp]))
  comp_id {_ y} f := by
    induction f using Quotient.ind with | _ p
    refine Quotient.sound (s := preHomSetoid _ _) ?_
    have h := sameArrowOrbit_id_iff.2 (mk_eq_mk_iff.1 ((Quotient.out_eq y).trans p.tgt_eq.symm))
    exact (PreHom.comp_rel _ _ (.refl p.hom) h.homRel).trans (.of_eq (by rw [Category.comp_id]))
  assoc f g h := by
    induction f using Quotient.ind with | _ p
    induction g using Quotient.ind with | _ q
    induction h using Quotient.ind with | _ r
    obtain ⟨c, k, hk, hc⟩ := q.exists_rel p.tgt_eq
    obtain ⟨d, l, hl, -⟩ := r.exists_rel hc
    refine Quotient.sound (s := preHomSetoid _ _) ?_
    have h₁ := PreHom.comp_rel _ r (p.comp_rel q (.refl _) hk) hl
    have h₂ := PreHom.comp_rel p _ (.refl _) (q.comp_rel r hk hl)
    exact (h₁.trans (.of_eq (by rw [Category.assoc]))).trans h₂.symm

end QuotientCat

/-- **The projection** `C ⥤ C/G`: an object is mapped to its orbit, and a morphism to its class. -/
noncomputable def quotientπ : C ⥤ QuotientCat ρ where
  obj := QuotientCat.mk ρ
  map f := Quotient.mk (QuotientCat.preHomSetoid _ _) ⟨_, _, f, rfl, rfl⟩
  map_id _ := Quotient.sound (s := QuotientCat.preHomSetoid _ _)
    (sameArrowOrbit_id_iff.2 (QuotientCat.mk_eq_mk_iff.1 (Quotient.out_eq _).symm)).homRel
  map_comp f k := Quotient.sound (s := QuotientCat.preHomSetoid _ _)
    (QuotientCat.PreHom.comp_rel ⟨_, _, f, rfl, rfl⟩ ⟨_, _, k, rfl, rfl⟩ (.refl f) (.refl k)).symm

variable {ρ}

/-- The projection maps an object to its orbit. -/
theorem quotientπ_obj (x : C) : (quotientπ ρ).obj x = QuotientCat.mk ρ x := rfl

/-- **The objects of `C/G` are the orbits of the objects of `C`.** -/
theorem quotientπ_obj_eq_iff {x y : C} :
    (quotientπ ρ).obj x = (quotientπ ρ).obj y ↔ SameObjOrbit ρ x y :=
  QuotientCat.mk_eq_mk_iff

/-- The projection is surjective on objects. -/
theorem quotientπ_obj_surjective : Function.Surjective (quotientπ ρ).obj :=
  QuotientCat.mk_surjective

/-- The class of a morphism does not depend on the names of the source and the target. -/
theorem quotient_hom_mk_eq {x y x' y' : QuotientCat ρ} (p : QuotientCat.PreHom x y) (hx : x' = x)
    (hy : y' = y) :
    (eqToHom hx ≫ (Quotient.mk (QuotientCat.preHomSetoid x y) p : x ⟶ y) ≫ eqToHom hy.symm :
      x' ⟶ y') = Quotient.mk (QuotientCat.preHomSetoid x' y')
        ⟨p.src, p.tgt, p.hom, p.src_eq.trans hx.symm, p.tgt_eq.trans hy.symm⟩ := by
  subst hx hy
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- **Two morphisms of `C` have the same class in `C/G` if and only if they are related by
the congruence.** -/
theorem quotientπ_map_eq_iff {a b a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'} :
    Arrow.mk ((quotientπ ρ).map f) = Arrow.mk ((quotientπ ρ).map f') ↔ OrbitHomRel ρ f f' := by
  constructor
  · intro h
    obtain ⟨hx, hy, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
    exact Quotient.exact (s := QuotientCat.preHomSetoid _ _)
      (h.trans (quotient_hom_mk_eq ⟨_, _, f', rfl, rfl⟩ hx hy))
  · intro h
    have hx := QuotientCat.mk_eq_mk_iff.2 h.left
    have hy := QuotientCat.mk_eq_mk_iff.2 h.right
    refine (Arrow.mk_eq_mk_iff _ _).2 ⟨hx, hy, ?_⟩
    refine Eq.trans ?_ (quotient_hom_mk_eq ⟨_, _, f', rfl, rfl⟩ hx hy).symm
    exact Quotient.sound (s := QuotientCat.preHomSetoid _ _) h

/-- Every morphism of `C/G` is the class of a morphism of `C`. -/
theorem exists_quotientπ_map (a : Arrow (QuotientCat ρ)) :
    ∃ (x y : C) (f : x ⟶ y), a = Arrow.mk ((quotientπ ρ).map f) := by
  obtain ⟨_, _, q, rfl⟩ := a.mk_surjective
  induction q using Quotient.ind with | _ p
  obtain ⟨a, b, f, rfl, rfl⟩ := p
  exact ⟨a, b, f, rfl⟩

/-- Every morphism of `C/G` with source the orbit of `x` is the class of a morphism with
source `x`. -/
theorem exists_quotientπ_map_of_left {x : C} (a : Arrow (QuotientCat ρ))
    (h : a.left = (quotientπ ρ).obj x) :
    ∃ (y : C) (f : x ⟶ y), a = Arrow.mk ((quotientπ ρ).map f) := by
  obtain ⟨x', y, f, rfl⟩ := exists_quotientπ_map a
  obtain ⟨g, rfl⟩ := quotientπ_obj_eq_iff.1 h
  exact ⟨_, (act ρ g).map f, quotientπ_map_eq_iff.2 (.smul g f)⟩

/-- Every morphism of `C/G` with target the orbit of `y` is the class of a morphism with
target `y`. -/
theorem exists_quotientπ_map_of_right {y : C} (a : Arrow (QuotientCat ρ))
    (h : a.right = (quotientπ ρ).obj y) :
    ∃ (x : C) (f : x ⟶ y), a = Arrow.mk ((quotientπ ρ).map f) := by
  obtain ⟨x, y', f, rfl⟩ := exists_quotientπ_map a
  obtain ⟨g, rfl⟩ := quotientπ_obj_eq_iff.1 h
  exact ⟨_, (act ρ g).map f, quotientπ_map_eq_iff.2 (.smul g f)⟩

variable (ρ) in
/-- The projection is invariant. -/
theorem act_comp_quotientπ (g : G) : act ρ g ⋙ quotientπ ρ = quotientπ ρ :=
  Arrow.functor_ext fun _ _ f => quotientπ_map_eq_iff.2 (OrbitHomRel.smul g f).symm

variable (ρ) in
/-- Functors from `C/G` are determined by their compositions with the projection. -/
theorem quotient_functor_ext {F F' : QuotientCat ρ ⥤ D}
    (h : quotientπ ρ ⋙ F = quotientπ ρ ⋙ F') : F = F' := by
  refine Arrow.functor_ext fun x y q => ?_
  obtain ⟨a, b, f, hf⟩ := exists_quotientπ_map (Arrow.mk q)
  rw [hf]
  exact congrArg (fun H : C ⥤ D => Arrow.mk (H.map f)) h

/-- The map on the objects of `C/G` that is given by an invariant functor. -/
def quotientObjDesc (F : C ⥤ D) (hF : ∀ g, act ρ g ⋙ F = F) : QuotientCat ρ → D :=
  Quotient.lift F.obj fun x y h => by
    obtain ⟨g, rfl⟩ := h
    exact (CategoryTheory.Functor.congr_obj (hF g) x).symm

/-- The value of the induced functor on the class of an object. -/
theorem quotientObjDesc_eq (F : C ⥤ D) (hF : ∀ g, act ρ g ⋙ F = F) {a : C} {x : QuotientCat ρ}
    (h : QuotientCat.mk ρ a = x) : quotientObjDesc F hF x = F.obj a := by
  subst h
  rfl

/-- The functor on `C/G` given by an invariant functor on `C`. -/
def quotientDesc (F : C ⥤ D) (hF : ∀ g, act ρ g ⋙ F = F) : QuotientCat ρ ⥤ D where
  obj := quotientObjDesc F hF
  map {x y} := Quotient.lift (fun p => eqToHom (quotientObjDesc_eq F hF p.src_eq) ≫ F.map p.hom ≫
      eqToHom (quotientObjDesc_eq F hF p.tgt_eq).symm) fun p q h => by
    obtain ⟨hx, hy, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (h.map_eq hF)
    simp [h]
  map_id x := by
    obtain ⟨x, rfl⟩ := quotientπ_obj_surjective x
    rw [← CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans ((Category.comp_id _).trans (F.map_id x))
  map_comp {x y z} p q := by
    obtain ⟨a, b, f, hf⟩ := exists_quotientπ_map (Arrow.mk p)
    obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf
    obtain ⟨c, k, hk⟩ := exists_quotientπ_map_of_left (x := b) (Arrow.mk q) rfl
    obtain ⟨_, rfl, h'⟩ := (Arrow.mk_eq_mk_iff _ _).1 hk
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h h'
    obtain rfl := h
    obtain rfl := h'
    rw [← CategoryTheory.Functor.map_comp]
    have key {a b : C} (f : a ⟶ b) : 𝟙 (F.obj a) ≫ F.map f ≫ 𝟙 (F.obj b) = F.map f := by simp
    exact (key (f ≫ k)).trans ((F.map_comp f k).trans (congrArg₂ _ (key f).symm (key k).symm))

/-- The functor given by an invariant functor, composed with the projection, is this functor. -/
theorem quotientπ_comp_desc (F : C ⥤ D) (hF : ∀ g, act ρ g ⋙ F = F) :
    quotientπ ρ ⋙ quotientDesc F hF = F :=
  Arrow.functor_ext fun _ _ f => congrArg (Arrow.mk (X := F.obj _) (Y := F.obj _))
    ((Category.id_comp (F.map f ≫ 𝟙 (F.obj _))).trans (Category.comp_id (F.map f)))

variable (ρ) in
/-- **The universal property of `C/G`**: a functor on `C` that is invariant under `G` factors
uniquely through the projection. -/
theorem existsUnique_quotientDesc (F : C ⥤ D) (hF : ∀ g, act ρ g ⋙ F = F) :
    ∃! F' : QuotientCat ρ ⥤ D, quotientπ ρ ⋙ F' = F :=
  ⟨quotientDesc F hF, quotientπ_comp_desc F hF, fun _ h =>
    quotient_functor_ext ρ (h.trans (quotientπ_comp_desc F hF).symm)⟩

end QuotientCat

/-! ### The explicit description of the congruence -/

section Decomposition

variable (ρ : G →* End (Cat.of C))

/-- Two morphisms have decompositions of the same positive length such that corresponding factors
lie in the same orbits. -/
inductive HaveOrbitDecomp : ∀ {a b a' b' : C}, (a ⟶ b) → (a' ⟶ b') → Prop
  /-- Decompositions with one factor. -/
  | single {a b a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'}
      (h : SameArrowOrbit ρ (Arrow.mk f) (Arrow.mk f')) : HaveOrbitDecomp f f'
  /-- A further factor at the beginning. -/
  | cons {a b c a' b' c' : C} {f : a ⟶ b} {k : b ⟶ c} {f' : a' ⟶ b'} {k' : b' ⟶ c'}
      (h : SameArrowOrbit ρ (Arrow.mk f) (Arrow.mk f')) (h' : HaveOrbitDecomp k k') :
      HaveOrbitDecomp (f ≫ k) (f' ≫ k')

variable {ρ}

/-- The relation only depends on the arrows. -/
theorem HaveOrbitDecomp.of_eq {a b a' b' c d c' d' : C} {f : a ⟶ b} {f' : a' ⟶ b'} {k : c ⟶ d}
    {k' : c' ⟶ d'} (h : HaveOrbitDecomp ρ f f') (hf : Arrow.mk f = Arrow.mk k)
    (hf' : Arrow.mk f' = Arrow.mk k') : HaveOrbitDecomp ρ k k' := by
  obtain ⟨rfl, rfl, hf⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf
  obtain ⟨rfl, rfl, hf'⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf hf'
  exact hf ▸ hf' ▸ h

/-- Morphisms with decompositions into parts in the same orbits are related. -/
theorem HaveOrbitDecomp.orbitHomRel {a b a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'}
    (h : HaveOrbitDecomp ρ f f') : OrbitHomRel ρ f f' := by
  induction h with
  | single h => exact h.homRel
  | cons h _ ih => exact h.homRel.comp ih

/-- The relation is symmetric. -/
theorem HaveOrbitDecomp.symm {a b a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'}
    (h : HaveOrbitDecomp ρ f f') : HaveOrbitDecomp ρ f' f := by
  induction h with
  | single h => exact .single h.symm
  | cons h _ ih => exact .cons h.symm ih

/-- Decompositions of two composable morphisms can be joined. -/
theorem HaveOrbitDecomp.comp {a b c a' b' c' : C} {f : a ⟶ b} {k : b ⟶ c} {f' : a' ⟶ b'}
    {k' : b' ⟶ c'} (h : HaveOrbitDecomp ρ f f') (h' : HaveOrbitDecomp ρ k k') :
    HaveOrbitDecomp ρ (f ≫ k) (f' ≫ k') := by
  induction h with
  | single h => exact .cons h h'
  | cons h _ ih => simpa only [Category.assoc] using .cons h (ih h')

/-- The relation of having decompositions with factors in the same orbits, on the arrows. -/
def orbitDecompRel (ρ : G →* End (Cat.of C)) (x y : Arrow C) : Prop :=
  HaveOrbitDecomp ρ x.hom y.hom

/-- A morphism that can be composed with the first of two related morphisms can be moved within its
orbit such that it can be composed with the second one. -/
theorem exists_transGen_comp_right {x y : Arrow C}
    (h : Relation.TransGen (orbitDecompRel ρ) x y) {c : C} (k : x.right ⟶ c) :
    ∃ (c' : C) (k' : y.right ⟶ c'), SameArrowOrbit ρ (Arrow.mk k) (Arrow.mk k') ∧
      Relation.TransGen (orbitDecompRel ρ) (Arrow.mk (x.hom ≫ k)) (Arrow.mk (y.hom ≫ k')) := by
  have key {x y : Arrow C} (h : orbitDecompRel ρ x y) {c : C} (k : x.right ⟶ c) :
      ∃ (c' : C) (k' : y.right ⟶ c'), SameArrowOrbit ρ (Arrow.mk k) (Arrow.mk k') ∧
        orbitDecompRel ρ (Arrow.mk (x.hom ≫ k)) (Arrow.mk (y.hom ≫ k')) := by
    obtain ⟨g, hg⟩ := h.orbitHomRel.right
    have hk : SameArrowOrbit ρ (Arrow.mk k) (Arrow.mk (eqToHom hg.symm ≫ (act ρ g).map k)) :=
      ⟨g, (Arrow.arrow_mk_eqToHom_comp _ _).symm⟩
    exact ⟨_, _, hk, HaveOrbitDecomp.comp h (.single hk)⟩
  induction h with
  | single h =>
    obtain ⟨c', k', hk, h'⟩ := key h k
    exact ⟨c', k', hk, .single h'⟩
  | tail _ h ih =>
    obtain ⟨c', k', hk, h'⟩ := ih
    obtain ⟨c'', k'', hk', h''⟩ := key h k'
    exact ⟨c'', k'', hk.trans hk', h'.tail h''⟩

/-- A morphism that can be composed with the first of two related morphisms can be moved within its
orbit such that it can be composed with the second one. -/
theorem exists_transGen_comp_left {x y : Arrow C}
    (h : Relation.TransGen (orbitDecompRel ρ) x y) {c : C} (k : c ⟶ x.left) :
    ∃ (c' : C) (k' : c' ⟶ y.left), SameArrowOrbit ρ (Arrow.mk k) (Arrow.mk k') ∧
      Relation.TransGen (orbitDecompRel ρ) (Arrow.mk (k ≫ x.hom)) (Arrow.mk (k' ≫ y.hom)) := by
  have key {x y : Arrow C} (h : orbitDecompRel ρ x y) {c : C} (k : c ⟶ x.left) :
      ∃ (c' : C) (k' : c' ⟶ y.left), SameArrowOrbit ρ (Arrow.mk k) (Arrow.mk k') ∧
        orbitDecompRel ρ (Arrow.mk (k ≫ x.hom)) (Arrow.mk (k' ≫ y.hom)) := by
    obtain ⟨g, hg⟩ := h.orbitHomRel.left
    have hk : SameArrowOrbit ρ (Arrow.mk k) (Arrow.mk ((act ρ g).map k ≫ eqToHom hg)) :=
      ⟨g, (Arrow.arrow_mk_comp_eqToHom _ _).symm⟩
    exact ⟨_, _, hk, .cons hk h⟩
  induction h with
  | single h =>
    obtain ⟨c', k', hk, h'⟩ := key h k
    exact ⟨c', k', hk, .single h'⟩
  | tail _ h ih =>
    obtain ⟨c', k', hk, h'⟩ := ih
    obtain ⟨c'', k'', hk', h''⟩ := key h k'
    exact ⟨c'', k'', hk.trans hk', h'.tail h''⟩

/-- **The explicit description of the congruence**: two morphisms are related if and only if they
are related by the transitive closure of the relation of having decompositions of the same length
with corresponding factors in the same orbits. -/
theorem orbitHomRel_iff_transGen {a b a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'} :
    OrbitHomRel ρ f f' ↔
      Relation.TransGen (orbitDecompRel ρ) (Arrow.mk f) (Arrow.mk f') := by
  constructor
  · intro h
    induction h with
    | smul g f => exact .single (.single ⟨g, rfl⟩)
    | symm _ ih =>
      have := Relation.transGen_swap.2 ih
      exact Relation.TransGen.mono (p := orbitDecompRel ρ)
        (fun x y (h : orbitDecompRel ρ y x) => HaveOrbitDecomp.symm h) _ _ this
    | trans _ _ ih ih' => exact ih.trans ih'
    | @comp a b c a' b' c' f k f' k' _ _ ih ih' =>
      obtain ⟨d, k₁, hk, h₁⟩ := exists_transGen_comp_right ih k
      obtain ⟨e, f₁, hf, h₂⟩ := exists_transGen_comp_left
        (x := Arrow.mk k₁) (y := Arrow.mk k') (.head (.single hk.symm) ih') f'
      exact h₁.trans (h₂.tail (.cons hf.symm (.single (.refl _))))
  · intro h
    have key {x y : Arrow C} (h : Relation.TransGen (orbitDecompRel ρ) x y) :
        OrbitHomRel ρ x.hom y.hom := by
      induction h with
      | single h => exact h.orbitHomRel
      | tail _ h ih => exact ih.trans h.orbitHomRel
    exact key h

/-- **The congruence is the least one**: it is contained in every equivalence relation on the arrows
that relates every arrow to its images under the group and is compatible with composition. -/
theorem OrbitHomRel.le {r : Arrow C → Arrow C → Prop} (hr : Equivalence r)
    (hG : ∀ (g : G) (x : Arrow C), r x (actArrow ρ g x))
    (hcomp : ∀ {a b c a' b' c' : C} (f : a ⟶ b) (k : b ⟶ c) (f' : a' ⟶ b') (k' : b' ⟶ c'),
      r (Arrow.mk f) (Arrow.mk f') → r (Arrow.mk k) (Arrow.mk k') →
        r (Arrow.mk (f ≫ k)) (Arrow.mk (f' ≫ k')))
    {a b a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'} (h : OrbitHomRel ρ f f') :
    r (Arrow.mk f) (Arrow.mk f') := by
  induction h with
  | smul g f => exact hG g (Arrow.mk f)
  | symm _ ih => exact hr.symm ih
  | trans _ _ ih ih' => exact hr.trans ih ih'
  | comp _ _ ih ih' => exact hcomp _ _ _ _ ih ih'

end Decomposition

/-! ### The quotient as a colimit -/

section Colimit

open Limits

variable {C : Type u} [Category.{max u v} C] (ρ : G →* End (Cat.of C))

/-- The projection to `C/G` as a cocone of the diagram of the action in the category of
categories. -/
noncomputable def quotientCocone : Cocone (SingleObj.functor ρ) where
  pt := Cat.of (QuotientCat ρ)
  ι :=
    { app := fun _ => (quotientπ ρ).toCatHom
      naturality := fun _ _ g => Cat.Hom.ext (act_comp_quotientπ ρ g) }

/-- **The quotient `C/G` is the colimit of the action in the category of categories.** -/
noncomputable def isColimitQuotientCocone : IsColimit (quotientCocone ρ) where
  desc s := (quotientDesc (s.ι.app (SingleObj.star G)).toFunctor fun g =>
    congrArg Cat.Hom.toFunctor
      (s.w (j := SingleObj.star G) (j' := SingleObj.star G) g)).toCatHom
  fac _ _ := Cat.Hom.ext (quotientπ_comp_desc _ _)
  uniq _ _ hm := Cat.Hom.ext (quotient_functor_ext ρ
    ((congrArg Cat.Hom.toFunctor (hm (SingleObj.star G))).trans (quotientπ_comp_desc _ _).symm))

end Colimit

/-! ### Acyclic quotients -/

section Acyclic

variable (ρ : G →* End (Cat.of C))

/-- The orbits of the objects are antichains: there is no arrow between two different objects of
an orbit. -/
def HasAntichainOrbits : Prop :=
  ∀ ⦃g : G⦄ ⦃x : C⦄, (x ⟶ (act ρ g).obj x) → (act ρ g).obj x = x

variable {ρ}

/-- If the orbits are antichains, then an arrow between two objects of the same orbit has equal
source and target. -/
theorem HasAntichainOrbits.eq (h : HasAntichainOrbits ρ) {x y : C} (hxy : SameObjOrbit ρ x y)
    (f : x ⟶ y) : x = y := by
  obtain ⟨g, rfl⟩ := hxy
  exact (h f).symm

/-- An arrow from `x` to `g x` gives arrows from `x` to `gⁿ x` for all `n`. -/
theorem nonempty_hom_act_pow {g : G} {x : C} (f : x ⟶ (act ρ g).obj x) (n : ℕ) :
    Nonempty ((act ρ g).obj x ⟶ (act ρ (g ^ (n + 1))).obj x) := by
  induction n with
  | zero => exact ⟨eqToHom (by simp)⟩
  | succ n ih =>
    obtain ⟨k⟩ := ih
    refine ⟨(act ρ g).map f ≫ (act ρ g).map k ≫ eqToHom ?_⟩
    rw [← act_mul_obj, ← pow_succ']

/-- If a positive power of `g` fixes `x` and there is an arrow from `x` to `g x`, then `g`
fixes `x`. -/
theorem act_obj_eq_of_pow [IsAcyclicCat C] {g : G} {x : C} (f : x ⟶ (act ρ g).obj x) {n : ℕ}
    (hn : 0 < n) (h : (act ρ (g ^ n)).obj x = x) : (act ρ g).obj x = x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨k⟩ := nonempty_hom_act_pow f n
  exact IsAcyclicCat.obj_eq (k ≫ eqToHom h) f

/-- For an acyclic category with finitely many objects, the orbits of every group action are
antichains. -/
theorem HasAntichainOrbits.of_finite_objects [IsAcyclicCat C] [Finite C] :
    HasAntichainOrbits ρ := by
  intro g x f
  obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => (act ρ (g ^ n)).obj x
  wlog hlt : m < n generalizing m n
  · exact this n m hmn.symm h.symm (lt_of_le_of_ne (not_lt.1 hlt) hmn.symm)
  refine act_obj_eq_of_pow f (Nat.sub_pos_of_lt hlt) (act_obj_injective ρ (g ^ m) ?_)
  rw [← act_mul_obj, ← pow_add, Nat.add_sub_cancel' hlt.le]
  exact h.symm

/-- For an action of a finite group on an acyclic category the orbits are antichains. -/
theorem HasAntichainOrbits.of_finite_group [IsAcyclicCat C] [Finite G] :
    HasAntichainOrbits ρ := fun g x f =>
  act_obj_eq_of_pow f (orderOf_pos g) (by rw [pow_orderOf_eq_one, act_one_obj])

/-- In an acyclic category, a morphism related to an identity is an identity. -/
theorem OrbitHomRel.isIdentity_iff [IsAcyclicCat C] {a b a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'}
    (h : OrbitHomRel ρ f f') : a = b ↔ a' = b' := by
  induction h with
  | smul g f => exact (act_obj_injective ρ g).eq_iff.symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | @comp a b c a' b' c' f k f' k' _ _ ih ih' =>
    constructor
    · rintro rfl
      have h := IsAcyclicCat.obj_eq f k
      exact (ih.1 h).trans (ih'.1 h.symm)
    · rintro rfl
      have h := IsAcyclicCat.obj_eq f' k'
      exact (ih.2 h).trans (ih'.2 h.symm)

/-- **The quotient of an acyclic category is acyclic if and only if the orbits of the objects are
antichains.** -/
theorem isAcyclicCat_quotientCat_iff [IsAcyclicCat C] :
    IsAcyclicCat (QuotientCat ρ) ↔ HasAntichainOrbits ρ := by
  constructor
  · intro _ g x f
    have h := IsAcyclicCat.end_eq_id ((quotientπ ρ).map f ≫ eqToHom (QuotientCat.mk_act g x))
    have h' : Arrow.mk ((quotientπ ρ).map f) = Arrow.mk ((quotientπ ρ).map (𝟙 x)) := by
      refine (Arrow.arrow_mk_comp_eqToHom _ (QuotientCat.mk_act g x)).symm.trans ?_
      rw [CategoryTheory.Functor.map_id]
      exact congrArg Arrow.mk h
    exact ((quotientπ_map_eq_iff.1 h').isIdentity_iff.2 rfl).symm
  · intro hρ
    refine ⟨fun {x} q => ?_, fun {x y} p q => ?_⟩
    · obtain ⟨a, b, f, hf⟩ := exists_quotientπ_map (Arrow.mk q)
      obtain ⟨rfl, hb, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf
      obtain rfl := hρ.eq (quotientπ_obj_eq_iff.1 hb) f
      rw [h, IsAcyclicCat.end_eq_id f, CategoryTheory.Functor.map_id]
      simp
    · obtain ⟨a, b, f, hf⟩ := exists_quotientπ_map (Arrow.mk p)
      obtain ⟨rfl, rfl, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf
      obtain ⟨c, k, hk⟩ := exists_quotientπ_map_of_left (x := b) (Arrow.mk q) rfl
      obtain ⟨-, hc, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 hk
      obtain rfl := hρ.eq (quotientπ_obj_eq_iff.1 hc) (f ≫ k)
      rw [IsAcyclicCat.obj_eq f k]

/-- The quotient of an acyclic category by a finite group is acyclic. -/
instance [IsAcyclicCat C] [Finite G] : IsAcyclicCat (QuotientCat ρ) :=
  isAcyclicCat_quotientCat_iff.2 .of_finite_group

/-- The quotient of an acyclic category with finitely many objects by a group is acyclic. -/
instance [IsAcyclicCat C] [Finite C] : IsAcyclicCat (QuotientCat ρ) :=
  isAcyclicCat_quotientCat_iff.2 .of_finite_objects

/-- The quotient of a finite category has finitely many objects. -/
instance [Finite C] : Finite (QuotientCat ρ) := Finite.of_surjective _ quotientπ_obj_surjective

/-- The quotient of a finite category has finitely many arrows. -/
instance [Finite (Arrow C)] : Finite (Arrow (QuotientCat ρ)) :=
  Finite.of_surjective (quotientπ ρ).mapArrow.obj fun a => by
    obtain ⟨x, y, f, rfl⟩ := exists_quotientπ_map a
    exact ⟨Arrow.mk f, rfl⟩

end Acyclic

/-! ### The colimit in the category of acyclic categories -/

section ColimitAC

open Limits

variable {C : Type u} [Category.{max u v} C] [IsAcyclicCat C]

/-- An action of a group on an acyclic category as an object of the category `AC`, as an action on
the category. -/
abbrev catAction (ρ : G →* End (AC.of C)) : G →* End (Cat.of C) :=
  ((ObjectProperty.ι _).mapEnd (AC.of C)).comp ρ

/-- An action on an acyclic category as an action in the category `AC` of acyclic categories. -/
def acAction (ρ : G →* End (Cat.of C)) : G →* End (AC.of C) where
  toFun g := .of ⟨(ρ g).asHom⟩
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

variable (ρ : G →* End (AC.of C)) [IsAcyclicCat (QuotientCat (catAction ρ))]

/-- The projection to `C/G` as a cocone of the diagram of the action in the category of acyclic
categories. -/
noncomputable def quotientCoconeAC : Cocone (SingleObj.functor ρ) where
  pt := AC.of (QuotientCat (catAction ρ))
  ι :=
    { app := fun _ => ⟨(quotientπ (catAction ρ)).toCatHom⟩
      naturality := fun _ _ g =>
        ObjectProperty.hom_ext _ (Cat.Hom.ext (act_comp_quotientπ (catAction ρ) g)) }

/-- **The quotient `C/G` is the colimit of the action in the category of acyclic categories**, if it
is acyclic. This is the case for finite groups, and for categories with finitely many objects. -/
noncomputable def isColimitQuotientCoconeAC : IsColimit (quotientCoconeAC ρ) where
  desc s := ⟨(quotientDesc (ρ := catAction ρ) (s.ι.app (SingleObj.star G)).hom.toFunctor fun g =>
    congrArg (fun f : AC.of C ⟶ s.pt => f.hom.toFunctor)
      (s.w (j := SingleObj.star G) (j' := SingleObj.star G) g)).toCatHom⟩
  fac _ _ := ObjectProperty.hom_ext _ (Cat.Hom.ext (quotientπ_comp_desc _ _))
  uniq _ _ hm := ObjectProperty.hom_ext _ (Cat.Hom.ext (quotient_functor_ext (catAction ρ)
    ((congrArg Cat.Hom.toFunctor ((ObjectProperty.ι _).congr_map
      (hm (SingleObj.star G)))).trans (quotientπ_comp_desc _ _).symm)))

end ColimitAC

end AcyclicCat

end TopComb

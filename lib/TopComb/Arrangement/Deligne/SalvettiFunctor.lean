module

public import TopComb.Arrangement.Deligne.PosetCovering
public import TopComb.Arrangement.Deligne.SimplicialArrangement

/-!
# The functor from the Salvetti poset to the category of positive galleries

The Salvetti poset of an arrangement of hyperplanes consists of the pairs `(A, C)` of a face `A` and
a region `C` with `A ≤ C`, and `(A, C) ≤ (A', A' ∘ C)` for `A ≤ A'`. The minimal galleries from `C`
to `A' ∘ C` are the morphisms of a functor from the Salvetti poset to the category of positive
galleries. Together with `ArrowPoset` it gives a model of the covering of the Salvetti complex that
belongs to the groupoid of galleries, and its positive part.

## Main definitions

* `AffineArrangement.salvettiFunctor l`: the functor to the category of positive galleries;
* `AffineArrangement.salvettiGalFunctor l`: the functor to the groupoid of galleries;
* `AffineArrangement.PosArrow R₀`: the poset of the triples `(A, C, h)` of an element `(A, C)` of
  the Salvetti poset and a class `h` of positive galleries from `R₀` to `C`;
* `AffineArrangement.PosArrow.top a`: the class `h`, continued by the minimal galleries from `C` to
  the region that is opposite to `C` at the face `A`.

## Main results

* `AffineArrangement.PosArrow.top_eq`: if `a ≤ b`, then `top a` is `top b`, continued by a minimal
  gallery.

## References

* M. Salvetti, *Topology of the complement of real hyperplanes in ℂ^N*, Invent. Math. 88 (1987),
  603–618.
-/

@[expose] public section

open Set CategoryTheory
open scoped TopComb.SignVector

namespace TopComb

/-- The elements of the poset of arrows above `(p, g)` correspond to the elements above `p`. -/
def ArrowPoset.iciOrderIso {P : Type*} [PartialOrder P] {C : Type*} [Category* C] {F : P ⥤ C}
    {X : C} (a : ArrowPoset F X) : Set.Ici a ≃o Set.Ici a.base where
  toFun b := ⟨b.1.base, b.2.1⟩
  invFun p := ⟨⟨p.1, a.hom ≫ F.map (homOfLE p.2)⟩, p.2, rfl⟩
  left_inv b := Subtype.ext (eq_of_le_of_le (e := a) ⟨b.2.1, rfl⟩ b.2 rfl)
  right_inv _ := rfl
  map_rel_iff' {b c} := by
    refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    rw [← b.2.2, ← c.2.2, Category.assoc, ← F.map_comp]
    rfl

namespace AffineArrangement

open Gallery

variable {ι K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  {l : ι → V →ₗ[K] K}

namespace SalvettiPoset

variable {p q r : SalvettiPoset (centralForms l)}

/-- The region of an element of the Salvetti poset. -/
def reg (p : SalvettiPoset (centralForms l)) : Region l := ⟨p.region, p.region_ne_zero⟩

theorem reg_ne_zero (p : SalvettiPoset (centralForms l)) (i : ι) : p.reg.signs i ≠ 0 :=
  p.region_ne_zero i

theorem face_eq (p : SalvettiPoset (centralForms l)) (i : ι) :
    p.face.signs i = 0 ∨ p.face.signs i = p.reg.signs i :=
  or_iff_not_imp_left.2 fun h => p.face_le_region i h

theorem face_eq_of_le (h : p ≤ q) (i : ι) :
    p.face.signs i = 0 ∨ p.face.signs i = q.face.signs i :=
  or_iff_not_imp_left.2 fun h' => h.1 i h'

theorem signs_reg_of_le (h : p ≤ q) (i : ι) :
    q.reg.signs i = if q.face.signs i = 0 then p.reg.signs i else q.face.signs i :=
  congrFun h.2 i

/-- A pair of a region and one of its faces. -/
def ofLE (A : Face (centralForms l)) (C : Region l) (h : A ≤ C.face) :
    SalvettiPoset (centralForms l) := ⟨A, C.face, C.ne_zero, h⟩

@[simp] theorem reg_ofLE (A : Face (centralForms l)) (C : Region l) (h : A ≤ C.face) :
    (ofLE A C h).reg = C := rfl

theorem ext_reg (h : p.face = q.face) (h' : p.reg = q.reg) : p = q :=
  SalvettiPoset.ext h (congrArg Region.face h')

variable [IsStrictOrderedRing K] [Finite ι]

/-- The region that is opposite to the region of `p` at the face of `p`. -/
noncomputable def far (p : SalvettiPoset (centralForms l)) : Region l := Region.oppAt p.face p.reg

theorem signs_far (p : SalvettiPoset (centralForms l)) (i : ι) :
    p.far.signs i = if p.face.signs i = 0 then -p.reg.signs i else p.face.signs i := rfl

private theorem btw_aux : ∀ a b c d : SignType, d ≠ 0 → (a = 0 ∨ a = b) → (b = 0 ∨ b = c) →
    ((if b = 0 then d else b) = d ∨
      (if b = 0 then d else b) = if c = 0 then (if b = 0 then d else b) else c) := by
  decide

omit [IsStrictOrderedRing K] in
/-- For `p ≤ q ≤ r` the region of `q` lies between the regions of `p` and of `r`. -/
theorem btw_reg (h : p ≤ q) (h' : q ≤ r) : Btw p.reg q.reg r.reg := by
  rw [Region.btw_iff]
  intro i
  rw [signs_reg_of_le h', signs_reg_of_le h]
  exact btw_aux _ _ _ _ (p.reg_ne_zero i) (face_eq_of_le h i) (face_eq_of_le h' i)

private theorem btw_aux₂ : ∀ a b c : SignType, c ≠ 0 → (a = 0 ∨ a = c) → (a = 0 ∨ a = b) →
    ((if b = 0 then c else b) = c ∨ (if b = 0 then c else b) = if a = 0 then -c else a) ∧
    ((if b = 0 then -(if b = 0 then c else b) else b) = (if b = 0 then c else b) ∨
      (if b = 0 then -(if b = 0 then c else b) else b) = if a = 0 then -c else a) := by
  decide

/-- For `p ≤ q` the region of `q` lies between the region of `p` and its opposite region. -/
theorem btw_reg_far (h : p ≤ q) : Btw p.reg q.reg p.far := by
  rw [Region.btw_iff]
  intro i
  rw [signs_reg_of_le h, signs_far]
  exact (btw_aux₂ _ _ _ (p.reg_ne_zero i) (p.face_eq i) (face_eq_of_le h i)).1

/-- For `p ≤ q` the region opposite to the region of `q` lies between the region of `q` and the
region opposite to the region of `p`. -/
theorem btw_far_far (h : p ≤ q) : Btw q.reg q.far p.far := by
  rw [Region.btw_iff]
  intro i
  rw [signs_far, signs_reg_of_le h, signs_far]
  exact (btw_aux₂ _ _ _ (p.reg_ne_zero i) (p.face_eq i) (face_eq_of_le h i)).2

end SalvettiPoset

open SalvettiPoset

variable [IsStrictOrderedRing K] [Finite ι]

variable (l) in
/-- **The functor from the Salvetti poset to the category of positive galleries**: the pair `(A, C)`
goes to `C`, and the relation `(A, C) ≤ (A', C')` to the class of the minimal galleries from `C`
to `C'`. -/
noncomputable def salvettiFunctor : SalvettiPoset (centralForms l) ⥤ Positive (Region l) where
  obj p := pt p.reg
  map {p q} _ := geod p.reg q.reg
  map_id p := geod_self p.reg
  map_comp f g := (geod_comp_geod (btw_reg (leOfHom f) (leOfHom g))).symm

variable (l) in
/-- The functor from the Salvetti poset to the groupoid of galleries. -/
noncomputable def salvettiGalFunctor : SalvettiPoset (centralForms l) ⥤ Gal (Region l) :=
  salvettiFunctor l ⋙ FreeGroupoid.of _

/-- **The positive part of the covering of the Salvetti poset**: the triples of a region `C`, a face
`A` of `C` and a class of positive galleries from `R₀` to `C`. -/
abbrev PosArrow (R₀ : Region l) : Type _ := ArrowPoset (salvettiFunctor l) (pt R₀)

namespace PosArrow

variable {R₀ : Region l} {a b : PosArrow R₀}

/-- The class of positive galleries of a triple. -/
def gal (a : PosArrow R₀) : pt R₀ ⟶ pt a.base.reg := a.hom

/-- The triple of a pair and a class of positive galleries. -/
def of (p : SalvettiPoset (centralForms l)) (h : pt R₀ ⟶ pt p.reg) : PosArrow R₀ := ⟨p, h⟩

omit [IsStrictOrderedRing K] in
theorem le_iff_gal :
    a ≤ b ↔ a.base ≤ b.base ∧ a.gal ≫ geod a.base.reg b.base.reg = b.gal :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The classes of the galleries with the starting point `R₀`. -/
abbrev Germ (R₀ : Region l) : Type _ := Σ C : Region l, pt R₀ ⟶ pt C

/-- The class `f`, continued by the minimal galleries from the end of `f` to `E`. -/
noncomputable def Germ.step (f : Germ R₀) (E : Region l) : Germ R₀ := ⟨E, f.2 ≫ geod f.1 E⟩

omit [IsStrictOrderedRing K] in
theorem Germ.step_eq_self (f : Germ R₀) {E : Region l} (h : E = f.1) : f.step E = f := by
  subst h
  exact congrArg (Sigma.mk f.1) ((congrArg (f.2 ≫ ·) (geod_self _)).trans (Category.comp_id _))

omit [IsStrictOrderedRing K] in
theorem Germ.weight_step (f : Germ R₀) (E : Region l) :
    weight (f.step E).2 = weight f.2 + d f.1 E :=
  (weight_comp _ _).trans (congrArg _ (weight_geod _ _))

/-- The class of the galleries of `(A, C, h)`, continued by the minimal galleries from `C` to the
region that is opposite to `C` at the face `A`. -/
noncomputable def top (a : PosArrow R₀) : Germ R₀ :=
  ⟨a.base.far, a.gal ≫ geod a.base.reg a.base.far⟩

theorem top_eq (h : a ≤ b) : top a = (top b).step a.base.far := by
  refine congrArg (Sigma.mk _) ?_
  change a.gal ≫ geod a.base.reg a.base.far = (b.gal ≫ geod b.base.reg b.base.far) ≫
    geod b.base.far a.base.far
  rw [← (le_iff_gal.1 h).2, Category.assoc, Category.assoc,
    geod_comp_geod (btw_far_far (le_iff_gal.1 h).1),
    geod_comp_geod (btw_reg_far (le_iff_gal.1 h).1)]

end PosArrow

end AffineArrangement

end TopComb

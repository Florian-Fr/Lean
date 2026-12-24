module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.ConeSequence
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.Algebra.Category.Grp.Preadditive

/-!
# Homotopy functors and split summands

Let `C` be a class of pointed `G`-spaces and `F` a functor from `C` to a preadditive category.

* `IsHalfExact F`: the functor `F` is homotopy invariant, it sends constant maps to zero, and it is
  exact on the sequences `X → Y → C(i)` of the maps `i` with a left inverse. The functors `h_a` of a
  stable equivariant homology theory have this property
  (`StableHomologyTheory.isHalfExact`), and so do the functors `h^a` of a cohomology theory,
  considered as covariant functors into the opposite category of the category of abelian groups
  (`StableCohomologyTheory.isHalfExact`). So statements on such functors hold for homology and
  cohomology.
* `IsHalfExact.map_eq_add`: if `X` is a retract of `Y`, by maps `i` and `p`, and if `r` and `s` are
  self-maps of `Y` such that `r` is constant on `X`, `s` is the identity on `X`, and `r` and `s`
  agree modulo `X`, then `F(s) = F(r) + F(i p)`. This is the additivity of `F` for finite wedges.

The theories are those of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, (6.8),
p. 144–146.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w

namespace TopComb

open PointedGSpace

variable {G : Type v} [Group G] {C : ObjectProperty (PointedGSpace.{u} G)}

section Functor

variable {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟]

/-- **Half exact homotopy functors** on the class `C` of pointed `G`-spaces: homotopy invariant
functors which send constant maps to zero and are exact on the sequences `X → Y → C(i)` of the maps
`i : X → Y` with a left inverse `p`. The exactness is the statement that a morphism `u` into `F(Y)`
which becomes zero in `F(C(i))` is `F(i) F(p) u`. -/
structure IsHalfExact (F : C.FullSubcategory ⥤ 𝒟) : Prop where
  map_congr : ∀ {X Y : C.FullSubcategory} (f g : X ⟶ Y), Homotopic f.hom g.hom → F.map f = F.map g
  map_const : ∀ {X Y : C.FullSubcategory} (f : X ⟶ Y), Homotopic f.hom (constHom X.obj Y.obj) →
    F.map f = 0
  factor : ∀ {X Y : C.FullSubcategory} (i : X ⟶ Y) (p : Y ⟶ X) (hi : C (cone i.hom)),
    i ≫ p = 𝟙 X → ∀ {Z : 𝒟} (u : Z ⟶ F.obj Y),
      u ≫ F.map (ObjectProperty.homMk (coneIncl i.hom) : Y ⟶ ⟨_, hi⟩) = 0 →
        u ≫ F.map p ≫ F.map i = u

/-- **Additivity for a split summand.** Let `i : X → Y` have the left inverse `p`, and let `r` and
`s` be self-maps of `Y` such that `r p` is constant, `s p = p` and `r`, `s` are homotopic as maps to
the cone of `i`. Then `F(s) = F(r) + F(i p)`. -/
theorem IsHalfExact.map_eq_add {F : C.FullSubcategory ⥤ 𝒟} (hF : IsHalfExact F)
    {X Y : C.FullSubcategory} (i : X ⟶ Y) (p : Y ⟶ X) (hi : C (cone i.hom)) (hip : i ≫ p = 𝟙 X)
    (r s : Y ⟶ Y) (hr : Homotopic (r ≫ p).hom (constHom Y.obj X.obj)) (hs : s ≫ p = p)
    (hrs : Homotopic (r.hom ≫ coneIncl i.hom) (s.hom ≫ coneIncl i.hom)) :
    F.map s = F.map r + F.map (p ≫ i) := by
  let P : Y ⟶ ⟨_, hi⟩ := ObjectProperty.homMk (coneIncl i.hom)
  have h1 : F.map i ≫ F.map P = 0 := by
    rw [← F.map_comp]
    exact hF.map_const _ (MappingCone.incl_comp_homotopic X.obj.smul_pt (map i.hom))
  have h2 : F.map r ≫ F.map P = F.map s ≫ F.map P := by
    rw [← F.map_comp, ← F.map_comp]
    exact hF.map_congr _ _ hrs
  have h3 : F.map i ≫ F.map p = 𝟙 _ := by rw [← F.map_comp, hip, F.map_id]
  have h4 : F.map r ≫ F.map p = 0 := by
    rw [← F.map_comp]
    exact hF.map_const _ hr
  have h5 : F.map s ≫ F.map p = F.map p := by rw [← F.map_comp, hs]
  have h6 := hF.factor i p hi hip (F.map s - F.map r - F.map p ≫ F.map i) (by
    change _ ≫ F.map P = 0
    rw [Preadditive.sub_comp, Preadditive.sub_comp, h2, sub_self, Category.assoc, h1,
      Limits.comp_zero, sub_self])
  rw [← Category.assoc, Preadditive.sub_comp, Preadditive.sub_comp _ _ (F.map p), h4, h5,
    Category.assoc (F.map p), h3, Category.comp_id, sub_zero, sub_self, Limits.zero_comp] at h6
  rw [F.map_comp, ← sub_eq_iff_eq_add', ← sub_eq_zero, ← h6]

end Functor

variable [Finite G] {A : Type*} [AddCommGroup A]

/-- The functors `h_a` of a stable equivariant homology theory are half exact. -/
theorem StableHomologyTheory.isHalfExact (T : StableHomologyTheory.{u, v, w} C A)
    (hP : ContainsPoints C) (a : A) : IsHalfExact (T.h a) where
  map_congr f g h := T.homotopy_invariance a f g h
  map_const f h := T.map_eq_zero_of_homotopic_const hP a f h
  factor {X Y} i p hi hip Z u hu := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ ?_)
    obtain ⟨x, hx⟩ := (T.exact a i hi (u z)).1 (congrArg (fun f ↦ f.hom z) hu)
    change (T.h a).map i ((T.h a).map p (u z)) = u z
    rw [← hx, ← map_comp_apply a i p, hip, map_id_apply]

/-- The functors `h^a` of a stable equivariant cohomology theory, as covariant functors into the
opposite category of the category of abelian groups, are half exact. -/
theorem StableCohomologyTheory.isHalfExact (T : StableCohomologyTheory.{u, v, w} C A)
    (hP : ContainsPoints C) (a : A) : IsHalfExact (T.h a).rightOp where
  map_congr f g h := congrArg Quiver.Hom.op (T.homotopy_invariance a f g h)
  map_const f h := congrArg Quiver.Hom.op (T.map_eq_zero_of_homotopic_const hP a f h)
  factor {X Y} i p hi hip Z u hu := by
    refine Quiver.Hom.unop_inj (AddCommGrpCat.hom_ext (AddMonoidHom.ext
      fun (y : (T.h a).obj (.op Y)) ↦ ?_))
    have h1 : (T.h a).map i.op ((T.h a).map p.op ((T.h a).map i.op y)) = (T.h a).map i.op y := by
      rw [← ConcreteCategory.comp_apply, ← (T.h a).map_comp, ← op_comp, hip, op_id,
        (T.h a).map_id]
      rfl
    obtain ⟨x, hx⟩ := (T.exact a i hi (y - (T.h a).map p.op ((T.h a).map i.op y))).1
      ((map_sub ((T.h a).map i.op).hom _ _).trans (sub_eq_zero.2 h1.symm))
    have h2 := congrArg (fun f ↦ f.unop.hom x) hu
    change u.unop _ = 0 at h2
    change u.unop ((T.h a).map p.op ((T.h a).map i.op y)) = u.unop y
    refine (sub_eq_zero.1 ((map_sub u.unop.hom _ _).symm.trans ?_)).symm
    exact (congrArg u.unop.hom hx.symm).trans h2

end TopComb

module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import TopComb.AcyclicCat.Nerve
public import TopComb.AcyclicCat.QuotientDefs
public import TopComb.Trisp.FixedSimplices

/-!
# The subcategory fixed by an endofunctor, and the nerve

Let `T : C ⥤ C` be a functor. The objects and the morphisms that are fixed by `T` form a subcategory
`TopComb.AcyclicCat.FixedCat T` of `C`. Its nerve is the subcomplex of the nerve of `C` that
consists of the simplices fixed by the nerve of `T` (`range_nerveMap_fixedInclusion`,
`fixedNerveIso`), and its realization is the space of the fixed points of the realization of the
nerve of `T` (`range_toTop_nerveMap_fixedInclusion`, `fixedNerveHomeomorph`). This holds for all
categories and all functors.

For a finite acyclic category and a functor that is injective on objects there are no arrows between
an object `x` and `T x`, unless `T x = x` (`obj_eq_of_hom_of_injective`). For the constant functor
on a chain with two elements there is such an arrow (`exists_hom_obj_ne`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Proposition 14.19.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial Topology

universe v u

namespace TopComb.AcyclicCat

variable {C : Type u} [Category.{v} C] (T : C ⥤ C)

/-- **The subcategory fixed by `T`**: the objects are the objects `x` with `T x = x`. -/
structure FixedCat where
  /-- The object of `C`. -/
  obj : C
  /-- The object is fixed by `T`. -/
  obj_eq : T.obj obj = obj

namespace FixedCat

variable {T}

/-- The arrow of a composition is fixed if both arrows are fixed. -/
theorem mapArrow_comp {x y z : C} {f : x ⟶ y} {g : y ⟶ z}
    (hf : T.mapArrow.obj (Arrow.mk f) = Arrow.mk f)
    (hg : T.mapArrow.obj (Arrow.mk g) = Arrow.mk g) :
    T.mapArrow.obj (Arrow.mk (f ≫ g)) = Arrow.mk (f ≫ g) := by
  obtain ⟨hx, hy, hf⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf
  obtain ⟨_, hz, hg⟩ := (Arrow.mk_eq_mk_iff _ _).1 hg
  refine (Arrow.mk_eq_mk_iff _ _).2 ⟨hx, hz, ?_⟩
  change T.map f = _ at hf
  change T.map g = _ at hg
  simp [hf, hg]

/-- The morphisms of the fixed subcategory are the morphisms `f` with `T f = f`. -/
instance : Category (FixedCat T) where
  Hom x y := {f : x.obj ⟶ y.obj // T.mapArrow.obj (Arrow.mk f) = Arrow.mk f}
  id x := ⟨𝟙 x.obj, by
    refine (Arrow.mk_eq_mk_iff _ _).2 ⟨x.obj_eq, x.obj_eq, ?_⟩
    simp⟩
  comp f g := ⟨f.1 ≫ g.1, mapArrow_comp f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (T) in
/-- The inclusion of the fixed subcategory. -/
def inclusion : FixedCat T ⥤ C where
  obj x := x.obj
  map f := f.1

/-- The inclusion on objects. -/
@[simp]
theorem inclusion_obj (x : FixedCat T) : (inclusion T).obj x = x.obj := rfl

/-- The inclusion on morphisms. -/
@[simp]
theorem inclusion_map {x y : FixedCat T} (f : x ⟶ y) : (inclusion T).map f = f.1 := rfl

/-- The functor `T` restricts to the identity on the fixed subcategory. -/
theorem inclusion_comp : inclusion T ⋙ T = inclusion T := by
  refine CategoryTheory.Functor.ext (fun x => x.obj_eq) fun x y f => ?_
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 f.2
  exact h

/-- The fixed subcategory of an acyclic category is acyclic. -/
instance [IsAcyclicCat C] : IsAcyclicCat (FixedCat T) where
  end_eq_id f := Subtype.ext (IsAcyclicCat.end_eq_id f.1)
  obj_eq {x y} f g := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    obtain rfl : x = y := IsAcyclicCat.obj_eq f.1 g.1
    rfl

/-- Functors to the fixed subcategory are equal if their compositions with the inclusion are. -/
theorem functor_ext {K : Type*} [Category* K] {F F' : K ⥤ FixedCat T}
    (h : F ⋙ inclusion T = F' ⋙ inclusion T) : F = F' := by
  have h₀ (k : K) : F.obj k = F'.obj k := by
    have h₁ : (F.obj k).obj = (F'.obj k).obj := congrArg (fun H : K ⥤ C => H.obj k) h
    cases hF : F.obj k
    cases hF' : F'.obj k
    rw [hF, hF'] at h₁
    cases h₁
    rfl
  refine CategoryTheory.Functor.ext h₀ fun k k' f => Subtype.ext ?_
  have h₁ := CategoryTheory.Functor.congr_hom h f
  refine h₁.trans ?_
  have he {x y : FixedCat T} (e : x = y) :
      (inclusion T).map (eqToHom e) = eqToHom (congrArg FixedCat.obj e) := by
    subst e
    rfl
  change _ = (inclusion T).map (eqToHom (h₀ k) ≫ F'.map f ≫ eqToHom (h₀ k').symm)
  rw [Functor.map_comp, Functor.map_comp, he, he]
  rfl

/-- A functor `F` with `T F = F` factors through the fixed subcategory. -/
def lift {K : Type*} [Category* K] (F : K ⥤ C) (h : F ⋙ T = F) : K ⥤ FixedCat T where
  obj k := ⟨F.obj k, congrArg (fun H : K ⥤ C => H.obj k) h⟩
  map {k k'} f := ⟨F.map f, (Arrow.mk_eq_mk_iff _ _).2
    ⟨congrArg (fun H : K ⥤ C => H.obj k) h, congrArg (fun H : K ⥤ C => H.obj k') h,
      CategoryTheory.Functor.congr_hom h f⟩⟩
  map_id k := Subtype.ext (F.map_id k)
  map_comp f g := Subtype.ext (F.map_comp f g)

/-- The composition of the lift with the inclusion. -/
theorem lift_comp_inclusion {K : Type*} [Category* K] (F : K ⥤ C) (h : F ⋙ T = F) :
    lift F h ⋙ inclusion T = F := rfl

end FixedCat

open FixedCat

/-! ### The nerve -/

instance mono_nerveMap_inclusion : Mono (nerveMap (inclusion T)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  exact (mono_iff_injective _).2 fun F F' h => functor_ext h

/-- **The nerve of the fixed subcategory is the subcomplex of the simplices of the nerve that are
fixed by `T`.** -/
theorem range_nerveMap_fixedInclusion :
    SSet.Subcomplex.range (nerveMap (inclusion T)) = fixedSubcomplex (nerveMap T) := by
  ext n s
  constructor
  · rintro ⟨F, rfl⟩
    exact congrArg (fun H : FixedCat T ⥤ C => (show _ ⥤ FixedCat T from F) ⋙ H) inclusion_comp
  · intro h
    exact ⟨lift s h, lift_comp_inclusion s h⟩

/-- The isomorphism of the nerve of the fixed subcategory with the subcomplex of the fixed
simplices. -/
def fixedNerveIso :
    nerve (FixedCat T) ≅ ((fixedSubcomplex (nerveMap T) : (nerve C).Subcomplex) : SSet) :=
  asIso (SSet.Subcomplex.toRange (nerveMap (inclusion T))) ≪≫
    eqToIso (congrArg _ (range_nerveMap_fixedInclusion T))

/-- The isomorphism is given by the inclusion. -/
theorem fixedNerveIso_hom_ι : (fixedNerveIso T).hom ≫ (fixedSubcomplex (nerveMap T)).ι =
    nerveMap (inclusion T) := by
  have h {A B : (nerve C).Subcomplex} (e : A = B) :
      eqToHom (congrArg (fun S : (nerve C).Subcomplex => (S : SSet)) e) ≫ B.ι = A.ι := by
    subst e
    rfl
  rw [fixedNerveIso, Iso.trans_hom, Category.assoc, eqToIso.hom]
  exact (congrArg _ (h (range_nerveMap_fixedInclusion T))).trans (SSet.Subcomplex.toRange_ι _)

/-- The inclusion of the fixed subcategory induces a closed embedding of the realizations of the
nerves. -/
theorem isClosedEmbedding_nerveMap_fixedInclusion :
    IsClosedEmbedding (SSet.toTop.map (nerveMap (inclusion T))) := isClosedEmbedding_toTop_map _

/-- **The realization of the nerve of the fixed subcategory is the set of the fixed points** of the
realization of the nerve of `T`. -/
theorem range_toTop_nerveMap_fixedInclusion :
    Set.range (SSet.toTop.map (nerveMap (inclusion T))) =
      Function.fixedPoints (SSet.toTop.map (nerveMap T)) := by
  have h : ⇑(SSet.toTop.map (nerveMap (inclusion T))) =
      SSet.toTop.map (fixedSubcomplex (nerveMap T)).ι ∘
        TopCat.homeoOfIso (SSet.toTop.mapIso (fixedNerveIso T)) := by
    rw [← fixedNerveIso_hom_ι, SSet.toTop.map_comp]
    rfl
  rw [h, (Homeomorph.surjective _).range_comp, range_toTop_fixedSubcomplex]

/-- The homeomorphism of the realization of the nerve of the fixed subcategory with the space of the
fixed points. -/
def fixedNerveHomeomorph :
    SSet.toTop.obj (nerve (FixedCat T)) ≃ₜ Function.fixedPoints (SSet.toTop.map (nerveMap T)) :=
  (isClosedEmbedding_nerveMap_fixedInclusion T).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_toTop_nerveMap_fixedInclusion T))

/-- The homeomorphism is given by the inclusion. -/
theorem fixedNerveHomeomorph_apply (z : SSet.toTop.obj (nerve (FixedCat T))) :
    (fixedNerveHomeomorph T z : SSet.toTop.obj (nerve C)) =
      SSet.toTop.map (nerveMap (inclusion T)) z := rfl

/-! ### Arrows between an object and its image -/

variable {T}

/-- In an acyclic category an object `x` with an arrow `x ⟶ T x`, whose iterated images return to
`x`, is fixed by `T`. -/
theorem obj_eq_of_hom_of_isPeriodicPt [IsAcyclicCat C] {x : C} {n : ℕ} (hn : 0 < n)
    (hx : Function.IsPeriodicPt T.obj n x) (h : Nonempty (x ⟶ T.obj x) ∨ Nonempty (T.obj x ⟶ x)) :
    T.obj x = x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  -- An arrow between `x` and `T x` gives arrows between `T x` and all later images of `x`.
  rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · have key (k : ℕ) (y : C) (f : y ⟶ T.obj y) : Nonempty (T.obj y ⟶ T.obj^[k + 1] y) := by
      induction k generalizing y with
      | zero => exact ⟨𝟙 _⟩
      | succ k ih => exact (ih (T.obj y) (T.map f)).map fun g => T.map f ≫ g
    obtain ⟨g⟩ := key n x f
    exact IsAcyclicCat.obj_eq (g ≫ eqToHom hx) f
  · have key (k : ℕ) (y : C) (f : T.obj y ⟶ y) : Nonempty (T.obj^[k + 1] y ⟶ T.obj y) := by
      induction k generalizing y with
      | zero => exact ⟨𝟙 _⟩
      | succ k ih => exact (ih (T.obj y) (T.map f)).map fun g => g ≫ T.map f
    obtain ⟨g⟩ := key n x f
    exact IsAcyclicCat.obj_eq f (eqToHom hx.symm ≫ g)

/-- **Let `C` be an acyclic category with finitely many objects and let `T` be injective on
objects.** If there is an arrow between `x` and `T x`, in one of the two directions, then
`T x = x`. -/
theorem obj_eq_of_hom_of_injective [IsAcyclicCat C] [Finite C] (hT : Function.Injective T.obj)
    {x : C} (h : Nonempty (x ⟶ T.obj x) ∨ Nonempty (T.obj x ⟶ x)) : T.obj x = x := by
  obtain ⟨n, hn, hx⟩ := Function.mem_periodicPts.1 (hT.mem_periodicPts x)
  exact obj_eq_of_hom_of_isPeriodicPt hn hx h

/-- For the constant functor on the chain `0 < 1` there is an arrow between the object `1` and its
image `0`. -/
theorem exists_hom_obj_ne :
    ∃ (T : Fin 2 ⥤ Fin 2) (x : Fin 2), T.obj x ≠ x ∧ Nonempty (T.obj x ⟶ x) :=
  ⟨(Functor.const (Fin 2)).obj 0, 1, by decide, ⟨homOfLE (by decide)⟩⟩

end TopComb.AcyclicCat

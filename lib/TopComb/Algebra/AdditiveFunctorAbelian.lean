module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# The abelian category of additive functors

Let `C` be a preadditive category and `D` an abelian category. The additive functors `C ⥤ D` are
closed under limits and colimits, which are computed objectwise
(`TopComb.additiveFunctor_isClosedUnderLimitsOfShape`,
`TopComb.additiveFunctor_isClosedUnderColimitsOfShape`). So the category `C ⥤+ D` of additive
functors is abelian (`TopComb.additiveFunctorAbelian`). The evaluation at an object is an exact
functor (`TopComb.additiveEvaluation`), and a sequence of additive functors is exact if and only if
its values at all objects are exact (`TopComb.additiveFunctor_exact_iff`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace TopComb

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

section Closure

variable (J : Type*) [Category* J]

/-- **Limits of additive functors are additive**, for the shapes `J` for which the target category
has limits. -/
instance additiveFunctor_isClosedUnderLimitsOfShape [HasLimitsOfShape J D] :
    (additiveFunctor C D).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le F := by
    rintro ⟨p⟩
    refine ⟨fun {X Y f g} ↦ (isLimitOfPreserves ((evaluation C D).obj Y) p.isLimit).hom_ext
      fun j ↦ ?_⟩
    have : (p.diag.obj j).Additive := p.prop_diag_obj j
    have h (a : X ⟶ Y) : F.map a ≫ (p.π.app j).app Y = (p.π.app j).app X ≫ (p.diag.obj j).map a :=
      (p.π.app j).naturality a
    change F.map (f + g) ≫ (p.π.app j).app Y = (F.map f + F.map g) ≫ (p.π.app j).app Y
    rw [Preadditive.add_comp, h, h, h, Functor.map_add, Preadditive.comp_add]

/-- **Colimits of additive functors are additive**, for the shapes `J` for which the target category
has colimits. -/
instance additiveFunctor_isClosedUnderColimitsOfShape [HasColimitsOfShape J D] :
    (additiveFunctor C D).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le F := by
    rintro ⟨p⟩
    refine ⟨fun {X Y f g} ↦ (isColimitOfPreserves ((evaluation C D).obj X) p.isColimit).hom_ext
      fun j ↦ ?_⟩
    have : (p.diag.obj j).Additive := p.prop_diag_obj j
    have h (a : X ⟶ Y) : (p.ι.app j).app X ≫ F.map a = (p.diag.obj j).map a ≫ (p.ι.app j).app Y :=
      ((p.ι.app j).naturality a).symm
    change (p.ι.app j).app X ≫ F.map (f + g) = (p.ι.app j).app X ≫ (F.map f + F.map g)
    rw [Preadditive.comp_add, h, h, h, Functor.map_add, Preadditive.add_comp]

end Closure

instance additiveFunctor_containsZero [HasZeroObject D] : (additiveFunctor C D).ContainsZero where
  exists_zero := ⟨(Functor.const C).obj 0, Functor.isZero _ fun _ ↦ isZero_zero D,
    ⟨fun {_ _ _ _} ↦ (isZero_zero D).eq_of_tgt _ _⟩⟩

instance additiveFunctor_isClosedUnderKernels [HasEqualizers D] :
    (additiveFunctor C D).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hf⟩
    exact ObjectProperty.prop_of_isLimit _ hk (by rintro (_ | _); exacts [hf.1, hf.2])

instance additiveFunctor_isClosedUnderCokernels [HasCoequalizers D] :
    (additiveFunctor C D).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hf⟩
    exact ObjectProperty.prop_of_isColimit _ hk (by rintro (_ | _); exacts [hf.1, hf.2])

instance additiveFunctor_isClosedUnderFiniteProducts [HasFiniteProducts D] :
    (additiveFunctor C D).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape _ _ := inferInstance

variable (C) in
/-- **The evaluation at an object** `X` as a functor on the category of additive functors. -/
abbrev additiveEvaluation (D : Type*) [Category* D] [Preadditive D] (X : C) : (C ⥤+ D) ⥤ D :=
  AdditiveFunctor.forget C D ⋙ (evaluation C D).obj X

end TopComb

namespace TopComb

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Abelian D]

/-- **The category of additive functors** to an abelian category is abelian. -/
noncomputable abbrev additiveFunctorAbelian : Abelian (C ⥤+ D) := inferInstance

instance additiveFunctor_forget_preservesFiniteLimits :
    PreservesFiniteLimits (AdditiveFunctor.forget C D) := by
  have (X Y : C ⥤+ D) (f : X ⟶ Y) := (additiveFunctor C D).preservesKernels_ι f
  exact Functor.preservesFiniteLimits_of_preservesKernels _

instance additiveFunctor_forget_preservesFiniteColimits :
    PreservesFiniteColimits (AdditiveFunctor.forget C D) := by
  have (X Y : C ⥤+ D) (f : X ⟶ Y) := (additiveFunctor C D).preservesCokernels_ι f
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

/-- **Exactness is objectwise**: a sequence of additive functors is exact if and only if its value
at every object is exact. -/
theorem additiveFunctor_exact_iff (S : ShortComplex (C ⥤+ D)) :
    S.Exact ↔ ∀ X : C, (S.map (additiveEvaluation C D X)).Exact := by
  refine ⟨fun h X ↦ h.map (additiveEvaluation C D X), fun h ↦ ?_⟩
  rw [← S.exact_map_iff_of_faithful (AdditiveFunctor.forget C D)]
  exact ShortComplex.exact_of_forall_evaluation _ h

/-- A sequence of additive functors is a short exact sequence if and only if its value at every
object is a short exact sequence. -/
theorem additiveFunctor_shortExact_iff (S : ShortComplex (C ⥤+ D)) :
    S.ShortExact ↔ ∀ X : C, (S.map (additiveEvaluation C D X)).ShortExact := by
  refine ⟨fun h X ↦ h.map_of_exact (additiveEvaluation C D X), fun h ↦ ?_⟩
  have h' : (S.map (AdditiveFunctor.forget C D)).ShortExact :=
    ShortComplex.shortExact_of_forall_evaluation _ h
  exact .mk' ((additiveFunctor_exact_iff S).2 fun X ↦ (h X).exact)
    ((AdditiveFunctor.forget C D).mono_of_mono_map h'.mono_f)
    ((AdditiveFunctor.forget C D).epi_of_epi_map h'.epi_g)

end TopComb

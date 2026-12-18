module

public import TauCeti.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact

@[expose] public section

/-!
# Filtered colimits of exact sequences of modules

Direct limits of exact sequences of modules over a directed set are exact (Bredon,
*Introduction to Compact Transformation Groups*, p. 143: the direct limit functor is exact). For
functors `F₁ F₂ F₃ : J ⥤ ModuleCat R` from a small filtered category and natural transformations
`a : F₁ ⟶ F₂`, `b : F₂ ⟶ F₃` that are exact at every object, the induced maps of the colimits are
exact (`TopComb.Cech.exact_colimMap`).
-/

noncomputable section

open CategoryTheory Limits

namespace TopComb.Cech

universe w v u

variable {J : Type w} [SmallCategory J] [IsFiltered J] {R : Type u} [Ring R]
  [UnivLE.{w, v}] {F₁ F₂ F₃ : J ⥤ ModuleCat.{v} R}

/-- **Filtered colimits of exact sequences are exact**: if `F₁(j) → F₂(j) → F₃(j)` is exact for
every `j`, then `lim→ F₁ → lim→ F₂ → lim→ F₃` is exact. -/
theorem exact_colimMap (a : F₁ ⟶ F₂) (b : F₂ ⟶ F₃)
    (h : ∀ j, Function.Exact (a.app j).hom (b.app j).hom) :
    Function.Exact (colimMap a).hom (colimMap b).hom := by
  have hzero : a ≫ b = 0 := by
    ext j x
    exact (h j).apply_apply_eq_zero x
  let S : ShortComplex (J ⥤ ModuleCat.{v} R) := ShortComplex.mk a b hzero
  have hS : S.Exact := by
    refine ShortComplex.exact_of_forall_evaluation _ fun j => ?_
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr (h j)
  have := colim.exact_mapShortComplex hS (colimit.isColimit F₁) (colimit.isColimit F₂)
    (colimit.isColimit F₃) (colimMap a) (colimMap b) (fun j => ι_colimMap a j)
    (fun j => ι_colimMap b j)
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp this

end TopComb.Cech

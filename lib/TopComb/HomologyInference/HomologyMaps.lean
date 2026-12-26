module

public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Homotopy equivalences and singular homology

A continuous map that is a homotopy equivalence induces isomorphisms in singular homology, with
coefficients in an object of a preadditive category with coproducts and homology.

* `TopComb.HomologyInference.isIso_singularHomologyMap`: the statement for a map.
* `TopComb.HomologyInference.singularHomologyIso`: the isomorphism for a homotopy equivalence.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology
open scoped ContinuousMap

universe u v w

namespace TopComb.HomologyInference

variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
  [CategoryWithHomology C] (R : C) (i : ℕ) {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homotopic maps induce the same map in singular homology. -/
theorem singularHomologyMap_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) :
    ((singularHomologyFunctor C i).obj R).map (TopCat.ofHom f) =
      ((singularHomologyFunctor C i).obj R).map (TopCat.ofHom g) :=
  h.elim fun H => TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H R i

/-- The isomorphism in singular homology induced by a homotopy equivalence. -/
@[simps]
def singularHomologyIso (e : X ≃ₕ Y) :
    ((singularHomologyFunctor C i).obj R).obj (TopCat.of X) ≅
      ((singularHomologyFunctor C i).obj R).obj (TopCat.of Y) where
  hom := ((singularHomologyFunctor C i).obj R).map (TopCat.ofHom e.toFun)
  inv := ((singularHomologyFunctor C i).obj R).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← Functor.map_comp, ← TopCat.ofHom_comp,
      singularHomologyMap_eq_of_homotopic C R i e.left_inv, TopCat.ofHom_id,
      CategoryTheory.Functor.map_id]
  inv_hom_id := by
    rw [← Functor.map_comp, ← TopCat.ofHom_comp,
      singularHomologyMap_eq_of_homotopic C R i e.right_inv, TopCat.ofHom_id,
      CategoryTheory.Functor.map_id]

/-- A continuous map that is a homotopy equivalence induces an isomorphism in singular homology. -/
theorem isIso_singularHomologyMap {f : C(X, Y)} (h : ∃ e : X ≃ₕ Y, e.toFun = f) :
    IsIso (((singularHomologyFunctor C i).obj R).map (TopCat.ofHom f)) := by
  obtain ⟨e, rfl⟩ := h
  exact (singularHomologyIso C R i e).isIso_hom

end TopComb.HomologyInference

module

public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
public import TauCeti.AlgebraicTopology.Cellular.Dimension
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Basic

@[expose] public section

/-!
# Singular cohomology and pullbacks

`Postnikov.H X M n`, singular cohomology with coefficients in a module, the pullback
`Postnikov.pull` along continuous maps, its functoriality (`pull_id`, `pull_comp`) and homotopy
invariance, and
`Postnikov.Surj r f`: `f` is surjective on cohomology up to degree `r`.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/CohomologyFactor.lean` (general part).
-/

noncomputable section
open Finset
namespace TopComb.Postnikov

open ContinuousMap Topology CategoryTheory Limits MonoidalCategory TauCeti
variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
variable {R : Type} [CommRing R]
abbrev H (X : Type) [TopologicalSpace X] (M : ModuleCat.{0} R) (n : ℕ) := (TopCat.of X).singularCohomology (ModuleCat.of R R) R M n
def pull (f : C(X,Y)) (M : ModuleCat.{0} R) (n : ℕ) : H Y M n ⟶ H X M n := TopCat.singularCohomologyMap (TopCat.ofHom f) n
theorem pull_comp (f : C(X,Y)) (g : C(Y,B)) (M : ModuleCat.{0} R) (n) (x : H B M n) :
    pull (g.comp f) M n x = pull f M n (pull g M n x) :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (TopCat.ofHom f) (TopCat.ofHom g) n) x
theorem pull_id {M : ModuleCat.{0} R} {n : ℕ} (x : H X M n) :
    pull (ContinuousMap.id X) M n x = x :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id (TopCat.of X) n) x
theorem pull_homotopic {f g : C(X,Y)} (h : f.Homotopic g) (M : ModuleCat.{0} R) (n) :
    pull f M n = pull g M n := by
  obtain ⟨F⟩ := h
  exact TopCat.Homotopy.congr_singularCohomologyMap (f := TopCat.ofHom f) (g := TopCat.ofHom g) F _ _ _ n

variable {V : Type} [Fintype V] (K : AbstractSimplicialComplex V) {r d : ℕ}
def Surj (r : ℕ) (f : C(X,Y)) := ∀ (R : Type) (_ : CommRing R) (M : ModuleCat.{0} R) (n : ℕ),
  n ≤ r → Function.Surjective (pull f M n)

end TopComb.Postnikov

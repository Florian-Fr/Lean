module

import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Sigma
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic

/-!
# Linear cohomology operations on cellular spaces

An operation in the sense of §3.2 of arXiv:2503.17130 is natural for maps of CW
complexes. Transport across the cohomology isomorphism of the CW approximation
extends the operation to every space, including spaces with many path components.
The approximation square commutes up to homotopy, which suffices for naturality.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

universe u

namespace TopComb.OperationStability

variable {k : Type u} [Field k] {l m : ℕ}

/-- The underlying space is Hausdorff and admits a CW structure. -/
def Cellular (X : TopCat.{u}) : Prop :=
  T2Space X ∧ Nonempty (Topology.CWComplex (Set.univ : Set X))

theorem cellular_approx (X : TopCat.{u}) : Cellular (sigmaCWApproximation X) :=
  ⟨inferInstance, ⟨inferInstance⟩⟩

theorem cellular_realization {V : Type u} (K : AbstractSimplicialComplex V) :
    Cellular (TopCat.of (AbstractSimplicialComplex.Realization K)) := by
  let : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  exact ⟨inferInstance, ⟨K.realizationCWComplex⟩⟩

/-- Singular cohomology over a field. -/
abbrev H (k : Type u) [Field k] (n : ℕ) (X : TopCat.{u}) : ModuleCat.{u} k :=
  X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n

/-- Pullback on cohomology. -/
abbrev pull (k : Type u) [Field k] (n : ℕ) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    H k n Y ⟶ H k n X := TopCat.singularCohomologyMap f n

theorem pull_homotopic (k : Type u) [Field k] (n : ℕ) {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (h : ContinuousMap.Homotopic f.hom g.hom) : pull k n f = pull k n g := by
  obtain ⟨h⟩ := h
  exact TopCat.Homotopy.congr_singularCohomologyMap (f := f) (g := g) h _ _ _ n

theorem pull_iso (k : Type u) [Field k] (n : ℕ) {X Y : TopCat.{u}} {f : X ⟶ Y}
    (h : f.hom.IsWeakHomotopyEquivalence) : IsIso (pull k n f) := by
  have : Projective (ModuleCat.of k k) := ModuleCat.projective_of_free
    (Module.Basis.singleton Unit k)
  have hq := h.quasiIso_chainComplexMap (ModuleCat.of k k)
  have hc : HomologicalComplex.homotopyEquivalences _ _
      (TopCat.singularCochainComplexMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) f) :=
    ChainComplex.homotopyEquivalences_linearYonedaFunctor_map_of_projective _ k
      (ModuleCat.of k k)
  have he := (HomologicalComplex.mem_quasiIso_iff _).1
    (homotopyEquivalences_le_quasiIso _ _ _ hc)
  unfold pull
  exact inferInstance

/-- A linear cohomology operation of bidegree `(l,m)`, natural on cellular spaces. -/
structure Operation (k : Type u) [Field k] (l m : ℕ) where
  /-- Action on a CW complex. -/
  app : ∀ X : TopCat.{u}, Cellular X → (H k l X ⟶ H k m X)
  /-- Pullback commutes with the operation. -/
  naturality : ∀ {X Y : TopCat.{u}} (hx : Cellular X) (hy : Cellular Y) (f : X ⟶ Y),
    pull k l f ≫ app X hx = app Y hy ≫ pull k m f

/-- The comparison isomorphism for an arbitrary CW approximation. -/
def comparison (k : Type u) [Field k] (n : ℕ) (X : TopCat.{u}) :
    H k n X ≅ H k n (sigmaCWApproximation X) :=
  letI := pull_iso k n (f := sigmaCWApproximationMap X)
    (isWeakHomotopyEquivalence_sigmaCWApproximationMap X)
  asIso (pull k n (sigmaCWApproximationMap X))

/-- A chosen lift to CW approximations. -/
def liftMap {X Y : TopCat.{u}} (f : X ⟶ Y) :
    sigmaCWApproximation X ⟶ sigmaCWApproximation Y :=
  TopCat.ofHom (sigmaCWApproximationLift f.hom)

theorem comparison_natural (k : Type u) [Field k] (n : ℕ) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    pull k n f ≫ (comparison k n X).hom =
      (comparison k n Y).hom ≫ pull k n (liftMap f) := by
  change pull k n f ≫ pull k n (sigmaCWApproximationMap X) =
    pull k n (sigmaCWApproximationMap Y) ≫ pull k n _
  unfold pull
  rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp]
  exact pull_homotopic k n (comp_sigmaCWApproximationLift_homotopic f.hom).symm

namespace Operation

variable (θ : Operation k l m)

/-- Transport the operation across the CW comparison. -/
def extend (X : TopCat.{u}) : H k l X ⟶ H k m X :=
  (comparison k l X).hom ≫ θ.app _ (cellular_approx X) ≫ (comparison k m X).inv

theorem extend_comp (X : TopCat.{u}) :
    θ.extend X ≫ (comparison k m X).hom =
      (comparison k l X).hom ≫ θ.app _ (cellular_approx X) := by simp [extend]

/-- Transport agrees with the given operation wherever it was defined. -/
theorem extend_eq {X : TopCat.{u}} (hx : Cellular X) : θ.extend X = θ.app X hx := by
  apply (cancel_mono (comparison k m X).hom).mp
  rw [extend_comp]
  exact θ.naturality (cellular_approx X) hx (sigmaCWApproximationMap X)

theorem extend_natural {X Y : TopCat.{u}} (f : X ⟶ Y) :
    pull k l f ≫ θ.extend X = θ.extend Y ≫ pull k m f := by
  apply (cancel_mono (comparison k m X).hom).mp
  rw [Category.assoc, extend_comp, ← Category.assoc, comparison_natural, Category.assoc,
    θ.naturality, Category.assoc (θ.extend Y), comparison_natural, ← Category.assoc (θ.extend Y),
    extend_comp, Category.assoc]

end Operation
end TopComb.OperationStability

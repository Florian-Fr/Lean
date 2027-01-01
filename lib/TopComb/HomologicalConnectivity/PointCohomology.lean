module

public import TopComb.Cech.Acyclic
public import TopComb.Cech.ClosedUnionSequence
public import TopComb.Cech.Homotopy
public import TopComb.Cech.SemifreeThom
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Spaces with the Čech cohomology of a point in a degree

The condition on the fibres in the theorem of Vietoris and Begle
(`TopComb.Cech.vietorisBegle_of_acyclic`) is that the map of the fibre to a point induces
isomorphisms in Čech cohomology in a range of degrees.

* `TopComb.Cech.isIso_pointCohomologyMap_of_contractibleSpace`: this holds in all degrees for
  contractible paracompact Hausdorff spaces;
* `TopComb.Cech.isIso_pointCohomologyMap_of_homeo`: the condition is invariant under
  homeomorphisms;
* `TopComb.Cech.subsingleton_cohomology_of_isIso_pointCohomologyMap`: in a positive degree it
  implies that the cohomology vanishes.

The statements hold for all coefficient modules. For polyhedra see
`TopComb.isIso_pointCohomologyMap_poly`.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace TopComb.Cech

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

/-- For a contractible paracompact Hausdorff space the map to a point induces isomorphisms in Čech
cohomology. -/
theorem isIso_pointCohomologyMap_of_contractibleSpace (X : Type u) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] [ContractibleSpace X] (n : ℕ) : IsIso (pointCohomologyMap X M n) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv X PUnit.{u + 1}
  exact (cohomologyIsoOfHomotopyEquiv .rel M n e).isIso_hom

/-- That the map to a point induces an isomorphism in Čech cohomology in some degree is a property
that is invariant under homeomorphisms. -/
theorem isIso_pointCohomologyMap_of_homeo {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {n : ℕ} (h : IsIso (pointCohomologyMap X M n)) :
    IsIso (pointCohomologyMap Y M n) := by
  rw [ConcreteCategory.isIso_iff_bijective] at h ⊢
  have he := bijective_cohomologyMap_homeomorph M n e (A := ∅) (B := ∅) rfl
  refine (Function.Bijective.of_comp_iff' he _).1 ?_
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp h
  exact (cohomologyMap_apply_comp _ continuous_const continuous_const (fun _ => rfl) _ _ _ x).symm

/-- If the map to a point induces an isomorphism in Čech cohomology in a positive degree, then the
cohomology in this degree vanishes. -/
theorem subsingleton_cohomology_of_isIso_pointCohomologyMap {X : Type u} [TopologicalSpace X]
    {n : ℕ} (hn : 0 < n) (h : IsIso (pointCohomologyMap X M n)) :
    Subsingleton (cohomology PUnit.{1} X ∅ M n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have := ModuleCat.subsingleton_of_isZero (isZero_cohomology_point M m)
  exact ((ConcreteCategory.isIso_iff_bijective _).1 h).2.subsingleton

end TopComb.Cech

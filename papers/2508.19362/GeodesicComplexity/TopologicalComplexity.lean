module

public import GeodesicComplexity.Defs
public import PaperLib.Topology.Homotopy.SectionalCategory

@[expose] public section

/-!
# Topological complexity (Definition 1.3)

Definition 1.3 is the vendored `TauCeti.topologicalComplexityCount` (the unnormalized count of
open sets), defined there through homotopy sections of the endpoint map. This file shows that it
is the least number of open sets covering `X × X`, each with a motion planning rule
(Definition 1.2), as printed.
-/

open Set unitInterval

namespace GeodesicComplexity

variable {X : Type*} [TopologicalSpace X]

/-- A set `U ⊆ X × X` has a motion planning rule (Definition 1.2) if and only if it admits a
homotopy section of the endpoint map. -/
lemma nonempty_motionPlanningRule_iff (U : Set (X × X)) :
    Nonempty (MotionPlanningRule X U) ↔
      (TauCeti.freePathEndpoints X).HasHomotopySectionOn U := by
  rw [TauCeti.hasHomotopySectionOn_freePathEndpoints_iff]
  constructor
  · rintro ⟨ρ⟩
    refine ⟨⟨ρ.toFun, ρ.continuous_toFun⟩, fun q => ?_⟩
    have := ρ.pathEnds_toFun q
    simp only [pathEnds_apply, Prod.ext_iff] at this
    exact this
  · rintro ⟨s, hs⟩
    exact ⟨⟨s, s.continuous, fun q => Prod.ext (hs q).1 (hs q).2⟩⟩

/-- **Definition 1.3.** The topological complexity (the unnormalized
`TauCeti.topologicalComplexityCount`) is the least `k` such that `X × X` is covered by `k` open
sets, each with a motion planning rule. -/
theorem topologicalComplexityCount_eq :
    TauCeti.topologicalComplexityCount X =
      ⨅ (k : ℕ) (_ : ∃ U : Fin k → Set (X × X), (∀ i, IsOpen (U i)) ∧ ⋃ i, U i = univ ∧
        ∀ i, Nonempty (MotionPlanningRule X (U i))), (k : ℕ∞) := by
  rw [TauCeti.topologicalComplexityCount, TauCeti.sectionalCategoryCount]
  refine iInf_congr fun k => iInf_congr_Prop ?_ fun _ => rfl
  simp_rw [nonempty_motionPlanningRule_iff]
  constructor
  · rintro ⟨c⟩
    exact ⟨fun i => c.opens i, fun i => (c.opens i).isOpen,
      eq_univ_of_univ_subset c.subset_iUnion, c.hasHomotopySection⟩
  · rintro ⟨U, hU, hcov, hs⟩
    exact ⟨⟨fun i => ⟨U i, hU i⟩, hcov.symm.subset, hs⟩⟩

end GeodesicComplexity

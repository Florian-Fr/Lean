module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere

/-!
# Counting labeled shellable spheres

For a vertex count `N` the vertex labels are the natural numbers less than `N`.
The two conditions are shellability and the combinatorial sphere property.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.ShellableCount

/-- Shellable combinatorial `D`-spheres on `N` labels. -/
def spheres (D N : ℕ) : Set (PreAbstractSimplicialComplex ℕ) :=
  {K | K.IsShellable D ∧ K.IsCombinatorialSphere D ∧ ∀ v : ℕ, {v} ∈ K ↔ v < N}

/-- Number of labeled shellable spheres in dimension `D`. -/
noncomputable def count (D N : ℕ) := (spheres D N).ncard

theorem subset_labels {D N : ℕ} {K : PreAbstractSimplicialComplex ℕ}
    (h : K ∈ spheres D N) {T : Finset ℕ} (ht : T ∈ K) : T ⊆ range N :=
  fun v hv => mem_range.mpr ((h.2.2 v).mp
    ((K.isRelLowerSet_faces ht).2 (singleton_subset_iff.mpr hv) (singleton_nonempty _)))

theorem spheres_finite (D N : ℕ) : (spheres D N).Finite := by
  have h : (fun K : PreAbstractSimplicialComplex ℕ => K.faces) '' (spheres D N) ⊆
      Set.powerset ((range N).powerset : Set (Finset ℕ)) := by
    rintro _ ⟨K,hK,rfl⟩ T ht
    exact mem_powerset.mpr (subset_labels hK ht)
  exact ((finite_toSet _).powerset.subset h).of_finite_image
    (fun _ _ _ _ he => PreAbstractSimplicialComplex.ext he)

end TopComb.ShellableCount

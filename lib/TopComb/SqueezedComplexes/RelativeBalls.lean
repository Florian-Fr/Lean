module

public import TopComb.SqueezedComplexes.BallShelling
public import TopComb.SubwordComplexes.ShellableBalls

/-!
# Relative squeezed balls are balls

Let `D` be a nonempty initial set of tuples, and let `E ⊆ lowered D` be an initial set.

* `TopComb.Squeezed.isShellable_relativeBall`: the complex with the facets `facet a`, `a ∈ D ∖ E`,
  is shellable.
* `TopComb.Squeezed.isCombinatorialBall_relativeBall`: **it is a combinatorial ball**, since it is a
  shellable pseudomanifold with boundary.
* `TopComb.Squeezed.isCombinatorialSphere_boundary`: its boundary is a combinatorial sphere.

## References

* I. Novik and H. Zheng, *Many neighborly spheres*, Math. Ann. 388 (2024), 969–984, Lemma 3.11.
* L. E. Grisales Gómez, *Shellability of relative squeezed balls and spheres*, arXiv:2607.20717,
  Theorem 4.10 and Remark 4.15.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex

namespace TopComb.Squeezed

variable {t : ℕ} {D E : Finset (Fin t → ℕ)}

/-- The reverse lexicographic order can be used at all levels of the recursion in `ballLT`. -/
theorem isCompatible_revLex (hD : IsInitialSet D) : IsCompatible t (fun _ _ => RevLex) D :=
  .of_forall hD fun _ _ S _ => isLinearExtension_revLex S

theorem IsInitialSet.mem_of_mem_sdiff (hD : IsInitialSet D) :
    ∀ a ∈ D \ E, IsAdmissible a := fun a ha => hD.isAdmissible a (mem_sdiff.1 ha).1

/-- An enumeration of the facets generates the complex. -/
theorem relativeBall_eq_ofFacets {m : ℕ} {e : Fin m → Fin t → ℕ}
    (he : Set.range e = ((D \ E : Finset _) : Set _)) :
    ofFacetFinset ((D \ E).image facet) = ofFacets fun j => facet (e j) := by
  refine Shelling.ofFacetFinset_eq_ofFacets ?_
  rw [coe_image, ← he, ← Set.range_comp]
  rfl

theorem isShellable_relativeBall (hD : IsInitialSet D) (hE : IsInitialSet E)
    (hED : E ⊆ lowered D) (ht : 1 ≤ t) :
    (ofFacetFinset ((D \ E).image facet)).IsShellable (2 * t - 1) := by
  obtain ⟨e, he, hlt⟩ := Shelling.exists_enumeration (D \ E) _
    (isStrictTotalOrder_ballLT hD (isCompatible_revLex hD) sdiff_subset)
  exact isShellable_iff.2 ⟨_, _, (isShellingOrder_facet hD (isCompatible_revLex hD) hED
    (fun b hb a ha hle => hE.mem_of_le b hb a (hD.isAdmissible a ha) hle) ht he hlt).1,
      relativeBall_eq_ofFacets he⟩

/-- A nonempty initial set contains a tuple `a` such that `pushRight a i` does not belong to the
set for any `i`. This tuple does not belong to the lowered set. -/
theorem IsInitialSet.exists_forall_pushRight_notMem (hD : IsInitialSet D) (hne : D.Nonempty)
    (ht : 1 ≤ t) : ∃ a ∈ D, a ∉ Squeezed.lowered D ∧ ∀ i, Squeezed.pushRight a i ∉ D := by
  obtain ⟨a, ha, hmax⟩ := D.exists_max_image (fun a => ∑ i, a i) hne
  have h1 : ∀ i, Squeezed.pushRight a i ∉ D := fun i hi => by
    refine (hmax _ hi).not_gt (sum_lt_sum (fun p _ => le_pushRight a i p) ⟨i, mem_univ i, ?_⟩)
    rw [pushRight_self]
    exact Nat.lt_succ_self _
  refine ⟨a, ha, fun h => h1 ⟨0, ht⟩ ?_, h1⟩
  rw [hD.mem_lowered_iff (hD.isAdmissible a ha), raiseFrom_zero] at h
  exact hD.mem_of_le _ h _ ((hD.isAdmissible a ha).pushRight _) (pushRight_le a _)

/-- **Relative squeezed balls are combinatorial balls.** -/
theorem isCombinatorialBall_relativeBall (hD : IsInitialSet D) (hE : IsInitialSet E)
    (hED : E ⊆ lowered D) (ht : 1 ≤ t) (hne : D.Nonempty) :
    (ofFacetFinset ((D \ E).image facet)).IsCombinatorialBall (2 * t - 1) := by
  obtain ⟨a, ha, haL, hpush⟩ := hD.exists_forall_pushRight_notMem hne ht
  refine isCombinatorialBall_of_isShellable (by omega) (isShellable_relativeBall hD hE hED ht)
    (isWeakPseudomanifold_complex hD.mem_of_mem_sdiff ht)
    ((isBoundaryRidge_complex_iff hD.mem_of_mem_sdiff ht).2 ⟨(a, ⟨0, ht⟩, false),
      mem_boundaryRidges.2 ⟨mem_sdiff.2 ⟨ha, fun h => haL (hED h)⟩, fun h =>
        hpush _ (mem_sdiff.1 h).1⟩, rfl⟩)

/-- The boundaries of relative squeezed balls are combinatorial spheres. -/
theorem isCombinatorialSphere_boundary (hD : IsInitialSet D) (hE : IsInitialSet E)
    (hED : E ⊆ lowered D) (ht : 1 ≤ t) (hne : D.Nonempty) :
    ((ofFacetFinset ((D \ E).image facet)).pseudomanifoldBoundary
      (2 * t - 1)).IsCombinatorialSphere (2 * t - 2) :=
  IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary
    (isCombinatorialBall_relativeBall hD hE hED ht hne) (by omega)

end TopComb.Squeezed

module

public import TopComb.Polytopes.FacetInequalities
public import TopComb.Convex.VPolyhedron

/-!
# The representation of polytopes by their facets

* `TopComb.Polytopes.isConvexPolyhedron_of_affineSubspace`: the set of solutions of finitely many
  inequalities in an affine subspace is a convex polyhedron.
* `TopComb.Polytopes.isPolytope_iff_facet_inequalities`: a set is a polytope if and only if it is
  bounded, has finitely many facets, and is the intersection of its affine hull with one closed
  half-space for each facet.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Theorem 2.15(7).
-/

public section

open Set Convex

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- The solutions of finitely many inequalities in an affine subspace form a convex polyhedron. -/
theorem isConvexPolyhedron_of_affineSubspace {ι : Type*} [Finite ι] (A : AffineSubspace ℝ E)
    (g : ι → (E →ᴬ[ℝ] ℝ)) : TauCeti.IsConvexPolyhedron {x | x ∈ A ∧ ∀ i, g i x ≤ 0} :=
  (isConvexPolyhedron_coe_affineSubspace A).inter (TauCeti.isConvexPolyhedron_setOf_forall g)

/-- **The representation of polytopes by facets** (G. M. Ziegler, *Lectures on Polytopes*, Theorem
2.15(7)): a set is a polytope if and only if it is bounded, has finitely many facets, and is the
intersection of its affine hull with closed half-spaces, one for each facet. -/
theorem isPolytope_iff_facet_inequalities :
    IsPolytope P ↔ Bornology.IsBounded P ∧ {H | IsFacet P H}.Finite ∧
      ∃ (l : {H // IsFacet P H} → StrongDual ℝ E) (c : {H // IsFacet P H} → ℝ),
        (∀ H, H.1 = {x ∈ P | l H x = c H}) ∧
          P = {x | x ∈ affineSpan ℝ P ∧ ∀ H, l H x ≤ c H} := by
  constructor
  · intro hP
    refine ⟨hP.isCompact.isBounded, finite_facets hP, ?_⟩
    rcases P.eq_empty_or_nonempty with rfl | hne
    · have h0 : ∀ H : {H // IsFacet (∅ : Set E) H}, False := fun H =>
        H.2.2.1.ne_empty (subset_empty_iff.1 H.2.1.subset)
      exact ⟨0, 0, fun H => (h0 H).elim, by simp⟩
    · exact exists_facet_inequalities
        (isCompactPolyhedron_iff_nonempty_and_isPolytope.2 ⟨hne, hP⟩).isConvexPolyhedron
  · rintro ⟨hb, hfin, l, c, -, h⟩
    rcases P.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp⟩
    · have : Finite {H // IsFacet P H} := hfin.to_subtype
      have h1 : P = {x | x ∈ affineSpan ℝ P ∧ ∀ H, functionalSub (l H) (c H) x ≤ 0} := by
        simpa using h
      have h2 : TauCeti.IsConvexPolyhedron P := by
        rw [h1]
        exact isConvexPolyhedron_of_affineSubspace _ _
      exact (isCompactPolyhedron_iff_nonempty_and_isPolytope.1
        ⟨hne, Metric.isCompact_of_isClosed_isBounded h2.isClosed hb, h2⟩).2

end TopComb.Polytopes

module

public import TopComb.Polytope.BoundarySphere
public import TopComb.Rigidity.Pseudomanifold
public import TopComb.Shelling.ReversedRestrictionSets

/-!
# Restriction faces

Lemmas 9 and 10 of arXiv:2609.19938. A shelling `F 0, …, F (N - 1)` of a pure simplicial complex is
given by the vertex sets of the facets. The restriction face of `F i` is
`PreAbstractSimplicialComplex.restrictionSet F i`, the set of the `v ∈ F i` such that `F i ∖ {v}` is
contained in an earlier facet.

* `HamiltonFaceLattices.lemma_9`: the faces that appear for the first time in `F i` are the interval
  from the restriction face to `F i`.
* `HamiltonFaceLattices.lemma_10`: for the boundary of a simplicial polytope, the restriction faces
  of the reversed order are the complements.
* `HamiltonFaceLattices.lemma_10_sphere`: the same for simplicial spheres.
-/

@[expose] public section

open PreAbstractSimplicialComplex Metric TopComb TopComb.Polytope

namespace HamiltonFaceLattices

/-- **Lemma 9** (faces that appear first in `F i`). Let `F 0, …, F (N - 1)` be a shelling of a
pure simplicial complex. The subsets of `F i` that are in no earlier facet are precisely the sets
between the restriction face of `F i` and `F i`. -/
theorem lemma_9 {ι : Type*} {d N : ℕ} {F : Fin N → Finset ι} (hF : IsShellingOrder d F)
    (i : Fin N) :
    {σ | σ ⊆ F i} \ ⋃ j < i, {σ | σ ⊆ F j} = Set.Icc (restrictionSet F i) (F i) := by
  ext σ
  refine Iff.trans ?_ (Shelling.subset_and_forall_not_subset_iff hF)
  simp

/-- **Lemma 10** (complementary restriction faces). Let `P` be a simplicial polytope of dimension at
least two and let `F 0, …, F (N - 1)` be a shelling of its boundary complex. The restriction face of
`F i` in the reversed order is `F i ∖ R i`, where `R i` is the restriction face of `F i` in the
given order. -/
theorem lemma_10 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] {P : Set E} (hP : Convex.IsPolytope P) (hs : IsSimplicial P)
    (hd : 2 ≤ Convex.affineDim P) {N : ℕ} {F : Fin N → Finset E}
    (hF : IsShellingOrder (Convex.affineDim P - 1) F) (hK : ofFacets F = boundaryComplex P)
    (i : Fin N) : restrictionSet (F ∘ Fin.rev) i.rev = F i \ restrictionSet F i := by
  have h := isClosedPseudomanifold_boundaryComplex hP hs (d := Convex.affineDim P) (by omega) rfl
  refine Shelling.restrictionSet_rev (by omega) (isShellingOrder_iff.1 hF).1 hF.injective ?_ i
  exact hK ▸ isClosedWeakPseudomanifold_iff.2 ⟨h.isWeakPseudomanifold, h.2⟩

/-- **Lemma 10 for simplicial spheres.** Let `F 0, …, F (N - 1)` be a shelling of a simplicial
complex that is homeomorphic to the sphere of dimension `d ≥ 1`. The restriction face of `F i` in
the reversed order is `F i ∖ R i`, where `R i` is the restriction face of `F i` in the given
order. -/
theorem lemma_10_sphere {ι : Type*} [DecidableEq ι] {d N : ℕ} (hd : 1 ≤ d) {F : Fin N → Finset ι}
    (hF : IsShellingOrder d F)
    (e : Nerve.Poly (ofFacets F) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (i : Fin N) :
    restrictionSet (F ∘ Fin.rev) i.rev = F i \ restrictionSet F i :=
  Shelling.restrictionSet_rev hd (isShellingOrder_iff.1 hF).1 hF.injective
    (Rigidity.isNormalPseudomanifold_of_homeomorph_sphere hd (finite_faces_ofFacets F) e).1 i

end HamiltonFaceLattices

module

public import TopComb.NearlyNeighborly.SewingPolytopes
public import TopComb.Polytopes.IntegralFacetLists

/-!
# A neighborly 5-polytope with nine vertices whose missing faces are triangles

There are nine points with integral coordinates in `ℝ^5` whose convex hull is a `2`-neighborly
simplicial polytope with 30 facets such that all missing faces have three elements. Its boundary
complex is the complex of the polytope `P⁰₄₂` in the enumeration of the neighborly `5`-polytopes
with nine vertices. With the numbers `0, …, 8` for the vertices `1, …, 9` in the paper, the pairs
`{0, 8}, {2, 5}` satisfy the condition for the sewing. The coordinates are obtained from the affine
Gale diagram in the paper.

* `TopComb.NearlyNeighborly.isSimplicialFacetSystem_ninePoints`: the polytope and its facets.
* `TopComb.NearlyNeighborly.isSewable_ninePoints`: the pairs.

## References

* I. Novik, H. Zheng, *Missing faces of neighborly and nearly neighborly polytopes and spheres*,
  arXiv:2505.20699, Section 7.2.
* W. Finbow, *Simplicial neighbourly 5-polytopes with nine vertices*, Bol. Soc. Mat. Mex. 21
  (2014), 39–51.
-/

@[expose] public section

open Finset TopComb.Leray TopComb.Polytopes

namespace TopComb.NearlyNeighborly

/-- Nine points in `ℝ^5`. -/
def ninePoints : Fin 9 → Fin 5 → ℤ :=
  ![![0, 0, 1, 1, 2],
    ![1, 2, 0, 2, 0],
    ![1, 0, 0, 0, 0],
    ![2, 1, 2, 0, 1],
    ![0, 0, 1, 2, 0],
    ![0, 1, 0, 0, 1],
    ![2, 1, 0, 0, 0],
    ![0, 0, 1, 1, 0],
    ![0, 1, 1, 0, 2]]

/-- The facets of the hull of the nine points, as binary numbers, with supporting functions. -/
def ninePointsFacetList : List (ℕ × ℤ × List ℤ) :=
  [(55, -1, [1, 2, 5, -2, -1]), (87, 2, [-2, 2, 2, -2, -1]), (103, 1, [-1, 1, 4, -1, -2]),
    (91, 7, [-5, 3, 1, -4, -2]), (283, 7, [1, -2, -3, -2, -1]), (331, 7, [-3, -1, 2, -1, -4]),
    (307, 3, [5, -2, 1, -2, -1]), (355, 7, [-3, -1, 6, -1, -6]), (93, 7, [-7, 7, 1, -4, -2]),
    (157, 1, [-1, 3, -1, 0, 0]), (333, 3, [-3, 3, 2, 3, -4]), (397, -1, [1, 3, -2, 3, 0]),
    (181, -1, [1, 1, 1, 0, 0]), (357, 1, [-1, 1, 2, 1, -2]), (421, -1, [1, 1, 0, 1, 0]),
    (409, 2, [1, 0, -2, 0, 0]), (433, 0, [1, 0, 0, 0, 0]), (182, -1, [1, 0, 1, 0, 1]),
    (214, 0, [0, 0, 0, 0, 1]), (230, -1, [1, -1, 0, 1, 2]), (218, 3, [-1, -1, -3, 0, 6]),
    (410, 7, [5, -6, -7, 0, 3]), (234, -1, [3, -5, -3, 4, 6]), (362, 2, [0, -2, 0, 1, 0]),
    (426, 1, [3, -4, -3, 2, 3]), (434, 1, [3, -2, -1, 0, 1]), (220, 1, [-1, 1, -1, 0, 2]),
    (236, -1, [1, -1, -1, 2, 2]), (364, 0, [0, 0, 0, 1, 0]), (428, -1, [1, 0, -1, 2, 1])]

theorem checkFacetList_ninePoints : checkFacetList ninePoints ninePointsFacetList = true := by
  decide +kernel

/-- The facets of the hull of the nine points. -/
def ninePointsFacets : Finset (Finset (Fin 9)) := maskFamily 9 ninePointsFacetList

/-- The nine points are the vertices of a simplicial polytope with the facets in the list. -/
theorem isSimplicialFacetSystem_ninePoints :
    IsSimplicialFacetSystem (integralPoint ninePoints) ninePointsFacets :=
  isSimplicialFacetSystem_of_check checkFacetList_ninePoints

theorem mem_facesOf_ninePoints {t : Finset (Fin 9)} :
    t ∈ facesOf (ninePointsFacets : Set (Finset (Fin 9))) ↔ ∃ W ∈ ninePointsFacets, t ⊆ W :=
  Iff.rfl

/-- The missing faces of the polytope, as binary numbers. -/
def ninePointsMissing : List ℕ := [262, 14, 336, 112, 193, 131, 276, 56, 448, 41]

/-- The missing faces of the link of the first pair, as binary numbers. -/
def ninePointsLinkMissing : List ℕ := [6, 130, 20, 40, 80, 192]

private theorem ninePoints_dichotomy : ∀ t : Finset (Fin 9), (∃ W ∈ ninePointsFacets, t ⊆ W) ∨
    ∃ m ∈ ninePointsMissing, maskSet 9 m ⊆ t := by
  decide +kernel

private theorem ninePoints_missing : ∀ m ∈ ninePointsMissing, #(maskSet 9 m) = 3 ∧
    ¬∃ W ∈ ninePointsFacets, maskSet 9 m ⊆ W := by
  decide +kernel

private theorem ninePoints_link_dichotomy : ∀ t : Finset (Fin 9),
    (∃ W ∈ ninePointsFacets, t ∪ {0, 8} ⊆ W) ∨
      ∃ m ∈ ninePointsLinkMissing, maskSet 9 m ⊆ t := by
  decide +kernel

private theorem ninePoints_link_missing : ∀ m ∈ ninePointsLinkMissing, #(maskSet 9 m) = 2 ∧
    ¬∃ W ∈ ninePointsFacets, maskSet 9 m ∪ {0, 8} ⊆ W := by
  decide +kernel

private theorem ninePoints_pairs : ∃ W ∈ ninePointsFacets, {2, 5} ∪ {0, 8} ⊆ W := by
  decide +kernel

/-- All missing faces have three elements. -/
theorem hasMissingFacesOfCard_ninePoints :
    HasMissingFacesOfCard 2 (facesOf (ninePointsFacets : Set (Finset (Fin 9)))) univ := by
  intro t _ ht
  obtain ⟨m, hm, hmt⟩ := (ninePoints_dichotomy t).resolve_left ht
  exact ⟨_, hmt, ninePoints_missing m hm⟩

/-- **The pairs of vertices for the sewing.** -/
theorem isSewable_ninePoints :
    IsSewable [(0, 8), (2, 5)] (facesOf (ninePointsFacets : Set (Finset (Fin 9)))) univ := by
  refine ⟨by decide, fun t _ hc => ?_, fun h => absurd h (by decide), by decide,
    fun t ht hc => ?_, fun _ t ht htF => ?_, ⟨by decide, by decide, ?_⟩⟩
  · by_contra ht
    obtain ⟨m, hm, hmt⟩ := (ninePoints_dichotomy t).resolve_left ht
    have h1 := card_le_card hmt
    rw [(ninePoints_missing m hm).1] at h1
    exact absurd (h1.trans hc) (by decide)
  · refine ⟨disjoint_of_subset_left ht sdiff_disjoint, ?_⟩
    by_contra h
    obtain ⟨m, hm, hmt⟩ := (ninePoints_link_dichotomy t).resolve_left h
    have h1 := card_le_card hmt
    rw [(ninePoints_link_missing m hm).1] at h1
    exact absurd (h1.trans hc) (by decide)
  · have h0 : Disjoint t {0, 8} := disjoint_of_subset_left ht sdiff_disjoint
    obtain ⟨m, hm, hmt⟩ := (ninePoints_link_dichotomy t).resolve_left fun h => htF ⟨h0, h⟩
    exact ⟨_, hmt, (ninePoints_link_missing m hm).1, fun h => (ninePoints_link_missing m hm).2 h.2⟩
  · rw [empty_union]
    exact ninePoints_pairs

end TopComb.NearlyNeighborly

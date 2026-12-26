module

public import TopComb.MatroidGeometry.BooleanBuildingSet
public import TopComb.MatroidGeometry.InitialMatroid
public import TopComb.MatroidGeometry.PolytopeDimension
public import TopComb.MatroidGeometry.SemilatticeNestedSets
public import TopComb.MatroidGeometry.UniformMatroid

/-!
# The geometry of matroids

This module collects the results on nested set complexes, Bergman complexes and matroid polytopes.

## Building sets and nested set complexes

* `TopComb.MatroidGeometry.IsLatticeBuildingSet G`: building sets `G` of a finite lattice, and more
  generally of a finite partially ordered set with least element (Feichtner and Kozlov, after De
  Concini and Procesi). `TopComb.MatroidGeometry.isLatticeBuildingSet_iff` describes them by the
  joins of the factors.
* `TopComb.MatroidGeometry.nestedSetComplex G`: the complex of the nested sets without the greatest
  element. For the largest building set it is the order complex of the proper part
  (`TopComb.MatroidGeometry.nestedSetComplex_ne_bot`).
* `TopComb.MatroidGeometry.reflTransGen_stellarSubdivision_nestedSetComplex`: **the theorem of
  Feichtner and Müller**: let `G ⊆ H` be building sets of a finite lattice that contain the greatest
  element. The nested set complex of `G` becomes the nested set complex of `H` by a sequence of
  stellar subdivisions. So for all building sets that contain the greatest element the nested set
  complex is homeomorphic to the order complex of the proper part of the lattice
  (`TopComb.MatroidGeometry.nonempty_homeomorph_nestedSetComplex_orderComplex`), and for geometric
  lattices with a nonempty proper part it is a wedge of spheres
  (`TopComb.MatroidGeometry.nonempty_homotopyEquiv_sphereWedge_nestedSetComplex`).
* `TopComb.MatroidGeometry.nonempty_homeomorph_semilatticeNestedSetComplex_orderComplex`: the result
  for meet-semilattices.
* `TopComb.MatroidGeometry.isLatticeBuildingSet_finset_iff`: in the Boolean lattice, building sets
  are the building sets of the theory of nestohedra.

## Bergman complexes

* `TopComb.MatroidGeometry.bergmanFan M`: the vectors that attain their minimum at least twice on
  every circuit; these are the vectors whose superlevel sets are flats
  (`TopComb.MatroidGeometry.mem_bergmanFan_iff_isFlat`) and, for `M.E = univ`, the vectors whose
  initial matroid has no loops (`TopComb.MatroidGeometry.mem_bergmanFan_iff_loopless`).
* `TopComb.MatroidGeometry.exists_homeomorph_orderComplex_bergmanComplex`: **the theorem of Ardila
  and Klivans**: for a matroid without loops whose ground set is the whole finite type
  (`M.E = univ`), the Bergman complex is homeomorphic to the order complex of the proper part of the
  lattice of flats. Under the same hypotheses it is, for rank at least two, a wedge of spheres
  (`TopComb.MatroidGeometry.nonempty_homotopyEquiv_sphereWedge_bergmanComplex`).
* `TopComb.MatroidGeometry.isFanComplex_nestedSetComplex`,
  `TopComb.MatroidGeometry.initialMatroid_eq_of_support_eq`: **the theorem of Feichtner and
  Sturmfels**: under the same hypotheses, the nested set fans of the building sets that contain the
  greatest element have the Bergman fan as support and refine its coarse structure.

## Matroid polytopes

* `TopComb.MatroidGeometry.extremePoints_matroidPolytope`,
  `TopComb.MatroidGeometry.isFace_segment_matroidPolytope_iff`: the vertices and the edges.
* `TopComb.MatroidGeometry.exists_matroid_iff_edges`: **the theorem of Gelfand, Goresky, MacPherson
  and Serganova**.
* `TopComb.MatroidGeometry.exists_matroid_of_isFace`: the faces are matroid polytopes.
* `TopComb.MatroidGeometry.matroidPolytope_eq`: **the theorem of Edmonds** on the rank inequalities.
* `TopComb.MatroidGeometry.affineDim_matroidPolytope`: the dimension.

## Example

The uniform matroid of rank `2` on three elements is the matroid of three lines in general position
in the plane. Its Bergman fan is the tropical line: the vectors in `ℝ³` that attain their minimum at
least twice. Modulo the constant vectors it consists of three rays, and the matroid polytope is a
triangle.
-/

@[expose] public section

open Set

namespace TopComb.MatroidGeometry

/-- **The tropical line**: the Bergman fan of the uniform matroid of rank `2` on three elements is
the union of three half-planes. -/
theorem mem_bergmanFan_uniformMatroid_two_three {w : Fin 3 → ℝ} :
    w ∈ bergmanFan (uniformMatroid (Fin 3) 2 (by simp)) ↔
      (w 0 = w 1 ∧ w 0 ≤ w 2) ∨ (w 0 = w 2 ∧ w 0 ≤ w 1) ∨ (w 1 = w 2 ∧ w 1 ≤ w 0) := by
  rw [mem_bergmanFan_uniformMatroid]
  have h1 : ∀ C : Set (Fin 3), C.ncard = 2 + 1 ↔ C = univ := fun C => by
    rw [eq_univ_iff_ncard, Nat.card_fin]
  simp only [h1, forall_eq, mem_univ, true_and, forall_const]
  constructor
  · rintro ⟨a, b, hab, h, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    fin_cases a <;> fin_cases b <;> simp_all
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨0, 1, by decide, h, fun c => by fin_cases c <;> simp [← h, h']⟩
    · exact ⟨0, 2, by decide, h, fun c => by fin_cases c <;> simp [← h, h']⟩
    · exact ⟨1, 2, by decide, h, fun c => by fin_cases c <;> simp [← h, h']⟩

/-- The matroid polytope of the uniform matroid of rank `2` on three elements is the triangle of the
vectors in the unit cube with coordinate sum `2`. -/
example : matroidPolytope (uniformMatroid (Fin 3) 2 (by simp)) =
    {x | x ∈ Icc 0 1 ∧ ∑ a, x a = ((2 : ℕ) : ℝ)} :=
  matroidPolytope_uniformMatroid

end TopComb.MatroidGeometry

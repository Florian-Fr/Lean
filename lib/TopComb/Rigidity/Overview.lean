module

public import TopComb.Rigidity.Cone
public import TopComb.Rigidity.Manifolds

/-!
# Rigidity of graphs and the lower bound theorem

This module collects the results on infinitesimally rigid frameworks and their application to the
face numbers of triangulated spheres.

**Frameworks.** A framework of a graph `G` in `K^d` is a map `p : V → Fin d → K`. In the theorems on
generic rigidity the graphs are finite and the field `K` is infinite.

* `TopComb.Rigidity.IsInfinitesimallyRigid G p`: every infinitesimal motion is trivial. If `d`
  vertices are affinely independent, this holds if and only if the rigidity matrix has the rank
  `d |V| - C(d + 1, 2)` (`TopComb.Rigidity.isInfinitesimallyRigid_iff_rank_add`). The linear
  dependences of the rows are the stresses (`TopComb.Rigidity.mem_stresses_iff`).
* `TopComb.Rigidity.GenericallyRigid K d G`: some framework in `K^d` is infinitesimally rigid; then
  the frameworks outside of the zero set of a nonzero polynomial are infinitesimally rigid
  (`TopComb.Rigidity.genericallyRigid_iff_eventually`).
* The gluing lemma for two subgraphs with `d` common vertices, for frameworks
  (`TopComb.Rigidity.IsRigidOn.union`) and for generic rigidity
  (`TopComb.Rigidity.GenericallyRigid.union`).
* The cone lemma (W. Whiteley, `TopComb.Rigidity.genericallyRigid_coneGraph_iff`): the cone over `G`
  is generically `(d + 1)`-rigid if and only if `G` is generically `d`-rigid.
* Vertex splitting (W. Whiteley, `TopComb.Rigidity.GenericallyRigid.vertexSplitting`).

**Graphs of cycles and pseudomanifolds.**

* **Fogelsanger's theorem** (`TopComb.Rigidity.IsMinimalCycle.genericallyRigid`): the graph of a
  minimal cycle modulo 2 on sets with `d ≥ 3` elements is generically `d`-rigid.
* The graph of a finite strongly connected closed pseudomanifold of dimension `n ≥ 2` is generically
  `(n + 1)`-rigid (`TopComb.Rigidity.genericallyRigid_oneSkeleton`); this includes the triangulated
  spheres (`TopComb.Rigidity.genericallyRigid_of_homeomorph_sphere`) and Gluck's theorem on
  triangulated 2-spheres (`TopComb.Rigidity.genericallyRigid_three_of_homeomorph_sphere`).

**The lower bound theorem.**

* `(n + 1) f_0 ≤ f_1 + C(n + 2, 2)` for these pseudomanifolds
  (`TopComb.Rigidity.mul_faceCount_zero_le`), which is the inequality `h_1 ≤ h_2`
  (`TopComb.Rigidity.hNumber_one_le_hNumber_two`).
* The bounds for all face numbers of normal pseudomanifolds
  (`TopComb.Rigidity.choose_mul_faceCount_zero_le`,
  `TopComb.Rigidity.mul_faceCount_zero_le_facets`), of triangulated spheres
  (`TopComb.Rigidity.lowerBound_of_homeomorph_sphere`), and of simplicial polytopes
  (D. Barnette, `TopComb.Rigidity.lowerBound_boundaryComplex`).
* Stacked spheres satisfy the equalities (`TopComb.Rigidity.faceCount_of_isStacked`,
  `TopComb.Rigidity.faceCount_facets_of_isStacked`), and for `n ≥ 3` each of the equalities
  characterizes the stacked spheres among the finite normal pseudomanifolds
  (`TopComb.Rigidity.isStacked_iff_faceCount_one_eq`,
  `TopComb.Rigidity.isStacked_iff_hNumber_eq`, `TopComb.Rigidity.isStacked_iff_faceCount_eq`,
  `TopComb.Rigidity.isStacked_iff_faceCount_facets_eq`).
* Triangulated connected manifolds without boundary are normal pseudomanifolds
  (`TopComb.Rigidity.isNormalPseudomanifold_of_chartedSpace`). The theorems of G. Kalai for them are
  `TopComb.Rigidity.genericallyRigid_of_chartedSpace`, `TopComb.Rigidity.lowerBound_of_chartedSpace`
  and `TopComb.Rigidity.isStacked_of_chartedSpace`.

## Example

`TopComb.Rigidity.faceCount_le_of_homeomorph_three_sphere`: a triangulation of the 3-sphere with `n`
vertices has at least `4 n - 10` edges and at least `3 n - 10` tetrahedra.

## References

* W. Whiteley, *Cones, infinity and 1-story buildings*, Structural Topology 8 (1983), 53–70.
* H. Gluck, *Almost all simply connected closed surfaces are rigid*, in: Geometric Topology, Lecture
  Notes in Math. 438 (1975), 225–239.
* A. Fogelsanger, *The generic rigidity of minimal cycles*, Ph.D. thesis, Cornell University (1988).
* G. Kalai, *Rigidity and the lower bound theorem 1*, Invent. Math. 88 (1987), 125–151.
* D. Barnette, *A proof of the lower bound conjecture for convex polytopes*, Pacific J. Math. 46
  (1973), 349–354.
-/

@[expose] public section

open Metric PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex

namespace TopComb.Rigidity

/-- **Example.** A triangulation of the 3-sphere with `n` vertices has at least `4 n - 10` edges and
at least `3 n - 10` tetrahedra. -/
theorem faceCount_le_of_homeomorph_three_sphere {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    4 * K.faceCount 0 ≤ K.faceCount 1 + 10 ∧ 3 * K.faceCount 0 ≤ K.faceCount 3 + 10 := by
  obtain ⟨h1, h2⟩ := lowerBound_of_homeomorph_sphere (n := 3) (by omega) hK e
  exact ⟨h1 1 le_rfl (by omega), h2⟩

end TopComb.Rigidity

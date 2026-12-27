module

public import TopComb.ComplexClasses.ConnectedLinks
public import TopComb.ManifoldFaceNumbers.HomologyManifold
public import TopComb.Rigidity.StackedEquality

/-!
# The lower bound theorem for triangulated manifolds

Let `K` be a finite simplicial complex whose polyhedron is homeomorphic to a connected manifold
without boundary of dimension `n`. The triangulation need not be combinatorial.

* `TopComb.Rigidity.isNormalPseudomanifold_of_chartedSpace`: if `n ≥ 1`, then `K` is a normal
  pseudomanifold.
* `TopComb.Rigidity.genericallyRigid_of_chartedSpace`: **the graph of a triangulated manifold of
  dimension `n ≥ 2` is generically `(n + 1)`-rigid**.
* `TopComb.Rigidity.lowerBound_of_chartedSpace`: **the lower bound theorem for triangulated
  manifolds**.
* `TopComb.Rigidity.isStacked_of_chartedSpace`: if `n ≥ 3` and one of the bounds is attained, then
  `K` is a stacked sphere.

## References

* D. Barnette, *Graph theorems for manifolds*, Israel J. Math. 16 (1973), 62–72.
* G. Kalai, *Rigidity and the lower bound theorem 1*, Invent. Math. 88 (1987), 125–151:
  Theorems 1.1 and 1.2.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex
  TopComb.Pseudomanifold

namespace TopComb.Rigidity

variable {ι : Type*} [DecidableEq ι] [Finite ι] {K : PreAbstractSimplicialComplex ι} {n : ℕ}
  {X : Type} [TopologicalSpace X] [T1Space X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

/-- **Triangulations of connected manifolds** without boundary of dimension `n ≥ 1` are normal
pseudomanifolds. -/
theorem isNormalPseudomanifold_of_chartedSpace (hn : 1 ≤ n) (e : Nerve.Poly K ≃ₜ X) :
    IsNormalPseudomanifold K n := by
  have hH := ManifoldFaceNumbers.isHomologyManifold_of_chartedSpace (k := ZMod 2) (d := n) e
  have hB := LocalHomology.isBuchsbaum_of_chartedSpace (R := ZMod 2) n e
  have hc : IsConnectedComplex K :=
    ComplexClasses.connectedSpace_poly_iff.1 (e.symm.surjective.connectedSpace e.symm.continuous)
  have hne : K ≠ ⊥ := by
    rintro rfl
    obtain ⟨⟨x, hx⟩, -⟩ := hc
    exact hx
  have h2 : ∀ r, K.IsRidge n r → (K.incidentFacets n r).encard = 2 := by
    intro r hr
    rw [← (Set.toFinite _).cast_ncard_eq]
    rw [isRidge_iff] at hr
    rw [incidentFacets_def]
    exact congrArg _ (hH.ncard_facets (by omega) (.inr hr.1) hr.2)
  refine ⟨isClosedWeakPseudomanifold_iff.2 ⟨isWeakPseudomanifold_iff.2
    ⟨hH.isPure, fun r hr => (h2 r hr).le⟩, pseudomanifoldBoundary_eq_bot_iff.2 fun r hr => ?_⟩, hc,
    fun s hs hcs => ?_⟩
  · rw [isBoundaryRidge_iff] at hr
    exact absurd ((h2 r hr.1).symm.trans hr.2) (by decide)
  · exact isAcyclicBelow_two_iff.1
      (((isBuchsbaum_iff_of_isPure hH.isPure hne).1 hB s hs).mono (by omega))

/-- **The graph of a triangulated connected manifold** without boundary of dimension `n ≥ 2` is
generically `(n + 1)`-rigid (G. Kalai, 1987, Theorem 1.2). -/
theorem genericallyRigid_of_chartedSpace (k : Type*) [Field k] [Infinite k] (hn : 2 ≤ n)
    (e : Nerve.Poly K ≃ₜ X) :
    GenericallyRigid k (n + 1) (K.oneSkeleton.induce (vertices K)) :=
  genericallyRigid_of_isNormalPseudomanifold k hn (Set.toFinite _)
    (isNormalPseudomanifold_of_chartedSpace (by omega) e)

/-- **The lower bound theorem for triangulated manifolds** (D. Barnette, 1973; G. Kalai, 1987,
Theorem 1.1 (i)). Let `K` be a triangulation of a connected manifold without boundary of dimension
`n ≥ 1`. Then `f_j ≥ C(n + 1, j) f_0 - j C(n + 2, j + 1)` for `1 ≤ j < n`, and
`f_n ≥ n f_0 - (n + 2) (n - 1)`. -/
theorem lowerBound_of_chartedSpace (hn : 1 ≤ n) (e : Nerve.Poly K ≃ₜ X) :
    (∀ j, 1 ≤ j → j < n →
      (n + 1).choose j * K.faceCount 0 ≤ K.faceCount j + j * (n + 2).choose (j + 1)) ∧
    n * K.faceCount 0 ≤ K.faceCount n + (n + 2) * (n - 1) :=
  have hK := isNormalPseudomanifold_of_chartedSpace hn e
  ⟨fun _ hj hjn => choose_mul_faceCount_zero_le hj hjn (Set.toFinite _) hK,
    mul_faceCount_zero_le_facets hn (Set.toFinite _) hK⟩

/-- **Equality in the lower bound theorem for triangulated manifolds** (G. Kalai, 1987,
Theorem 1.1 (ii)). Let `K` be a triangulation of a connected manifold without boundary of dimension
`n ≥ 3`. If one of the bounds for `f_1, …, f_n` in `lowerBound_of_chartedSpace` is attained, then
`K` is a stacked sphere. -/
theorem isStacked_of_chartedSpace (hn : 3 ≤ n) (e : Nerve.Poly K ≃ₜ X)
    (h : (∃ j, 1 ≤ j ∧ j < n ∧
        K.faceCount j + j * (n + 2).choose (j + 1) = (n + 1).choose j * K.faceCount 0) ∨
      K.faceCount n + (n + 2) * (n - 1) = n * K.faceCount 0) :
    IsStacked n K := by
  have hK : IsNormalPseudomanifold K n := isNormalPseudomanifold_of_chartedSpace (by omega) e
  rcases h with ⟨j, hj, hjn, h⟩ | h
  · exact (isStacked_iff_faceCount_eq hn hj hjn (Set.toFinite _) hK).2 h
  · exact (isStacked_iff_faceCount_facets_eq hn (Set.toFinite _) hK).2 h

end TopComb.Rigidity

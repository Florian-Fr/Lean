module

public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Voronoi cells (Definition 2.8, Lemma 2.6)
-/

open Set

namespace GeodesicComplexity

variable {X : Type*} [PseudoMetricSpace X]

/-- **Definition 2.8.** The Voronoi cell of `p` with respect to a finite set `P` of points: the
points `x` that are at least as close to `p` as to every point of `P`. For `p ∈ P` this is
`{x | d(x, p) = min_{p' ∈ P} d(x, p')}` (`mem_voronoiCell_iff`). -/
def voronoiCell (P : Finset X) (p : X) : Set X :=
  {x | ∀ p' ∈ P, dist x p ≤ dist x p'}

/-- **Definition 2.8.** The Voronoi diagram of `P`: the set of the Voronoi cells of its points. -/
def voronoiDiagram (P : Finset X) : Set (Set X) :=
  (voronoiCell P) '' (P : Set X)

/-- For `p ∈ P`, the Voronoi cell of `p` is `{x | d(x, p) = min_{p' ∈ P} d(x, p')}` as printed
in Definition 2.8. -/
lemma mem_voronoiCell_iff {P : Finset X} {p : X} (hp : p ∈ P) {x : X} :
    x ∈ voronoiCell P p ↔ dist x p = P.inf' ⟨p, hp⟩ (dist x ·) := by
  constructor
  · intro hx
    exact le_antisymm ((Finset.le_inf'_iff _ _).mpr hx) (Finset.inf'_le _ hp)
  · intro hx p' hp'
    rw [hx]
    exact Finset.inf'_le _ hp'

/-- **Definition 2.8.** The Voronoi diagram of a nonempty finite set covers `X`. -/
lemma sUnion_voronoiDiagram {P : Finset X} (hP : P.Nonempty) : ⋃₀ voronoiDiagram P = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨p, hp, hmin⟩ := P.exists_min_image (dist x ·) hP
  exact ⟨voronoiCell P p, mem_image_of_mem _ hp, fun p' hp' => hmin p' hp'⟩

/-- **Lemma 2.6.** If `P ⊆ P'`, the Voronoi cell of `p` with respect to `P'` is contained in its
Voronoi cell with respect to `P`. -/
theorem lemma_2_6 {P P' : Finset X} (h : P ⊆ P') (p : X) : voronoiCell P' p ⊆ voronoiCell P p :=
  fun _ hx p' hp' => hx p' (h hp')

end GeodesicComplexity

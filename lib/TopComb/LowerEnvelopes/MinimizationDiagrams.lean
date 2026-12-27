module

public import Mathlib.Order.Preorder.Finite
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Minimization diagrams

Let `A i`, `i ∈ ι`, be sets in `X × β`, where the coordinate in the linearly ordered set `β` is
regarded as the height. The region of `A i` in the minimization diagram consists of the points `x`
for which the lowest point of the union of all sets above `x` belongs to `A i`. If the sets are
graphs of functions, then this means that `f i` has the least value at `x`. For the functions
"distance from the set `s i`" in a metric space the regions are those of the Voronoi diagram.

## Main definitions

* `TopComb.LowerEnvelopes.minimizationRegion A i`: the region of `A i`.

## Main results

* `TopComb.LowerEnvelopes.minimizationRegion_graph`,
  `TopComb.LowerEnvelopes.minimizationRegion_graphOn`: the regions for graphs of functions.
* `TopComb.LowerEnvelopes.iUnion_minimizationRegion_graph`: for finitely many functions the regions
  cover the space.
* `TopComb.LowerEnvelopes.minimizationRegion_infDist`: the Voronoi diagram of a family of sets.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.7.
-/

@[expose] public section

namespace TopComb.LowerEnvelopes

variable {ι X β : Type*}

/-- **The region of `A i` in the minimization diagram** of the sets `A j` in `X × β`: the points `x`
for which the lowest point above `x` of the union of all sets exists and belongs to `A i`. -/
def minimizationRegion [LE β] (A : ι → Set (X × β)) (i : ι) : Set X :=
  {x | ∃ y, (x, y) ∈ A i ∧ ∀ j z, (x, z) ∈ A j → y ≤ z}

/-- The minimization diagram for graphs of partially defined functions. -/
theorem minimizationRegion_graphOn [LE β] (D : ι → Set X) (f : ι → X → β) (i : ι) :
    minimizationRegion (fun i => {p : X × β | p.1 ∈ D i ∧ p.2 = f i p.1}) i =
      {x ∈ D i | ∀ j, x ∈ D j → f i x ≤ f j x} := by
  ext x
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun j hj => (show y = f i x from h2) ▸ h3 j (f j x) ⟨hj, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨f i x, ⟨h1, rfl⟩, by rintro j z ⟨h3, h4⟩; exact (show z = f j x from h4) ▸ h2 j h3⟩

/-- The minimization diagram for graphs of functions. -/
theorem minimizationRegion_graph [LE β] (f : ι → X → β) (i : ι) :
    minimizationRegion (fun i => {p : X × β | p.2 = f i p.1}) i = {x | ∀ j, f i x ≤ f j x} := by
  simpa using minimizationRegion_graphOn (fun _ => Set.univ) f i

/-- The regions of finitely many functions cover the space. -/
theorem iUnion_minimizationRegion_graph [LinearOrder β] [Finite ι] [Nonempty ι] (f : ι → X → β) :
    ⋃ i, minimizationRegion (fun i => {p : X × β | p.2 = f i p.1}) i = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => f i x
  exact Set.mem_iUnion.2 ⟨i, (minimizationRegion_graph f i).symm ▸ hi⟩

/-- **Voronoi diagrams as minimization diagrams.** For sets `s i` in a metric space the minimization
diagram of the graphs of the functions `x ↦ dist (x, s i)` consists of the regions of the Voronoi
diagram: the region of `s i` is the set of the points whose distance from `s i` is not larger than
the distance from any other of the sets. -/
theorem minimizationRegion_infDist [PseudoMetricSpace X] (s : ι → Set X) (i : ι) :
    minimizationRegion (fun i => {p : X × ℝ | p.2 = Metric.infDist p.1 (s i)}) i =
      {x | ∀ j, Metric.infDist x (s i) ≤ Metric.infDist x (s j)} :=
  minimizationRegion_graph (fun i x => Metric.infDist x (s i)) i

end TopComb.LowerEnvelopes

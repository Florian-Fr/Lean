module

public import TopComb.GraphDistortion.Bounds
public import TopComb.GraphDistortion.SmallRatio
public import TopComb.GraphDistortion.Optimal
public import TauCeti.Topology.MetricSpace.Length.Proper

/-!
# Gromov–Hausdorff distances in finite metric graphs

The finite-tree statements use finite covers by segments. For a general graph,
`Core.Graph` describes a finite collection of core edges with a finite sequence
of interval attachments. The metric is a length metric. Compactness follows
from the interval cover and geodesicity from the proper length-space theorem.
-/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric TauCeti GromovHyperbolic ENNReal

variable {X E : Type*} [MetricSpace X] {S Y : Set X}

namespace FiniteTree

theorem compact (h : FiniteTree X) : CompactSpace X := by
  obtain ⟨_,A,hA,he,h⟩ := h
  constructor
  rw [← he]
  refine hA.isCompact_sUnion fun e he => ?_
  obtain ⟨x,y,hh⟩ := h e he
  exact hh.isCompact

/-- The non-cut points of a finite tree are among the endpoints of any
cover by finitely many segments. -/
theorem finite (h : FiniteTree X) : (noncut X).Finite := by
  obtain ⟨ht,A,hA,he,h⟩ := h
  choose a b hh using fun i : A => h i.val i.property
  have := hA.to_subtype
  refine ((finite_range a).union (finite_range b)).subset ?_
  intro p hp
  obtain ⟨e,he',hm⟩ := mem_sUnion.mp (show p ∈ ⋃₀ A by rw [he]; trivial)
  let i : A := ⟨e,he'⟩
  by_cases ha : a i = p
  · exact .inl ⟨i,ha⟩
  by_cases hb : b i = p
  · exact .inr ⟨i,hb⟩
  exact (mem_of_isPreconnected ht.2 (show IsPreconnected ({p}ᶜ : Set X) from hp)
    ha hb ((hh i).dist_add_dist hm) rfl).elim

theorem ends (h : FiniteTree X) : leaves X = noncut X := by
  refine Subset.antisymm (fun _ hx => hx.1) (fun x hx => ⟨hx,?_⟩)
  rw [h.finite.sdiff.isClosed.closure_eq]
  exact fun he => he.2 rfl

variable [Nonempty X]

/-- Theorem 4.3. -/
theorem equality (h : FiniteTree X) (hs : boundaryGap (leaves X) S < gap S) :
    correspondenceEGHDist X S = gap S := by
  have := h.compact
  have := h.1.1
  rw [h.ends] at hs
  exact tree_equality hs

/-- Corollary 4.5. -/
theorem comparison (h : FiniteTree X) {ε : ℝ≥0∞} (hy : gap Y ≤ ε)
    (hs : boundaryGap (leaves X) S + ε < hausdorffEDist S Y) :
    hausdorffEDist S Y - 2 * ε ≤ correspondenceEGHDist S Y := by
  have := h.compact
  have := h.1.1
  rw [h.ends] at hs
  exact two_samples hy hs

/-- Theorem 7.3. -/
theorem fractional (h : FiniteTree X) (S : Set X) :
    min (min (gap S / 2) (leafLength (leaves X) ∅ / 4)) (separation (leaves X) / 2) ≤
      correspondenceEGHDist X S := by
  have := h.compact
  have := h.1.1
  rw [h.ends]
  exact tree_fractional S

end FiniteTree

open Real in
/-- The threshold formulation of Theorem 5.1. -/
theorem circle_equality {A : Set Loop}
    (h : correspondenceEGHDist Loop A < ENNReal.ofReal (π/3)) :
    correspondenceEGHDist Loop A = gap A :=
  (gh_le_gap _).antisymm ((min_le_iff.mp (circle_lower A)).resolve_right h.not_ge)

theorem Grown.compact {T : Set X} (hg : Grown S T) (hc : IsCompact S) : IsCompact T := by
  induction hg with
  | base => exact hc
  | attach _ _ _ he _ ih =>
    exact ih.union (isCompact_Icc.image_of_continuousOn
      (edge_continuous (fun s hs t ht => (he s hs t ht).le)))

namespace Core.Graph

variable [Fintype E] {G : Core X E}

theorem compact (hg : G.Graph) : CompactSpace X :=
  ⟨Grown.compact hg.spans (isCompact_iUnion fun i =>
    isCompact_Icc.image_of_continuousOn (edge_continuous (G.edge i)))⟩

variable [Nonempty X] [IsLengthSpace X]

/-- Theorem 6.11. -/
theorem equality (hg : G.Graph)
    (hl : (GraphDistortion.leaves X).Nonempty → boundaryGap (GraphDistortion.leaves X) S < gap S)
    (hd : correspondenceEGHDist X S < G.shortest / 24) :
    correspondenceEGHDist X S = gap S := by
  have := hg.compact
  have : IsGeodesicSpace X := isGeodesicSpace_of_properSpace
  exact graph_equality hg hl hd

/-- Theorem 7.5. -/
theorem fractional (hg : G.Graph) (S : Set X) :
    min (min (min (gap S / 2) (leafLength (GraphDistortion.leaves X) G.base / 4))
      (separation (GraphDistortion.leaves X) / 2)) (G.shortest / 24) ≤
        correspondenceEGHDist X S := by
  have := hg.compact
  have : IsGeodesicSpace X := isGeodesicSpace_of_properSpace
  exact graph_fractional hg S

end Core.Graph

end TopComb.GraphDistortion

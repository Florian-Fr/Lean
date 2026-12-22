module

public import TopComb.Dimension.SmallFrontier
import Mathlib.Topology.ShrinkingLemma

/-!
# Small frontiers around closed sets of manifold points

For a closed set in a metrizable space all of whose points are locally Euclidean
of dimension n + 1, the pointwise small frontier theorem passes to a neighbourhood
of the entire closed set. First handle a compact set by a finite union of coordinate
balls. A locally finite refinement and closed shrinking reduce the general case
to compact pieces. This gives the manifold case of Lemma 1.3 of Kushkuley and
Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*.
-/

@[expose] public section

open Topology TopologicalSpace Set Metric

namespace TopComb

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X] {n : ℕ} {K W : Set X}

/-- A common upper bound on the dimensions of the frontiers passes to a locally
finite union. The frontier of the union is covered by its intersections with the
individual frontiers. -/
theorem hasCoveringDimLE_frontier_iUnion {ι : Type*} {U : ι → Set X} (hl : LocallyFinite U)
    (hd : ∀ i, HasCoveringDimLE (frontier (U i)) n) :
    HasCoveringDimLE (frontier (⋃ i, U i)) n := by
  let B := frontier (⋃ i, U i)
  let F (i : ι) := (Subtype.val : B → X) ⁻¹' frontier (U i)
  have hl' : LocallyFinite F :=
    (hl.closure.subset (g := fun i => frontier (U i)) fun _ =>
      frontier_subset_closure).preimage_continuous continuous_subtype_val
  refine hl'.hasCoveringDimLE_of_isClosed_cover
    (fun _ => isClosed_frontier.preimage continuous_subtype_val) ?_ fun i => ?_
  · refine eq_univ_of_forall fun x => ?_
    have hx : x.val ∈ closure (⋃ i, U i) := x.2.1
    rw [hl.closure_iUnion] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, hi, fun h => x.2.2 (interior_mono (subset_iUnion U i) h)⟩
  · have he : IsEmbedding (fun x : F i => x.1.1) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    exact (he.codRestrict _ (fun x => x.property)).hasCoveringDimLE (hd i)

/-- **Small frontier around a compact set** (Kushkuley and Balanov, Lemma 1.3).
The ambient space need only be locally Euclidean at points of the given set. -/
theorem exists_open_small_frontier_of_isCompact (hK : IsCompact K)
    (h : ∀ x ∈ K, IsLocallyEuclideanAt x (n + 1)) (hW : IsOpen W) (hs : K ⊆ W) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ W ∧ HasCoveringDimLE (frontier U) n := by
  choose V ho hv hw hd using fun x : K =>
    (h x x.2).exists_open_small_frontier (hW.mem_nhds (hs x.2))
  obtain ⟨s, hcov⟩ := hK.elim_finite_subcover V ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hv _⟩)
  let U : s → Set X := fun i => V i
  have hl : LocallyFinite U := locallyFinite_of_finite _
  refine ⟨⋃ i, U i, isOpen_iUnion (fun i => ho i), ?_, ?_,
    hasCoveringDimLE_frontier_iUnion hl (fun i => hd i)⟩
  · intro x hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩
  · rw [hl.closure_iUnion]
    exact iUnion_subset fun i => hw i

/-- **Small frontier around a closed set** (Kushkuley and Balanov, Lemma 1.3).
In a metrizable space, a closed set of locally Euclidean points of dimension n + 1
has arbitrarily small open neighbourhoods with frontier of dimension at most n. -/
theorem exists_open_small_frontier_of_isClosed (hK : IsClosed K)
    (h : ∀ x ∈ K, IsLocallyEuclideanAt x (n + 1)) (hW : IsOpen W) (hs : K ⊆ W) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ W ∧ HasCoveringDimLE (frontier U) n := by
  have aux (x : K) : ∃ V : Set X, IsOpen V ∧ x.1 ∈ V ∧ V ⊆ W ∧ IsCompact (closure V) := by
    obtain ⟨φ, hφ, ⟨v, hv⟩, hw⟩ := (h x x.2).exists_subset (hW.mem_nhds (hs x.2))
    refine ⟨φ '' ball v 1, hφ.isOpenMap _ isOpen_ball, ⟨v, mem_ball_self one_pos, hv⟩,
      (image_subset_range _ _).trans hw, ?_⟩
    have hc := (isCompact_closedBall v 1).image hφ.continuous
    exact hc.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono ball_subset_closedBall) hc.isClosed)
  choose V ho hv hw hc using aux
  obtain ⟨U, hU, hu, hl, huv⟩ := precise_refinement_set hK V ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hv _⟩)
  obtain ⟨F, hF, hf, hfu⟩ := exists_subset_iUnion_closed_subset hK hU
    (fun x _ => hl.point_finite x) hu
  have hcf (i : K) : IsCompact (K ∩ F i) :=
    (hc i).of_isClosed_subset (hK.inter (hf i)) (inter_subset_right.trans
      ((hfu i).trans ((huv i).trans subset_closure)))
  choose T ht hoT htu hd using fun i : K =>
    exists_open_small_frontier_of_isCompact (hcf i) (fun x hx => h x hx.1)
      (hU i) (inter_subset_right.trans (hfu i))
  have hlt : LocallyFinite T := hl.subset (fun i => subset_closure.trans (htu i))
  refine ⟨⋃ i, T i, isOpen_iUnion ht, ?_, ?_, hasCoveringDimLE_frontier_iUnion hlt hd⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hF hx)
    exact mem_iUnion.mpr ⟨i, hoT i ⟨hx, hi⟩⟩
  · rw [hlt.closure_iUnion]
    exact iUnion_subset fun i => (htu i).trans ((huv i).trans (hw i))

end TopComb

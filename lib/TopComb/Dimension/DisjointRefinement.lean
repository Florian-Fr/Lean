module

public import TopComb.Dimension.CompactFrontier
import Mathlib.Topology.ShrinkingLemma
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Disjoint open refinements whose closures cover

For Lemma 1.14 of Kushkuley and Balanov, order a locally finite cover by open sets
with lower-dimensional frontiers. Delete from each member the closures of all earlier
ones. At a point x there is a first closure containing x, because only finitely many
closures meet x. The resulting disjoint open sets have closures covering the space,
and their complement lies in the union of the original frontiers.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopComb

variable {X ι : Type*} [TopologicalSpace X] [MetrizableSpace X] {n : ℕ} {U : ι → Set X}

/-- A locally finite open cover by sets with small frontiers admits a disjoint
open refinement whose closures cover and whose uncovered set has small dimension. -/
theorem exists_disjoint_refinement_of_small_frontiers (ho : ∀ i, IsOpen (U i))
    (hl : LocallyFinite U) (hc : ⋃ i, U i = univ)
    (hd : ∀ i, HasCoveringDimLE (frontier (U i)) n) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧ (⋃ i, closure (V i)) = univ ∧
      HasCoveringDimLE ((⋃ i, V i)ᶜ : Set X) n := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let P (i : ι) := ⋃ j : {j : ι // j < i}, closure (U j)
  have hp (i) : IsClosed (P i) :=
    (hl.closure.comp_injective Subtype.val_injective).isClosed_iUnion fun _ => isClosed_closure
  let V (i : ι) := U i ∩ (P i)ᶜ
  have hmin (x : X) : ∃ i, x ∈ closure (U i) ∧ x ∉ P i := by
    let T := {i | x ∈ closure (U i)}
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc.ge (mem_univ x))
    have hT : T.Nonempty := ⟨i, subset_closure hi⟩
    obtain ⟨k, hk, hm⟩ := exists_min_image T id (hl.closure.point_finite x) hT
    refine ⟨k, hk, fun h => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact j.2.not_ge (hm j hj)
  have hdisj (i j : ι) (hij : i < j) : Disjoint (V i) (V j) :=
    disjoint_left.mpr fun _ hi hj =>
      hj.2 (mem_iUnion.mpr ⟨⟨i, hij⟩, subset_closure hi.1⟩)
  refine ⟨V, fun i => (ho i).inter (hp i).isOpen_compl, fun _ => inter_subset_left,
    fun {i j} hij => (lt_or_gt_of_ne hij).elim (hdisj i j) (fun h => (hdisj j i h).symm), ?_, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hx, hn⟩ := hmin x
    exact mem_iUnion.mpr ⟨i, (hp i).isOpen_compl.closure_inter ⟨hx, hn⟩⟩
  · let Z : Set X := (⋃ i, V i)ᶜ
    let F (i : ι) := (Subtype.val : Z → X) ⁻¹' frontier (U i)
    have hlf : LocallyFinite F :=
      (hl.closure.subset (g := fun i => frontier (U i))
        (fun _ => frontier_subset_closure)).preimage_continuous continuous_subtype_val
    refine hlf.hasCoveringDimLE_of_isClosed_cover
      (fun _ => isClosed_frontier.preimage continuous_subtype_val) ?_ fun i => ?_
    · refine eq_univ_of_forall fun x => ?_
      obtain ⟨i, hx, hn⟩ := hmin x
      exact mem_iUnion.mpr ⟨i, hx, fun h =>
        x.2 (mem_iUnion.mpr ⟨i, interior_subset h, hn⟩)⟩
    · have he : IsEmbedding (fun x : F i => x.1.1) :=
        IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
      exact (he.codRestrict _ (fun x => x.property)).hasCoveringDimLE (hd i)

/-- **Disjoint refinement with covering closures**, Lemma 1.14 (p. 20) of Kushkuley
and Balanov for locally Euclidean spaces of dimension n + 1. -/
theorem exists_disjoint_refinement_of_locallyEuclidean (h : ∀ x : X, IsLocallyEuclideanAt x (n + 1))
    (ho : ∀ i, IsOpen (U i)) (hl : LocallyFinite U) (hc : ⋃ i, U i = univ) :
    ∃ V : ι → Set X, LocallyFinite V ∧ (∀ i, IsOpen (V i)) ∧
      (∀ i, closure (V i) ⊆ U i) ∧ Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (⋃ i, closure (V i)) = univ ∧ HasCoveringDimLE ((⋃ i, V i)ᶜ : Set X) n ∧
      ∀ i, HasCoveringDimLE (frontier (V i)) n := by
  obtain ⟨F, hf, hF, hFU⟩ := exists_iUnion_eq_closed_subset ho hl.point_finite hc
  choose W hw hfw hwu hd using fun i =>
    exists_open_small_frontier_of_isClosed (hF i) (fun x _ => h x) (ho i) (hFU i)
  have hlw : LocallyFinite W := hl.subset (fun i => subset_closure.trans (hwu i))
  have hcw : ⋃ i, W i = univ := eq_univ_of_univ_subset (hf.ge.trans (iUnion_mono hfw))
  obtain ⟨V, hv, hvw, hdisj, hcov, hdim⟩ :=
    exists_disjoint_refinement_of_small_frontiers hw hlw hcw hd
  refine ⟨V, hlw.subset hvw, hv, fun i => (closure_mono (hvw i)).trans (hwu i),
    hdisj, hcov, hdim, fun i => ?_⟩
  have hs : frontier (V i) ⊆ (⋃ j, V j)ᶜ := by
    intro x hx hmem
    obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
    by_cases hij : i = j
    · subst j
      exact hx.2 (by rwa [(hv i).interior_eq])
    · have hs : V i ⊆ (V j)ᶜ := fun _ hy => disjoint_left.mp (hdisj hij) hy
      exact closure_minimal hs (hv j).isClosed_compl hx.1 hj
  exact (IsEmbedding.inclusion hs).hasCoveringDimLE hdim

end TopComb

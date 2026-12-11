module

public import TopComb.Covering.FreeCells
public import TopComb.Index.Basic

@[expose] public section

/-!
# The index from free cells

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/CellIndex.lean`.
-/

noncomputable section
namespace TopComb.EquivariantMorse

open Set Topology ConnectedCover Sampling ContinuousMap TauCeti
open Topology.RelCWComplex
variable {G Y : Type} [Group G] {d : ℕ}

variable [TopologicalSpace Y] [MulAction G Y]

section
variable [T2Space Y] [CWComplex (univ : Set Y)] {n : ℕ}
omit [MulAction G Y] in
theorem same_cell {i j : cell (univ : Set Y) n} {y : Y} (h : y ∈ openCell n i) (h' : y ∈ closedCell n j) :
    i = j := by
  rw [←cellFrontier_union_openCell_eq_closedCell] at h'
  rcases h' with h'|h'
  · exact False.elim (Set.disjoint_left.mp (CWComplex.disjoint_skeletonLT_openCell (j := i) le_rfl)
      (CWComplex.cellFrontier_subset_skeletonLT n j h') h)
  by_contra he
  exact Set.disjoint_left.mp (CWComplex.disjoint_openCell_of_ne (i := i) (j := j) (by simpa)) h h'
end

/-- Any map intertwining a source involution with a nonidentity element of
order two on the free model gives the sphere witness. One closed test for
each degree selects one cell from every pair in that degree. -/
theorem FreeCells.index {X : Type} [MetricSpace X] (h : FreeCells G Y d)
    (g : G) (hg : g ≠ 1) (hgg : g*g=1) (τ : C(X,X)) (hi : Function.Involutive τ)
    (f : C(X,Y)) (he : ∀ x,f (τ x) = g • f x) : IndexLE τ d := by
  classical
  obtain ⟨_,_,_,_,hf,hd,ha⟩ := h
  choose a ha heq using ha
  let _ (n : ℕ) := a n
  let _ (n : ℕ) := ha n
  have (n : ℕ) : Finite (cell (univ : Set Y) n) := RelCWComplex.FiniteType.finite_cell n
  let _ (n : ℕ) := Fintype.ofFinite (cell (univ : Set Y) n)
  let label (n) := Fintype.equivFin (cell (univ : Set Y) n)
  let selected (n) (i : cell (univ : Set Y) n) := label n i < label n (g • i)
  let S (n) := ⋃ i : {i // selected n i},closedCell n i.val
  have hc (n) : IsClosed (S n) := isClosed_iUnion_of_finite fun _ => isClosed_closedCell
  have test (n) (i : cell (univ : Set Y) n) (y : Y) (hy : y ∈ openCell n i) :
      y ∈ S n ↔ selected n i := by
    constructor
    · intro hs;obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hs
      rw [same_cell hy hj];exact j.2
    intro hs;exact mem_iUnion.mpr ⟨⟨i,hs⟩,openCell_subset_closedCell _ _ hy⟩
  apply indexLE_of_closed_tests τ hi (fun k => f ⁻¹' S k.val) (fun k => (hc _).preimage f.continuous)
  intro x
  have hx : f x ∈ ⋃ (n : ℕ) (i : cell (univ : Set Y) n), openCell n i := by
    rw [CWComplex.iUnion_openCell_eq_complex];exact mem_univ _
  obtain ⟨n,i,hit⟩ := Set.mem_iUnion₂.mp hx
  have hn : n ≤ d := by by_contra! hc;have := hd _ hc;exact isEmptyElim i
  have h' : f (τ x) ∈ openCell n (g • i) := by
    obtain ⟨z,hz,ez⟩ := hit
    exact ⟨z,hz,by rw [heq,ez,he]⟩
  have hne : label n i ≠ label n (g • i) := fun e =>
    hg (IsCancelSMul.right_cancel g 1 i (((label n).injective e).symm.trans (one_smul G _).symm))
  refine ⟨⟨n,by omega⟩,?_⟩
  simp only [mem_preimage,test n i _ hit,test n (g • i) _ h',selected,←mul_smul,hgg,one_smul]
  exact (lt_or_gt_of_ne hne).imp (fun h => ⟨h,not_lt.mpr h.le⟩) (fun h => ⟨h,not_lt.mpr h.le⟩)
end TopComb.EquivariantMorse

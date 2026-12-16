module

public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

/-!
# Cellular homeomorphisms permute the open cells

Let a group `G` act on a Hausdorff CW complex `E` of finite type by homeomorphisms, each of which
is cellular: it maps every skeleton into itself. Then every element of `G` carries each open
`n`-cell onto an open `n`-cell (`TopComb.CellAction.exists_smul_openCell_eq`). Since `g⁻¹` is
cellular as well, `g` maps `skeleton n ∖ skeleton (n - 1)` onto itself; there the open `n`-cells
are connected and relatively open (the complement of an open cell is cut out by the closed set
formed by the `(n - 1)`-skeleton and the other closed `n`-cells), so the connected image of an open
cell lies in one open cell, and the same argument for `g⁻¹` gives equality.

This is the form in which the book J. Matoušek, *Using the Borsuk–Ulam Theorem* (2003), p. 98,
uses a cellular action: the interior of each cell is mapped onto the interior of a cell of the same
dimension.
-/

noncomputable section

open Metric Set Topology Topology.RelCWComplex TauCeti
open scoped Pointwise

universe u

namespace TopComb.CellAction

variable {E : Type u} [TopologicalSpace E] [T2Space E] [CWComplex (univ : Set E)]
  {G : Type*} [Group G] [MulAction G E]

/-- A map preserving the skeleta `skeleton k` preserves the skeleta `skeletonLT m`. -/
theorem mapsTo_skeletonLT {f : E → E}
    (hf : ∀ k : ℕ, MapsTo f (skeleton (univ : Set E) k : Set E) (skeleton (univ : Set E) k))
    (m : ℕ) : MapsTo f (skeletonLT (univ : Set E) m : Set E) (skeletonLT (univ : Set E) m) := by
  rcases m with _ | k
  · intro x hx
    simp [CWComplex.skeletonLT_zero_eq_empty] at hx
  · rw [Nat.cast_succ]
    exact hf k

/-- A point of `skeletonLT (n + 1)` outside `skeletonLT n` lies in an open `n`-cell. -/
theorem exists_mem_openCell {n : ℕ} {x : E}
    (hx : x ∈ (skeletonLT (univ : Set E) ((n + 1 : ℕ) : ℕ∞) : Set E))
    (hx' : x ∉ (skeletonLT (univ : Set E) n : Set E)) : ∃ j : cell (univ : Set E) n,
      x ∈ openCell n j := by
  rcases mem_skeletonLT_or_exists_map hx with h | ⟨j, y, hy, rfl⟩
  · exact absurd h hx'
  · exact ⟨j, y, mem_ball_zero_iff.2 hy, rfl⟩

/-- A point of an open `n`-cell is not in the closed `n`-cell of another cell. This is the
contrapositive of `TopComb.EquivariantMorse.same_cell` (`Covering/CellIndex.lean`). -/
theorem notMem_closedCell_of_mem_openCell {n : ℕ} {j j' : cell (univ : Set E) n} {x : E}
    (hx : x ∈ openCell n j') (hne : j' ≠ j) : x ∉ closedCell n j := by
  rw [← cellFrontier_union_openCell_eq_closedCell]
  rintro (h | h)
  · exact (disjoint_skeletonLT_openCell (C := (univ : Set E)) (n := (n : ℕ∞))
      le_rfl).notMem_of_mem_left (cellFrontier_subset_skeletonLT n j h) hx
  · exact (disjoint_openCell_of_ne (by simpa using hne.symm)).notMem_of_mem_left h hx

omit [T2Space E] in
/-- An open cell is preconnected. -/
theorem isPreconnected_openCell {n : ℕ} (i : cell (univ : Set E) n) :
    IsPreconnected (openCell n i) :=
  (convex_ball (0 : Fin n → ℝ) 1).isPreconnected.image _
    ((continuousOn n i).mono ball_subset_closedBall)

variable [RelCWComplex.FiniteType (univ : Set E)] [ContinuousConstSMul G E]
  (hcellular : ∀ (g : G) (k : ℕ),
    MapsTo (g • ·) (skeleton (univ : Set E) k : Set E) (skeleton (univ : Set E) k))

include hcellular in
/-- A cellular translation carries an open `n`-cell into an open `n`-cell. -/
theorem exists_smul_openCell_subset (g : G) {n : ℕ} (i : cell (univ : Set E) n) :
    ∃ j : cell (univ : Set E) n, g • openCell n i ⊆ openCell n j := by
  classical
  have hmaps (a : G) (m : ℕ) := mapsTo_skeletonLT (hcellular a) m
  -- The translate of the open cell lies in `skeletonLT (n + 1) ∖ skeletonLT n`.
  have hA {y : E} (hy : y ∈ openCell n i) :
      g • y ∈ (skeletonLT (univ : Set E) ((n + 1 : ℕ) : ℕ∞) : Set E) ∧
        g • y ∉ (skeletonLT (univ : Set E) n : Set E) := by
    refine ⟨hmaps g (n + 1) ?_, fun h ↦ ?_⟩
    · rw [Nat.cast_succ]
      exact openCell_subset_skeletonLT n i hy
    · have : g⁻¹ • g • y ∈ (skeletonLT (univ : Set E) n : Set E) := hmaps g⁻¹ n h
      rw [inv_smul_smul] at this
      exact (disjoint_skeletonLT_openCell (C := (univ : Set E)) (n := (n : ℕ∞)) le_rfl
        ).notMem_of_mem_left this hy
  obtain ⟨x, hx⟩ : (openCell n i).Nonempty := openCell_nonempty n i
  obtain ⟨j, hj⟩ := exists_mem_openCell (hA hx).1 (hA hx).2
  refine ⟨j, ?_⟩
  have : Finite (cell (univ : Set E) n) := RelCWComplex.FiniteType.finite_cell n
  set Z : Set E := (skeletonLT (univ : Set E) n : Set E) ∪
    ⋃ j' ∈ {j' : cell (univ : Set E) n | j' ≠ j}, closedCell n j'
  have hZ : IsClosed Z := (skeletonLT (univ : Set E) n).closed.union
    ((Set.toFinite _).isClosed_biUnion fun _ _ ↦ isClosed_closedCell)
  have hconn : IsPreconnected (g • openCell n i) := by
    rw [← image_smul]
    exact (isPreconnected_openCell i).image _ (continuous_const_smul g).continuousOn
  -- The points of the translate in the open cell of `j` avoid `Z`.
  have hnotZ {y : E} (hy : y ∈ openCell n j)
      (hy' : y ∉ (skeletonLT (univ : Set E) n : Set E)) : y ∉ Z := by
    rintro (h | h)
    · exact hy' h
    · obtain ⟨j', hj', hy''⟩ := mem_iUnion₂.1 h
      exact notMem_closedCell_of_mem_openCell hy (Ne.symm hj') hy''
  have hcover : g • openCell n i ⊆ Zᶜ ∪ (closedCell n j)ᶜ := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨j', hj'⟩ := exists_mem_openCell (hA hy).1 (hA hy).2
    by_cases hjj : j' = j
    · exact Or.inl (hnotZ (hjj ▸ hj') (hA hy).2)
    · exact Or.inr (notMem_closedCell_of_mem_openCell hj' hjj)
  have hdisj : g • openCell n i ∩ (Zᶜ ∩ (closedCell n j)ᶜ) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨⟨y, hy, rfl⟩, hZy, hcy⟩
    obtain ⟨j', hj'⟩ := exists_mem_openCell (hA hy).1 (hA hy).2
    by_cases hjj : j' = j
    · exact hcy (openCell_subset_closedCell n j (hjj ▸ hj'))
    · exact hZy (Or.inr (mem_iUnion₂.2 ⟨j', hjj, openCell_subset_closedCell n j' hj'⟩))
  rcases isPreconnected_iff_subset_of_disjoint.1 hconn Zᶜ (closedCell n j)ᶜ hZ.isOpen_compl
      isClosed_closedCell.isOpen_compl hcover hdisj with h | h
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨j', hj'⟩ := exists_mem_openCell (hA hy).1 (hA hy).2
    by_cases hjj : j' = j
    · exact hjj ▸ hj'
    · exact absurd (Or.inr (mem_iUnion₂.2 ⟨j', hjj, openCell_subset_closedCell n j' hj'⟩))
        (h ⟨y, hy, rfl⟩)
  · exact absurd (openCell_subset_closedCell n j hj) (h ⟨x, hx, rfl⟩)

include hcellular in
/-- **Cellular homeomorphisms permute the open cells.** If every element of `G` acts on the
Hausdorff CW complex `E` of finite type by a homeomorphism mapping each skeleton into itself, then
every element carries each open `n`-cell onto an open `n`-cell. -/
theorem exists_smul_openCell_eq (g : G) (n : ℕ) (i : cell (univ : Set E) n) :
    ∃ j : cell (univ : Set E) n, g • openCell n i = openCell n j := by
  obtain ⟨j, hj⟩ := exists_smul_openCell_subset hcellular g i
  obtain ⟨i', hi'⟩ := exists_smul_openCell_subset hcellular g⁻¹ j
  obtain ⟨x, hx⟩ : (openCell n i).Nonempty := openCell_nonempty n i
  have hxi' : x ∈ openCell n i' := by
    have : g⁻¹ • g • x ∈ g⁻¹ • openCell n j := smul_mem_smul_set (hj (smul_mem_smul_set hx))
    rw [inv_smul_smul] at this
    exact hi' this
  have hii : i' = i := by
    have := eq_of_not_disjoint_openCell (not_disjoint_iff.2 ⟨x, hxi', hx⟩)
    exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
  subst hii
  refine ⟨j, hj.antisymm ?_⟩
  rw [subset_smul_set_iff]
  exact hi'

end TopComb.CellAction

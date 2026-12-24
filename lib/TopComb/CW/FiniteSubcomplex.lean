module

public import TauCeti.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Topology.CWComplex.Classical.Finite
import TauCeti.Topology.CWComplex.Classical.CompactSupport

@[expose] public section

/-!
# Finite subcomplexes of a CW complex

* `TopComb.attachCell`: the subcomplex obtained from a subcomplex `E` by adding one cell whose
  boundary lies in `E`.
* `TopComb.unionSubcomplex`: the union of an arbitrary family of subcomplexes.
* `TopComb.exists_finite_subcomplex_of_isCompact`: every compact subset of a (relative) CW complex
  lies in a subcomplex with finitely many cells.

For the last statement see A. Hatcher, *Algebraic Topology*, Proposition A.1. The complex is an
arbitrary (relative) CW complex in a Hausdorff space; a compact set meets finitely many open cells,
and every cell lies in a finite subcomplex by induction on its dimension.
-/

noncomputable section

open Set Metric Topology
open Topology.RelCWComplex Topology.RelCWComplex.Subcomplex

namespace TopComb

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- The subcomplex obtained from a subcomplex `E` by adding the cell `j`, whose boundary lies in
`E`. -/
def attachCell (E : Subcomplex C) {n : ℕ} (j : cell C n) (h : cellFrontier n j ⊆ E) :
    Subcomplex C where
  carrier := E ∪ closedCell n j
  I m := E.I m ∪ {i | (⟨m, i⟩ : Σ m, cell C m) = ⟨n, j⟩}
  closed' := E.closed.union isClosed_closedCell
  union' := by
    refine subset_antisymm (union_subset (E.base_subset.trans subset_union_left)
      (iUnion₂_subset fun m i => ?_)) (union_subset ?_ ?_)
    · obtain ⟨i, hi | hi⟩ := i
      · exact ((openCell_subset_closedCell m i).trans (E.closedCell_subset_of_mem hi)).trans
          subset_union_left
      · obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.1 hi
        obtain rfl := eq_of_heq hi
        exact (openCell_subset_closedCell m i).trans subset_union_right
    · intro x hx
      obtain hD | ⟨m, i, hi, hx⟩ := E.mem_iff_mem_base_or_exists_mem_openCell.1 hx
      · exact Or.inl hD
      · exact Or.inr (mem_iUnion₂.2 ⟨m, ⟨i, Or.inl hi⟩, hx⟩)
    · rw [← cellFrontier_union_openCell_eq_closedCell]
      refine union_subset (fun x hx => ?_) fun x hx =>
        Or.inr (mem_iUnion₂.2 ⟨n, ⟨j, Or.inr rfl⟩, hx⟩)
      obtain hD | ⟨m, i, hi, hx⟩ := E.mem_iff_mem_base_or_exists_mem_openCell.1 (h hx)
      · exact Or.inl hD
      · exact Or.inr (mem_iUnion₂.2 ⟨m, ⟨i, Or.inl hi⟩, hx⟩)

/-- The underlying set of `E` with one cell added. -/
@[simp]
theorem coe_attachCell (E : Subcomplex C) {n : ℕ} (j : cell C n) (h : cellFrontier n j ⊆ E) :
    (attachCell E j h : Set X) = (E : Set X) ∪ closedCell n j := rfl

/-- The cells of `E` with one cell added. -/
theorem mem_attachCell_I (E : Subcomplex C) {n : ℕ} (j : cell C n) (h : cellFrontier n j ⊆ E)
    {m : ℕ} {i : cell C m} : i ∈ (attachCell E j h).I m ↔
      i ∈ E.I m ∨ (⟨m, i⟩ : Σ m, cell C m) = ⟨n, j⟩ := Iff.rfl

/-- The added cell is a cell of the new subcomplex. -/
theorem self_mem_attachCell_I (E : Subcomplex C) {n : ℕ} (j : cell C n)
    (h : cellFrontier n j ⊆ E) : j ∈ (attachCell E j h).I n := Or.inr rfl

/-- A subcomplex is contained in the subcomplex with one cell added. -/
theorem le_attachCell (E : Subcomplex C) {n : ℕ} (j : cell C n) (h : cellFrontier n j ⊆ E) :
    E ≤ attachCell E j h := subset_union_left

/-- The union of a family of subcomplexes, together with the base. -/
def unionSubcomplex (S : Set (Subcomplex C)) : Subcomplex C :=
  Subcomplex.mk' C (D ∪ ⋃ E ∈ S, (E : Set X)) (fun n => {j | ∃ E ∈ S, j ∈ E.I n})
    (by
      rintro n ⟨j, E, hE, hj⟩
      exact (E.closedCell_subset_of_mem hj).trans
        ((subset_biUnion_of_mem (u := fun E : Subcomplex C => (E : Set X)) hE).trans
          subset_union_right))
    (by
      refine subset_antisymm (union_subset subset_union_left (iUnion₂_subset ?_))
        (union_subset subset_union_left (iUnion₂_subset fun E hE x hx => ?_))
      · rintro n ⟨j, E, hE, hj⟩ x hx
        exact Or.inr (mem_iUnion₂.2 ⟨E, hE, E.closedCell_subset_of_mem hj
          (openCell_subset_closedCell n j hx)⟩)
      · obtain hD | ⟨m, i, hi, hx⟩ := E.mem_iff_mem_base_or_exists_mem_openCell.1 hx
        · exact Or.inl hD
        · exact Or.inr (mem_iUnion₂.2 ⟨m, ⟨i, E, hE, hi⟩, hx⟩))

/-- The underlying set of a union of subcomplexes. -/
theorem coe_unionSubcomplex (S : Set (Subcomplex C)) :
    (unionSubcomplex S : Set X) = D ∪ ⋃ E ∈ S, (E : Set X) := rfl

/-- The cells of a union of subcomplexes. -/
theorem mem_unionSubcomplex_I (S : Set (Subcomplex C)) {n : ℕ} {j : cell C n} :
    j ∈ (unionSubcomplex S).I n ↔ ∃ E ∈ S, j ∈ E.I n := Iff.rfl

/-- Each member of a family of subcomplexes lies in the union. -/
theorem le_unionSubcomplex {S : Set (Subcomplex C)} {E : Subcomplex C} (hE : E ∈ S) :
    E ≤ unionSubcomplex S := fun _ hx => Or.inr (mem_iUnion₂.2 ⟨E, hE, hx⟩)

/-! ### Finite subcomplexes -/

/-- The set of all cells of a subcomplex. -/
def subcomplexCells (E : Subcomplex C) : Set (Σ n, cell C n) := {a | a.2 ∈ E.I a.1}

omit [T2Space X] in
/-- Membership in the set of all cells of a subcomplex. -/
theorem mem_subcomplexCells {E : Subcomplex C} {a : Σ n, cell C n} :
    a ∈ subcomplexCells E ↔ a.2 ∈ E.I a.1 := Iff.rfl

/-- A subcomplex with finitely many cells is a finite (relative) CW complex, and conversely. -/
theorem finite_subcomplexCells_iff (E : Subcomplex C) :
    (subcomplexCells E).Finite ↔ RelCWComplex.Finite (E : Set X) := by
  rw [RelCWComplex.finite_iff_finite_cells, ← Set.finite_coe_iff]
  exact Equiv.finite_iff
    { toFun := fun a => ⟨a.1.1, a.1.2, a.2⟩
      invFun := fun a => ⟨⟨a.1, a.2.1⟩, a.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [T2Space X] in
private theorem exists_finite_of_finite {A : Set (Σ n, cell C n)} (hA : A.Finite)
    (h : ∀ a ∈ A, ∃ E : Subcomplex C, (subcomplexCells E).Finite ∧ a ∈ subcomplexCells E) :
    ∃ E : Subcomplex C, (subcomplexCells E).Finite ∧ A ⊆ subcomplexCells E := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨⊥, Set.finite_empty.subset fun a ha => ha, empty_subset _⟩
  | @insert a A _ _ ih =>
    obtain ⟨E, hE, hAE⟩ := ih fun b hb => h b (mem_insert_of_mem _ hb)
    obtain ⟨F, hF, haF⟩ := h a (mem_insert _ _)
    exact ⟨F ⊔ E, (hF.union hE).subset fun b hb => hb,
      insert_subset (Or.inl haF) fun b hb => Or.inr (hAE hb)⟩

/-- Every cell of a (relative) CW complex lies in a subcomplex with finitely many cells. -/
theorem exists_finite_subcomplex_of_cell {n : ℕ} (j : cell C n) :
    ∃ E : Subcomplex C, (subcomplexCells E).Finite ∧ j ∈ E.I n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨I, hI⟩ := cellFrontier_subset_finite_openCell (C := C) n j
    have hfin : {a : Σ m, cell C m | a.1 < n ∧ a.2 ∈ I a.1}.Finite := by
      refine (((Finset.range n).sigma I).finite_toSet).subset fun a ha => ?_
      simpa using ha
    obtain ⟨E, hE, hIE⟩ := exists_finite_of_finite hfin fun a ha => ih a.1 ha.1 a.2
    have hf : cellFrontier n j ⊆ E := hI.trans (union_subset E.base_subset
      (iUnion₂_subset fun m hm => iUnion₂_subset fun i hi =>
        (openCell_subset_closedCell m i).trans
          (E.closedCell_subset_of_mem (hIE (a := ⟨m, i⟩) ⟨hm, hi⟩))))
    exact ⟨attachCell E j hf, (hE.union (Set.finite_singleton ⟨n, j⟩)).subset fun a ha => ha,
      self_mem_attachCell_I E j hf⟩

/-- **Compact subsets of a CW complex.** Every compact subset of a (relative) CW complex lies in a
subcomplex with finitely many cells. -/
theorem exists_finite_subcomplex_of_isCompact {K : Set X} (hK : IsCompact K) (hKC : K ⊆ C) :
    ∃ E : Subcomplex C, RelCWComplex.Finite (E : Set X) ∧ K ⊆ E := by
  obtain ⟨E, hE, hA⟩ := exists_finite_of_finite
    (TauCeti.finite_setOf_nonempty_inter_openCell_of_isCompact (C := C) (D := D) hK)
    fun a _ => exists_finite_subcomplex_of_cell a.2
  refine ⟨E, (finite_subcomplexCells_iff E).1 hE, fun x hx => ?_⟩
  have hxC := hKC hx
  rw [← union_iUnion_openCell_eq_complex (C := C) (D := D)] at hxC
  obtain hD | hxC := hxC
  · exact E.base_subset hD
  · obtain ⟨n, j, hj⟩ := mem_iUnion₂.1 hxC
    exact E.closedCell_subset_of_mem (hA (a := ⟨n, j⟩) ⟨x, hx, hj⟩)
      (openCell_subset_closedCell n j hj)

end TopComb

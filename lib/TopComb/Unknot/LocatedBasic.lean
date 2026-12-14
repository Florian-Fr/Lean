module

public import TopComb.Unknot.Cells

@[expose] public section

/-!
# Located collapses

The collapse lemmas conclude `Collapses X Y` and forget where the elementary steps lie. For the
intrinsic expansion invariance (`SublevelStep.lean`) each step must lie in a region where a chart is
affine. This file records collapses together with a predicate on each step's cell and kept part.

* `ElemCollapseIn D X Y`: `X = Y ∪ C` for a collapse cell `C` with kept part `K = C ∩ Y`, and
  `D C K`.
* `CollapsesIn D`: finite sequences of such steps. `CollapsesIn.collapses` forgets `D`;
  `CollapsesIn.mono` weakens it.
* `collapsesIn_iUnion_cells`: `collapses_iUnion_cells` (removing cells in order of
  decreasing dimension), keeping track of the cells.
-/

noncomputable section

open Set

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An elementary collapse `X ↘ Y` along a collapse cell `(C, K)` satisfying `D C K`. -/
def ElemCollapseIn (D : Set E → Set E → Prop) (X Y : Set E) : Prop :=
  ∃ C K : Set E, IsCollapseCell C K ∧ IsClosed Y ∧ C ∩ Y = K ∧ X = Y ∪ C ∧ D C K

/-- A collapse by steps along cells satisfying `D`. -/
def CollapsesIn (D : Set E → Set E → Prop) : Set E → Set E → Prop :=
  Relation.ReflTransGen (ElemCollapseIn D)

theorem ElemCollapseIn.elemCollapse {D : Set E → Set E → Prop} {X Y : Set E}
    (h : ElemCollapseIn D X Y) : ElemCollapse X Y := by
  obtain ⟨C, K, hC, hY, hCY, rfl, -⟩ := h
  exact hC.elemCollapse Y hY hCY

theorem CollapsesIn.collapses {D : Set E → Set E → Prop} {X Y : Set E}
    (h : CollapsesIn D X Y) : Collapses X Y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact ih.tail hst.elemCollapse

theorem CollapsesIn.refl (D : Set E → Set E → Prop) (X : Set E) : CollapsesIn D X X :=
  Relation.ReflTransGen.refl

theorem CollapsesIn.trans {D : Set E → Set E → Prop} {X Y Z : Set E} (h₁ : CollapsesIn D X Y)
    (h₂ : CollapsesIn D Y Z) : CollapsesIn D X Z :=
  Relation.ReflTransGen.trans h₁ h₂

theorem ElemCollapseIn.collapsesIn {D : Set E → Set E → Prop} {X Y : Set E}
    (h : ElemCollapseIn D X Y) : CollapsesIn D X Y :=
  Relation.ReflTransGen.single h

theorem CollapsesIn.mono {D D' : Set E → Set E → Prop} (hDD : ∀ C K, D C K → D' C K)
    {X Y : Set E} (h : CollapsesIn D X Y) : CollapsesIn D' X Y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨C, K, hC, hY, hCY, hX, hD⟩ := hst
    exact ih.tail ⟨C, K, hC, hY, hCY, hX, hDD C K hD⟩

/-- **Removing cells in order of decreasing dimension, located** (`collapses_iUnion_cells`
keeping track of the cells). -/
theorem collapsesIn_iUnion_cells {D : Set E → Set E → Prop} {ι : Type*} [Finite ι]
    (C K : ι → Set E) (dim : ι → ℕ) (hC : ∀ i, IsCollapseCell (C i) (K i))
    (hD : ∀ i, D (C i) (K i)) {Y : Set E} (hY : IsClosed Y)
    (h1 : ∀ i, K i ⊆ Y ∪ ⋃ (j) (_ : dim j < dim i), C j)
    (h2 : ∀ i j, j ≠ i → dim j ≤ dim i → (C i \ K i) ∩ C j = ∅)
    (h3 : ∀ i, (C i \ K i) ∩ Y = ∅) :
    CollapsesIn D (Y ∪ ⋃ i, C i) Y :=
  L20Contact.chain_iUnion_cells (ElemCollapseIn D) C K dim
    (fun i => ⟨(hC i).isClosed, (hC i).subset,
      fun _ hY hCY => ⟨C i, K i, hC i, hY, hCY, rfl, hD i⟩⟩) hY h1 h2 h3

end TopComb

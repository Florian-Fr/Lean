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
    CollapsesIn D (Y ∪ ⋃ i, C i) Y := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ n (T : Finset ι), T.card = n → (∀ i ∈ T, ∀ j, dim j < dim i → j ∈ T) →
      CollapsesIn D (Y ∪ ⋃ i ∈ T, C i) Y by
    have := H _ Finset.univ rfl fun _ _ j _ => Finset.mem_univ j
    simpa using this
  intro n
  induction n with
  | zero =>
    intro T hT _
    rw [Finset.card_eq_zero.1 hT]
    simpa using CollapsesIn.refl D Y
  | succ n ih =>
    intro T hT hdown
    have hne : T.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i, hiT, hmax⟩ := T.exists_max_image dim hne
    set T' := T.erase i with hT'
    have hT'card : T'.card = n := by rw [Finset.card_erase_of_mem hiT]; omega
    have hdown' : ∀ i' ∈ T', ∀ j, dim j < dim i' → j ∈ T' := by
      intro i' hi' j hj
      refine Finset.mem_erase.2 ⟨fun hji => ?_, hdown i' (Finset.mem_of_mem_erase hi') j hj⟩
      subst hji
      exact absurd (hmax i' (Finset.mem_of_mem_erase hi')) (not_le.2 hj)
    set Y' := Y ∪ ⋃ j ∈ T', C j with hY'
    have hY'c : IsClosed Y' :=
      hY.union (isClosed_biUnion_finset fun j _ => (hC j).isClosed)
    have hsplit : Y ∪ ⋃ j ∈ T, C j = Y' ∪ C i := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact Or.inl (Or.inl hx)
        · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
          by_cases hji : j = i
          · subst hji
            exact Or.inr hxj
          · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨hji, hj⟩, hxj⟩))
      · rintro ((hx | hx) | hx)
        · exact Or.inl hx
        · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
          exact Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_of_mem_erase hj, hxj⟩)
        · exact Or.inr (mem_iUnion₂.2 ⟨i, hiT, hx⟩)
    have hCY' : C i ∩ Y' = K i := by
      apply Subset.antisymm
      · intro x ⟨hxC, hxY'⟩
        by_contra hxK
        rcases hxY' with hxY | hx
        · exact (h3 i).subset ⟨⟨hxC, hxK⟩, hxY⟩
        · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          exact (h2 i j hji (hmax j (Finset.mem_of_mem_erase hj))).subset
            ⟨⟨hxC, hxK⟩, hxj⟩
      · intro x hxK
        refine ⟨(hC i).subset hxK, ?_⟩
        rcases h1 i hxK with hxY | hx
        · exact Or.inl hxY
        · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
          refine Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨?_, hdown i hiT j hj⟩, hxj⟩)
          rintro rfl
          exact lt_irrefl _ hj
    rw [hsplit]
    exact (ElemCollapseIn.collapsesIn ⟨C i, K i, hC i, hY'c, hCY', rfl, hD i⟩).trans
      (ih T' hT'card hdown')

end TopComb

module

public import TopComb.Unknot.Collapse

@[expose] public section

/-!
# Removing finitely many cells in order of decreasing dimension

The combinatorial core of Zeeman's "collapse prismwise from the top, in order of decreasing
dimension of the prisms" (*Seminar on combinatorial topology*, Ch. IV, proof of Lemma 20).

A **collapse cell** is a closed set `C` with a kept part `K ⊆ C` such that `Y ∪ C ↘ Y` is an
elementary collapse whenever `Y` is closed and `C ∩ Y = K`. Images of admissible model prisms
are collapse cells (`isCollapseCell_image_prism`).

`collapses_iUnion_cells`: let `Cᵢ` (`i` in a finite type) be collapse cells with kept parts
`Kᵢ` and "dimensions" `dim i`, and let `Y` be closed. Suppose:
* (h1) each kept part lies in `Y` together with the cells of smaller dimension;
* (h2) the free part `Cᵢ \ Kᵢ` misses every other cell of dimension `≤ dim i`;
* (h3) the free part misses `Y`.

Then `Y ∪ ⋃ᵢ Cᵢ ↘ Y`. The proof removes a cell of maximal dimension and inducts; it is done once,
for any step relation `R` (`L20Contact.IsCellR`, `L20Contact.chain_iUnion_cells`), and used for
elementary collapses here, for located collapses (`collapsesIn_iUnion_cells`) and for the
annotated steps of Lemma 20 (`Lemma20Contact.lean`).
-/

noncomputable section

open Set

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `C` is a **collapse cell** with kept part `K`: `C` is closed, `K ⊆ C`, and `Y ∪ C ↘ Y` is an
elementary collapse for every closed `Y` meeting `C` exactly in `K`. -/
structure IsCollapseCell (C K : Set E) : Prop where
  isClosed : IsClosed C
  subset : K ⊆ C
  elemCollapse : ∀ Y : Set E, IsClosed Y → C ∩ Y = K → ElemCollapse (Y ∪ C) Y

/-- Images of admissible model prisms under affine maps injective on them are collapse cells. -/
theorem isCollapseCell_image_prism [FiniteDimensional ℝ E] {k : ℕ}
    (φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E) {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ}
    (had : PrismAdmissible a b) (hinj : InjOn φ (prism a b)) :
    IsCollapseCell (φ '' prism a b) (φ '' prismKept a b) where
  isClosed := ((isCompact_prism a b).image φ.continuous_of_finiteDimensional).isClosed
  subset := image_mono (prismKept_subset_prism a b)
  elemCollapse _ hY hCY := ⟨k, φ, a, b, had, hinj, hY, rfl, hCY⟩

/-! ### Cells for any step relation -/

namespace L20Contact

section Cells

/-- A **collapse cell for a step relation `R`**: like `IsCollapseCell`, with the elementary
collapse replaced by an `R`-step. -/
structure IsCellR (R : Set E → Set E → Prop) (C K : Set E) : Prop where
  isClosed : IsClosed C
  subset : K ⊆ C
  step : ∀ Y : Set E, IsClosed Y → C ∩ Y = K → R (Y ∪ C) Y

omit [NormedSpace ℝ E] in
/-- **Removing cells in order of decreasing dimension**, for any step relation
(`collapses_iUnion_cells`, annotated). -/
theorem chain_iUnion_cells (R : Set E → Set E → Prop) {ι : Type*} [Finite ι] (C K : ι → Set E)
    (dim : ι → ℕ) (hC : ∀ i, IsCellR R (C i) (K i)) {Y : Set E} (hY : IsClosed Y)
    (h1 : ∀ i, K i ⊆ Y ∪ ⋃ (j) (_ : dim j < dim i), C j)
    (h2 : ∀ i j, j ≠ i → dim j ≤ dim i → (C i \ K i) ∩ C j = ∅)
    (h3 : ∀ i, (C i \ K i) ∩ Y = ∅) :
    Relation.ReflTransGen R (Y ∪ ⋃ i, C i) Y := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ n (T : Finset ι), T.card = n → (∀ i ∈ T, ∀ j, dim j < dim i → j ∈ T) →
      Relation.ReflTransGen R (Y ∪ ⋃ i ∈ T, C i) Y by
    have := H _ Finset.univ rfl fun _ _ j _ => Finset.mem_univ j
    simpa using this
  intro n
  induction n with
  | zero =>
    intro T hT _
    rw [Finset.card_eq_zero.1 hT]
    simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen R Y Y)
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
      apply Set.Subset.antisymm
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
    exact Relation.ReflTransGen.head ((hC i).step Y' hY'c hCY') (ih T' hT'card hdown')

end Cells

end L20Contact

/-- **Removing cells in order of decreasing dimension** (`L20Contact.chain_iUnion_cells` for
elementary collapses). -/
theorem collapses_iUnion_cells {ι : Type*} [Finite ι] (C K : ι → Set E) (dim : ι → ℕ)
    (hC : ∀ i, IsCollapseCell (C i) (K i)) {Y : Set E} (hY : IsClosed Y)
    (h1 : ∀ i, K i ⊆ Y ∪ ⋃ (j) (_ : dim j < dim i), C j)
    (h2 : ∀ i j, j ≠ i → dim j ≤ dim i → (C i \ K i) ∩ C j = ∅)
    (h3 : ∀ i, (C i \ K i) ∩ Y = ∅) :
    Collapses (Y ∪ ⋃ i, C i) Y :=
  L20Contact.chain_iUnion_cells ElemCollapse C K dim
    (fun i => ⟨(hC i).isClosed, (hC i).subset, (hC i).elemCollapse⟩) hY h1 h2 h3

end TopComb

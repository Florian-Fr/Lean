module

public import TopComb.Shelling.FacetDecomposability

/-!
# Vertex decomposable complexes can be completed without additional vertices

A theorem of M. Coleman, A. Dochtermann, N. Geist and S. Oh: the family of the facets of a pure
vertex decomposable complex on a finite set `U`, with `n` elements each, can be extended to the
family of all subsets of `U` with `n` elements by adding one set at a time such that every complex
that occurs is vertex decomposable. The elements of `U` need not be vertices of the complex.

* `TopComb.extends_powersetCard_of_subset`: the skeleton of a simplex is extended to the skeleton of
  a larger simplex.
* `TopComb.FacetDecomposable.extends_powersetCard_of_vertexDecomposable`: **the completion theorem
  for vertex decomposable complexes** (Theorem 2.9 and Corollary 2.11 of arXiv:2011.12225, Theorem
  3.5 of arXiv:2609.32721). The translation to simplicial complexes is in
  `TopComb.Shelling.DecomposableCompletion`.

## References

* M. Coleman, A. Dochtermann, N. Geist, S. Oh, *Completing and extending shellings of vertex
  decomposable complexes*, SIAM J. Discrete Math. 36 (2022), arXiv:2011.12225, Section 2.
-/

@[expose] public section

open Finset

namespace TopComb

variable {V : Type*} [DecidableEq V] {𝓕 : Finset (Finset V)} {U W : Finset V} {n k : ℕ}

/-- The subsets of `U ∪ {x}` with `n + 1` elements that contain `x`, and those that do not. -/
theorem powersetCard_insert_eq {x : V} (hx : x ∉ U) :
    (insert x U).powersetCard (n + 1) =
      U.powersetCard (n + 1) ∪ (U.powersetCard n).image (· ∪ {x}) := by
  rw [powersetCard_succ_insert hx]
  congr 1
  exact image_congr fun s _ => by rw [union_comm]; rfl

/-- The skeleton of a simplex can be extended to the skeleton of a larger simplex. -/
theorem extends_powersetCard_of_subset (hWU : W ⊆ U) (hn : n ≤ #W) :
    FacetExtends (FacetDecomposable k n) (W.powersetCard n) (U.powersetCard n) := by
  rcases n with _ | n
  · rw [powersetCard_zero, powersetCard_zero]
    exact .refl _ _
  obtain ⟨R, hR⟩ : ∃ R, R = U \ W := ⟨_, rfl⟩
  have hU : U = W ∪ R := by rw [hR, union_sdiff_of_subset hWU]
  have hdisj : Disjoint W R := hR ▸ disjoint_sdiff
  rw [hU]
  clear hU hR hWU
  induction R using Finset.induction_on with
  | empty =>
    rw [union_empty]
    exact .refl _ _
  | insert y R hy ih =>
    have hyW : y ∉ W ∪ R := by
      rw [mem_union, not_or]
      exact ⟨disjoint_right.1 hdisj (mem_insert_self _ _), hy⟩
    refine (ih (hdisj.mono_right (subset_insert _ _))).trans ?_
    have hle : n + 1 ≤ #(W ∪ R) := hn.trans (card_le_card subset_union_left)
    rw [union_insert, powersetCard_insert_eq hyW]
    refine (facetDecomposable_powersetCard hle).extends_glue (singleton_nonempty y) (by simp)
      (by simp) (facetDecomposable_powersetCard (by omega)) ?_ ?_ ?_
    · exact fun H hH h => hyW ((mem_powersetCard.1 hH).1 (singleton_subset_iff.1 h))
    · exact fun G hG => disjoint_singleton_right.2 fun h => hyW ((mem_powersetCard.1 hG).1 h)
    · intro G hG f hf
      obtain ⟨h1, h2⟩ := mem_powersetCard.1 hG
      obtain ⟨H, h3, h4, h5⟩ := exists_subsuperset_card_eq h1 (n := n + 1) (by omega) hle
      refine ⟨H, mem_powersetCard.2 ⟨h4, h5⟩, ?_⟩
      rw [mem_singleton.1 hf, erase_singleton, union_empty]
      exact h3

/-- **Completion of vertex decomposable complexes** (Theorem 2.9 and Corollary 2.11 of
arXiv:2011.12225, Theorem 3.5 of arXiv:2609.32721). Let `𝓕` be the family of the facets of a vertex
decomposable complex with `n` elements in each facet, all contained in the finite set `U`. Then `𝓕`
can be extended to the family of all subsets of `U` with `n` elements by adding one set at a time
through vertex decomposable families. -/
theorem FacetDecomposable.extends_powersetCard_of_vertexDecomposable
    (h : FacetDecomposable 0 n 𝓕) (hU : ∀ H ∈ 𝓕, H ⊆ U) :
    FacetExtends (FacetDecomposable 0 n) 𝓕 (U.powersetCard n) := by
  induction h generalizing U with
  | single s =>
    rw [← powersetCard_self s]
    exact extends_powersetCard_of_subset (hU s (mem_singleton_self s)) le_rfl
  | @glue n m D L F hF hFk hmn hD hL hFD hFL hbd ih₁ ih₂ =>
    obtain ⟨v, rfl⟩ := card_eq_one.1 (le_antisymm hFk hF.card_pos)
    obtain rfl : n = m + 1 := by simpa using hmn.symm
    have hvU : v ∈ U := by
      obtain ⟨G, hG⟩ := hL.nonempty
      exact hU _ (mem_union_right _ (mem_image_of_mem (· ∪ {v}) hG))
        (mem_union_right _ (mem_singleton_self v))
    have hDU : ∀ H ∈ D, H ⊆ U.erase v := fun H hH =>
      subset_erase.2 ⟨hU H (mem_union_left _ hH), fun h => hFD H hH (singleton_subset_iff.2 h)⟩
    have hLU : ∀ G ∈ L, G ⊆ U.erase v := fun G hG =>
      subset_erase.2 ⟨subset_union_left.trans
        (hU _ (mem_union_right _ (mem_image_of_mem (· ∪ {v}) hG))),
        disjoint_singleton_right.1 (hFL G hG)⟩
    have hle : m + 1 ≤ #(U.erase v) := by
      obtain ⟨H, hH⟩ := hD.nonempty
      exact hD.card_eq H hH ▸ card_le_card (hDU H hH)
    have hFD' : ∀ H ∈ (U.erase v).powersetCard (m + 1), ¬ {v} ⊆ H := fun H hH h =>
      notMem_erase v U ((mem_powersetCard.1 hH).1 (singleton_subset_iff.1 h))
    have h1 := FacetDecomposable.extends_deletion hF hFk hmn (ih₁ hDU) hL hFD' hFL hbd
    refine h1.trans ?_
    have h2 : U.powersetCard (m + 1) =
        (U.erase v).powersetCard (m + 1) ∪ ((U.erase v).powersetCard m).image (· ∪ {v}) := by
      rw [← powersetCard_insert_eq (notMem_erase v U), insert_erase hvU]
    rw [h2]
    refine FacetDecomposable.extends_link hF hFk hmn (facetDecomposable_powersetCard hle)
      (ih₂ hLU) hFD' ?_ ?_
    · exact fun G hG => disjoint_singleton_right.2 fun h =>
        notMem_erase v U ((mem_powersetCard.1 hG).1 h)
    · intro G hG f hf
      obtain ⟨h1, h2⟩ := mem_powersetCard.1 hG
      obtain ⟨H, h3, h4, h5⟩ := exists_subsuperset_card_eq h1 (n := m + 1) (by omega) hle
      refine ⟨H, mem_powersetCard.2 ⟨h4, h5⟩, ?_⟩
      rw [mem_singleton.1 hf, erase_singleton, union_empty]
      exact h3

end TopComb

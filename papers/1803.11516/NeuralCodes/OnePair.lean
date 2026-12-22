module

public import NeuralCodes.CellStep

/-!
# Adding one free pair

A simplex and one missing facet form an elementary expansion if all the
other facets are already present. A bound on the number of vertices of the
new simplex preserves the dimension bound on the complex.
-/

@[expose] public section

namespace NeuralCodes.Cells

open PreAbstractSimplicialComplex Finset

/-- Add the specified free pair and retain exactly the old faces outside it. -/
theorem expansion (K : Cx) (h : Small K) (lower upper : Finset ℕ) (extra : ℕ)
    (he : upper = insert extra lower) (hx : extra ∉ lower)
    (hn : lower.Nonempty) (hm : lower ∉ K) (hc : upper.card ≤ 4)
    (hf : ∀ v ∈ lower, upper.erase v ∈ K) :
    ∃ Y : Cx, Small Y ∧ Y.CollapsesTo K ∧
      ∀ m, m ∈ Y ↔ m ∈ K ∨ m = lower ∨ m = upper := by
  subst upper
  let Y := K ⊔ simplex (insert extra lower)
  have hs : lower ⊂ insert extra lower := ssubset_insert hx
  have hy (m : Finset ℕ) : m ∈ Y ↔ m ∈ K ∨ m = lower ∨ m = insert extra lower := by
    change m ∈ K ∨ m ∈ simplex _ ↔ _
    rw [mem_simplex]
    constructor
    · rintro (hk | ⟨hmn, hsub⟩)
      · exact .inl hk
      by_cases hl : lower ⊆ m
      · right
        by_cases he : extra ∈ m
        · exact .inr (hsub.antisymm (insert_subset he hl))
        · have hml : m ⊆ lower := by
            intro v hv
            exact (mem_insert.mp (hsub hv)).resolve_left (fun e => he (e ▸ hv))
          exact .inl (hml.antisymm hl)
      · obtain ⟨v, hv, hn⟩ := not_subset.mp hl
        exact .inl ((K.isRelLowerSet_faces (hf v hv)).2 (subset_erase.mpr ⟨hsub, hn⟩) hmn)
    · rintro (hk | rfl | rfl)
      · exact .inl hk
      · exact .inr ⟨hn, hs.subset⟩
      · exact .inr ⟨insert_nonempty _ _, Subset.rfl⟩
  have hnK (m : Finset ℕ) (hk : m ∈ K) : ¬ lower ⊆ m :=
    fun hl => hm ((K.isRelLowerSet_faces hk).2 hl hn)
  refine ⟨Y, ⟨?_, ?_⟩, ?_, hy⟩
  · exact (h.1.union ((Set.finite_singleton (insert extra lower)).insert lower)).subset
      fun m hm => (hy m).mp hm
  · intro m hm
    rcases (hy m).mp hm with hk | rfl | rfl
    · exact h.2 m hk
    · exact (card_le_card hs.subset).trans hc
    · exact hc
  · have hp : Y.IsFreePair lower (insert extra lower) := by
      refine ⟨(hy _).mpr (.inr (.inl rfl)), (hy _).mpr (.inr (.inr rfl)), hs, ?_⟩
      intro m hm hl
      exact ((hy m).mp hm).resolve_left (fun hk => hnK m hk hl)
    refine CollapsesTo.single (ElementaryCollapsesTo.of_isFreePair hp ?_)
    refine SetLike.ext fun m => ?_
    rw [mem_deletion, hy]
    constructor
    · intro hk
      exact ⟨.inl hk, hnK m hk⟩
    · rintro ⟨hk | rfl | rfl, hl⟩
      · exact hk
      · exact (hl Subset.rfl).elim
      · exact (hl hs.subset).elim

variable {K : Cx} {a b c d : ℕ}

/-- Add a vertex by an edge to an existing vertex. -/
theorem expand_vertex (h : Small K) (hm : ({a} : Finset ℕ) ∉ K) (hb : ({b} : Finset ℕ) ∈ K) :
    ∃ Y : Cx, Small Y ∧ Y.CollapsesTo K ∧
      ∀ m, m ∈ Y ↔ m ∈ K ∨ m = {a} ∨ m = {b, a} := by
  have e : b ≠ a := fun e => hm (e ▸ hb)
  refine expansion K h _ _ b rfl (by simp [e]) (by simp) hm (card_le_two.trans (by decide)) ?_
  simp [erase_insert_of_ne e, hb]

private theorem deleted_face {s : Finset ℕ} (h : d ≠ a) (hK : insert d s ∈ K) :
    (insert d (insert a s)).erase a ∈ K := by
  rw [erase_insert_of_ne h]
  exact (K.isRelLowerSet_faces hK).2 (insert_subset_insert d (erase_insert_subset a s))
    (insert_nonempty _ _)

/-- Complete a triangle along two of its edges. -/
theorem expand_edge (h : Small K) (hm : ({a, b} : Finset ℕ) ∉ K)
    (ha : ({c, a} : Finset ℕ) ∈ K) (hb : ({c, b} : Finset ℕ) ∈ K) :
    ∃ Y : Cx, Small Y ∧ Y.CollapsesTo K ∧
      ∀ m, m ∈ Y ↔ m ∈ K ∨ m = {a, b} ∨ m = {c, a, b} := by
  have ea : c ≠ a := fun e => hm (e ▸ hb)
  have eb : c ≠ b := by rintro rfl; exact hm (by rwa [pair_comm])
  refine expansion K h _ _ c rfl (by simp [ea, eb]) (by simp) hm
    (card_le_three.trans (by decide)) ?_
  intro v hv
  rcases mem_insert.mp hv with rfl | hv
  · exact deleted_face ea hb
  · rw [mem_singleton.mp hv, pair_comm a b]
    exact deleted_face eb ha

/-- Complete a tetrahedron along three of its triangles. -/
theorem expand_triangle (h : Small K) (hm : ({a, b, c} : Finset ℕ) ∉ K)
    (hab : ({d, a, b} : Finset ℕ) ∈ K) (hac : ({d, a, c} : Finset ℕ) ∈ K)
    (hbc : ({d, b, c} : Finset ℕ) ∈ K) :
    ∃ Y : Cx, Small Y ∧ Y.CollapsesTo K ∧
      ∀ m, m ∈ Y ↔ m ∈ K ∨ m = {a, b, c} ∨ m = {d, a, b, c} := by
  have ea : d ≠ a := fun e => hm (e ▸ hbc)
  have eb : d ≠ b := by rintro rfl; exact hm (by rwa [insert_comm])
  have ec : d ≠ c := by rintro rfl; exact hm (by rwa [pair_comm b d, insert_comm a d])
  refine expansion K h _ _ d rfl (by simp [ea, eb, ec]) (by simp) hm card_le_four ?_
  intro v hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact deleted_face ea hbc
  · rw [insert_comm a]
    exact deleted_face eb hac
  · rw [pair_comm b, insert_comm a]
    exact deleted_face ec hab

end NeuralCodes.Cells

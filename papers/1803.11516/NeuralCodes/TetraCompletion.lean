module

public import NeuralCodes.CellCompletion
public import NeuralCodes.CellStep
public import NeuralCodes.CellHurewicz
public import NeuralCodes.TetraChains

/-!
# Completing a complex by tetrahedra

List the faces before and after attaching tetrahedra along a basis of second
homology. All proper faces of the added tetrahedra are already present, so
the two lists generate complexes with the same two-skeleton.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.SetChain

private theorem finite_rows (K : Cx) (hk : K.faces.Finite) :
    ∃ l : Rows, listComplex l = K ∧ ∀ s, s ∈ wordSet l ↔ s ∈ K := by
  let l := hk.toFinset.toList.map Finset.toList
  have hl (s : Finset ℕ) : s ∈ wordSet l ↔ s ∈ K := by
    change s ∈ wordSet l ↔ s ∈ K.faces
    simp [wordSet, l]
  refine ⟨l, SetLike.ext fun s => ?_, hl⟩
  rw [listComplex, mem_downClosure]
  constructor
  · rintro ⟨hn, t, ht, hs⟩
    exact (K.isRelLowerSet_faces ((hl t).mp ht)).2 hs hn
  · intro hs
    exact ⟨(K.isRelLowerSet_faces hs).1, s, (hl s).mpr hs, Finset.Subset.rfl⟩

/-- Attaching the specified tetrahedra after an expansion gives a completion. -/
theorem tetra_completion {x : Rows} (Y : Cx) (hy : Small Y) (hc : Y.CollapsesTo (listComplex x))
    (T : Set (Finset ℕ)) (hf : T.Finite) (ht : ∀ t ∈ T, t.card = 4)
    (hp : ∀ t ∈ T, ∀ s ⊂ t, s ∈ aug Y) (hb : BoundaryBasis (aug Y) T)
    (hz : ∀ j, 1 ≤ j → j ≠ 2 → HZero ℤ (augmented x) j) : Completion x := by
  let Z : Cx := {
    faces := Y.faces ∪ T
    isRelLowerSet_faces := by
      rintro t (h | h)
      · obtain ⟨hn, hd⟩ := Y.isRelLowerSet_faces h
        exact ⟨hn, fun s hs hsn => Or.inl (hd hs hsn)⟩
      · refine ⟨Finset.card_pos.mp (by rw [ht t h]; decide), ?_⟩
        intro s hs hsn
        by_cases he : s = t
        · exact Or.inr (he.symm ▸ h)
        exact Or.inl ((hp t h s (Finset.ssubset_iff_subset_ne.mpr ⟨hs, he⟩)).resolve_left
          hsn.ne_empty) }
  obtain ⟨y, ey, _⟩ := finite_rows Y hy.1
  obtain ⟨z, ez, hm⟩ := finite_rows Z (hy.1.union hf)
  have ea : augmented z = aug Y ∪ T := by
    rw [augmented, ez]
    ext s
    exact or_assoc.symm
  refine ⟨y, z, ey.symm ▸ hc, ?_, ?_, ?_⟩
  · intro s hs
    rw [ey, ez]
    change s ∈ Y ↔ s ∈ Y ∨ s ∈ T
    exact (or_iff_left (fun h => by have := ht s h; omega)).symm
  · intro s hs
    rcases (hm s).mp hs with h | h
    · exact hy.2 s h
    · exact (ht s h).le
  · rw [ea]
    apply attach_hZero ht hb
    intro j hj hj'
    exact (hZero_equiv (nonempty_homotopyEquiv_of_collapsesTo hc).some j hj).mp (hz j hj hj')

end NeuralCodes.Cells

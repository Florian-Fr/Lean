module

public import TopComb.ColoredTverberg.Cells

@[expose] public section

/-!
# Inserting and deleting the missing vertex

The boundary incidences of top BMZ cells are in bijection with the possible rainbow insertions
into codimension-one cells. The missing vertex is recorded explicitly, avoiding any dependence
on a chosen enumeration of cells.
-/

noncomputable section

open Finset

namespace TopComb

variable {r N d : ℕ}

theorem mem_insertAt {α : Type*} [DecidableEq α] {μ : Fin r → Finset α}
    {j i : Fin r} {u v : α} :
    v ∈ insertAt μ j u i ↔ v ∈ μ i ∨ (i = j ∧ v = u) := by
  by_cases hij : i = j
  · subst hij
    simp [or_comm]
  · simp [insertAt_of_ne μ u hij, hij]

theorem cellVerts_delFacet {μ : Fin r → Finset (Fin (N + 1))}
    (hdisj : ∀ i j, i ≠ j → Disjoint (μ i) (μ j))
    {j : Fin r} {u : Fin (N + 1)} (hu : u ∈ μ j) :
    cellVerts (delFacet μ j u) = (cellVerts μ).erase u := by
  ext v
  constructor
  · intro hv
    obtain ⟨i, hi⟩ := mem_cellVerts.mp hv
    refine mem_erase.mpr ⟨?_, mem_cellVerts.mpr ⟨i, delFacet_subset μ j i u hi⟩⟩
    intro he
    subst he
    by_cases hij : i = j
    · subst hij
      simp at hi
    · have hi' : v ∈ μ i := (delFacet_of_ne μ v hij) ▸ hi
      exact Finset.disjoint_left.mp (hdisj i j hij) hi' hu
  · intro hv
    obtain ⟨hvu, hv⟩ := mem_erase.mp hv
    obtain ⟨i, hi⟩ := mem_cellVerts.mp hv
    refine mem_cellVerts.mpr ⟨i, ?_⟩
    by_cases hij : i = j
    · subst hij
      simpa using mem_erase.mpr ⟨hvu, hi⟩
    · simpa [delFacet_of_ne μ u hij] using hi

theorem IsPiCell.insertAt {K : Cx N} {μ : Fin r → Finset (Fin (N + 1))}
    (h : IsPiCell K (fun _ => N) μ) {j : Fin r} {u : Fin (N + 1)}
    (hu : u ∉ cellVerts μ) (hf : insert u (μ j) ∈ K.faces) :
    IsPiCell K (fun _ => N) (insertAt μ j u) := by
  apply isPiCell_const_iff.mpr
  constructor
  · intro i
    by_cases hij : i = j
    · subst hij
      simpa using hf
    · simpa [insertAt_of_ne μ u hij] using h.1 i
  · intro i k hik
    apply Finset.disjoint_left.mpr
    intro v hvi hvk
    rcases mem_insertAt.mp hvi with hi | ⟨rfl, rfl⟩
    · rcases mem_insertAt.mp hvk with hk | ⟨rfl, rfl⟩
      · exact Finset.disjoint_left.mp (h.2.1 i k hik) hi hk
      · exact hu (mem_cellVerts.mpr ⟨i, hi⟩)
    · rcases mem_insertAt.mp hvk with hk | ⟨rfl, _⟩
      · exact hu (mem_cellVerts.mpr ⟨k, hk⟩)
      · exact hik rfl

theorem IsBMZTop.delFacet {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (h : IsBMZTop r d μ) {j : Fin r} {u : Fin ((r - 1) * (d + 1) + 1)}
    (hu : u ∈ μ j) (hj : 2 ≤ (μ j).card) : IsBMZCodimOne r d (delFacet μ j u) := by
  refine ⟨h.1.delFacet hj, ?_⟩
  have hd := prodDim_delFacet hu hj
  rw [h.2] at hd
  omega

theorem IsBMZCodimOne.insertAt (hr : 2 ≤ r)
    {τ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (h : IsBMZCodimOne r d τ) {j : Fin r} {u : Fin ((r - 1) * (d + 1) + 1)}
    (hu : cellVerts τ = univ.erase u) (hf : insert u (τ j) ∈ (bmzCx r d).faces) :
    IsBMZTop r d (insertAt τ j u) := by
  apply (isBMZTop_iff (by omega : 1 ≤ r)).mpr
  refine ⟨h.1.insertAt (by simp [hu]) hf, ?_⟩
  rw [cellVerts_insertAt, hu]
  simp

/-- A top cell together with one of its genuine boundary incidences. -/
abbrev BMZFacet (r d : ℕ) :=
  {p : (Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) ×
      Fin r × Fin ((r - 1) * (d + 1) + 1) //
    IsBMZTop r d p.1 ∧ p.2.2 ∈ p.1 p.2.1 ∧ 2 ≤ (p.1 p.2.1).card}

/-- A codimension-one cell, its unique missing vertex, and a permissible receiving row. -/
abbrev BMZCoface (r d : ℕ) :=
  {p : (Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) ×
      Fin r × Fin ((r - 1) * (d + 1) + 1) //
    IsBMZCodimOne r d p.1 ∧ cellVerts p.1 = univ.erase p.2.2 ∧
      insert p.2.2 (p.1 p.2.1) ∈ (bmzCx r d).faces}

instance : Finite (BMZFacet r d) := inferInstance
instance : Finite (BMZCoface r d) := inferInstance

/-- The insertion/deletion reindexing for the cellular boundary sum. -/
def bmzFacetEquiv (hr : 2 ≤ r) : BMZFacet r d ≃ BMZCoface r d where
  toFun p := ⟨(delFacet p.1.1 p.1.2.1 p.1.2.2, p.1.2.1, p.1.2.2), by
    refine ⟨p.2.1.delFacet p.2.2.1 p.2.2.2, ?_, ?_⟩
    · rw [cellVerts_delFacet p.2.1.1.2.1 p.2.2.1,
        ((isBMZTop_iff (by omega : 1 ≤ r)).mp p.2.1).2]
    · dsimp only
      rw [delFacet_self, insert_erase p.2.2.1]
      exact p.2.1.1.1 p.1.2.1⟩
  invFun p := ⟨(insertAt p.1.1 p.1.2.1 p.1.2.2, p.1.2.1, p.1.2.2), by
    refine ⟨p.2.1.insertAt hr p.2.2.1 p.2.2.2, by simp, ?_⟩
    have hu : p.1.2.2 ∉ p.1.1 p.1.2.1 := by
      intro hu
      have hv := mem_cellVerts.mpr ⟨p.1.2.1, hu⟩
      simp [p.2.2.1] at hv
    have hn := p.2.1.1.nonempty p.1.2.1
    dsimp only
    rw [insertAt_self, card_insert_of_notMem hu]
    have := card_pos.mpr hn
    omega⟩
  left_inv p := by
    apply Subtype.ext
    change (insertAt (delFacet p.1.1 p.1.2.1 p.1.2.2) p.1.2.1 p.1.2.2,
      p.1.2.1, p.1.2.2) = p.1
    rw [insertAt_delFacet p.2.2.1]
  right_inv p := by
    have hu : p.1.2.2 ∉ p.1.1 p.1.2.1 := by
      intro hu
      have hv := mem_cellVerts.mpr ⟨p.1.2.1, hu⟩
      simp [p.2.2.1] at hv
    apply Subtype.ext
    change (delFacet (insertAt p.1.1 p.1.2.1 p.1.2.2) p.1.2.1 p.1.2.2,
      p.1.2.1, p.1.2.2) = p.1
    rw [delFacet_insertAt hu]

end TopComb

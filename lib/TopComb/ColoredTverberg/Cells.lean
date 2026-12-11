module

public import TopComb.ColoredTverberg.Rainbow
public import TopComb.PL.Coboundary

@[expose] public section

/-!
# Cells of the full rainbow deleted product

The dimension bound is constant and equals the dimension of the ambient simplex. Thus it
places no restriction on an individual factor. Top-dimensional cells partition the entire
vertex set; codimension-one cells omit exactly one vertex.
-/

noncomputable section

open Finset

namespace TopComb

variable {r N d : ℕ}

/-- The vertices used by a tuple of factors. -/
def cellVerts {α : Type*} [DecidableEq α] (μ : Fin r → Finset α) : Finset α :=
  univ.biUnion μ

@[simp]
theorem mem_cellVerts {α : Type*} [DecidableEq α] {μ : Fin r → Finset α} {v : α} :
    v ∈ cellVerts μ ↔ ∃ i, v ∈ μ i := by
  simp [cellVerts]

theorem cellVerts_tupAct {α : Type*} [DecidableEq α] (π : Equiv.Perm (Fin r))
    (μ : Fin r → Finset α) : cellVerts (tupAct π μ) = cellVerts μ := by
  ext v
  simp only [mem_cellVerts, tupAct_apply]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨π.symm i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨π i, by simpa using hi⟩

/-- A tuple with the full dimension bound is a cell exactly when its factors are disjoint
nonempty faces. -/
theorem isPiCell_const_iff {K : Cx N} {μ : Fin r → Finset (Fin (N + 1))} :
    IsPiCell K (fun _ => N) μ ↔
      (∀ i, μ i ∈ K.faces) ∧ (∀ i j, i ≠ j → Disjoint (μ i) (μ j)) := by
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨hf, hd⟩
    refine ⟨hf, hd, 1, fun i => ?_⟩
    simpa using card_le_univ (μ i)

theorem prodDim_add_r_eq_sum_card {μ : Fin r → Finset (Fin (N + 1))}
    (hne : ∀ i, (μ i).Nonempty) : prodDim μ + r = ∑ i, (μ i).card := by
  calc
    prodDim μ + r = ∑ i, (dims μ i + 1) := by simp [prodDim, sum_add_distrib]
    _ = ∑ i, (μ i).card := by
      apply sum_congr rfl
      intro i _
      exact Nat.sub_add_cancel (card_pos.mpr (hne i))

theorem IsPiCell.card_cellVerts {K : Cx N} {dd : Fin r → ℕ}
    {μ : Fin r → Finset (Fin (N + 1))} (h : IsPiCell K dd μ) :
    (cellVerts μ).card = prodDim μ + r := by
  rw [cellVerts, card_biUnion (fun i _ j _ hij => h.2.1 i j hij)]
  exact (prodDim_add_r_eq_sum_card h.nonempty).symm

/-- A top-dimensional cell of the BMZ deleted product. -/
def IsBMZTop (r d : ℕ) (μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) : Prop :=
  IsCell (bmzCx r d) (fun _ => (r - 1) * (d + 1)) ((r - 1) * d) μ

/-- A cell one dimension below the top. -/
def IsBMZCodimOne (r d : ℕ)
    (μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) : Prop :=
  IsCell (bmzCx r d) (fun _ => (r - 1) * (d + 1)) ((r - 1) * d - 1) μ

/-- A codimension-one cell omitting the distinguished singleton-color vertex. -/
def IsBMZStar (r d : ℕ) (μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) : Prop :=
  IsBMZCodimOne r d μ ∧ Fin.last ((r - 1) * (d + 1)) ∉ cellVerts μ

theorem isBMZTop_iff {r d : ℕ} (hr : 1 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))} :
    IsBMZTop r d μ ↔
      IsPiCell (bmzCx r d) (fun _ => (r - 1) * (d + 1)) μ ∧ cellVerts μ = univ := by
  have hdim : (r - 1) * d + r = (r - 1) * (d + 1) + 1 := by
    have := Nat.sub_add_cancel hr
    nlinarith
  constructor
  · rintro ⟨hpi, htop⟩
    refine ⟨hpi, eq_of_subset_of_card_le (subset_univ _) ?_⟩
    rw [hpi.card_cellVerts, htop, card_univ, Fintype.card_fin, hdim]
  · rintro ⟨hpi, hfull⟩
    refine ⟨hpi, ?_⟩
    have hc := hpi.card_cellVerts
    rw [hfull, card_univ, Fintype.card_fin] at hc
    omega

theorem isBMZCodimOne_iff {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))} :
    IsBMZCodimOne r d μ ↔
      IsPiCell (bmzCx r d) (fun _ => (r - 1) * (d + 1)) μ ∧
        ∃ u, cellVerts μ = univ.erase u := by
  have hr' : 1 ≤ r := by omega
  have hdim : ((r - 1) * d - 1) + r = (r - 1) * (d + 1) := by
    have := Nat.sub_add_cancel hr'
    have hp : 0 < (r - 1) * d := Nat.mul_pos (by omega) (by omega)
    have hmul := Nat.mul_add (r - 1) d 1
    omega
  constructor
  · rintro ⟨hpi, hcodim⟩
    refine ⟨hpi, ?_⟩
    have hc : (univ \ cellVerts μ).card = 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hpi.card_cellVerts,
        hcodim, hdim]
      omega
    obtain ⟨u, hu⟩ := card_eq_one.mp hc
    refine ⟨u, ?_⟩
    ext v
    have hh := congrArg (fun s => v ∈ s) hu
    simp only [mem_sdiff, mem_univ, true_and, mem_singleton] at hh
    simp only [mem_erase, mem_univ, and_true]
    tauto
  · rintro ⟨hpi, u, hu⟩
    refine ⟨hpi, ?_⟩
    have hc := hpi.card_cellVerts
    rw [hu, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin] at hc
    omega

theorem isBMZStar_iff {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))} :
    IsBMZStar r d μ ↔
      IsPiCell (bmzCx r d) (fun _ => (r - 1) * (d + 1)) μ ∧
        cellVerts μ = univ.erase (Fin.last ((r - 1) * (d + 1))) := by
  rw [IsBMZStar, isBMZCodimOne_iff hr hd]
  constructor
  · rintro ⟨⟨hpi, u, hu⟩, hstar⟩
    have he : u = Fin.last ((r - 1) * (d + 1)) := by
      exact (by simpa [hu] using hstar : Fin.last ((r - 1) * (d + 1)) = u).symm
    exact ⟨hpi, he ▸ hu⟩
  · rintro ⟨hpi, hu⟩
    exact ⟨⟨hpi, _, hu⟩, by simp [hu]⟩

/-- Insert a new vertex in one factor. -/
def insertAt {α : Type*} [DecidableEq α] (μ : Fin r → Finset α) (j : Fin r) (u : α) :
    Fin r → Finset α :=
  Function.update μ j (insert u (μ j))

@[simp]
theorem insertAt_self {α : Type*} [DecidableEq α] (μ : Fin r → Finset α)
    (j : Fin r) (u : α) : insertAt μ j u j = insert u (μ j) := by simp [insertAt]

theorem insertAt_of_ne {α : Type*} [DecidableEq α] (μ : Fin r → Finset α)
    {j i : Fin r} (u : α) (hij : i ≠ j) : insertAt μ j u i = μ i := by
  simp [insertAt, hij]

@[simp]
theorem insertAt_delFacet {μ : Fin r → Finset (Fin (N + 1))} {j : Fin r}
    {u : Fin (N + 1)} (hu : u ∈ μ j) : insertAt (delFacet μ j u) j u = μ := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp [hu]
  · simp [insertAt_of_ne _ _ hi, delFacet_of_ne _ _ hi]

@[simp]
theorem delFacet_insertAt {μ : Fin r → Finset (Fin (N + 1))} {j : Fin r}
    {u : Fin (N + 1)} (hu : u ∉ μ j) : delFacet (insertAt μ j u) j u = μ := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp [hu]
  · simp [insertAt_of_ne _ _ hi, delFacet_of_ne _ _ hi]

theorem cellVerts_insertAt {α : Type*} [DecidableEq α] (μ : Fin r → Finset α)
    (j : Fin r) (u : α) : cellVerts (insertAt μ j u) = insert u (cellVerts μ) := by
  ext v
  simp only [mem_cellVerts, mem_insert]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hij : i = j
    · subst hij
      rw [insertAt_self] at hi
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl rfl
      · exact Or.inr ⟨_, hi⟩
    · exact Or.inr ⟨i, (insertAt_of_ne μ u hij) ▸ hi⟩
  · rintro (rfl | ⟨i, hi⟩)
    · exact ⟨j, by simp⟩
    · refine ⟨i, ?_⟩
      by_cases hij : i = j
      · subst hij
        rw [insertAt_self]
        exact mem_insert_of_mem hi
      · simpa [insertAt_of_ne μ u hij] using hi

end TopComb

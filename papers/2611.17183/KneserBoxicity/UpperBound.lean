module

public import KneserBoxicity.Preliminaries

/-!
# Lemma 3.1 of arXiv:2611.17183

The complement of the Kneser graph `K(n,k)` is the union of `n - 2k` graphs without induced `2K₂`.
An edge `{A, B}` belongs to the graph with the index `min (A ∪ B)`, and to the last graph if
`A ∪ B` has no element among the first `n - 2k - 1`.
-/

@[expose] public section

open SimpleGraph Finset TopComb TopComb.Boxicity

namespace KneserBoxicity

variable {n k : ℕ}

/-- The set `S` has the index `j`: all elements of `S` are at least `j`, and `j` is the last index
`n - 2k - 1` or an element of `S`. -/
def HasIndex (n k j : ℕ) (S : Finset (Fin n)) : Prop :=
  (∀ x ∈ S, j ≤ (x : ℕ)) ∧ (j = n - 2 * k - 1 ∨ ∃ x ∈ S, (x : ℕ) = j)

/-- Every set has an index `j < n - 2k`. -/
theorem exists_hasIndex (hn : 2 * k + 1 ≤ n) (S : Finset (Fin n)) :
    ∃ j : Fin (n - 2 * k), HasIndex n k j S := by
  by_cases h : ∀ x ∈ S, n - 2 * k - 1 ≤ (x : ℕ)
  · exact ⟨⟨n - 2 * k - 1, by omega⟩, h, Or.inl rfl⟩
  · push Not at h
    obtain ⟨y, hy, hlt⟩ := h
    have hmin := S.min'_mem ⟨y, hy⟩
    have hle := S.min'_le y hy
    refine ⟨⟨S.min' ⟨y, hy⟩, by have : (S.min' ⟨y, hy⟩ : ℕ) ≤ y := hle; omega⟩,
      fun x hx => S.min'_le x hx, Or.inr ⟨_, hmin, rfl⟩⟩

/-- The graph `G_j` in the proof of Lemma 3.1: the edges of the complement of `K(n,k)` with the
index `j`. -/
def indexGraph (n k j : ℕ) : SimpleGraph {A : Finset (Fin n) // #A = k} where
  Adj A B := A ≠ B ∧ ¬Disjoint A.1 B.1 ∧ HasIndex n k j (A.1 ∪ B.1)
  symm := ⟨fun A B h => ⟨h.1.symm, fun h' => h.2.1 h'.symm, by rw [union_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem card_union_of_ne {A B : {A : Finset (Fin n) // #A = k}} (h : A ≠ B) :
    k + 1 ≤ #(A.1 ∪ B.1) := by
  by_contra hlt
  have hle : #(A.1 ∪ B.1) ≤ k := by omega
  have h1 := eq_of_subset_of_card_le (subset_union_left (s₁ := A.1) (s₂ := B.1))
    (by rw [A.2]; omega)
  have h2 := eq_of_subset_of_card_le (subset_union_right (s₁ := A.1) (s₂ := B.1))
    (by rw [B.2]; omega)
  exact h (Subtype.ext (h1.trans h2.symm))

/-- The graphs `G_j` have no induced `2K₂`. -/
theorem isTwoK2Free_indexGraph (hn : 2 * k + 1 ≤ n) (j : ℕ) : IsTwoK2Free (indexGraph n k j) := by
  refine isTwoK2Free_iff.2 fun A₁ B₁ A₂ B₂ h₁ h₂ n1 n2 n3 n4 => ?_
  -- the two unions have a common element `x`, and `x = j` unless `j` is the last index
  obtain ⟨x, hx1, hx2, hxj⟩ : ∃ x ∈ A₁.1 ∪ B₁.1, x ∈ A₂.1 ∪ B₂.1 ∧
      (j = n - 2 * k - 1 ∨ (x : ℕ) = j) := by
    by_cases hj : j = n - 2 * k - 1
    · by_contra! hne
      have hdisj : Disjoint (A₁.1 ∪ B₁.1) (A₂.1 ∪ B₂.1) :=
        disjoint_left.2 fun x hx hx' => (hne x hx hx').1 hj
      have hsub : (A₁.1 ∪ B₁.1) ∪ (A₂.1 ∪ B₂.1) ⊆ univ.filter fun x : Fin n => ¬ (x : ℕ) < j := by
        intro x hx
        rw [mem_filter, not_lt]
        refine ⟨mem_univ _, ?_⟩
        rcases mem_union.1 hx with hx | hx
        · exact h₁.2.2.1 x hx
        · exact h₂.2.2.1 x hx
      have hcard := card_le_card hsub
      rw [card_union_of_disjoint hdisj, filter_not, card_sdiff_of_subset (filter_subset _ _),
        Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at hcard
      have h1 := card_union_of_ne h₁.1
      have h2 := card_union_of_ne h₂.1
      omega
    · obtain ⟨x, hx, hxj⟩ := h₁.2.2.2.resolve_left hj
      obtain ⟨y, hy, hyj⟩ := h₂.2.2.2.resolve_left hj
      exact ⟨x, hx, by rwa [Fin.ext (hxj.trans hyj.symm)], Or.inr hxj⟩
  have key {X Y : {A : Finset (Fin n) // #A = k}} (hne : X ≠ Y) (hX : X.1 ⊆ A₁.1 ∪ B₁.1)
      (hY : Y.1 ⊆ A₂.1 ∪ B₂.1) (hxX : x ∈ X.1) (hxY : x ∈ Y.1) : (indexGraph n k j).Adj X Y := by
    refine ⟨hne, fun h => disjoint_left.1 h hxX hxY, fun z hz => ?_, ?_⟩
    · rcases mem_union.1 hz with hz | hz
      · exact h₁.2.2.1 z (hX hz)
      · exact h₂.2.2.1 z (hY hz)
    · exact hxj.imp id fun h => ⟨x, mem_union_left _ hxX, h⟩
  rcases mem_union.1 hx1 with h1 | h1 <;> rcases mem_union.1 hx2 with h2 | h2
  · exact Or.inl (key n1 subset_union_left subset_union_left h1 h2)
  · exact Or.inr (Or.inl (key n2 subset_union_left subset_union_right h1 h2))
  · exact Or.inr (Or.inr (Or.inl (key n3 subset_union_right subset_union_left h1 h2)))
  · exact Or.inr (Or.inr (Or.inr (key n4 subset_union_right subset_union_right h1 h2)))

/-- The complement of `K(n,k)` is the union of the graphs `G_j`. -/
theorem compl_K_eq_iSup (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (K n k)ᶜ = ⨆ j : Fin (n - 2 * k), indexGraph n k j := by
  ext A B
  rw [compl_K_adj hk, iSup_adj]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨j, hj⟩ := exists_hasIndex hn (A.1 ∪ B.1)
    exact ⟨j, h1, h2, hj⟩
  · rintro ⟨j, h1, h2, -⟩
    exact ⟨h1, h2⟩

/-- **Lemma 3.1 of arXiv:2611.17183.** For `k ≥ 2` and `n ≥ 2k + 1` the complement of `K(n,k)` is
the union of `n - 2k` graphs without induced `2K₂`. -/
theorem lemma_3_1 (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    coveringNumber {H | IsTwoK2Free H} (K n k)ᶜ ≤ n - 2 * k :=
  coveringNumber_le _ (fun j => isTwoK2Free_indexGraph hn j) (compl_K_eq_iSup (by omega) hn)

end KneserBoxicity

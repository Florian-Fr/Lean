module

public import KneserBoxicity.Preliminaries

/-!
# Lemma 3.4 of arXiv:2611.17183

If the complement of the Kneser graph `K(n,k)` is the union of graphs without induced `2K₂`, then
there are at least `n - 2k` graphs.

Every set `T` with `k + 1` elements is the union of two different `k`-element sets, which intersect
and hence are an edge in one of the graphs; let this graph be the colour of `T`. With fewer than
`n - 2k` graphs, two disjoint sets with `k + 1` elements have the same colour, by the theorem of
Lovász in the form of Greene, and the two edges induce a `2K₂`. The proof in the paper uses
Greene's theorem on open and closed sets (`theorem_3_2`) directly for the sets of pairs; the
argument is the same.
-/

@[expose] public section

open SimpleGraph Finset TopComb TopComb.Boxicity

namespace KneserBoxicity

variable {n k : ℕ}

/-- A set with `k + 1 ≥ 3` elements is the union of two different `k`-element sets that intersect.
-/
theorem exists_union_eq (hk : 2 ≤ k) {T : Finset (Fin n)} (hT : #T = k + 1) :
    ∃ A B : {A : Finset (Fin n) // #A = k}, (K n k)ᶜ.Adj A B ∧ A.1 ∪ B.1 = T := by
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < #T by omega)
  have hc {z} (hz : z ∈ T) : #(T.erase z) = k := by rw [card_erase_of_mem hz, hT]; rfl
  refine ⟨⟨T.erase x, hc hx⟩, ⟨T.erase y, hc hy⟩, (compl_K_adj (by omega)).2 ⟨fun h => ?_, ?_⟩, ?_⟩
  · have h : T.erase x = T.erase y := congrArg Subtype.val h
    exact notMem_erase y T (h ▸ mem_erase.2 ⟨hxy.symm, hy⟩)
  · intro h
    have h1 : 0 < #((T.erase x).erase y) := by
      rw [card_erase_of_mem (mem_erase.2 ⟨hxy.symm, hy⟩), hc hx]; omega
    obtain ⟨z, hz⟩ := card_pos.1 h1
    rw [mem_erase, mem_erase] at hz
    exact disjoint_left.1 h (mem_erase.2 hz.2) (mem_erase.2 ⟨hz.1, hz.2.2⟩)
  · ext z
    simp only [mem_union, mem_erase]
    constructor
    · rintro (h | h) <;> exact h.2
    · intro hz
      by_cases hzx : z = x
      · exact Or.inr ⟨hzx ▸ hxy, hz⟩
      · exact Or.inl ⟨hzx, hz⟩

/-- If the complement of `K(n,k)` is the union of `ℓ` graphs without induced `2K₂`, then
`n - 2k ≤ ℓ`. -/
theorem le_of_compl_K_eq_iSup (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) {ℓ : ℕ}
    (H : Fin ℓ → SimpleGraph {A : Finset (Fin n) // #A = k}) (hH : ∀ i, IsTwoK2Free (H i))
    (hG : (K n k)ᶜ = ⨆ i, H i) : n - 2 * k ≤ ℓ := by
  by_contra! hlt
  have hcol (T : {T : Finset (Fin n) // #T = k + 1}) :
      ∃ (i : Fin ℓ) (A B : {A : Finset (Fin n) // #A = k}), (H i).Adj A B ∧ A.1 ∪ B.1 = T.1 := by
    obtain ⟨A, B, h, hT⟩ := exists_union_eq hk T.2
    rw [hG, iSup_adj] at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i, A, B, hi, hT⟩
  choose c A B hadj hT using hcol
  -- two disjoint sets of the same colour
  obtain ⟨S, T, hST, hc⟩ : ∃ S T, Disjoint S.1 T.1 ∧ c S = c T := by
    obtain hn' | ⟨m, rfl⟩ : n = 2 * k + 1 ∨ ∃ m, n = 2 * (k + 1) + m := by
      rcases Nat.lt_or_ge (2 * k + 1) n with h | h
      · exact Or.inr ⟨n - 2 * (k + 1), by omega⟩
      · exact Or.inl (by omega)
    · -- there are no graphs, but there is an edge
      obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k + 1)
        (by rw [card_univ, Fintype.card_fin]; omega)
      exact absurd (c ⟨T, hT⟩).2 (by omega)
    · obtain ⟨S, T, h, hc⟩ := exists_disjoint_eq_of_generalPosition
        (fun T => Fin.castLE (show ℓ ≤ m + 1 by omega) (c T))
      exact ⟨S, T, h, Fin.castLE_injective _ hc⟩
  -- an edge between the two pairs is not in the complement of `K(n,k)`
  have hno {X Y : {A : Finset (Fin n) // #A = k}} (hX : X.1 ⊆ S.1) (hY : Y.1 ⊆ T.1) :
      X ≠ Y ∧ ¬ (H (c S)).Adj X Y := by
    have hd : Disjoint X.1 Y.1 := disjoint_of_subset_left hX (disjoint_of_subset_right hY hST)
    have h1 := ((K_adj (by omega)).2 hd)
    refine ⟨h1.ne, fun h => ?_⟩
    have h2 : (K n k)ᶜ.Adj X Y := by rw [hG, iSup_adj]; exact ⟨_, h⟩
    exact ((compl_K_adj (by omega)).1 h2).2 hd
  have hAS : (A S).1 ⊆ S.1 := by rw [← hT S]; exact subset_union_left
  have hBS : (B S).1 ⊆ S.1 := by rw [← hT S]; exact subset_union_right
  have hAT : (A T).1 ⊆ T.1 := by rw [← hT T]; exact subset_union_left
  have hBT : (B T).1 ⊆ T.1 := by rw [← hT T]; exact subset_union_right
  have := isTwoK2Free_iff.1 (hH (c S)) _ _ _ _ (hadj S) (hc ▸ hadj T) (hno hAS hAT).1
    (hno hAS hBT).1 (hno hBS hAT).1 (hno hBS hBT).1
  rcases this with h | h | h | h
  · exact (hno hAS hAT).2 h
  · exact (hno hAS hBT).2 h
  · exact (hno hBS hAT).2 h
  · exact (hno hBS hBT).2 h

/-- **Lemma 3.4 of arXiv:2611.17183.** For `k ≥ 2` and `n ≥ 2k + 1` the complement of `K(n,k)` is
not the union of fewer than `n - 2k` graphs without induced `2K₂`. -/
theorem lemma_3_4 (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    n - 2 * k ≤ coveringNumber {H | IsTwoK2Free H} (K n k)ᶜ := by
  obtain ⟨H, hH, hG⟩ := Nat.sInf_mem (s := {ℓ | ∃ H : Fin ℓ → SimpleGraph _,
    (∀ i, H i ∈ {H | IsTwoK2Free H}) ∧ (K n k)ᶜ = ⨆ i, H i})
    (by
      obtain ⟨ℓ, H, hH, hG⟩ := exists_eq_iInf (𝒜 := {H | IsC4Free H}) isC4Free_top_sdiff_edge
        (K n k)
      exact ⟨ℓ, fun i => (H i)ᶜ, fun i => isC4Free_iff_isTwoK2Free_compl.1 (hH i),
        by rw [hG, compl_iInf]⟩)
  exact le_of_compl_K_eq_iSup hk hn H hH hG

end KneserBoxicity

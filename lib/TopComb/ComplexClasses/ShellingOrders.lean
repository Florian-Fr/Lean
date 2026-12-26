module

public import TopComb.ComplexClasses.Dimension

/-!
# Shelling orders in terms of boundary complexes

Two descriptions of the shellings of a pure complex, from 11.2 of A. Björner, *Topological methods*,
Handbook of Combinatorics (1995). They agree with the predicate `IsShellingOrder`.

* `TopComb.ComplexClasses.isShellingOrder_iff_card_inter`: for `i < k` there is `j < k` with
  `σ_i ∩ σ_k ⊆ σ_j ∩ σ_k` and `dim (σ_j ∩ σ_k) = d - 1`;
* `TopComb.ComplexClasses.isShellingOrder_iff_boundary`: for every facet `σ_k` after the first one
  the intersection of the boundary complex of `σ_k` with the union of the boundary complexes of the
  earlier facets is pure of dimension `d - 1`.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti

namespace TopComb.ComplexClasses

variable {ι : Type*} {d m : ℕ} {F : Fin m → Finset ι}

/-- **Shellings by intersections of facets.** Sets `F 0, …, F (m - 1)` with `d + 1` elements form a
shelling if and only if for `i < k` there is `j < k` such that `F i ∩ F k ⊆ F j ∩ F k` and
`F j ∩ F k` has dimension `d - 1`. -/
theorem isShellingOrder_iff_card_inter [DecidableEq ι] (hF : ∀ i, (F i).card = d + 1) :
    IsShellingOrder d F ↔
      ∀ i k, i < k → ∃ j < k, F i ∩ F k ⊆ F j ∩ F k ∧ (F j ∩ F k).card = d := by
  rw [isShellingOrder_iff_finset]
  constructor
  · rintro ⟨-, h⟩ i k hik
    obtain ⟨j, x, hjk, hx, hsub, he⟩ := h i k hik
    exact ⟨j, hjk, hsub, by rw [he, card_erase_of_mem hx, hF, Nat.add_sub_cancel]⟩
  · refine fun h => ⟨hF, fun i k hik => ?_⟩
    obtain ⟨j, hjk, hsub, hcard⟩ := h i k hik
    have h1 : (F k \ (F j ∩ F k)).card = 1 := by
      rw [card_sdiff_of_subset inter_subset_right, hF, hcard, Nat.add_sub_cancel_left]
    obtain ⟨x, hx⟩ := card_eq_one.1 h1
    have hx' : x ∈ F k \ (F j ∩ F k) := hx ▸ mem_singleton_self x
    refine ⟨j, x, hjk, (mem_sdiff.1 hx').1, hsub, eq_of_subset_of_card_le ?_ ?_⟩
    · exact subset_erase.2 ⟨inter_subset_right, (mem_sdiff.1 hx').2⟩
    · rw [card_erase_of_mem (mem_sdiff.1 hx').1, hF, hcard, Nat.add_sub_cancel]

/-- The intersection of the boundary complex of the facet `F k` with the union of the boundary
complexes of the earlier facets. -/
def boundaryIntersection (F : Fin m → Finset ι) (k : Fin m) : PreAbstractSimplicialComplex ι :=
  (⨆ i : {i // i < k}, simplexBoundary (F i)) ⊓ simplexBoundary (F k)

theorem mem_boundaryIntersection {k : Fin m} {σ : Finset ι} :
    σ ∈ boundaryIntersection F k ↔ σ.Nonempty ∧ (∃ i < k, σ ⊂ F i) ∧ σ ⊂ F k := by
  have h : σ ∈ (⨆ i : {i // i < k}, simplexBoundary (F i)) ↔
      ∃ i : {i // i < k}, σ ∈ simplexBoundary (F i) := by
    change σ ∈ ⋃ K ∈ Set.range fun i : {i // i < k} => simplexBoundary (F i), K.faces ↔ _
    rw [Set.mem_iUnion₂]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨_, ⟨i, rfl⟩, hi⟩⟩
  change σ ∈ (⨆ i : {i // i < k}, simplexBoundary (F i)) ∧ σ ∈ simplexBoundary (F k) ↔ _
  rw [h, mem_simplexBoundary]
  constructor
  · rintro ⟨⟨i, hi⟩, hne, hk⟩
    exact ⟨hne, ⟨i, i.2, (mem_simplexBoundary.1 hi).2⟩, hk⟩
  · rintro ⟨hne, ⟨i, hik, hi⟩, hk⟩
    exact ⟨⟨⟨i, hik⟩, mem_simplexBoundary.2 ⟨hne, hi⟩⟩, hne, hk⟩

/-- **Shellings by boundary complexes.** Different sets `F 0, …, F (m - 1)` with `d + 1` elements
form a shelling if and only if for every `k` that is not the first index the intersection of the
boundary complex of `F k` with the union of the boundary complexes of the earlier sets is pure of
dimension `d - 1`: it has dimension `d - 1`, and each of its faces lies in a face with `d`
vertices. The empty face is counted, so for `d = 0` there is no condition. -/
theorem isShellingOrder_iff_boundary (hF : ∀ i, (F i).card = d + 1) (hinj : Function.Injective F) :
    IsShellingOrder d F ↔ ∀ k : Fin m, 0 < k.1 →
      HasDimension (boundaryIntersection F k) (d - 1) ∧
        ∀ σ ∈ augFaces (boundaryIntersection F k), ∃ τ ∈ augFaces (boundaryIntersection F k),
          σ ⊆ τ ∧ τ.card = d := by
  classical
  rw [isShellingOrder_iff_card_inter hF]
  have hss : ∀ {i j} {σ : Finset ι}, i ≠ j → σ ⊆ F i → σ ⊆ F j → σ ⊂ F i := by
    intro i j σ hij hi hj
    refine hi.ssubset_of_ne ?_
    rintro rfl
    exact hij (hinj (eq_of_subset_of_card_le hj (by rw [hF, hF])))
  have hle : ∀ k, ∀ σ ∈ augFaces (boundaryIntersection F k), σ.card ≤ d := by
    rintro k σ (rfl | hσ)
    · simp
    · have := card_lt_card (mem_boundaryIntersection.1 hσ).2.2
      rw [hF] at this
      omega
  constructor
  · intro h k hk
    have key : ∀ σ ∈ augFaces (boundaryIntersection F k),
        ∃ τ ∈ augFaces (boundaryIntersection F k), σ ⊆ τ ∧ τ.card = d := by
      intro σ hσ
      obtain ⟨i, hik, hi, hk⟩ : ∃ i < k, σ ⊆ F i ∧ σ ⊆ F k := by
        rcases hσ with rfl | hσ
        · exact ⟨⟨0, by omega⟩, hk, empty_subset _, empty_subset _⟩
        · obtain ⟨-, ⟨i, hik, hi⟩, hk⟩ := mem_boundaryIntersection.1 hσ
          exact ⟨i, hik, hi.1, hk.1⟩
      obtain ⟨j, hjk, hsub, hcard⟩ := h i k hik
      refine ⟨F j ∩ F k, ?_, (subset_inter hi hk).trans hsub, hcard⟩
      rcases (F j ∩ F k).eq_empty_or_nonempty with he | hne
      · exact .inl he
      · exact .inr (mem_boundaryIntersection.2 ⟨hne,
          ⟨j, hjk, hss hjk.ne inter_subset_left inter_subset_right⟩,
          hss hjk.ne' inter_subset_right inter_subset_left⟩)
    refine ⟨⟨?_, ?_⟩, key⟩
    · obtain ⟨τ, hτ, -, hcard⟩ := key ∅ empty_mem_augFaces
      exact ⟨τ, hτ, by rw [hcard]⟩
    · rintro n ⟨σ, hσ, rfl⟩
      have := hle k σ hσ
      omega
  · intro h i k hik
    have hmem : F i ∩ F k ∈ augFaces (boundaryIntersection F k) := by
      rcases (F i ∩ F k).eq_empty_or_nonempty with he | hne
      · exact .inl he
      · exact .inr (mem_boundaryIntersection.2 ⟨hne,
          ⟨i, hik, hss hik.ne inter_subset_left inter_subset_right⟩,
          hss hik.ne' inter_subset_right inter_subset_left⟩)
    have hk : 0 < k.1 := lt_of_le_of_lt (Nat.zero_le _) hik
    obtain ⟨τ, hτ, hsub, hcard⟩ := (h k hk).2 _ hmem
    obtain ⟨j, hjk, hj, hτk⟩ : ∃ j < k, τ ⊆ F j ∧ τ ⊆ F k := by
      rcases hτ with rfl | hτ
      · exact ⟨i, hik, empty_subset _, empty_subset _⟩
      · obtain ⟨-, ⟨j, hjk, hj⟩, hk⟩ := mem_boundaryIntersection.1 hτ
        exact ⟨j, hjk, hj.1, hk.1⟩
    refine ⟨j, hjk, hsub.trans (subset_inter hj hτk), le_antisymm ?_ ?_⟩
    · have := card_lt_card (hss hjk.ne (inter_subset_left (s₂ := F k)) inter_subset_right)
      rw [hF] at this
      omega
    · exact hcard ▸ card_le_card (subset_inter hj hτk)

end TopComb.ComplexClasses

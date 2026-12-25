module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import TopComb.Kneser.AlmostBounds

/-!
# Monochromatic matchings of prescribed sizes

The Alon–Frankl–Lovász theorem in the form in which it is printed in N. Alon, P. Frankl and
L. Lovász, *The chromatic number of Kneser hypergraphs* (1986), and its extension to matchings whose
size depends on the color. The ground set is an arbitrary finite type.

* `exists_monochromatic_disjoint`: Theorem 1.1. If `n ≥ k r + (t - 1)(k - 1)` and the `r`-subsets
  of an `n`-set are colored with `t` colors, there are `k` pairwise disjoint `r`-subsets of the
  same color.
* `exists_disjoint_of_color`: Corollary 1.2. If `k₁ ≥ kᵢ` for all colors `i` and
  `n ≥ k₁ r + ∑_{i ≠ 1} (kᵢ - 1)`, there are a color `i` and `kᵢ` pairwise disjoint `r`-subsets of
  color `i`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

/-- **Theorem 1.1 of N. Alon, P. Frankl and L. Lovász**, *The chromatic number of Kneser
hypergraphs* (1986): if the `r`-subsets of a set with at least `k r + (t - 1)(k - 1)` elements are
colored with `t` colors, there are `k` pairwise disjoint `r`-subsets of the same color. -/
theorem exists_monochromatic_disjoint {α ι : Type*} [Fintype α] [Fintype ι]
    {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hn : k * r + (Fintype.card ι - 1) * (k - 1) ≤ Fintype.card α) (c : Finset α → ι) :
    ∃ (i : ι) (A : Fin k → Finset α), (∀ j, (A j).card = r ∧ c (A j) = i) ∧
      ∀ j j', j ≠ j' → Disjoint (A j) (A j') := by
  classical
  have ht : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨c ∅⟩
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let f : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hkr : k * r = k * (r - 1) + k := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have hkt : (k - 1) * Fintype.card ι = (Fintype.card ι - 1) * (k - 1) + (k - 1) := by
    rw [← Nat.succ_mul, Nat.mul_comm]
    congr 1
    omega
  have hle : k * r ≤ Fintype.card α := le_trans (Nat.le_add_right _ _) hn
  have hnot : ¬ FamilyColorable k (Fintype.card ι) (kSets (Fintype.card α) r) := by
    intro h
    have h1 := familyChromatic_le h
    rw [familyChromatic_kSets hk hr hle, Nat.div_le_iff_le_mul_add_pred (by omega)] at h1
    omega
  obtain ⟨σ, hσ, hd, hm⟩ := not_familyColorable_iff.mp hnot
    (fun σ => (f (c (σ.map e.toEmbedding))).val) (fun σ _ => (f _).isLt)
  refine ⟨c ((σ ⟨0, by omega⟩).map e.toEmbedding), fun j => (σ j).map e.toEmbedding, fun j => ?_,
    fun j j' h => (disjoint_map _).mpr (hd j j' h)⟩
  exact ⟨by rw [card_map]; exact hσ j, f.injective (Fin.ext (hm j _))⟩

/-- **Corollary 1.2 of N. Alon, P. Frankl and L. Lovász**, *The chromatic number of Kneser
hypergraphs* (1986): let the `r`-subsets of a finite set be colored with the elements of `ι`, let
`k i` be positive integers with maximum `k i₀ ≥ 2`, and let the set have at least
`k i₀ * r + ∑_{i ≠ i₀} (k i - 1)` elements. Then, for some color `i`, there are `k i` pairwise
disjoint `r`-subsets of color `i`. For the proof the set is enlarged, for each color `i`, by
`k i₀ - k i` elements, and a subset that contains such an element for some `i` gets such a
color. -/
theorem exists_disjoint_of_color {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {r : ℕ} (hr : 1 ≤ r) (k : ι → ℕ) (i₀ : ι) (hk : ∀ i, k i ≤ k i₀) (hk₀ : 2 ≤ k i₀)
    (hn : k i₀ * r + ∑ i ∈ univ.erase i₀, (k i - 1) ≤ Fintype.card α) (c : Finset α → ι) :
    ∃ (i : ι) (A : Fin (k i) → Finset α), (∀ j, (A j).card = r ∧ c (A j) = i) ∧
      ∀ j j', j ≠ j' → Disjoint (A j) (A j') := by
  classical
  let Y : Type _ := Σ i : ι, Fin (k i₀ - k i)
  let c' : Finset (α ⊕ Y) → ι := fun B =>
    if h : B.toRight.Nonempty then h.choose.1 else c B.toLeft
  have hcardY : Fintype.card Y = ∑ i ∈ univ.erase i₀, (k i₀ - k i) := by
    rw [Fintype.card_sigma, ← add_sum_erase univ _ (mem_univ i₀)]
    simp
  have hsum : (Fintype.card ι - 1) * (k i₀ - 1) ≤
      ∑ i ∈ univ.erase i₀, (k i - 1) + ∑ i ∈ univ.erase i₀, (k i₀ - k i) := by
    rw [← sum_add_distrib]
    calc (Fintype.card ι - 1) * (k i₀ - 1) = ∑ _i ∈ univ.erase i₀, (k i₀ - 1) := by
          rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun i _ => by have := hk i; omega
  obtain ⟨i, B, hB, hd⟩ := exists_monochromatic_disjoint (α := α ⊕ Y) (ι := ι) hk₀ hr
    (by rw [Fintype.card_sum, hcardY]; omega) c'
  -- at most `k i₀ - k i` of the sets contain one of the additional elements
  let J : Finset (Fin (k i₀)) := univ.filter fun j => ¬ (B j).toRight.Nonempty
  have hbad : (univ.filter fun j => (B j).toRight.Nonempty).card ≤ k i₀ - k i := by
    have h0 : (univ : Finset (Fin (k i₀ - k i))).card = k i₀ - k i := by simp
    rw [← h0]
    refine card_le_card_of_forall_subsingleton
      (fun j y => (⟨i, y⟩ : Y) ∈ (B j).toRight) (fun j hj => ?_) fun y _ j hj j' hj' => ?_
    · have h := (mem_filter.mp hj).2
      have h1 : h.choose.1 = i := by
        have := (hB j).2
        simpa only [c', dite_eq_left h] using this
      have h2 : (⟨h.choose.1, h.choose.2⟩ : Y) ∈ (B j).toRight := h.choose_spec
      have h3 : ∃ y : Fin (k i₀ - k i), (⟨i, y⟩ : Y) ∈ (B j).toRight := h1 ▸ ⟨h.choose.2, h2⟩
      obtain ⟨y, hy⟩ := h3
      exact ⟨y, mem_univ _, hy⟩
    · by_contra hne
      exact disjoint_left.mp (hd j j' hne) (mem_toRight.mp hj.2) (mem_toRight.mp hj'.2)
  have hJ : k i ≤ J.card := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (k i₀))))
      (fun j => (B j).toRight.Nonempty)
    rw [card_univ, Fintype.card_fin] at h
    have := hk i
    change _ ≤ (univ.filter fun j => ¬ (B j).toRight.Nonempty).card
    omega
  obtain ⟨J', hJ', hcard⟩ := exists_subset_card_eq hJ
  let e := J'.orderEmbOfFin hcard
  have he : ∀ j, ¬ (B (e j)).toRight.Nonempty := fun j =>
    (mem_filter.mp (hJ' (J'.orderEmbOfFin_mem hcard j))).2
  refine ⟨i, fun j => (B (e j)).toLeft, fun j => ⟨?_, ?_⟩, fun j j' hjj => ?_⟩
  · have h := card_toLeft_add_card_toRight (u := B (e j))
    rw [not_nonempty_iff_eq_empty.mp (he j), card_empty, (hB (e j)).1] at h
    exact h
  · have h := (hB (e j)).2
    simpa only [c', dite_eq_right (he j)] using h
  · refine disjoint_left.mpr fun x hx hx' => ?_
    exact disjoint_left.mp (hd _ _ fun h => hjj (e.injective h)) (mem_toLeft.mp hx)
      (mem_toLeft.mp hx')

end TopComb

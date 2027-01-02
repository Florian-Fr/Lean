module

public import TopComb.GeometryOfNumbers.SectionVolumeBounds

/-!
# The ordered-sequence inequality

Section 5 of arXiv:2610.41125, for real numbers `a_1 ≥ ⋯ ≥ a_n ≥ 0`. Sets
`{s_1 < ⋯ < s_k} ⊆ {1, …, n}` are finite sets of indices in `Fin n`, where `i : Fin n` stands for
the number `i + 1`, and `w_S = ∏ r, 1 / (s_r - s_{r-1})` is
`TopComb.GeometryOfNumbers.sectionWeight S`.

* `proposition_5_1`: the comparison of the sums over the `k`-element sets;
* `proposition_5_1_max`: the same comparison for the sets with the largest element `m`;
* `corollary_5_2`: the sum over all sets.
-/

@[expose] public section

open Finset TopComb.GeometryOfNumbers

namespace LatticePointBounds

variable {n : ℕ} {a : Fin n → ℝ}

/-- The extension of `a` by `0`. -/
private noncomputable def extend (a : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then a ⟨i, h⟩ else 0

private theorem extend_coe (a : Fin n → ℝ) (i : Fin n) : extend a i = a i := by simp [extend]

private theorem extend_nonneg (ha0 : ∀ i, 0 ≤ a i) (i : ℕ) : 0 ≤ extend a i := by
  rw [extend]
  split_ifs
  · exact ha0 _
  · exact le_rfl

private theorem antitone_extend (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) : Antitone (extend a) :=
  fun i j hij => by
    by_cases hj : j < n
    · have h : i < n := hij.trans_lt hj
      rw [extend, extend, dite_eq_left h, dite_eq_left hj]
      exact ha hij
    · rw [extend, dite_eq_right hj]
      exact extend_nonneg ha0 i

/-- **Proposition 5.1 of arXiv:2610.41125**: for `a_1 ≥ ⋯ ≥ a_n ≥ 0` and every `k`,
`1 / k! * ∑ S, ∏ r, a_{s_r} / (s_r - s_{r-1}) ≤ ∑ S, ∏ r, a_{s_r} / s_r`, where the sums are over
the sets `S = {s_1 < ⋯ < s_k}` and `s_0 = 0`. -/
theorem proposition_5_1 (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) (k : ℕ) :
    1 / (k.factorial : ℝ) * ∑ S ∈ powersetCard k univ, sectionWeight S * ∏ i ∈ S, a i ≤
      ∑ S ∈ powersetCard k univ, ∏ i ∈ S, a i / ((i : ℝ) + 1) := by
  have h1 := orderedSum_div_factorial_le (antitone_extend ha ha0) (extend_nonneg ha0) k n
  have h2 (f : Finset ℕ → ℝ) : ∑ S ∈ powersetCard k (range n), f S =
      ∑ S ∈ powersetCard k (univ : Finset (Fin n)), f (S.map Fin.valEmbedding) := by
    have h3 := sum_finset_fin (n := n) fun S => if S.card = k then f S else 0
    rw [← sum_filter, ← sum_filter] at h3
    simpa only [card_map, powersetCard_eq_filter, powerset_univ] using h3.symm
  rw [orderedSum, harmonicSum, h2, h2] at h1
  simp only [prod_map, Fin.valEmbedding_apply, extend_coe] at h1
  rw [one_div, inv_mul_eq_div]
  exact h1

/-- **Proposition 5.1 of arXiv:2610.41125** for the sets with the largest element `m` and
`k ≥ 1`. -/
theorem proposition_5_1_max (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) {k : ℕ} (hk : 1 ≤ k)
    (m : Fin n) :
    1 / (k.factorial : ℝ) * ∑ S ∈ powersetCard k univ with m ∈ S ∧ ∀ s ∈ S, s ≤ m,
        sectionWeight S * ∏ i ∈ S, a i ≤
      ∑ S ∈ powersetCard k univ with m ∈ S ∧ ∀ s ∈ S, s ≤ m, ∏ i ∈ S, a i / ((i : ℝ) + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 := layerSum_div_factorial_le (antitone_extend ha ha0) (extend_nonneg ha0) k m
  have h0 : (m : ℕ) + 1 ≤ n := m.2
  have h2 (f : Finset ℕ → ℝ) : ∑ S ∈ powersetCard (k + 1) (range (m + 1)) with (m : ℕ) ∈ S, f S =
      ∑ S ∈ powersetCard (k + 1) (univ : Finset (Fin n)) with m ∈ S ∧ ∀ s ∈ S, s ≤ m,
        f (S.map Fin.valEmbedding) := by
    have h3 := sum_finset_fin (n := n) fun S =>
      if S.card = k + 1 ∧ (m : ℕ) ∈ S ∧ ∀ s ∈ S, s ≤ (m : ℕ) then f S else 0
    rw [← sum_filter, ← sum_filter] at h3
    have h4 : (powersetCard (k + 1) (range (m + 1))).filter (fun S => (m : ℕ) ∈ S) =
        (range n).powerset.filter
          fun S => S.card = k + 1 ∧ (m : ℕ) ∈ S ∧ ∀ s ∈ S, s ≤ (m : ℕ) := by
      ext S
      simp only [mem_filter, mem_powersetCard, mem_powerset, subset_iff, mem_range,
        Nat.lt_succ_iff]
      constructor
      · rintro ⟨⟨h5, h6⟩, h7⟩
        exact ⟨fun s hs => (Nat.lt_succ_of_le (h5 hs)).trans_le h0, h6, h7, fun s hs => h5 hs⟩
      · rintro ⟨-, h6, h7, h5⟩
        exact ⟨⟨fun _ hs => h5 hs, h6⟩, h7⟩
    rw [h4, ← h3]
    have h5 : (powersetCard (k + 1) (univ : Finset (Fin n))) =
        univ.filter fun S => S.card = k + 1 := by
      rw [powersetCard_eq_filter, powerset_univ]
    rw [h5, filter_filter]
    refine sum_congr (filter_congr fun S _ => ?_) fun _ _ => rfl
    simp [mem_map, Fin.val_inj]
  have h3 : extend a m / ((m : ℝ) + 1) * harmonicSum (extend a) k m =
      ∑ S ∈ powersetCard (k + 1) (range (m + 1)) with (m : ℕ) ∈ S,
        ∏ s ∈ S, extend a s / ((s : ℝ) + 1) := by
    have h4 := harmonicSum_succ (extend a) k m
    rw [harmonicSum, ← sum_filter_add_sum_filter_not _ fun S => (m : ℕ) ∈ S, add_comm] at h4
    have h5 : (powersetCard (k + 1) (range (m + 1))).filter (fun S => ¬ (m : ℕ) ∈ S) =
        powersetCard (k + 1) (range m) := by
      ext S
      simp only [mem_filter, mem_powersetCard, subset_iff, mem_range, Nat.lt_succ_iff]
      constructor
      · rintro ⟨⟨h6, h7⟩, h8⟩
        exact ⟨fun s hs => lt_of_le_of_ne (h6 hs) fun h => h8 (h ▸ hs), h7⟩
      · rintro ⟨h6, h7⟩
        exact ⟨⟨fun s hs => (h6 hs).le, h7⟩, fun h => (h6 h).false⟩
    rw [h5, harmonicSum] at h4
    exact (add_left_cancel h4).symm
  rw [h3, layerSum_eq_sum, h2, h2] at h1
  simp only [prod_map, Fin.valEmbedding_apply, extend_coe] at h1
  rw [one_div, inv_mul_eq_div]
  exact h1

/-- **Corollary 5.2 of arXiv:2610.41125**: for `a_1 ≥ ⋯ ≥ a_n ≥ 0`,
`∑ S, w_S / |S|! * ∏ i ∈ S, a_i ≤ ∏ i, (1 + a_i / i)`. -/
theorem corollary_5_2 (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) :
    ∑ S, sectionWeight S / S.card.factorial * ∏ i ∈ S, a i ≤ ∏ i : Fin n, (1 + a i / (i + 1)) :=
  sum_sectionWeight_le ha ha0

end LatticePointBounds

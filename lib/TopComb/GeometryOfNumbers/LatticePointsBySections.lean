module

public import TopComb.GeometryOfNumbers.CoordinateSections
public import TopComb.GeometryOfNumbers.CumulativeCoordinates
public import TopComb.GeometryOfNumbers.SubsetBlocks

/-!
# Integer points and the volumes of the coordinate sections

Let `A` be a fully shifted body in `ℝ^n` and let `V_S` be the volume of the section of `A` with the
coordinate subspace of `S`. The number of integer points of `A` is at most `∑ S, w_S * V_S`, where
`w_S` is the product of the numbers `1 / (s_j - s_{j-1})` for `S = {s_1 < ⋯ < s_k} ⊆ {1, …, n}`
and `s_0 = 0`.

* `cellWeight S z`: the volume of the cell of an integer point `z` in the section of `S`, and `0` if
  `z` does not lie in the coordinate subspace of `S` or its last coordinate in `S` is not positive;
* `IsFullyShifted.sum_cellWeight_le`: **the sum of these volumes** over integer points of `A` is at
  most `V_S`;
* `blockCoeff S T`, `cellWeight_eq_blockCoeff`: this volume in terms of the support `T` of `z`;
* `sum_sectionWeight_mul_cellWeight`: **the weights** `w_S * cellWeight S z` of a nonnegative
  integer point `z` have the sum `1`;
* `IsFullyShifted.ncard_integerPoints_le`: **the bound by the volumes of the sections**;
* `IsFullyShifted.sum_cellWeight_eq`: in the case of equality in this bound, the sums over the cells
  are equal to the volumes of the sections.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), Lemma 4.1 and Proposition 4.2.
-/

@[expose] public section

open Finset Function MeasureTheory

namespace TopComb.GeometryOfNumbers

section General

variable {ι : Type*} [LinearOrder ι] {S : Finset ι} {z : ι → ℤ}

/-- The volume of the cell of the integer point `z` in the section of `S`, and `0` if `z` does not
lie in the coordinate subspace of `S` or its last coordinate in `S` is not positive. -/
noncomputable def cellWeight (S : Finset ι) (z : ι → ℤ) : ℝ :=
  open scoped Classical in
  if (∀ i ∉ S, z i = 0) ∧ ∀ j : S, 0 < tailSum (fun i : S => z i) j then
    (stabCard (tailSum fun i : S => z i) : ℝ)⁻¹ else 0

theorem cellWeight_nonneg (S : Finset ι) (z : ι → ℤ) : 0 ≤ cellWeight S z := by
  rw [cellWeight]; split_ifs <;> positivity

/-- The integer points with a cell in the section of `S`. -/
theorem of_cellWeight_ne_zero (h : cellWeight S z ≠ 0) :
    (∀ i ∉ S, z i = 0) ∧ (∀ j : S, 0 < tailSum (fun i : S => z i) j) ∧
      cellWeight S z = (stabCard (tailSum fun i : S => z i) : ℝ)⁻¹ := by
  rw [cellWeight] at h ⊢
  split_ifs at h ⊢ with h1
  · exact ⟨h1.1, h1.2, rfl⟩
  · exact absurd rfl h

theorem cellWeight_le_one (S : Finset ι) (z : ι → ℤ) : cellWeight S z ≤ 1 := by
  rw [cellWeight]
  split_ifs
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast stabCard_pos _)
  · exact zero_le_one

/-- **The sum of the volumes of the cells** of integer points of `A` in the section of `S` is at
most the volume of this section. -/
theorem IsFullyShifted.sum_cellWeight_le [Fintype ι] {A : Set (ι → ℝ)} (hA : IsFullyShifted A)
    (S : Finset ι) {F : Finset (ι → ℤ)} (hF : ∀ z ∈ F, z ∈ integerPoints A) :
    ∑ z ∈ F, cellWeight S z ≤ sectionVolume S A := by
  classical
  let r : (ι → ℤ) → S → ℤ := fun z i => z i
  let G := F.filter fun z => (∀ i ∉ S, z i = 0) ∧ ∀ j : S, 0 < tailSum (fun i : S => z i) j
  have hr : Set.InjOn r G := fun z hz w hw h => by
    have h1 := (mem_filter.1 hz).2.1
    have h2 := (mem_filter.1 hw).2.1
    ext i
    by_cases hi : i ∈ S
    · exact congrFun h ⟨i, hi⟩
    · rw [h1 i hi, h2 i hi]
  have h1 : ∑ z ∈ F, cellWeight S z = ∑ y ∈ G.image r, (stabCard (tailSum y) : ℝ)⁻¹ := by
    rw [sum_image hr, sum_filter]
    exact sum_congr rfl fun z _ => by rw [cellWeight]; congr
  rw [h1]
  refine (hA.coordSection S).sum_inv_stabCard_le fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
  obtain ⟨h2, h3, h4⟩ := mem_filter.1 hz
  refine ⟨?_, h4⟩
  have h5 : (fun i => (z i : ℝ)) ∈ A := hF z h2
  change extendZero S _ ∈ A
  convert h5 using 1
  ext i
  by_cases hi : i ∈ S
  · simp [extendZero_apply, hi, r]
  · simp [extendZero_apply, hi, h3 i hi]

/-- The cumulative coordinates of the restriction of `z` to `S`. -/
theorem tailSum_subtype (S : Finset ι) (z : ι → ℤ) (j : S) :
    tailSum (fun i : S => z i) j = ∑ i ∈ S with (j : ι) ≤ i, z i := by
  rw [tailSum, sum_filter, sum_filter, ← sum_coe_sort S]
  exact sum_congr rfl fun i _ => by simp only [Subtype.coe_le_coe]

private theorem sum_ge_eq_iff (hz : 0 ≤ z) {s s' : ι} (h : s ≤ s') :
    ∑ i ∈ S with s ≤ i, z i = ∑ i ∈ S with s' ≤ i, z i ↔ ∀ t ∈ S, z t ≠ 0 → s ≤ t → s' ≤ t := by
  have h1 : ∑ i ∈ S with s ≤ i, z i =
      ∑ i ∈ S with s' ≤ i, z i + ∑ i ∈ S with s ≤ i ∧ ¬ s' ≤ i, z i := by
    rw [← sum_filter_add_sum_filter_not (S.filter fun i => s ≤ i) fun i => s' ≤ i, filter_filter,
      filter_filter]
    congr 2
    ext i
    simp only [mem_filter]
    exact ⟨fun hi => ⟨hi.1, hi.2.2⟩, fun hi => ⟨hi.1, h.trans hi.2, hi.2⟩⟩
  rw [h1, add_eq_left, sum_eq_zero_iff_of_nonneg fun i _ => hz i]
  simp only [mem_filter, and_imp]
  constructor
  · intro h2 t ht h3 h4
    by_contra h5
    exact h3 (h2 t ht h4 h5)
  · intro h2 t ht h4 h5
    by_contra h3
    exact h5 (h2 t ht h3 h4)

variable {T : Finset ι}

private theorem sum_ge_eq_iff_block (hz : 0 ≤ z) (hT : ∀ t, t ∈ T ↔ t ∈ S ∧ z t ≠ 0) {s t : ι}
    (ht : t ∈ T) : ∑ i ∈ S with s ≤ i, z i = ∑ i ∈ S with t ≤ i, z i ↔
      s ≤ t ∧ ∀ t' ∈ T, t' < t → t' < s := by
  have h1 := (hT t).1 ht
  rcases le_or_gt s t with h | h
  · rw [sum_ge_eq_iff hz h]
    refine ⟨fun h2 => ⟨h, fun t' ht' h3 => ?_⟩, fun h2 t' ht' h3 h4 => ?_⟩
    · have h4 := (hT t').1 ht'
      by_contra h5
      exact h3.not_ge (h2 t' h4.1 h4.2 (not_lt.1 h5))
    · by_contra h5
      exact (h2.2 t' ((hT t').2 ⟨ht', h3⟩) (not_le.1 h5)).not_ge h4
  · rw [eq_comm, sum_ge_eq_iff hz h.le]
    exact iff_of_false (fun h2 => h.not_ge (h2 t h1.1 h1.2 le_rfl)) fun h2 => h.not_ge h2.1

/-- The number of permutations that fix the cumulative coordinates of `z` in `S` is the product of
the factorials of the sizes of the blocks of `S` that are marked by the nonzero coordinates. -/
theorem stabCard_tailSum_eq (hz : 0 ≤ z) (hT : ∀ t, t ∈ T ↔ t ∈ S ∧ z t ≠ 0)
    (hmax : ∀ s ∈ S, ∃ t ∈ T, s ≤ t) : stabCard (tailSum fun i : S => z i) =
      ∏ t ∈ T, (S.filter fun s => s ≤ t ∧ ∀ t' ∈ T, t' < t → t' < s).card.factorial := by
  have hTS : ∀ t ∈ T, t ∈ S := fun t ht => ((hT t).1 ht).1
  rw [stabCard_eq_prod]
  symm
  refine prod_bij (fun t ht => tailSum (fun i : S => z i) ⟨t, hTS t ht⟩)
    (fun t ht => by simp) ?_ ?_ ?_
  · intro t ht t' ht' h
    rw [tailSum_subtype, tailSum_subtype] at h
    exact le_antisymm ((sum_ge_eq_iff_block hz hT ht').1 h).1
      ((sum_ge_eq_iff_block hz hT ht).1 h.symm).1
  · intro k hk
    obtain ⟨s, -, rfl⟩ := mem_image.1 hk
    obtain ⟨t₀, ht₀, hst₀⟩ := hmax s s.2
    have hne : (T.filter fun t => (s : ι) ≤ t).Nonempty := ⟨t₀, mem_filter.2 ⟨ht₀, hst₀⟩⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 (min'_mem _ hne)
    refine ⟨_, h1, ?_⟩
    rw [tailSum_subtype, tailSum_subtype, eq_comm]
    refine (sum_ge_eq_iff_block hz hT h1).2 ⟨h2, fun t' ht' h3 => ?_⟩
    by_contra h4
    exact h3.not_ge (min'_le _ _ (mem_filter.2 ⟨ht', not_lt.1 h4⟩))
  · intro t ht
    congr 1
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      ⟨fun s => ⟨⟨s, (mem_filter.1 s.2).1⟩, ?_⟩, fun s => ⟨s.1, mem_filter.2 ⟨s.1.2, ?_⟩⟩,
        fun _ => rfl, fun _ => rfl⟩
    · rw [tailSum_subtype, tailSum_subtype]
      exact (sum_ge_eq_iff_block hz hT ht).2 (mem_filter.1 s.2).2
    · have h : tailSum (fun i : S => z i) s.1 = tailSum (fun i : S => z i) ⟨t, hTS t ht⟩ := s.2
      exact (sum_ge_eq_iff_block hz hT ht).1
        ((tailSum_subtype S z _).symm.trans (h.trans (tailSum_subtype S z _)))

/-- **The volume of the cell of an integer point with the support `T`** in the section of `S`: for
`T = {s_{r_1} < ⋯ < s_{r_l}} ⊆ S = {s_1 < ⋯ < s_d}` with the same largest element the product of
the numbers `1 / (r_h - r_{h-1})!`, where `r_0 = 0`, and `0` for other `T`. The number
`r_h - r_{h-1}` is the number of elements `s ≤ s_{r_h}` of `S` that are greater than all smaller
elements of `T`. -/
noncomputable def blockCoeff (S T : Finset ι) : ℝ :=
  open scoped Classical in
  if T ⊆ S ∧ ∀ s ∈ S, ∃ t ∈ T, s ≤ t then
    ∏ t ∈ T, (((S.filter fun s => s ≤ t ∧ ∀ t' ∈ T, t' < t → t' < s).card.factorial : ℕ) : ℝ)⁻¹
  else 0

/-- The volume of the cell of a nonnegative integer point depends only on its support. -/
theorem cellWeight_eq_blockCoeff (hz : 0 ≤ z) {T : Finset ι} (hT : ∀ i, i ∈ T ↔ z i ≠ 0) :
    cellWeight S z = blockCoeff S T := by
  have h1 : (∀ i ∉ S, z i = 0) ↔ T ⊆ S :=
    ⟨fun h i hi => by by_contra h2; exact (hT i).1 hi (h i h2),
      fun h i hi => by by_contra h2; exact hi (h ((hT i).2 h2))⟩
  have h2 (h : T ⊆ S) : (∀ j : S, 0 < tailSum (fun i : S => z i) j) ↔ ∀ s ∈ S, ∃ t ∈ T, s ≤ t := by
    simp only [tailSum_subtype, Subtype.forall]
    refine forall₂_congr fun j hj => ?_
    constructor
    · intro h3
      obtain ⟨t, ht, h4⟩ := exists_ne_zero_of_sum_ne_zero h3.ne'
      exact ⟨t, (hT t).2 h4, (mem_filter.1 ht).2⟩
    · rintro ⟨t, ht, h3⟩
      exact sum_pos' (fun i _ => hz i) ⟨t, mem_filter.2 ⟨h ht, h3⟩,
        lt_of_le_of_ne (hz t) (Ne.symm ((hT t).1 ht))⟩
  rw [cellWeight, blockCoeff]
  by_cases h4 : T ⊆ S
  swap
  · rw [ite_eq_right fun h => h4 (h1.1 h.1), ite_eq_right fun h => h4 h.1]
  by_cases h5 : ∀ s ∈ S, ∃ t ∈ T, s ≤ t
  swap
  · rw [ite_eq_right fun h => h5 ((h2 h4).1 h.2), ite_eq_right fun h => h5 h.2]
  rw [ite_eq_left ⟨h1.2 h4, (h2 h4).2 h5⟩, ite_eq_left ⟨h4, h5⟩, stabCard_tailSum_eq hz (T := T)
    (fun t => ⟨fun h => ⟨h4 h, (hT t).1 h⟩, fun h => (hT t).2 h.2⟩) h5, Nat.cast_prod,
    ← prod_inv_distrib]

end General

variable {n : ℕ}

/-- The weight of a set of coordinates: for `S = {s_1 < ⋯ < s_k} ⊆ {1, …, n}` and `s_0 = 0` the
product of the numbers `1 / (s_j - s_{j-1})`. The indices `1, …, n` are the numbers `i + 1` for
`i : Fin n`. -/
noncomputable def sectionWeight (S : Finset (Fin n)) : ℝ := gapWeight (S.map Fin.valEmbedding)

theorem sectionWeight_pos (S : Finset (Fin n)) : 0 < sectionWeight S := gapWeight_pos _

/-- Sums over the sets of coordinates as sums over sets of natural numbers. -/
theorem sum_finset_fin (f : Finset ℕ → ℝ) :
    ∑ S : Finset (Fin n), f (S.map Fin.valEmbedding) = ∑ S ∈ (range n).powerset, f S := by
  refine sum_nbij (fun S => S.map Fin.valEmbedding) (fun S _ => ?_)
    (fun S _ T _ h => map_injective _ h) (fun U hU => ?_) fun _ _ => rfl
  · refine mem_powerset.2 fun s hs => ?_
    obtain ⟨i, _, rfl⟩ := mem_map.1 hs
    exact mem_range.2 i.2
  · have h1 := mem_powerset.1 (mem_coe.1 hU)
    refine ⟨univ.filter fun i : Fin n => (i : ℕ) ∈ U, by simp, ?_⟩
    ext s
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hs => ⟨⟨s, mem_range.1 (h1 hs)⟩, hs, rfl⟩⟩

open scoped Classical in
private theorem cellWeight_eq {z : Fin n → ℤ} (hz : 0 ≤ z) (S : Finset (Fin n)) :
    cellWeight S z = if (univ.filter fun i => z i ≠ 0).map Fin.valEmbedding ⊆ S.map Fin.valEmbedding
        ∧ ∀ s ∈ S.map Fin.valEmbedding,
          ∃ t ∈ (univ.filter fun i => z i ≠ 0).map Fin.valEmbedding, s ≤ t then
      blockWeight (S.map Fin.valEmbedding) ((univ.filter fun i => z i ≠ 0).map Fin.valEmbedding)
      else 0 := by
  set T := univ.filter fun i => z i ≠ 0
  rw [cellWeight_eq_blockCoeff hz (T := T) fun i => by simp [T], blockCoeff]
  have h1 : (T ⊆ S ∧ ∀ s ∈ S, ∃ t ∈ T, s ≤ t) ↔ T.map Fin.valEmbedding ⊆ S.map Fin.valEmbedding ∧
      ∀ s ∈ S.map Fin.valEmbedding, ∃ t ∈ T.map Fin.valEmbedding, s ≤ t := by
    simp only [map_subset_map, mem_map, Fin.valEmbedding_apply, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, exists_exists_and_eq_and, Fin.val_fin_le]
  by_cases h2 : T ⊆ S ∧ ∀ s ∈ S, ∃ t ∈ T, s ≤ t
  swap
  · rw [ite_eq_right h2, ite_eq_right fun h => h2 (h1.2 h)]
  rw [ite_eq_left h2, ite_eq_left (h1.1 h2), blockWeight, prod_map]
  refine prod_congr rfl fun t _ => ?_
  have h6 : markedBlock (S.map Fin.valEmbedding) (T.map Fin.valEmbedding) (Fin.valEmbedding t) =
      (S.filter fun s => s ≤ t ∧ ∀ t' ∈ T, t' < t → t' < s).map Fin.valEmbedding := by
    ext s
    simp only [markedBlock, mem_filter, mem_map, Fin.valEmbedding_apply, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, Fin.val_fin_lt]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, h7, h8⟩
      exact ⟨i, ⟨hi, h7, h8⟩, rfl⟩
    · rintro ⟨i, ⟨hi, h7, h8⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, h7, h8⟩
  rw [h6, card_map]
  congr

/-- **The weights of a nonnegative integer point** in the sections have the sum `1`. -/
theorem sum_sectionWeight_mul_cellWeight {z : Fin n → ℤ} (hz : 0 ≤ z) :
    ∑ S, sectionWeight S * cellWeight S z = 1 := by
  have h := sum_gapWeight_mul_blockWeight_range (n := n)
    (T := (univ.filter fun i => z i ≠ 0).map Fin.valEmbedding) fun s hs => by
      obtain ⟨i, _, rfl⟩ := mem_map.1 hs
      exact mem_range.2 i.2
  rw [sum_filter, ← sum_finset_fin] at h
  rw [← h]
  refine sum_congr rfl fun S _ => ?_
  rw [cellWeight_eq hz, sectionWeight, mul_ite, mul_zero]
  congr

/-- The number of integer points as a sum over the sections. -/
theorem card_eq_sum_sectionWeight {F : Finset (Fin n → ℤ)} (hF : ∀ z ∈ F, 0 ≤ z) :
    (F.card : ℝ) = ∑ S, sectionWeight S * ∑ z ∈ F, cellWeight S z := by
  simp only [mul_sum]
  rw [sum_comm, sum_congr rfl fun z hz => sum_sectionWeight_mul_cellWeight (hF z hz)]
  simp

variable {A : Set (Fin n → ℝ)}

/-- **The bound by the volumes of the sections** for the number of integer points of a fully shifted
body. The summand of the empty set is `1`. -/
theorem IsFullyShifted.ncard_integerPoints_le (hA : IsFullyShifted A) :
    ((integerPoints A).ncard : ℝ) ≤ ∑ S, sectionWeight S * sectionVolume S A := by
  have hfin := finite_integerPoints hA.isCompact.isBounded
  have h1 : ∀ z ∈ hfin.toFinset, z ∈ integerPoints A := fun z hz => hfin.mem_toFinset.1 hz
  rw [Set.ncard_eq_toFinset_card _ hfin, card_eq_sum_sectionWeight fun z hz i => by
    have : (0 : ℝ) ≤ z i := hA.nonneg _ (h1 z hz) i
    exact_mod_cast this]
  exact sum_le_sum fun S _ =>
    mul_le_mul_of_nonneg_left (hA.sum_cellWeight_le S h1) (sectionWeight_pos S).le

/-- If the bound by the volumes of the sections is an equality, then the volumes of the cells of the
integer points in every section have the volume of the section as their sum. -/
theorem IsFullyShifted.sum_cellWeight_eq (hA : IsFullyShifted A) {F : Finset (Fin n → ℤ)}
    (hF : ∀ z, z ∈ F ↔ z ∈ integerPoints A)
    (h : ∑ S, sectionWeight S * sectionVolume S A ≤ (integerPoints A).ncard) (S : Finset (Fin n)) :
    ∑ z ∈ F, cellWeight S z = sectionVolume S A := by
  have h0 : integerPoints A = F := Set.ext fun z => (hF z).symm
  rw [h0, Set.ncard_coe_finset, card_eq_sum_sectionWeight fun z hz i => by
    have : (0 : ℝ) ≤ z i := hA.nonneg _ ((hF z).1 hz) i
    exact_mod_cast this] at h
  have h1 (S : Finset (Fin n)) := mul_le_mul_of_nonneg_left
    (hA.sum_cellWeight_le S fun z hz => (hF z).1 hz) (sectionWeight_pos S).le
  have h2 := (sum_eq_sum_iff_of_le fun S _ => h1 S).1 ((sum_le_sum fun S _ => h1 S).antisymm h) S
    (mem_univ S)
  exact mul_left_cancel₀ (sectionWeight_pos S).ne' h2

end TopComb.GeometryOfNumbers

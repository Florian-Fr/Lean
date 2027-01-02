module

public import TopComb.GeometryOfNumbers.SectionVolumeBounds

/-!
# Lattice cells and the volumes of the coordinate sections

Section 4 of arXiv:2610.41125. Sets `S ⊆ {1, …, n}` are finite sets of indices in `Fin n`, where
`i : Fin n` stands for the number `i + 1`.

* `supportCount A T`: the number `N_T` of integer points of `A` with the support `T`;
* `card_eq_one_add_sum_supportCount`: `G(A) = 1 + ∑ T ≠ ∅, N_T`;
* `lemma_4_1`: `V_S ≥ ∑ T ≠ ∅, c(S, T) N_T`;
* `equation_4_5`: `∑ S ≠ ∅, w_S c(S, T) = 1` for `T ≠ ∅`;
* `proposition_4_2`: `G(A) ≤ 1 + ∑ S ≠ ∅, w_S V_S`;
* `lemma_4_3`: `V_S ≤ n! / |S|! * vol A * ∏ j ∉ S, a_j⁻¹`;
* `equation_4_6`: the combination of the last two bounds.

The coefficient `c(S, T)` is `TopComb.GeometryOfNumbers.blockCoeff S T`, the weight `w_S` is
`TopComb.GeometryOfNumbers.sectionWeight S`, and `V_S` is
`TopComb.GeometryOfNumbers.sectionVolume S A`.
-/

@[expose] public section

open MeasureTheory Finset TopComb.GeometryOfNumbers

namespace LatticePointBounds

variable {n : ℕ} {A : Set (Fin n → ℝ)}

/-- The number `N_T` of the integer points `x` of `A` with `{i | x i > 0} = T`. -/
noncomputable def supportCount (A : Set (Fin n → ℝ)) (T : Finset (Fin n)) : ℕ :=
  {z ∈ integerPoints A | ∀ i, 0 < z i ↔ i ∈ T}.ncard

/-- Sums over a finite set of integer points, arranged by the supports. -/
theorem sum_eq_sum_supportCount {F : Finset (Fin n → ℤ)}
    (hF : ∀ z, z ∈ F ↔ z ∈ integerPoints A) (g : Finset (Fin n) → ℝ) :
    ∑ z ∈ F, g (univ.filter fun i => 0 < z i) = ∑ T, g T * supportCount A T := by
  rw [← sum_fiberwise F (fun z => univ.filter fun i => 0 < z i)]
  refine sum_congr rfl fun T _ => ?_
  have h1 : {z ∈ integerPoints A | ∀ i, 0 < z i ↔ i ∈ T} =
      (F.filter fun z => (univ.filter fun i => 0 < z i) = T : Finset (Fin n → ℤ)) := by
    ext z
    simp only [Set.mem_ofPred_eq, coe_filter, hF]
    refine and_congr_right fun _ => ?_
    simp [Finset.ext_iff]
  rw [supportCount, h1, Set.ncard_coe_finset, sum_congr rfl fun z hz => by
    rw [(mem_filter.1 hz).2], sum_const, nsmul_eq_mul, mul_comm]

/-- The origin is the only integer point with empty support. -/
theorem supportCount_empty (hA : IsAntiBlocking A) : supportCount A ∅ = 1 := by
  have h1 : {z ∈ integerPoints A | ∀ i, 0 < z i ↔ i ∈ (∅ : Finset (Fin n))} = {0} := by
    ext z
    simp only [Set.mem_ofPred_eq, notMem_empty, iff_false, not_lt, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, h⟩
      refine funext fun i => le_antisymm (h i) ?_
      have h2 : (0 : ℝ) ≤ z i := hA.nonneg _ hz i
      exact_mod_cast h2
    · rintro rfl
      refine ⟨?_, fun i => le_rfl⟩
      have h2 := hA.zero_mem
      change (fun k => (((0 : Fin n → ℤ) k : ℤ) : ℝ)) ∈ A
      convert h2 using 1
      ext k; simp
  rw [supportCount, h1, Set.ncard_singleton]

/-- `G(A) = 1 + ∑ T ≠ ∅, N_T` (Section 4 of arXiv:2610.41125). -/
theorem card_eq_one_add_sum_supportCount (hA : IsAntiBlocking A) :
    (integerPoints A).ncard = 1 + ∑ T with T.Nonempty, supportCount A T := by
  have hfin := finite_integerPoints hA.isCompact.isBounded
  have h1 := sum_eq_sum_supportCount (F := hfin.toFinset) (fun z => hfin.mem_toFinset)
    fun _ => 1
  have h2 : ((integerPoints A).ncard : ℝ) = ∑ T, (supportCount A T : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ hfin]; simpa using h1
  have h3 : (integerPoints A).ncard = ∑ T, supportCount A T := by exact_mod_cast h2
  rw [h3, ← sum_filter_add_sum_filter_not univ fun T : Finset (Fin n) => T.Nonempty, add_comm]
  congr 1
  have h4 : (univ.filter fun T : Finset (Fin n) => ¬ T.Nonempty) = {∅} := by
    ext T; simp
  rw [h4, sum_singleton, supportCount_empty hA]

/-- The value of `c(S, T)` for the sets of Lemma 4.1 of arXiv:2610.41125: for `T ⊆ S` with the same
largest element it is the product of the numbers `1 / (r_h - r_{h-1})!`, where `r_h - r_{h-1}` is
the number of elements of `S` between two consecutive elements of `T`, the upper one included. -/
theorem blockCoeff_eq {S T : Finset (Fin n)} (hTS : T ⊆ S) (hmax : ∀ s ∈ S, ∃ t ∈ T, s ≤ t) :
    blockCoeff S T = ∏ t ∈ T,
      (((S.filter fun s => s ≤ t ∧ ∀ t' ∈ T, t' < t → t' < s).card.factorial : ℕ) : ℝ)⁻¹ := by
  rw [blockCoeff, ite_eq_left ⟨hTS, hmax⟩]
  exact prod_congr rfl fun t _ => by congr

/-- The coefficient `c(S, T)` is `0` if `S` is not empty and `T` is not a subset of `S` with the
same largest element. -/
theorem blockCoeff_eq_zero {S T : Finset (Fin n)} (h : ¬ (T ⊆ S ∧ ∀ s ∈ S, ∃ t ∈ T, s ≤ t)) :
    blockCoeff S T = 0 := by
  rw [blockCoeff, ite_eq_right h]

/-- **Lemma 4.1 of arXiv:2610.41125**: `V_S ≥ ∑ T ≠ ∅, c(S, T) N_T` for a fully shifted body `A`
and a nonempty set `S` of coordinates. -/
theorem lemma_4_1 (hA : IsFullyShifted A) {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∑ T with T.Nonempty, blockCoeff S T * supportCount A T ≤ sectionVolume S A := by
  have hfin := finite_integerPoints hA.isCompact.isBounded
  have h1 := sum_eq_sum_supportCount (F := hfin.toFinset)
    (fun z => hfin.mem_toFinset) fun T => blockCoeff S T
  have h2 : ∑ T with T.Nonempty, blockCoeff S T * supportCount A T =
      ∑ T, blockCoeff S T * supportCount A T := by
    refine sum_subset (filter_subset _ _) fun T _ hT => ?_
    have h3 : T = ∅ := by simpa using hT
    obtain ⟨s, hs⟩ := hS
    rw [blockCoeff_eq_zero fun h => ?_, zero_mul]
    obtain ⟨t, ht, -⟩ := h.2 s hs
    simp [h3] at ht
  rw [h2, ← h1]
  refine le_trans (le_of_eq (sum_congr rfl fun z hz => ?_))
    (hA.sum_cellWeight_le S (F := hfin.toFinset) fun z hz => hfin.mem_toFinset.1 hz)
  have h3 : 0 ≤ z := fun i => by
    have : (0 : ℝ) ≤ z i := hA.nonneg _ (hfin.mem_toFinset.1 hz) i
    exact_mod_cast this
  exact (cellWeight_eq_blockCoeff h3 fun i => by
    rw [mem_filter, and_iff_right (mem_univ i)]
    exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (h3 i) h.symm⟩).symm

/-- **Equation (4.5) of arXiv:2610.41125**: `∑ S ≠ ∅, w_S c(S, T) = 1` for every nonempty `T`. -/
theorem equation_4_5 {T : Finset (Fin n)} (hT : T.Nonempty) :
    ∑ S with S.Nonempty, sectionWeight S * blockCoeff S T = 1 := by
  let z : Fin n → ℤ := fun i => if i ∈ T then 1 else 0
  have hz : 0 ≤ z := fun i => by simp only [z]; split_ifs <;> simp
  have h1 (S : Finset (Fin n)) : cellWeight S z = blockCoeff S T :=
    cellWeight_eq_blockCoeff hz fun i => by simp [z]
  have h2 := sum_sectionWeight_mul_cellWeight hz
  simp only [h1] at h2
  rw [← h2]
  refine sum_subset (filter_subset _ _) fun S _ hS => ?_
  have h3 : S = ∅ := by simpa using hS
  rw [blockCoeff_eq_zero, mul_zero]
  rintro ⟨h4, -⟩
  rw [h3, subset_empty] at h4
  exact hT.ne_empty h4

/-- **Proposition 4.2 of arXiv:2610.41125**: `G(A) ≤ 1 + ∑ S ≠ ∅, w_S V_S` for a fully shifted
body `A`. -/
theorem proposition_4_2 (hA : IsFullyShifted A) : ((integerPoints A).ncard : ℝ) ≤
    1 + ∑ S with S.Nonempty, sectionWeight S * sectionVolume S A := by
  refine hA.ncard_integerPoints_le.trans_eq ?_
  rw [← sum_filter_add_sum_filter_not univ fun S : Finset (Fin n) => S.Nonempty, add_comm]
  congr 1
  have h4 : (univ.filter fun S : Finset (Fin n) => ¬ S.Nonempty) = {∅} := by
    ext S; simp
  rw [h4, sum_singleton, sectionVolume_empty hA.zero_mem, mul_one, sectionWeight, map_empty,
    gapWeight_empty]

/-- **Lemma 4.3 of arXiv:2610.41125**: `V_S ≤ n! / |S|! * vol A * ∏ j ∉ S, a_j⁻¹` for an
anti-blocking body `A`; here `V_∅ = 1`. -/
theorem lemma_4_3 (hA : IsAntiBlocking A) (S : Finset (Fin n)) : sectionVolume S A ≤
    n.factorial / S.card.factorial * volume.real A * ∏ j ∈ Sᶜ, (intercept A j)⁻¹ := by
  have h1 := hA.sectionVolume_mul_prod_le S
  have h2 : 0 < ∏ j ∈ Sᶜ, intercept A j := prod_pos fun j _ => hA.intercept_pos j
  have h3 : (0 : ℝ) < S.card.factorial := by exact_mod_cast S.card.factorial_pos
  rw [Fintype.card_fin] at h1
  rw [prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ h2, div_mul_eq_mul_div, le_div_iff₀ h3]
  linarith

/-- The value `V_∅ = 1`. -/
theorem sectionVolume_empty_eq_one (hA : IsAntiBlocking A) : sectionVolume ∅ A = 1 :=
  sectionVolume_empty hA.zero_mem

/-- **Equation (4.6) of arXiv:2610.41125** for a fully shifted body `A`. -/
theorem equation_4_6 (hA : IsFullyShifted A) :
    ((integerPoints A).ncard : ℝ) ≤ ∑ S, sectionWeight S * sectionVolume S A ∧
      ∑ S, sectionWeight S * sectionVolume S A ≤
        n.factorial * volume.real A / (∏ i, intercept A i) *
        ∑ S, sectionWeight S / S.card.factorial * ∏ i ∈ S, intercept A i :=
  ⟨hA.ncard_integerPoints_le, hA.sum_sectionVolume_le⟩

end LatticePointBounds

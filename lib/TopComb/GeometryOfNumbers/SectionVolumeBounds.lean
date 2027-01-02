module

public import TopComb.GeometryOfNumbers.LatticePointsBySections

/-!
# The number of integer points of a fully shifted body

For a fully shifted body `A` in `ℝ^n` with the intercepts `a_1 ≥ ⋯ ≥ a_n` and the volume `V` the
number of integer points is at most `V * ∏ i, (1 + i / a_i)`.

* `sum_sectionWeight_le`: the sum of `w_S / |S|! * ∏ i ∈ S, a_i` is at most `∏ i, (1 + a_i / i)`;
* `IsAntiBlocking.sectionVolume_le`: the volume of a section compared with the volume of the body;
* `IsFullyShifted.ncard_integerPoints_le_prod`: **the bound for the number of integer points**;
* `IsFullyShifted.factorial_mul_sectionVolume_eq`, `IsFullyShifted.sum_cellWeight_eq_of_le`: the
  volumes of the sections and the sums of the volumes of the cells in the case of equality.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), Lemma 4.3, Corollary 5.2 and Section 6.1.
-/

@[expose] public section

open Finset Function MeasureTheory

namespace TopComb.GeometryOfNumbers

variable {n : ℕ} {A B : Set (Fin n → ℝ)}

/-- **The weighted sum over all sets of coordinates** for a nonincreasing nonnegative vector. -/
theorem sum_sectionWeight_le {a : Fin n → ℝ} (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) :
    ∑ S, sectionWeight S / S.card.factorial * ∏ i ∈ S, a i ≤ ∏ i : Fin n, (1 + a i / (i + 1)) := by
  let a' : ℕ → ℝ := fun i => if h : i < n then a ⟨i, h⟩ else 0
  have h1 (i : Fin n) : a' i = a i := by simp [a']
  have h2 : Antitone a' := fun i j hij => by
    by_cases hj : j < n
    · have h : i < n := hij.trans_lt hj
      simp only [a', dite_eq_left h, dite_eq_left hj]
      exact ha hij
    · simp only [a', dite_eq_right hj]
      split_ifs
      · exact ha0 _
      · exact le_rfl
  have h3 : ∀ i, 0 ≤ a' i := fun i => by
    simp only [a']
    split_ifs
    · exact ha0 _
    · exact le_rfl
  have h4 := sum_powerset_gapWeight_le h2 h3 n
  rw [← sum_finset_fin, ← Fin.prod_univ_eq_prod_range (fun i => 1 + a' i / ((i : ℝ) + 1))] at h4
  simpa only [card_map, prod_map, Fin.valEmbedding_apply, h1, sectionWeight] using h4

/-- The volume of a section: `V_S ≤ n! * V / ∏ a_i * (∏ i ∈ S, a_i) / |S|!`. -/
theorem IsAntiBlocking.sectionVolume_le (hB : IsAntiBlocking B) (S : Finset (Fin n)) :
    sectionVolume S B ≤ n.factorial * volume.real B / (∏ i, intercept B i) *
      ((∏ i ∈ S, intercept B i) / S.card.factorial) := by
  have h1 := hB.sectionVolume_mul_prod_le S
  have h2 : ∏ i, intercept B i = (∏ i ∈ S, intercept B i) * ∏ i ∈ Sᶜ, intercept B i :=
    (prod_mul_prod_compl S _).symm
  have h3 : 0 < ∏ i ∈ S, intercept B i := prod_pos fun i _ => hB.intercept_pos i
  have h4 : 0 < ∏ i ∈ Sᶜ, intercept B i := prod_pos fun i _ => hB.intercept_pos i
  have h5 : (0 : ℝ) < S.card.factorial := by exact_mod_cast S.card.factorial_pos
  rw [Fintype.card_fin] at h1
  rw [h2, div_mul_div_comm, le_div_iff₀ (by positivity)]
  calc _ = (S.card.factorial * sectionVolume S B * ∏ i ∈ Sᶜ, intercept B i) *
        ∏ i ∈ S, intercept B i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 h3.le

/-- The sum of the weighted volumes of the sections. -/
theorem IsAntiBlocking.sum_sectionVolume_le (hB : IsAntiBlocking B) :
    ∑ S, sectionWeight S * sectionVolume S B ≤ n.factorial * volume.real B / (∏ i, intercept B i) *
      ∑ S, sectionWeight S / S.card.factorial * ∏ i ∈ S, intercept B i := by
  rw [mul_sum]
  refine sum_le_sum fun S _ =>
    (mul_le_mul_of_nonneg_left (hB.sectionVolume_le S) (sectionWeight_pos S).le).trans_eq ?_
  ring

/-- The bound of the next theorem in two forms. -/
theorem IsAntiBlocking.factorial_mul_prod_eq (hB : IsAntiBlocking B) :
    n.factorial * volume.real B / (∏ i, intercept B i) *
        ∏ i : Fin n, (1 + intercept B i / (i + 1)) =
      volume.real B * ∏ i : Fin n, (1 + (i + 1) / intercept B i) := by
  have h1 : (n.factorial : ℝ) = ∏ i : Fin n, ((i : ℝ) + 1) := by
    rw [Fin.prod_univ_eq_prod_range (fun i => (i : ℝ) + 1) n, ← prod_range_add_one_eq_factorial]
    push_cast
    rfl
  have h2 : ∏ i, intercept B i ≠ 0 := (prod_pos fun i _ => hB.intercept_pos i).ne'
  rw [h1, div_mul_eq_mul_div, div_eq_iff h2, mul_right_comm, ← prod_mul_distrib, mul_comm,
    mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have h3 := (hB.intercept_pos i).ne'
  have h4 : (i : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- **The number of integer points of a fully shifted body** with the intercepts `a_1 ≥ ⋯ ≥ a_n` is
at most the volume times `∏ i, (1 + i / a_i)`. -/
theorem IsFullyShifted.ncard_integerPoints_le_prod (hA : IsFullyShifted A) :
    ((integerPoints A).ncard : ℝ) ≤
      volume.real A * ∏ i : Fin n, (1 + (i + 1) / intercept A i) := by
  have hpos : 0 ≤ n.factorial * volume.real A / ∏ i, intercept A i :=
    div_nonneg (by positivity) (prod_nonneg fun i _ => hA.intercept_nonneg i)
  rw [← hA.factorial_mul_prod_eq]
  exact hA.ncard_integerPoints_le.trans (hA.sum_sectionVolume_le.trans
    (mul_le_mul_of_nonneg_left (sum_sectionWeight_le hA.antitone_intercept
      hA.intercept_nonneg) hpos))

/-- In the case of equality all volumes of sections are those of a simplex:
`|S|! * V_S = ∏ i ∈ S, a_i`. -/
theorem IsFullyShifted.factorial_mul_sectionVolume_eq (hA : IsFullyShifted A)
    (h : volume.real A * ∏ i : Fin n, (1 + (i + 1) / intercept A i) ≤ (integerPoints A).ncard)
    (S : Finset (Fin n)) : S.card.factorial * sectionVolume S A = ∏ i ∈ S, intercept A i := by
  have hpos : 0 ≤ n.factorial * volume.real A / ∏ i, intercept A i :=
    div_nonneg (by positivity) (prod_nonneg fun i _ => hA.intercept_nonneg i)
  rw [← hA.factorial_mul_prod_eq] at h
  have h1 := (mul_le_mul_of_nonneg_left (sum_sectionWeight_le hA.antitone_intercept
    hA.intercept_nonneg) hpos).trans (h.trans hA.ncard_integerPoints_le)
  rw [mul_sum] at h1
  have h2 (S : Finset (Fin n)) : sectionWeight S * sectionVolume S A ≤
      n.factorial * volume.real A / (∏ i, intercept A i) *
        (sectionWeight S / S.card.factorial * ∏ i ∈ S, intercept A i) :=
    (mul_le_mul_of_nonneg_left (hA.sectionVolume_le S) (sectionWeight_pos S).le).trans_eq (by ring)
  have h3 (S : Finset (Fin n)) := (sum_eq_sum_iff_of_le fun S _ => h2 S).1
    ((sum_le_sum fun S _ => h2 S).antisymm h1) S (mem_univ S)
  have h4 (S : Finset (Fin n)) : S.card.factorial * sectionVolume S A =
      n.factorial * volume.real A / (∏ i, intercept A i) * ∏ i ∈ S, intercept A i := by
    have h5 : (S.card.factorial : ℝ) ≠ 0 := by exact_mod_cast S.card.factorial_ne_zero
    refine mul_left_cancel₀ (sectionWeight_pos S).ne' ?_
    rw [mul_left_comm, h3 S]
    field_simp
  have h5 := h4 ∅
  rw [sectionVolume_empty hA.zero_mem] at h5
  simp only [card_empty, Nat.factorial_zero, Nat.cast_one, prod_empty, mul_one] at h5
  rw [h4 S, ← h5, one_mul]

/-- In the case of equality the cells of the integer points fill all sections. -/
theorem IsFullyShifted.sum_cellWeight_eq_of_le (hA : IsFullyShifted A) {F : Finset (Fin n → ℤ)}
    (hF : ∀ z, z ∈ F ↔ z ∈ integerPoints A)
    (h : volume.real A * ∏ i : Fin n, (1 + (i + 1) / intercept A i) ≤ (integerPoints A).ncard)
    (S : Finset (Fin n)) : ∑ z ∈ F, cellWeight S z = sectionVolume S A := by
  have hpos : 0 ≤ n.factorial * volume.real A / ∏ i, intercept A i :=
    div_nonneg (by positivity) (prod_nonneg fun i _ => hA.intercept_nonneg i)
  rw [← hA.factorial_mul_prod_eq] at h
  exact hA.sum_cellWeight_eq hF (hA.sum_sectionVolume_le.trans ((mul_le_mul_of_nonneg_left
    (sum_sectionWeight_le hA.antitone_intercept hA.intercept_nonneg) hpos).trans h)) S

end TopComb.GeometryOfNumbers

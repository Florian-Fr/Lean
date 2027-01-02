module

public import TopComb.GeometryOfNumbers.FullyShiftedReduction
public import TopComb.GeometryOfNumbers.StandardSimplices

/-!
# Equality in the bound for the number of integer points

Let `B` be an anti-blocking body in `ℝ^n` with the volume `V` whose intercepts are at least
`r_1 ≥ ⋯ ≥ r_n > 0`. Then `B` has at most `V * ∏ i, (1 + i / r_i)` integer points, and equality
implies that `B` is the simplex `{x ≥ 0 | ∑ i, x i ≤ m}` for a positive integer `m`.

* `IsAntiBlocking.ncard_integerPoints_le_prod`: **the bound**;
* `IsFullyShifted.intercept_le_floor`, `IsFullyShifted.intercept_le_of_equality`: in the case of
  equality for a fully shifted body the intercepts are integers, and all of them are equal;
* `IsAntiBlocking.exists_eq_cornerSimplex`: **the case of equality**.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), Lemma 6.1.
-/

@[expose] public section

open Finset Function MeasureTheory

namespace TopComb.GeometryOfNumbers

variable {n : ℕ} {A B : Set (Fin n → ℝ)} {r : Fin n → ℝ}

private theorem prod_le_prod_of_le {a r : Fin n → ℝ} (hr0 : ∀ i, 0 < r i) (h : ∀ i, r i ≤ a i) :
    ∏ i : Fin n, (1 + ((i : ℝ) + 1) / a i) ≤ ∏ i : Fin n, (1 + ((i : ℝ) + 1) / r i) := by
  refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
  · have := (hr0 i).trans_le (h i)
    positivity
  · have := hr0 i
    gcongr
    exact h i

/-- **The bound for the number of integer points of an anti-blocking body** whose intercepts are at
least `r_1 ≥ ⋯ ≥ r_n > 0`. -/
theorem IsAntiBlocking.ncard_integerPoints_le_prod (hB : IsAntiBlocking B) (hr : Antitone r)
    (hr0 : ∀ i, 0 < r i) (hrB : ∀ i, r i ≤ intercept B i) :
    ((integerPoints B).ncard : ℝ) ≤ volume.real B * ∏ i : Fin n, (1 + (i + 1) / r i) := by
  obtain ⟨A, hA, hBA⟩ := exists_isFullyShifted hB
  obtain ⟨τ, hτ⟩ := hBA.exists_perm
  have h1 := le_of_antitone_of_perm hr hA.antitone_intercept τ fun k => (hrB k).trans (hτ k)
  have h2 : volume.real A = volume.real B := congrArg ENNReal.toReal hBA.volume_eq
  calc ((integerPoints B).ncard : ℝ) ≤ (integerPoints A).ncard := by exact_mod_cast hBA.ncard_le
    _ ≤ _ := hA.ncard_integerPoints_le_prod
    _ ≤ _ := by
      rw [h2]
      exact mul_le_mul_of_nonneg_left (prod_le_prod_of_le hr0 h1) measureReal_nonneg

private theorem sum_range_add_one_eq (N : ℕ) :
    ∑ j ∈ range N, ((j : ℝ) + 1) = N * (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

/-! ### Equality for fully shifted bodies -/

section Equality

variable (hA : IsFullyShifted A)
  (h : volume.real A * ∏ i : Fin n, (1 + (i + 1) / intercept A i) ≤ (integerPoints A).ncard)
include hA h

/-- In the case of equality the body is a simplex. -/
theorem IsFullyShifted.sum_div_le_one_of_equality {x : Fin n → ℝ} (hx : x ∈ A) :
    ∑ i, x i / intercept A i ≤ 1 := by
  have hL := isAntiBlocking_axialSimplex hA.intercept_pos
  have hLA := hA.axialSimplex_subset
  have h1 := hL.sectionVolume_mul_prod_le ∅
  rw [sectionVolume_empty hL.zero_mem] at h1
  simp only [card_empty, Nat.factorial_zero, Nat.cast_one, mul_one, compl_empty, one_mul] at h1
  have h2 := hA.factorial_mul_sectionVolume_eq h univ
  rw [sectionVolume_univ hA.isCompact.measurableSet, card_univ, ← prod_congr rfl fun i _ =>
    intercept_axialSimplex hA.intercept_pos i] at h2
  have h3 : volume.real A ≤ volume.real (axialSimplex (intercept A)) := by
    rw [← h2] at h1
    exact le_of_mul_le_mul_left h1 (by exact_mod_cast (Fintype.card (Fin n)).factorial_pos)
  have h4 := eq_of_subset_of_volume_le hLA hL.isCompact hA.convex hA.interior_nonempty
    ((ENNReal.toReal_le_toReal hA.isCompact.measure_lt_top.ne
      hL.isCompact.measure_lt_top.ne).1 h3)
  rw [← h4] at hx
  exact hx.2

/-- In the case of equality the intercepts are integers. -/
theorem IsFullyShifted.intercept_le_floor (i : Fin n) :
    intercept A i ≤ ⌊intercept A i⌋ := by
  have hfin := finite_integerPoints hA.isCompact.isBounded
  have hF : ∀ z, z ∈ hfin.toFinset ↔ z ∈ integerPoints A := fun z => hfin.mem_toFinset
  have h1 := hA.sum_cellWeight_eq_of_le hF h {i}
  have h2 := hA.factorial_mul_sectionVolume_eq h {i}
  simp only [card_singleton, Nat.factorial_one, Nat.cast_one, one_mul, prod_singleton] at h2
  rw [h2] at h1
  let G := hfin.toFinset.filter fun z => cellWeight {i} z ≠ 0
  have hG (z : Fin n → ℤ) (hz : z ∈ G) : (∀ j ≠ i, z j = 0) ∧ 0 < z i := by
    obtain ⟨h4, h5, -⟩ := of_cellWeight_ne_zero (mem_filter.1 hz).2
    refine ⟨fun j hj => h4 j (by simpa using hj), ?_⟩
    have h6 := h5 ⟨i, mem_singleton_self i⟩
    simpa [tailSum] using h6
  have h3 : ∑ z ∈ hfin.toFinset, cellWeight {i} z ≤ G.card := by
    rw [← sum_filter_ne_zero, card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun z _ => ?_
    exact_mod_cast cellWeight_le_one _ _
  have h4 : G.card ≤ (Icc 1 ⌊intercept A i⌋).card := by
    refine card_le_card_of_injOn (fun z => z i) (fun z hz => ?_) fun z hz w hw hzw => ?_
    · refine mem_coe.2 (mem_Icc.2 ⟨(hG z hz).2, Int.le_floor.2 ?_⟩)
      exact hA.le_intercept ((hF z).1 (mem_filter.1 hz).1) i
    · ext j
      by_cases hj : j = i
      · rw [hj]; exact hzw
      · rw [(hG z hz).1 j hj, (hG w hw).1 j hj]
  rw [Int.card_Icc, add_sub_cancel_right] at h4
  have h5 : 0 ≤ ⌊intercept A i⌋ := Int.floor_nonneg.2 (hA.intercept_nonneg i)
  calc intercept A i ≤ (G.card : ℝ) := h1 ▸ h3
    _ ≤ ((⌊intercept A i⌋.toNat : ℕ) : ℝ) := by exact_mod_cast h4
    _ = ((⌊intercept A i⌋.toNat : ℤ) : ℝ) := by push_cast; rfl
    _ = _ := by rw [Int.toNat_of_nonneg h5]

/-- In the case of equality all intercepts are equal. -/
theorem IsFullyShifted.intercept_le_of_equality {o i : Fin n} (hoi : o < i) :
    intercept A o ≤ intercept A i := by
  have hfin := finite_integerPoints hA.isCompact.isBounded
  have hF : ∀ z, z ∈ hfin.toFinset ↔ z ∈ integerPoints A := fun z => hfin.mem_toFinset
  have h1 := hA.sum_cellWeight_eq_of_le hF h {o, i}
  have h2 := hA.factorial_mul_sectionVolume_eq h {o, i}
  rw [card_pair hoi.ne, prod_pair hoi.ne] at h2
  simp only [Nat.factorial_two, Nat.cast_ofNat] at h2
  have hp := hA.intercept_pos o
  have hq := hA.intercept_pos i
  obtain ⟨N, hN⟩ : ∃ N : ℕ, intercept A i = N := by
    have h3 := (hA.intercept_le_floor h i).antisymm (Int.floor_le _)
    have h5 : 0 ≤ ⌊intercept A i⌋ := Int.floor_nonneg.2 hq.le
    refine ⟨⌊intercept A i⌋.toNat, h3.trans ?_⟩
    have h6 := Int.toNat_of_nonneg h5
    exact_mod_cast h6.symm
  set p := intercept A o
  rw [hN] at hq h2 ⊢
  let G := hfin.toFinset.filter fun z => cellWeight {o, i} z ≠ 0
  have htail (z : Fin n → ℤ) :
      tailSum (fun k : ({o, i} : Finset (Fin n)) => z k) ⟨i, by simp⟩ = z i ∧
      tailSum (fun k : ({o, i} : Finset (Fin n)) => z k) ⟨o, by simp⟩ = z o + z i := by
    constructor <;> rw [tailSum_subtype, sum_filter, sum_pair hoi.ne]
    · simp [hoi.not_ge]
    · simp [hoi.le]
  have hG (z : Fin n → ℤ) (hz : z ∈ G) : (∀ j, j ≠ o → j ≠ i → z j = 0) ∧ 0 ≤ z o ∧ 0 < z i ∧
      (z o : ℝ) / p + z i / N ≤ 1 ∧ cellWeight {o, i} z ≤ if z o = 0 then 1 / 2 else 1 := by
    obtain ⟨h4, h5, h6⟩ := of_cellWeight_ne_zero (mem_filter.1 hz).2
    have h7 := (hF z).1 (mem_filter.1 hz).1
    have h8 : (0 : ℝ) ≤ z o := hA.nonneg _ h7 o
    have h9 := hA.sum_div_le_one_of_equality h h7
    have h10 (k : Fin n) : 0 ≤ (z k : ℝ) / intercept A k :=
      div_nonneg (hA.nonneg _ h7 k) (hA.intercept_nonneg k)
    refine ⟨fun j ho hi => h4 j (by simp [ho, hi]), by exact_mod_cast h8, ?_, ?_, ?_⟩
    · rw [← (htail z).1]; exact h5 _
    · rw [← hN]
      refine le_trans (le_of_eq ?_) ((sum_le_sum_of_subset_of_nonneg (subset_univ {o, i})
        fun k _ _ => h10 k).trans h9)
      rw [sum_pair hoi.ne]
    · split_ifs with h0
      · have h11 : 2 ≤ stabCard (tailSum fun k : ({o, i} : Finset (Fin n)) => z k) := by
          refine two_le_stabCard (i := ⟨o, by simp⟩) (j := ⟨i, by simp⟩)
            (fun h => hoi.ne (congrArg Subtype.val h)) ?_
          rw [(htail z).1, (htail z).2, h0, zero_add]
        rw [h6, one_div]
        exact inv_anti₀ two_pos (by exact_mod_cast h11)
      · exact cellWeight_le_one _ _
  -- the sum over the rows `z i = j + 1`
  let K : ℕ → ℕ := fun j => ⌊p * (1 - (j + 1) / N)⌋₊
  let g : (_ : ℕ) × ℕ → ℝ := fun x => if x.2 = 0 then 1 / 2 else 1
  have h3 : ∑ z ∈ hfin.toFinset, cellWeight {o, i} z ≤
      ∑ x ∈ (range N).sigma fun j => range (K j + 1), g x := by
    rw [← sum_filter_ne_zero]
    refine sum_le_sum_of_injOn (fun z => ⟨(z i).toNat - 1, (z o).toNat⟩) ?_ ?_ ?_ ?_
    · intro z hz w hw hzw
      obtain ⟨h4, h5, h6, -⟩ := hG z hz
      obtain ⟨h4', h5', h6', -⟩ := hG w hw
      simp only [Sigma.mk.injEq, heq_eq_eq] at hzw
      ext j
      by_cases hjo : j = o
      · subst hjo; omega
      · by_cases hji : j = i
        · subst hji; omega
        · rw [h4 j hjo hji, h4' j hjo hji]
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
      obtain ⟨-, h5, h6, h7, -⟩ := hG z hz
      have h8 : (((z i).toNat - 1 : ℕ) : ℝ) + 1 = z i := by
        have : (((z i).toNat - 1 : ℕ) : ℤ) + 1 = z i := by omega
        exact_mod_cast this
      have h9 : (((z o).toNat : ℕ) : ℝ) = z o := by exact_mod_cast Int.toNat_of_nonneg h5
      have h5' : (0 : ℝ) ≤ z o := by exact_mod_cast h5
      simp only [mem_sigma, mem_range]
      refine ⟨?_, Nat.lt_succ_of_le (Nat.le_floor ?_)⟩
      · have h10 : (z i : ℝ) / N ≤ 1 := by linarith [div_nonneg h5' hp.le]
        rw [div_le_one hq] at h10
        have h11 : z i ≤ N := by exact_mod_cast h10
        omega
      · rw [h8, h9, mul_comm, ← div_le_iff₀ hp]
        linarith
    · intro z hz
      refine (hG z hz).2.2.2.2.trans (le_of_eq ?_)
      have h5 := (hG z hz).2.1
      have h6 : (z o).toNat = 0 ↔ z o = 0 := by omega
      simp only [g, h6]
    · intro x _ _
      simp only [g]
      split_ifs <;> norm_num
  have h4 : ∑ x ∈ (range N).sigma fun j => range (K j + 1), g x ≤
      ∑ j ∈ range N, (1 / 2 + p * (1 - (j + 1) / N)) := by
    rw [sum_sigma]
    refine sum_le_sum fun j hj => ?_
    have h5 : ((j : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_one hq]; exact_mod_cast mem_range.1 hj
    have h6 := Nat.floor_le (mul_nonneg hp.le (sub_nonneg.2 h5))
    rw [sum_range_succ']
    simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, sum_const, card_range,
      nsmul_eq_mul, mul_one, ite_true]
    linarith
  have h5 : ∑ j ∈ range N, (1 / 2 + p * (1 - ((j : ℝ) + 1) / N)) = N / 2 + p * (N - 1) / 2 := by
    have h6 : ∑ j ∈ range N, ((j : ℝ) + 1) = N * (N + 1) / 2 := sum_range_add_one_eq N
    have h7 (j : ℕ) : 1 / 2 + p * (1 - ((j : ℝ) + 1) / N) = (1 / 2 + p) - p / N * (j + 1) := by ring
    rw [sum_congr rfl fun j _ => h7 j, sum_sub_distrib, ← mul_sum, h6]
    simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring
  rw [h1] at h3
  have h6 := h3.trans h4
  rw [h5] at h6
  linarith

end Equality

/-- **The case of equality.** Let the intercepts of the anti-blocking body `B` be at least
`r_1 ≥ ⋯ ≥ r_n > 0`, and let `B` have at least `V * ∏ i, (1 + i / r_i)` integer points. Then `B` is
the simplex `{x ≥ 0 | ∑ i, x i ≤ m}` for a positive integer `m`, and all `r_i` are equal to `m`. -/
theorem IsAntiBlocking.exists_eq_cornerSimplex (hB : IsAntiBlocking B) (hr : Antitone r)
    (hr0 : ∀ i, 0 < r i) (hrB : ∀ i, r i ≤ intercept B i)
    (h : volume.real B * ∏ i : Fin n, (1 + (i + 1) / r i) ≤ (integerPoints B).ncard) :
    ∃ m : ℕ, 0 < m ∧ B = cornerSimplex (Fin n) m ∧ ∀ i, r i = m := by
  rcases n.eq_zero_or_pos with rfl | hn
  · refine ⟨1, one_pos, ?_, fun i => i.elim0⟩
    have h1 := (isAntiBlocking_cornerSimplex (ι := Fin 0) (m := (1 : ℕ)) (by simp)).zero_mem
    ext x
    rw [Subsingleton.elim x 0]
    exact iff_of_true hB.zero_mem h1
  obtain ⟨A, hA, hBA⟩ := exists_isFullyShifted hB
  obtain ⟨τ, hτ⟩ := hBA.exists_perm
  have h1 := le_of_antitone_of_perm hr hA.antitone_intercept τ fun k => (hrB k).trans (hτ k)
  have hV : volume.real A = volume.real B := congrArg ENNReal.toReal hBA.volume_eq
  have hV0 : 0 < volume.real A := ENNReal.toReal_pos
    (volume_ne_zero_of_interior_nonempty hA.interior_nonempty) hA.isCompact.measure_lt_top.ne
  have hAB : ((integerPoints B).ncard : ℝ) ≤ (integerPoints A).ncard := by
    exact_mod_cast hBA.ncard_le
  rw [← hV] at h
  have h2 := (mul_le_mul_of_nonneg_left (prod_le_prod_of_le hr0 h1) hV0.le).trans (h.trans hAB)
  have h3 : ∏ i : Fin n, (1 + ((i : ℝ) + 1) / r i) ≤
      ∏ i : Fin n, (1 + ((i : ℝ) + 1) / intercept A i) :=
    le_of_mul_le_mul_left (h.trans (hAB.trans hA.ncard_integerPoints_le_prod)) hV0
  have h4 (i : Fin n) : intercept A i = r i := by
    by_contra hne
    refine h3.not_gt (prod_lt_prod₀ (fun j _ => ?_) (fun j _ => ?_) ⟨i, mem_univ i, ?_⟩)
    · have := hA.intercept_pos j
      positivity
    · have := hr0 j
      gcongr
      exact h1 j
    · have := hr0 i
      have h5 : r i < intercept A i := lt_of_le_of_ne (h1 i) (Ne.symm hne)
      gcongr
  let o : Fin n := ⟨0, hn⟩
  have h5 (i : Fin n) : intercept A i = intercept A o := by
    have ho : o ≤ i := Nat.zero_le _
    refine le_antisymm (hA.antitone_intercept ho) ?_
    rcases ho.eq_or_lt with h6 | h6
    · rw [h6]
    · exact hA.intercept_le_of_equality h2 h6
  have h6 := (hA.intercept_le_floor h2 o).antisymm (Int.floor_le _)
  have h7 : 0 < ⌊intercept A o⌋ := by
    have := hA.intercept_pos o
    rw [h6] at this
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h7.le
  have hm0 : 0 < m := by omega
  have hm' : intercept A o = m := by rw [h6, hm]; simp
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  have h8 (i : Fin n) : intercept B i = m :=
    le_antisymm ((hτ i).trans_eq ((h5 _).trans hm'))
        (((h4 i).symm.trans ((h5 i).trans hm')).ge.trans
      (hrB i))
  refine ⟨m, hm0, ?_, fun i => (h4 i).symm.trans ((h5 i).trans hm')⟩
  have hS := isAntiBlocking_cornerSimplex (ι := Fin n) hm0'
  have h9 : cornerSimplex (Fin n) m ⊆ B := fun x hx => by
    refine hB.mem_of_sum_div_le_one hx.1 ?_
    rw [sum_congr rfl fun i _ => by rw [h8 i], ← sum_div, div_le_one hm0']
    exact hx.2
  refine (eq_of_subset_of_volume_le h9 hS.isCompact hB.convex hB.interior_nonempty ?_).symm
  rw [← ENNReal.toReal_le_toReal hB.isCompact.measure_lt_top.ne hS.isCompact.measure_lt_top.ne]
  change volume.real B ≤ volume.real (cornerSimplex (Fin n) m)
  have h10 := hA.factorial_mul_sectionVolume_eq h2 univ
  rw [sectionVolume_univ hA.isCompact.measurableSet, prod_congr rfl fun i _ => (h5 i).trans hm',
    prod_const, card_univ] at h10
  rw [volume_real_cornerSimplex hm0', ← hV, le_div_iff₀ (by positivity), mul_comm, h10]

end TopComb.GeometryOfNumbers

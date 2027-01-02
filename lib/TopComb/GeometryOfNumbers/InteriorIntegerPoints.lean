module

public import TopComb.GeometryOfNumbers.LatticePointsBySections

/-!
# Integer points in the interior of a fully shifted body

Let `A` be a fully shifted body in `ℝ^ι` and let `V_i` be the volume of the section of `A` with the
hyperplane `x i = 0`. The number of integer points in the interior of `A` is at least
`vol A - V_l - (∑ i ≠ l, V_i) / 2`, where `l` is the last coordinate.

* `two_mul_stabCard_le`: if two coordinates of `q` are equal, then at least twice as many
  permutations fix `q` as the vector without one of these coordinates;
* `inv_stabCard_le_cellWeight`: the corresponding comparison of cells in `A` and in a section;
* `IsFullyShifted.volume_le_ncard_interior`: **the bound for the integer points in the interior**.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), Lemma 7.1.
-/

@[expose] public section

open Finset Function MeasureTheory

namespace TopComb.GeometryOfNumbers

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- If the coordinates `i` and `j` of `q` are equal, then at least twice as many permutations fix
`q` as the vector without the coordinate `i`. -/
theorem two_mul_stabCard_le {q : ι → ℤ} {i j : ι} (hij : i ≠ j) (h : q i = q j) :
    2 * stabCard (fun k : (univ.erase i : Finset ι) => q k) ≤ stabCard q := by
  have hcard (k : ℤ) : Fintype.card {a : (univ.erase i : Finset ι) // q a = k} =
      ((univ.filter fun a => q a = k).erase i).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun a => ⟨a.1, ?_⟩, fun a => ⟨⟨a, ?_⟩, ?_⟩, fun _ => rfl,
      fun _ => rfl⟩
    · exact mem_erase.2 ⟨ne_of_mem_erase a.1.2, mem_filter.2 ⟨mem_univ _, a.2⟩⟩
    · exact mem_erase.2 ⟨ne_of_mem_erase a.2, mem_univ _⟩
    · exact (mem_filter.1 (mem_of_mem_erase a.2)).2
  have himage : univ.image (fun k : (univ.erase i : Finset ι) => q k) = univ.image q := by
    ext k
    simp only [mem_image, mem_univ, true_and, Subtype.exists, mem_erase]
    constructor
    · rintro ⟨a, _, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      by_cases ha : a = i
      · exact ⟨j, ⟨hij.symm, trivial⟩, by rw [ha, h]⟩
      · exact ⟨a, ⟨ha, trivial⟩, rfl⟩
  have hi : q i ∈ univ.image q := mem_image_of_mem _ (mem_univ i)
  rw [stabCard_eq_prod, stabCard_eq_prod, himage, ← mul_prod_erase _ _ hi, ← mul_prod_erase _ _ hi,
    ← mul_assoc]
  refine Nat.mul_le_mul ?_ (le_of_eq (prod_congr rfl fun k hk => ?_))
  · rw [hcard, card_erase_of_mem (by simp), Fintype.card_subtype]
    have h1 : 2 ≤ (univ.filter fun a => q a = q i).card := by
      rw [← card_pair hij]
      exact card_le_card fun a ha => by
        rcases mem_insert.1 ha with rfl | ha
        · simp
        · rw [mem_singleton.1 ha]; simp [h]
    have h2 := Nat.mul_factorial_pred (n := (univ.filter fun a => q a = q i).card) (by omega)
    exact (Nat.mul_le_mul_right _ h1).trans_eq h2
  · rw [hcard, erase_eq_of_notMem, Fintype.card_subtype]
    simpa using (ne_of_mem_erase hk).symm

/-- A cell of an integer point `z` with `z i = 0`, which is not the last coordinate, has at most
half of the volume of the cell of `z` in the section `x i = 0`. -/
theorem inv_stabCard_le_cellWeight {z : ι → ℤ} (hz : ∀ j, 0 < tailSum z j) {i : ι} (hi : z i = 0) :
    (stabCard (tailSum z) : ℝ)⁻¹ ≤ 1 / 2 * cellWeight (univ.erase i) z := by
  classical
  have h1 (j : (univ.erase i : Finset ι)) :
      tailSum (fun k : (univ.erase i : Finset ι) => z k) j = tailSum z j := by
    rw [tailSum_subtype, tailSum, sum_filter, sum_filter]
    refine sum_subset (subset_univ _) fun k _ hk => ?_
    have : k = i := by simpa using hk
    simp [this, hi]
  have h2 : tailSum (fun k : (univ.erase i : Finset ι) => z k) =
      fun j : (univ.erase i : Finset ι) => tailSum z j := funext h1
  -- the next coordinate
  have hne : (univ.filter fun k => i < k).Nonempty := by
    by_contra h
    have h3 := tailSum_eq z i
    rw [nextValue, dite_eq_right h, hi, add_zero] at h3
    exact (hz i).ne' h3
  have h3 : tailSum z i = tailSum z ((univ.filter fun k => i < k).min' hne) := by
    rw [tailSum_eq, hi, zero_add, nextValue, dite_eq_left hne]
  have h4 := two_mul_stabCard_le (mem_filter.1 (min'_mem _ hne)).2.ne h3
  have h5 : ∀ k ∉ (univ.erase i : Finset ι), z k = 0 := fun k hk => by
    have : k = i := by simpa using hk
    rw [this, hi]
  rw [cellWeight, ite_eq_left ⟨h5, fun j => by rw [h1]; exact hz j⟩, h2, one_div, ← mul_inv]
  exact inv_anti₀ (mul_pos two_pos (by exact_mod_cast stabCard_pos _)) (by exact_mod_cast h4)

/-- **The integer points in the interior of a fully shifted body.** Let `l` be the last coordinate.
The volume of `A` is at most the number of integer points in the interior plus the volume of the
section `x l = 0` and half of the volumes of the sections `x i = 0`, `i ≠ l`. -/
theorem IsFullyShifted.volume_le_ncard_interior {A : Set (ι → ℝ)} (hA : IsFullyShifted A) {l : ι}
    (hl : ∀ i, i ≤ l) :
    volume.real A ≤ (integerPoints (interior A)).ncard + sectionVolume (univ.erase l) A +
      1 / 2 * ∑ i ∈ univ.erase l, sectionVolume (univ.erase i) A := by
  classical
  have hfin := finite_integerPoints hA.isCompact.isBounded
  have hfin' := hfin.subset (integerPoints_mono interior_subset)
  let Q := hfin.toFinset.filter fun z => (∀ j, 0 < tailSum z j) ∧
    ((∀ i, 0 < z i) → z ∈ integerPoints (interior A))
  have htail (x : ι → ℝ) : tailSum x l = x l := by
    rw [tailSum, sum_eq_single l (fun j hj hne => absurd
      (le_antisymm (hl j) (mem_filter.1 hj).2) hne) fun h => absurd (by simp) h]
  have htailZ (z : ι → ℤ) : tailSum z l = z l := by
    rw [tailSum, sum_eq_single l (fun j hj hne => absurd
      (le_antisymm (hl j) (mem_filter.1 hj).2) hne) fun h => absurd (by simp) h]
  -- the cells above the points of `Q` cover the part `x l > 1`
  have hcov : tailSum '' (A ∩ {x | 1 < x l}) ⊆
      (⋃ z ∈ Q, sortedCell Int.floor (tailSum z)) ∪ ⋃ (j) (k : ℤ), {u : ι → ℝ | u j = k} := by
    rintro _ ⟨x, ⟨hxA, hxl⟩, rfl⟩
    by_cases hint : ∃ j, ∃ k : ℤ, tailSum x j = k
    · obtain ⟨j, k, hjk⟩ := hint
      exact Or.inr (Set.mem_iUnion₂.2 ⟨j, k, hjk⟩)
    left
    push Not at hint
    have hx0 := hA.nonneg x hxA
    have hanti := antitone_tailSum hx0
    let z : ι → ℤ := tailDiff fun j => ⌊tailSum x j⌋
    have hzt (j : ι) : tailSum z j = ⌊tailSum x j⌋ := congrFun (tailSum_tailDiff _) j
    have hpos (j : ι) : 0 < tailSum z j := by
      have h1 : 1 ≤ tailSum x j := by
        have h2 := hanti (hl j)
        rw [htail] at h2
        exact hxl.le.trans h2
      rw [hzt]
      exact Int.lt_iff_add_one_le.2 (Int.le_floor.2 (by simpa using h1))
    have hzcast : (fun i => (z i : ℝ)) = tailDiff fun j => (⌊tailSum x j⌋ : ℝ) := by
      refine tailSum_injective (funext fun j => ?_)
      rw [tailSum_intCast, hzt, tailSum_tailDiff]
    have hz0 : (0 : ι → ℝ) ≤ fun i => (z i : ℝ) := by
      rw [hzcast]
      refine tailDiff_nonneg (fun i j hij => ?_) fun j => ?_
      · exact Int.cast_le.2 (Int.floor_mono (hanti hij))
      · have h1 := hpos j
        rw [hzt] at h1
        have h2 : (0 : ℝ) < ⌊tailSum x j⌋ := by exact_mod_cast h1
        exact h2.le
    have hzA : z ∈ integerPoints A := hA.mem_of_tailSum_le hxA hz0 fun j => by
      rw [tailSum_intCast, hzt]; exact Int.floor_le _
    refine Set.mem_iUnion₂.2 ⟨z, mem_filter.2 ⟨hfin.mem_toFinset.2 hzA, hpos, fun hz => ?_⟩,
      hanti, fun j => (hzt j).symm⟩
    -- an integer point with positive coordinates lies in the interior
    have hz' (i : ι) : (0 : ℝ) < z i := by exact_mod_cast hz i
    obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ∀ j, (⌊tailSum x j⌋ : ℝ) + Fintype.card ι * ε ≤ tailSum x j := by
      obtain ⟨j₀, hj₀⟩ := @Finite.exists_min _ _ _ ⟨l⟩ _ fun j => Int.fract (tailSum x j)
      have h1 : 0 < Int.fract (tailSum x j₀) :=
        Int.fract_pos.2 (hint j₀ _)
      refine ⟨Int.fract (tailSum x j₀) / (Fintype.card ι + 1), by positivity, fun j => ?_⟩
      have h2 : (Fintype.card ι : ℝ) * (Int.fract (tailSum x j₀) / (Fintype.card ι + 1)) ≤
          Int.fract (tailSum x j₀) := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      have h3 := Int.floor_add_fract (tailSum x j)
      linarith [hj₀ j]
    refine hA.mem_interior_iff.2 ⟨hz', ε, hε, hA.mem_of_tailSum_le hxA
      (fun i => add_nonneg (hz0 i) hε.le) fun j => ?_⟩
    have h1 : tailSum (fun i => (z i : ℝ) + ε) j =
        tailSum (fun i => (z i : ℝ)) j + (univ.filter fun i => j ≤ i).card * ε := by
      rw [tailSum, tailSum, sum_add_distrib, sum_const, nsmul_eq_mul]
    rw [h1, tailSum_intCast, hzt]
    refine le_trans ?_ (hε' j)
    gcongr
    exact card_le_univ _
  have hnull : volume (⋃ (j) (k : ℤ), {u : ι → ℝ | u j = k}) = 0 :=
    measure_iUnion_null fun j => measure_iUnion_null fun k =>
      Measure.pi_hyperplane (fun _ => volume) j _
  have hQanti (z : ι → ℤ) (hz : z ∈ Q) : 0 ≤ z := fun i => by
    have h1 : (0 : ℝ) ≤ z i := hA.nonneg _ (hfin.mem_toFinset.1 (mem_filter.1 hz).1) i
    exact_mod_cast h1
  have hcell (z : ι → ℤ) (hz : z ∈ Q) := volume_sortedCell_mul_stabCard (ι := ι) Int.floor_mono
    (fun k => by rw [Int.preimage_floor_singleton]; simp) (antitone_tailSum (hQanti z hz))
  have hcellfin (z : ι → ℤ) (hz : z ∈ Q) :
      volume (sortedCell Int.floor (tailSum z)) ≠ ⊤ := fun h3 => by
    have h4 := hcell z hz
    rw [h3, ENNReal.top_mul (by exact_mod_cast (stabCard_pos _).ne')] at h4
    exact ENNReal.top_ne_one h4
  have h1 : volume.real (A ∩ {x | 1 < x l}) ≤ ∑ z ∈ Q, (stabCard (tailSum z) : ℝ)⁻¹ := by
    have h2 : volume (A ∩ {x | 1 < x l}) ≤ ∑ z ∈ Q, volume (sortedCell Int.floor (tailSum z)) := by
      rw [← volume_tailSum_image]
      refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
      rw [hnull, add_zero]
      exact measure_biUnion_finset_le _ _
    have h3 := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hcellfin) h2
    rw [ENNReal.toReal_sum hcellfin] at h3
    refine h3.trans_eq (sum_congr rfl fun z hz => ?_)
    exact volume_real_sortedCell_floor (antitone_tailSum (hQanti z hz))
  -- the points with positive coordinates and the other points
  have h2 : ∑ z ∈ Q, (stabCard (tailSum z) : ℝ)⁻¹ ≤ (integerPoints (interior A)).ncard +
      1 / 2 * ∑ i ∈ univ.erase l, sectionVolume (univ.erase i) A := by
    rw [← sum_filter_add_sum_filter_not Q fun z => ∀ i, 0 < z i]
    refine add_le_add ?_ ?_
    · rw [Set.ncard_eq_toFinset_card _ hfin', card_eq_sum_ones, Nat.cast_sum]
      refine le_trans (sum_le_sum fun z _ => ?_) (sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
        fun _ _ _ => by simp)
      · rw [Nat.cast_one]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast stabCard_pos _)
      · obtain ⟨h3, h4⟩ := mem_filter.1 hz
        exact hfin'.mem_toFinset.2 ((mem_filter.1 h3).2.2 h4)
    · calc _ ≤ ∑ z ∈ hfin.toFinset, 1 / 2 * ∑ i ∈ univ.erase l, cellWeight (univ.erase i) z := by
            refine le_trans (sum_le_sum fun z hz => ?_) (sum_le_sum_of_subset_of_nonneg
              ((filter_subset _ _).trans (filter_subset _ _)) fun z _ _ => mul_nonneg (by norm_num)
                (sum_nonneg fun i _ => cellWeight_nonneg _ _))
            obtain ⟨h3, h4⟩ := mem_filter.1 hz
            push Not at h4
            obtain ⟨i, hi⟩ := h4
            have hi0 : z i = 0 := le_antisymm hi (hQanti z h3 i)
            have hpos := (mem_filter.1 h3).2.1
            have hil : i ≠ l := fun h => by
              have := hpos l
              rw [htailZ, ← h, hi0] at this
              exact this.false
            refine (inv_stabCard_le_cellWeight hpos hi0).trans ?_
            gcongr
            exact single_le_sum (f := fun i => cellWeight (univ.erase i) z)
              (fun i _ => cellWeight_nonneg _ _) (mem_erase.2 ⟨hil, mem_univ i⟩)
        _ = 1 / 2 * ∑ i ∈ univ.erase l, ∑ z ∈ hfin.toFinset, cellWeight (univ.erase i) z := by
            rw [← mul_sum, sum_comm]
        _ ≤ _ := by
            gcongr with i _
            exact hA.sum_cellWeight_le _ fun z hz => hfin.mem_toFinset.1 hz
  have h3 : volume.real A ≤ volume.real (A ∩ {x | x l ≤ 1}) + volume.real (A ∩ {x | 1 < x l}) := by
    have h4 : A = (A ∩ {x | x l ≤ 1}) ∪ (A ∩ {x | 1 < x l}) := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, ← and_or_left]
      exact ⟨fun h => ⟨h, le_or_gt _ _⟩, fun h => h.1⟩
    nth_rw 1 [h4]
    exact measureReal_union_le _ _
  have h4 := hA.volume_inter_coord_le_one l
  linarith

end TopComb.GeometryOfNumbers

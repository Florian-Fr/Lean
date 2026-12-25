module

public import TopComb.ConfigurationCells.PlaneLoops

@[expose] public section

/-!
# Four points in the plane

The space `F(ℝ², 4)/𝔖₄` has mod-2 Betti numbers at most `1, 1, 1, 1` in the degrees `0, 1, 2, 3` and
no mod-2 cohomology in higher degrees (`finrank_four_le`).

The cells of `Bound` give the numbers `1, 3, 3, 1`. Let `Y` be the union of the charts of
`lowCells`; it is built from cells of the dimensions `0, 1, 1, 1, 2, 2`. The three one-dimensional
cells give three loops of `PlaneLoops`. In `Y` these loops are homotopic, and each of them is
detected by the sign class. Hence a class of `H¹(Y; 𝔽₂)` that vanishes on the first loop is zero
(`eq_zero_of_first`), so `H¹(Y; 𝔽₂)` has dimension one, and the Euler characteristic gives
`H²(Y; 𝔽₂) = 0` (`cellBound_low`). The two remaining cells have the dimensions `2` and `3`.
-/

noncomputable section

namespace TopComb.ConfigurationCells

open Module Topology
open TopComb.Height (F R H)
open TopComb.Geometry (UnorderedEuclidean)

/-- The union of the charts of `lowCells`. -/
abbrev Low : Set (UnorderedEuclidean 2 4) := chartUnion lowCells

/-- The union of the chart of the open cell and one chart of codimension one. -/
abbrev Pair (k : Fin 3) : Set (UnorderedEuclidean 2 4) := chartUnion {Pi.single k 1, 0}

/-- A class on `Low` vanishes on a subset. -/
def Vanishes (x : H Low 1) (A : Set (UnorderedEuclidean 2 4)) : Prop :=
  ∃ h : A ⊆ Low, res h 1 x = 0

variable {x : H Low 1}

theorem Vanishes.union {U W : Set (UnorderedEuclidean 2 4)} (hU : IsOpen U) (hW : IsOpen W)
    (h : finrank F (H ↥(U ∩ W) 0) = 1) (h₁ : Vanishes x U) (h₂ : Vanishes x W) :
    Vanishes x (U ∪ W) := by
  obtain ⟨hU', h₁⟩ := h₁
  obtain ⟨hW', h₂⟩ := h₂
  refine ⟨Set.union_subset hU' hW', eq_zero_of_res hU hW (fromProd_zero_surjective h) ?_ ?_⟩
  · rwa [res_res]
  · rwa [res_res]

/-- A class that vanishes on the union of the charts in `s` vanishes on the union with one further
chart, if the cell of this chart has dimension at least two. -/
theorem Vanishes.insert {s : Finset (Fin 3 → Fin 2)} {a : Fin 3 → Fin 2}
    (hs : Saturated (insert a s)) (ha : a ∉ s) (hmax : ∀ l ∈ s, codim l ≤ codim a)
    (hc : codim a = 2) (hal : a ∈ lowCells) (h : Vanishes x (chartUnion s)) :
    Vanishes x (chartUnion (insert a s)) := by
  rw [chartUnion_insert]
  refine h.union (isOpen_chartUnion s) (isOpen_chartSet a) ?_ ⟨?_, ?_⟩
  · rw [chartUnion_inter hs ha hmax, (isLink_chartSet a).finrank_eq, hc]
    rfl
  · exact Set.subset_biUnion_of_mem (u := chartSet) hal
  · have h := finrank_of_contractibleSpace (X := chartSet a) 1
    have := h.1
    have : Subsingleton (H (chartSet a) 1) := finrank_zero_iff.mp h.2
    exact Subsingleton.elim _ _

theorem codim_single (i : Fin 3) : codim (Pi.single i 1 : Fin 3 → Fin 2) = 1 := by
  revert i; unfold codim; decide

theorem eq_zero_of_codim : ∀ l : Fin 3 → Fin 2, codim l = 0 → l = 0 := by
  unfold codim; decide

theorem single_injective :
    ∀ j k : Fin 3, (Pi.single j 1 : Fin 3 → Fin 2) = Pi.single k 1 → j = k := by
  decide

theorem cellBound_pair (k : Fin 3) :
    CellBound (Pair k) (countCells ({Pi.single k 1, 0} : Finset (Fin 3 → Fin 2))) :=
  cellBound_chartUnion _ (by revert k; unfold Saturated codim; decide)

theorem countCells_pair (k : Fin 3) :
    countCells ({Pi.single k 1, 0} : Finset (Fin 3 → Fin 2)) 1 = 1 := by
  revert k; unfold countCells codim; decide

theorem codim_le_of_mem_lowCells : ∀ l ∈ lowCells, codim l ≤ 2 := by
  unfold codim; decide

theorem pair_inter {j k : Fin 3} (h : j ≠ k) : Pair j ∩ Pair k = chartSet 0 := by
  have hs (i : Fin 3) : chartSet 0 ⊆ Pair i := Set.subset_biUnion_of_mem (u := chartSet) (by simp)
  refine Set.Subset.antisymm ?_ (Set.subset_inter (hs j) (hs k))
  rintro z ⟨h₁, h₂⟩
  simp only [Pair, chartUnion, Finset.mem_insert, Finset.mem_singleton,
    Set.iUnion_iUnion_eq_or_left, Set.iUnion_iUnion_eq_left, Set.mem_union] at h₁ h₂
  rcases h₁ with ⟨p₁, hp₁, hz₁⟩ | h₁
  · rcases h₂ with ⟨p₂, hp₂, hz₂⟩ | h₂
    · obtain ⟨l, q, hq, hqz⟩ := exists_mem_cellSet z
      have h₀ := codim_le_of_proj_eq hp₁ hq (hz₁.trans hqz.symm)
      rw [codim_single] at h₀
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h₀ with h₀ | h₀
      · obtain rfl := eq_zero_of_codim l h₀
        exact cellSet_subset_chartSet 0 ⟨q, hq, hqz⟩
      · have e₁ := eq_of_proj_eq hp₁ hq (hz₁.trans hqz.symm) ((codim_single j).trans h₀.symm)
        have e₂ := eq_of_proj_eq hp₂ hq (hz₂.trans hqz.symm) ((codim_single k).trans h₀.symm)
        exact absurd (e₁.trans e₂.symm) fun e ↦ h (single_injective j k e)
    · exact h₂
  · exact h₁

theorem pair_subset (k : Fin 3) : Pair k ⊆ Low :=
  Set.biUnion_subset_biUnion_left (Finset.coe_subset.mpr (by revert k; decide))

/-- A class vanishes on the union of two charts if and only if it vanishes on a loop in it. -/
theorem vanishes_pair_iff (k : Fin 3) (b : OuterPair) (h : ∀ z, loop (z, b) ∈ Pair k)
    (h' : ∀ z, loop (z, b) ∈ Low) :
    Vanishes x (Pair k) ↔ Postnikov.pull (loopIn b h') R 1 x = 0 := by
  have he : Postnikov.pull (loopIn b h') R 1 x =
      Postnikov.pull (loopIn b h) R 1 (res (pair_subset k) 1 x) :=
    Postnikov.pull_comp (loopIn b h) (ContinuousMap.inclusion (pair_subset k)) R 1 x
  rw [he]
  constructor
  · rintro ⟨_, h₀⟩
    rw [h₀, map_zero]
  · exact fun h₀ ↦ ⟨pair_subset k,
      eq_zero_of_loopIn ((cellBound_pair k).finite 1)
        (((cellBound_pair k).finrank_le 1).trans_eq (countCells_pair k)) b h h₀⟩

/-- The loops at the ends of a path of parameters detect the same classes. -/
theorem vanishes_pair_iff_pair {j k : Fin 3} (b : C(unitInterval, OuterPair))
    (h : ∀ t z, loop (z, b t) ∈ Low) (h₀ : ∀ z, loop (z, b 0) ∈ Pair j)
    (h₁ : ∀ z, loop (z, b 1) ∈ Pair k) : Vanishes x (Pair j) ↔ Vanishes x (Pair k) := by
  rw [vanishes_pair_iff j (b 0) h₀ (h 0), vanishes_pair_iff k (b 1) h₁ (h 1),
    pull_loopIn_eq b h 1]

/-- A class of degree one on `Low` that vanishes on the first two charts is zero. -/
theorem eq_zero_of_first (h₀ : Vanishes x (Pair 0)) : x = 0 := by
  have h₁ : Vanishes x (Pair 1) := (vanishes_pair_iff_pair (path 1 (one_pow 2))
    (path_mem_lowCells 1 (one_pow 2)) loop_mem_zero loop_mem_one).mp h₀
  have h₂ : Vanishes x (Pair 2) := (vanishes_pair_iff_pair (path (-1) neg_one_sq)
    (path_mem_lowCells (-1) neg_one_sq) loop_mem_one' loop_mem_two).mp h₁
  have ho (k) : IsOpen (Pair k) := isOpen_chartUnion _
  have hf : finrank F (H (chartSet (0 : Fin 3 → Fin 2)) 0) = 1 := (finrank_of_contractibleSpace 0).2
  have h₀₁ := h₀.union (ho 0) (ho 1) (pair_inter (by decide : (0 : Fin 3) ≠ 1) ▸ hf) h₁
  have h₀₂ := h₀₁.union ((ho 0).union (ho 1)) (ho 2) (by
    rw [Set.union_inter_distrib_right, pair_inter (by decide), pair_inter (by decide),
      Set.union_self]
    exact hf) h₂
  have e : Pair 0 ∪ Pair 1 ∪ Pair 2 =
      chartUnion {0, ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} := by
    simp only [Pair, chartUnion, ← Finset.set_biUnion_union]
    congr! 3
    decide +revert
  rw [e] at h₀₂
  have h₃ := h₀₂.insert (a := ![1, 1, 0]) (by unfold Saturated codim; decide) (by decide)
    (by unfold codim; decide) (by unfold codim; decide) (by decide)
  have h₄ := h₃.insert (a := ![0, 1, 1]) (by unfold Saturated codim; decide) (by decide)
    (by unfold codim; decide) (by unfold codim; decide) (by decide)
  rw [show insert ![0, 1, 1] (insert ![1, 1, 0] {0, ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}) =
    lowCells by decide] at h₄
  obtain ⟨h, h₄⟩ := h₄
  exact (Postnikov.pull_id x).symm.trans h₄

theorem alternating_sum_three (a : ℕ → ℕ) (h : ∀ i, 3 ≤ i → a i = 0) {M : ℕ} (hM : 3 ≤ M) :
    ∑ i ∈ Finset.range M, (-1 : ℤ) ^ i * a i = a 0 - a 1 + a 2 := by
  rw [← Finset.sum_subset (Finset.range_mono hM) fun i _ hi ↦ by
    rw [h i (not_lt.mp fun h' ↦ hi (Finset.mem_range.mpr h')), Nat.cast_zero, mul_zero]]
  simp [Finset.sum_range_succ, sub_eq_add_neg]

/-- The space `Low` has the bounds `1, 1, 0, …` and Euler characteristic zero. -/
theorem cellBound_low : CellBound Low fun i ↦ if i < 2 then 1 else 0 := by
  have hs : Saturated lowCells := by unfold Saturated codim; decide
  have h := cellBound_chartUnion _ hs
  have := h.finite
  have hc₀ : countCells lowCells 0 = 1 := by unfold countCells codim; decide
  have hc₁ : countCells lowCells 1 = 3 := by unfold countCells codim; decide
  have hc₂ : countCells lowCells 2 = 2 := by unfold countCells codim; decide
  have hc₃ (i : ℕ) (hi : 3 ≤ i) : countCells lowCells i = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun l hl h' ↦ ?_)
    have := codim_le_of_mem_lowCells l hl
    omega
  have hf₃ (i : ℕ) (hi : 3 ≤ i) : finrank F (H Low i) = 0 :=
    Nat.le_zero.mp ((h.finrank_le i).trans_eq (hc₃ i hi))
  have hf₀ : finrank F (H Low 0) ≤ 1 := (h.finrank_le 0).trans_eq hc₀
  have hf₁ : finrank F (H Low 1) ≤ 1 := by
    have := (cellBound_pair 0).finite 1
    exact (LinearMap.finrank_le_finrank_of_injective (f := res (pair_subset 0) 1)
      ((injective_iff_map_eq_zero _).mpr fun x hx ↦ eq_zero_of_first ⟨_, hx⟩)).trans
      (((cellBound_pair 0).finrank_le 1).trans_eq (countCells_pair 0))
  have hpos : 1 ≤ finrank F (H Low 0) := by
    obtain ⟨u, hu⟩ := exists_value_eq (fun _ : Low ↦ (1 : F)) fun _ _ _ ↦ rfl
    refine finrank_pos_iff_exists_ne_zero.mpr ⟨u, fun h0 ↦ ?_⟩
    have := hu ⟨_, path_mem_lowCells 1 (one_pow 2) 0 (Classical.arbitrary _)⟩
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have hE : (finrank F (H Low 0) : ℤ) - finrank F (H Low 1) + finrank F (H Low 2) = 0 := by
    obtain ⟨N, hN⟩ := h.euler
    have := (hN (N + 3) (by omega)).2
    rw [alternating_sum_three _ hf₃ (by omega), alternating_sum_three _ hc₃ (by omega), hc₀, hc₁,
      hc₂] at this
    exact this
  have hf₂ : finrank F (H Low 2) = 0 := by omega
  refine ⟨h.finite, fun i ↦ ?_, 3, fun M hM ↦ ⟨ite_eq_right (by omega), ?_⟩⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi
    · exact hf₀
    · exact hf₁
    · exact hf₂.le
    · exact (hf₃ i hi).le.trans (Nat.zero_le _)
  · rw [alternating_sum_three _ hf₃ hM, hE,
      alternating_sum_three _ (fun i hi ↦ ite_eq_right (by omega)) hM]
    rfl

/-- The bounds `1, 1, 1, 1, 0, …` for the space of sets of four points of the plane, which has Euler
characteristic zero. -/
theorem cellBound_four : CellBound (UnorderedEuclidean 2 4) fun i ↦ if i < 4 then 1 else 0 := by
  have h₁ := cellBound_insert (a := ![1, 0, 1]) (by unfold Saturated codim; decide) (by decide)
    (by unfold codim; decide) cellBound_low
  have h₂ := cellBound_insert (a := ![1, 1, 1]) (by unfold Saturated codim; decide) (by decide)
    (by unfold codim; decide) h₁
  rw [show insert ![1, 1, 1] (insert ![1, 0, 1] lowCells) = Finset.univ by decide] at h₂
  have he : addCell (addCell (fun i ↦ if i < 2 then 1 else 0) (codim (![1, 0, 1] : Fin 3 → Fin 2)))
      (codim (![1, 1, 1] : Fin 3 → Fin 2)) = fun i ↦ if i < 4 then 1 else 0 := by
    funext i
    rw [addCell, addCell, show codim (![1, 0, 1] : Fin 3 → Fin 2) = 2 by unfold codim; decide,
      show codim (![1, 1, 1] : Fin 3 → Fin 2) = 3 by unfold codim; decide]
    split_ifs <;> omega
  exact he ▸ h₂.unordered

/-- The dimension of `Hⁱ(F(ℝ², 4)/𝔖₄; 𝔽₂)` is at most one for `i ≤ 3` and zero for `i ≥ 4`. -/
theorem finrank_four_le (i : ℕ) :
    finrank F (H (UnorderedEuclidean 2 4) i) ≤ if i < 4 then 1 else 0 :=
  cellBound_four.finrank_le i

end TopComb.ConfigurationCells

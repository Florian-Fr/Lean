module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TopComb.GeometryOfNumbers.FullyShiftedBodies
public import TopComb.GeometryOfNumbers.SortedCells

/-!
# Cumulative coordinates of fully shifted bodies

Let `ι` be finite and linearly ordered. The cumulative coordinates of `x` are the sums
`y j = ∑ i ≥ j, x i`. This is a unimodular change of coordinates, and nonnegative vectors `x` have
nonincreasing cumulative coordinates.

* `tailSum`, `tailDiff`, `tailSumEquiv`: the cumulative coordinates and the inverse map;
* `volume_tailSum_image`: the volume is preserved;
* `IsFullyShifted.mem_of_tailSum_le`: **a fully shifted body is an order ideal in the cumulative
  coordinates**: it contains with `x` all nonnegative `y` whose cumulative coordinates are at most
  those of `x`;
* `IsFullyShifted.sum_inv_stabCard_le`: **lattice points and volume**: the cells below the integer
  points of `A` whose last coordinate is positive have disjoint interiors and lie in `A`. So the sum
  of their volumes, which are the numbers `1 / stabCard (tailSum z)`, is at most the volume of `A`.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), Lemma 4.1.
-/

@[expose] public section

open Set Function MeasureTheory

namespace TopComb.GeometryOfNumbers

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

section TailSum

variable {R : Type*} [AddCommGroup R]

/-- The cumulative coordinates `∑ i ≥ j, x i`. -/
def tailSum (x : ι → R) (j : ι) : R := ∑ i with j ≤ i, x i

/-- The value of `u` at the successor of `j`, or `0` for the last index `j`. -/
def nextValue (u : ι → R) (j : ι) : R :=
  if h : (Finset.univ.filter fun i => j < i).Nonempty then u ((Finset.univ.filter _).min' h) else 0

/-- The differences of consecutive coordinates, the inverse of the cumulative coordinates. -/
def tailDiff (u : ι → R) (j : ι) : R := u j - nextValue u j

theorem sum_lt_eq_nextValue (x : ι → R) (j : ι) :
    ∑ i with j < i, x i = nextValue (tailSum x) j := by
  rw [nextValue]
  split_ifs with h
  · rw [tailSum]
    refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
    have h1 := (Finset.mem_filter.1 (Finset.min'_mem _ h)).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi => Finset.min'_le _ _ (by simpa using hi), fun hi => h1.trans_le hi⟩
  · rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty]

theorem tailSum_eq (x : ι → R) (j : ι) : tailSum x j = x j + nextValue (tailSum x) j := by
  rw [← sum_lt_eq_nextValue, tailSum]
  have h : (Finset.univ.filter fun i => j ≤ i) = insert j (Finset.univ.filter fun i => j < i) := by
    ext i; simp [le_iff_eq_or_lt, eq_comm]
  rw [h, Finset.sum_insert (by simp)]

@[simp]
theorem tailDiff_tailSum (x : ι → R) : tailDiff (tailSum x) = x := by
  ext j; rw [tailDiff, tailSum_eq]; simp

@[simp]
theorem tailSum_tailDiff (u : ι → R) : tailSum (tailDiff u) = u := by
  ext j
  induction j using WellFoundedGT.induction with
  | ind j ih =>
    have h : nextValue (tailSum (tailDiff u)) j = nextValue u j := by
      rw [nextValue, nextValue]
      split_ifs with h
      · exact ih _ (Finset.mem_filter.1 (Finset.min'_mem _ h)).2
      · rfl
    rw [tailSum_eq, h, tailDiff, sub_add_cancel]

theorem tailSum_injective : Injective (tailSum : (ι → R) → ι → R) :=
  LeftInverse.injective tailDiff_tailSum

end TailSum

theorem tailSum_intCast (z : ι → ℤ) (j : ι) :
    tailSum (fun i => (z i : ℝ)) j = ((tailSum z j : ℤ) : ℝ) := by
  simp [tailSum]

theorem antitone_tailSum {R : Type*} [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    {x : ι → R} (hx : 0 ≤ x) : Antitone (tailSum x) := fun i j hij =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk => by simpa using hij.trans (Finset.mem_filter.1 hk).2) fun k _ _ => hx k

/-- The differences of a nonnegative nonincreasing vector are nonnegative. -/
theorem tailDiff_nonneg {u : ι → ℝ} (hu : Antitone u) (h0 : 0 ≤ u) : 0 ≤ tailDiff u := fun j => by
  simp only [tailDiff, nextValue, Pi.zero_apply]
  split_ifs with h
  · exact sub_nonneg.2 (hu (Finset.mem_filter.1 (Finset.min'_mem _ h)).2.le)
  · simpa using h0 j

/-- The cumulative coordinates as a linear equivalence. -/
def tailSumEquiv (ι : Type*) [LinearOrder ι] [Fintype ι] : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun := tailSum
  invFun := tailDiff
  map_add' x y := by ext j; simp [tailSum, Finset.sum_add_distrib]
  map_smul' c x := by ext j; simp [tailSum, Finset.mul_sum]
  left_inv := tailDiff_tailSum
  right_inv := tailSum_tailDiff

theorem tailSumEquiv_apply (x : ι → ℝ) : tailSumEquiv ι x = tailSum x := rfl

/-- The cumulative coordinates preserve the volume. -/
theorem volume_tailSum_image (K : Set (ι → ℝ)) : volume (tailSum '' K) = volume K := by
  have h1 : LinearMap.det (tailSumEquiv ι).toLinearMap = 1 := by
    rw [← LinearMap.det_toMatrix', Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      rw [LinearMap.toMatrix'_apply]
      simp [tailSumEquiv_apply, tailSum]
    · intro i j hij
      rw [LinearMap.toMatrix'_apply]
      have : ¬ i ≤ j := not_le.2 hij
      simp [tailSumEquiv_apply, tailSum, this]
  have h2 := Measure.addHaar_image_linearMap volume (tailSumEquiv ι).toLinearMap K
  rw [h1, abs_one, ENNReal.ofReal_one, one_mul] at h2
  exact h2

/-! ### Order ideals -/

/-- **A fully shifted body is an order ideal in the cumulative coordinates.** -/
theorem IsFullyShifted.mem_of_tailSum_le {A : Set (ι → ℝ)} (hA : IsFullyShifted A) {x y : ι → ℝ}
    (hx : x ∈ A) (hy : 0 ≤ y) (h : tailSum y ≤ tailSum x) : y ∈ A := by
  have key (j : ι) : ∀ x ∈ A, (∀ i, j < i → x i = y i) → tailSum y ≤ tailSum x → y ∈ A := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro x hx hxy h
      have hj : y j ≤ x j := by
        have h1 := h j
        have h2 (u : ι → ℝ) : tailSum u j = u j + ∑ i with j < i, u i := by
          rw [tailSum_eq, sum_lt_eq_nextValue]
        have h3 : ∑ i with j < i, x i = ∑ i with j < i, y i :=
          Finset.sum_congr rfl fun i hi => hxy i (Finset.mem_filter.1 hi).2
        rw [h2, h2, h3] at h1
        linarith
      by_cases hp : (Finset.univ.filter fun i => i < j).Nonempty
      · set p := (Finset.univ.filter fun i => i < j).max' hp
        have hpj : p < j := (Finset.mem_filter.1 (Finset.max'_mem _ hp)).2
        have hlt (i : ι) (hi : p < i) : j ≤ i := by
          by_contra h1
          exact (Finset.le_max' _ i (by simpa using h1)).not_gt hi
        have h1 := hA.update_mem hx hpj (sub_nonneg.2 hj) (sub_le_self _ (hy j))
        rw [sub_sub_cancel] at h1
        set x' := update (update x j (y j)) p (x p + (x j - y j))
        have h2 (i : ι) (hi : p < i) : x' i = y i := by
          rcases (hlt i hi).eq_or_lt with rfl | h3
          · simp [x', hi.ne']
          · simp [x', hi.ne', h3.ne', hxy i h3]
        refine ih p hpj x' h1 h2 fun k => ?_
        rcases le_or_gt k p with hk | hk
        · refine (h k).trans_eq ?_
          have h3 : tailSum x' k - tailSum x k = 0 := by
            rw [tailSum, tailSum, ← Finset.sum_sub_distrib,
              ← Finset.sum_subset (s₁ := {p, j}) (fun i hi => ?_) fun i _ hi => ?_]
            · rw [Finset.sum_pair hpj.ne]
              simp [x', hpj.ne']
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hi with rfl | rfl
              · exact hk
              · exact hk.trans hpj.le
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              simp [x', hi.1, hi.2]
          linarith
        · refine (Finset.sum_congr rfl fun i hi => ?_).le
          exact (h2 i (hk.trans_le (Finset.mem_filter.1 hi).2)).symm
      · refine hA.mem_of_le x hx y hy fun i => ?_
        rcases lt_trichotomy i j with hi | rfl | hi
        · exact absurd ⟨i, by simpa using hi⟩ hp
        · exact hj
        · exact (hxy i hi).ge
  rcases isEmpty_or_nonempty ι with hι | hι
  · rwa [Subsingleton.elim y x]
  · exact key (Finset.univ.max' Finset.univ_nonempty) x hx
      (fun i hi => absurd (Finset.le_max' _ i (Finset.mem_univ i)) hi.not_ge) h

/-- **Lattice points and volume.** Let `Z` be a finite set of integer points of a fully shifted body
`A` with positive cumulative coordinates (that is, the last coordinate is positive). Then the sum of
the numbers `1 / stabCard (tailSum z)` over `z ∈ Z` is at most the volume of `A`. -/
theorem IsFullyShifted.sum_inv_stabCard_le {A : Set (ι → ℝ)} (hA : IsFullyShifted A)
    {Z : Finset (ι → ℤ)} (hZ : ∀ z ∈ Z, z ∈ integerPoints A ∧ ∀ j, 0 < tailSum z j) :
    ∑ z ∈ Z, (stabCard (tailSum z) : ℝ)⁻¹ ≤ volume.real A := by
  have hanti (z) (hz : z ∈ Z) : Antitone (tailSum z) := antitone_tailSum fun i => by
    have h1 : (0 : ℝ) ≤ z i := hA.nonneg _ (hZ z hz).1 i
    exact_mod_cast h1
  have h1 : ⋃ z ∈ Z, sortedCell Int.ceil (tailSum z) ⊆ tailSum '' A := by
    refine iUnion₂_subset fun z hz u hu => ⟨tailDiff u, ?_, tailSum_tailDiff u⟩
    have hu0 : 0 ≤ u := fun j => by
      have h2 : 0 < ⌈u j⌉ := by rw [hu.2 j]; exact (hZ z hz).2 j
      exact (Int.ceil_pos.1 h2).le
    refine hA.mem_of_tailSum_le (hZ z hz).1 (tailDiff_nonneg hu.1 hu0) fun j => ?_
    rw [tailSum_tailDiff, tailSum_intCast, ← hu.2 j]
    exact Int.le_ceil _
  have h2 : volume.real (⋃ z ∈ Z, sortedCell Int.ceil (tailSum z)) =
      ∑ z ∈ Z, (stabCard (tailSum z) : ℝ)⁻¹ := by
    have hfin : ∀ z ∈ Z, volume (sortedCell Int.ceil (tailSum z)) ≠ ⊤ := fun z hz h3 => by
      have h4 := volume_sortedCell_mul_stabCard (ι := ι) Int.ceil_mono
        (fun k => by rw [Int.preimage_ceil_singleton]; simp) (hanti z hz)
      rw [h3, ENNReal.top_mul (by exact_mod_cast (stabCard_pos _).ne')] at h4
      exact ENNReal.top_ne_one h4
    rw [measureReal_biUnion_finset (fun z _ w _ hzw =>
      disjoint_sortedCell _ fun h => hzw (tailSum_injective h))
      (fun z _ => measurableSet_sortedCell Int.ceil_mono.measurable _) hfin]
    exact Finset.sum_congr rfl fun z hz => volume_real_sortedCell_ceil (hanti z hz)
  rw [← h2, Measure.real, Measure.real, ← volume_tailSum_image A]
  refine ENNReal.toReal_mono ?_ (measure_mono h1)
  rw [volume_tailSum_image]; exact hA.isCompact.measure_lt_top.ne

end TopComb.GeometryOfNumbers

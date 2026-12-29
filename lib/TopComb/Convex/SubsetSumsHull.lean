module

public import TopComb.Convex.SteinitzConfinement
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The convex hull of the finite subset sums

For a finite or infinite family `v` of vectors in a real vector space, `finiteSubsums v` is the set
of the sums of its finite subfamilies, with the empty sum `0`. The convex hull of this set consists
of the combinations `∑ i ∈ F, t i • v i` with finitely many terms and coefficients in `[0, 1]`. In
dimension `d`, and with all vectors of norm at most `m`, every point of the hull has distance at
most `d * m` from one of the sums, and at most `√d / 2 * m` for a Euclidean norm.

## Main results

* `finiteSubsums`: the set of the finite subset sums.
* `mem_convexHull_finiteSubsums_iff`: its convex hull.
* `exists_mem_finiteSubsums_norm_sub_le`: the distance to the nearest sum, for every norm.
* `exists_mem_finiteSubsums_norm_sub_le_sqrt`: the bound for a Euclidean norm.
* `sqrt_div_two_le_norm_sub_of_orthonormal`: this bound is attained for an orthonormal basis.

## References

* E. Steinitz, *Bedingt konvergente Reihen und konvexe Systeme*, J. Reine Angew. Math. 143 (1913),
  128–175, § 15.
-/

@[expose] public section

open Finset Module

namespace TopComb

variable {ι : Type*}

/-- The sums of the finite subfamilies of a family of vectors, with the empty sum `0`. -/
def finiteSubsums {E : Type*} [AddCommMonoid E] (v : ι → E) : Set E :=
  Set.range fun F : Finset ι => ∑ i ∈ F, v i

theorem sum_mem_finiteSubsums {E : Type*} [AddCommMonoid E] (v : ι → E) (F : Finset ι) :
    ∑ i ∈ F, v i ∈ finiteSubsums v := ⟨F, rfl⟩

theorem zero_mem_finiteSubsums {E : Type*} [AddCommMonoid E] (v : ι → E) :
    (0 : E) ∈ finiteSubsums v := ⟨∅, Finset.sum_empty⟩

/-- Sums with coefficients in the unit interval over a finite set lie in the convex hull of the
subset sums. -/
theorem sum_smul_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] (v : ι → E)
    (F : Finset ι) (t : ι → ℝ) (ht : ∀ i ∈ F, 0 ≤ t i ∧ t i ≤ 1) :
    ∑ i ∈ F, t i • v i ∈ convexHull ℝ ((fun G : Finset ι => ∑ i ∈ G, v i) '' {G | G ⊆ F}) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact subset_convexHull ℝ _ ⟨∅, by simp, by simp⟩
  | insert a F ha ih =>
    have h1 := ih fun i hi => ht i (Finset.mem_insert_of_mem hi)
    set H := convexHull ℝ ((fun G : Finset ι => ∑ i ∈ G, v i) '' {G | G ⊆ insert a F}) with hH
    have h2 : convexHull ℝ ((fun G : Finset ι => ∑ i ∈ G, v i) '' {G | G ⊆ F}) ⊆ H := by
      refine convexHull_mono (Set.image_mono fun G hG => ?_)
      exact Set.Subset.trans hG (Finset.subset_insert a F)
    have h3 : ∀ y ∈ convexHull ℝ ((fun G : Finset ι => ∑ i ∈ G, v i) '' {G | G ⊆ F}),
        v a + y ∈ H := by
      intro y hy
      have h4 : v a + y ∈ (fun z => v a + z) ''
          convexHull ℝ ((fun G : Finset ι => ∑ i ∈ G, v i) '' {G | G ⊆ F}) := ⟨y, hy, rfl⟩
      have h5 := (AffineMap.const ℝ E (v a) + AffineMap.id ℝ E).image_convexHull
        ((fun G : Finset ι => ∑ i ∈ G, v i) '' {G | G ⊆ F})
      have h6 : v a + y ∈ convexHull ℝ ((AffineMap.const ℝ E (v a) + AffineMap.id ℝ E) ''
          ((fun G : Finset ι => ∑ i ∈ G, v i) '' {G | G ⊆ F})) := by
        rw [← h5]
        exact ⟨y, hy, by simp⟩
      refine convexHull_mono ?_ h6
      rintro _ ⟨_, ⟨G, hG, rfl⟩, rfl⟩
      refine ⟨insert a G, Finset.insert_subset_insert a hG, ?_⟩
      simp [Finset.sum_insert (fun h => ha (hG h))]
    rw [Finset.sum_insert ha]
    obtain ⟨h7, h8⟩ := ht a (Finset.mem_insert_self a F)
    have h9 := (convex_convexHull ℝ _) (h3 _ h1) (h2 h1) h7 (sub_nonneg.2 h8) (by ring)
    rw [← hH] at h9
    convert h9 using 1
    module

/-- **The convex hull of the finite subset sums** (E. Steinitz, J. Reine Angew. Math. 143 (1913),
§ 15, Satz 3, there for finite systems): it consists of the sums over finite subfamilies with
coefficients in the unit interval. -/
theorem mem_convexHull_finiteSubsums_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {v : ι → E}
    {y : E} : y ∈ convexHull ℝ (finiteSubsums v) ↔
      ∃ (F : Finset ι) (t : ι → ℝ), (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ y = ∑ i ∈ F, t i • v i := by
  classical
  constructor
  · intro hy
    refine convexHull_min (t := {z | ∃ (F : Finset ι) (t : ι → ℝ),
      (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ z = ∑ i ∈ F, t i • v i}) ?_ ?_ hy
    · rintro z ⟨F, rfl⟩
      exact ⟨F, 1, fun i => ⟨zero_le_one, le_rfl⟩, by simp⟩
    · rintro z ⟨F, t, ht, rfl⟩ w ⟨G, u, hu, rfl⟩ a b ha hb hab
      refine ⟨F ∪ G, fun i => a * (if i ∈ F then t i else 0) + b * (if i ∈ G then u i else 0),
        fun i => ?_, ?_⟩
      · have h1 : 0 ≤ (if i ∈ F then t i else 0) ∧ (if i ∈ F then t i else 0) ≤ 1 := by
          split_ifs
          exacts [ht i, ⟨le_rfl, zero_le_one⟩]
        have h2 : 0 ≤ (if i ∈ G then u i else 0) ∧ (if i ∈ G then u i else 0) ≤ 1 := by
          split_ifs
          exacts [hu i, ⟨le_rfl, zero_le_one⟩]
        refine ⟨add_nonneg (mul_nonneg ha h1.1) (mul_nonneg hb h2.1), ?_⟩
        calc _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left h1.2 ha)
              (mul_le_mul_of_nonneg_left h2.2 hb)
          _ = 1 := by rw [mul_one, mul_one, hab]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ite_smul,
          zero_smul]
        rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.filter_mem_eq_inter, Finset.union_inter_cancel_left,
          Finset.union_inter_cancel_right]
  · rintro ⟨F, t, ht, rfl⟩
    refine convexHull_mono ?_ (sum_smul_mem_convexHull v F t fun i _ => ht i)
    rintro _ ⟨G, -, rfl⟩
    exact ⟨G, rfl⟩

/-- **Points of the hull are near subset sums** (E. Steinitz, J. Reine Angew. Math. 143 (1913),
§ 15, Satz I): let `v` be a finite or infinite family of vectors of norm at most `m` in a normed
space of dimension `d`. Every point of the convex hull of the finite subset sums has distance at
most `d * m` from one of these sums. -/
theorem exists_mem_finiteSubsums_norm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v : ι → E} {m : ℝ} (hm : 0 ≤ m) (hv : ∀ i, ‖v i‖ ≤ m) {y : E}
    (hy : y ∈ convexHull ℝ (finiteSubsums v)) :
    ∃ s ∈ finiteSubsums v, ‖y - s‖ ≤ finrank ℝ E * m := by
  obtain ⟨F, t, ht, rfl⟩ := mem_convexHull_finiteSubsums_iff.1 hy
  obtain ⟨F', -, h⟩ := exists_subset_norm_sum_sub_le F v hm (fun i _ => hv i) t fun i _ => ht i
  exact ⟨_, ⟨F', rfl⟩, by rwa [norm_sub_rev]⟩

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rounding the coefficients one after the other: in an inner product space the sum over some
subset has squared distance at most `∑ i ∈ F, t i * (1 - t i) * ‖v i‖ ^ 2` from
`∑ i ∈ F, t i • v i`. -/
theorem exists_subset_norm_sum_sub_sq_le (v : ι → E) (F : Finset ι) (t : ι → ℝ)
    (ht : ∀ i ∈ F, 0 ≤ t i ∧ t i ≤ 1) (z : E) :
    ∃ F' ⊆ F, ‖z + ∑ i ∈ F', v i - ∑ i ∈ F, t i • v i‖ ^ 2 ≤
      ‖z‖ ^ 2 + ∑ i ∈ F, t i * (1 - t i) * ‖v i‖ ^ 2 := by
  classical
  induction F using Finset.induction_on generalizing z with
  | empty => exact ⟨∅, le_rfl, by simp⟩
  | insert a F ha ih =>
    have h1 := ih fun i hi => ht i (Finset.mem_insert_of_mem hi)
    obtain ⟨h7, h8⟩ := ht a (Finset.mem_insert_self a F)
    have key : ‖z + (1 - t a) • v a‖ ^ 2 ≤ ‖z‖ ^ 2 + t a * (1 - t a) * ‖v a‖ ^ 2 ∨
        ‖z - t a • v a‖ ^ 2 ≤ ‖z‖ ^ 2 + t a * (1 - t a) * ‖v a‖ ^ 2 := by
      rw [@norm_add_sq_real, @norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_right, inner_smul_right]
      by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left h.1.le h7,
        mul_le_mul_of_nonneg_left h.2.le (sub_nonneg.2 h8), h.1, h.2]
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rcases key with h | h
    · obtain ⟨G, hG, h2⟩ := h1 (z + (1 - t a) • v a)
      refine ⟨insert a G, Finset.insert_subset_insert a hG, ?_⟩
      rw [Finset.sum_insert fun h => ha (hG h)]
      calc _ = ‖z + (1 - t a) • v a + ∑ i ∈ G, v i - ∑ i ∈ F, t i • v i‖ ^ 2 := by
            congr 2
            module
        _ ≤ _ := by linarith
    · obtain ⟨G, hG, h2⟩ := h1 (z - t a • v a)
      refine ⟨G, hG.trans (Finset.subset_insert a F), ?_⟩
      calc _ = ‖z - t a • v a + ∑ i ∈ G, v i - ∑ i ∈ F, t i • v i‖ ^ 2 := by
            congr 2
            module
        _ ≤ _ := by linarith

/-- **The bound for the Euclidean norm** (E. Steinitz, J. Reine Angew. Math. 143 (1913), § 15,
remark on Satz I): for a finite or infinite family of vectors of length at most `m` in a Euclidean
space of dimension `d`, every point of the convex hull of the finite subset sums has distance at
most `√d / 2 * m` from one of these sums. -/
theorem exists_mem_finiteSubsums_norm_sub_le_sqrt [FiniteDimensional ℝ E] {v : ι → E} {m : ℝ}
    (hm : 0 ≤ m) (hv : ∀ i, ‖v i‖ ≤ m) {y : E} (hy : y ∈ convexHull ℝ (finiteSubsums v)) :
    ∃ s ∈ finiteSubsums v, ‖y - s‖ ≤ √(finrank ℝ E) / 2 * m := by
  classical
  obtain ⟨F, t, ht, rfl⟩ := mem_convexHull_finiteSubsums_iff.1 hy
  obtain ⟨t', h1, h2, h3⟩ := exists_few_fractional F v t fun i _ => ht i
  obtain ⟨F', -, h4⟩ := exists_subset_norm_sum_sub_sq_le v F t' h1 0
  refine ⟨_, ⟨F', rfl⟩, ?_⟩
  rw [norm_sub_rev, ← h2]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [zero_add, norm_zero] at h4
  refine h4.trans ?_
  rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), zero_pow two_ne_zero, zero_add]
  have h5 : ∀ i ∈ F, t' i * (1 - t' i) * ‖v i‖ ^ 2 ≤
      if 0 < t' i ∧ t' i < 1 then m ^ 2 / 4 else 0 := by
    intro i hi
    obtain ⟨h6, h7⟩ := h1 i hi
    split_ifs with h
    · have h8 : t' i * (1 - t' i) ≤ 1 / 4 := by nlinarith [sq_nonneg (t' i - 1 / 2)]
      have h9 : ‖v i‖ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hv i) 2
      calc _ ≤ 1 / 4 * m ^ 2 := mul_le_mul h8 h9 (by positivity) (by norm_num)
        _ = _ := by ring
    · rcases h6.eq_or_lt with h8 | h8
      · simp [← h8]
      · have h9 : t' i = 1 := h7.antisymm (not_lt.1 fun h10 => h ⟨h8, h10⟩)
        simp [h9]
  refine (Finset.sum_le_sum h5).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h6 : ((F.filter fun i => 0 < t' i ∧ t' i < 1).card : ℝ) ≤ finrank ℝ E := Nat.cast_le.2 h3
  nlinarith [sq_nonneg m]

/-- For an orthonormal basis of a Euclidean space of dimension `d` the point with all coordinates
`1 / 2`, which lies in the convex hull of the subset sums, has distance at least `√d / 2` from each
of these sums. So the constant in `exists_mem_finiteSubsums_norm_sub_le_sqrt` cannot be replaced by
a smaller one. -/
theorem sqrt_div_two_le_norm_sub_of_orthonormal [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∑ i, (1 / 2 : ℝ) • b i ∈ convexHull ℝ (finiteSubsums b) ∧
      ∀ s ∈ finiteSubsums b, √(finrank ℝ E) / 2 ≤ ‖∑ i, (1 / 2 : ℝ) • b i - s‖ := by
  classical
  refine ⟨mem_convexHull_finiteSubsums_iff.2 ⟨univ, fun _ => 1 / 2, fun _ => by norm_num, rfl⟩, ?_⟩
  rintro _ ⟨F, rfl⟩
  have h1 : ∑ i, (1 / 2 : ℝ) • b i - ∑ i ∈ F, b i =
      ∑ i, (if i ∈ F then (-1 / 2 : ℝ) else 1 / 2) • b i := by
    have h0 : ∑ i ∈ F, b i = ∑ i, if i ∈ F then b i else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · module
    · module
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  dsimp only
  rw [h1, ← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), finrank_eq_card_basis b.toBasis]
  have h2 : ∀ i ∈ (univ : Finset ι), (starRingEnd ℝ) (if i ∈ F then (-1 / 2 : ℝ) else 1 / 2) *
      (if i ∈ F then (-1 / 2 : ℝ) else 1 / 2) = 1 / 4 := fun i _ => by
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num
  linarith

end Euclidean

end TopComb

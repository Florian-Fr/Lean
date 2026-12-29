module

public import TopComb.Convex.DivisiblePoints
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Deep points that are not divisible

Let `x` be a point of a real vector space and `X` a finite set of points. If `x` belongs to the
convex hulls of `r` disjoint subsets of `X`, then every closed halfspace that contains `x` contains
at least `r` points of `X` (`TopComb.IsDivisiblePoint.le_card_halfspace`). In the plane the converse
holds if `X` has at least `3 r` points, see `TopComb.Convex.PlanarDivisiblePoints`. In spaces of
dimension at least `3` it does not hold, for any `r ≥ 2` and for arbitrarily large sets:

* `TopComb.isDivisiblePoint_map_iff`: divisible points and injective affine maps.
* `TopComb.exists_deep_not_isDivisiblePoint`: **in a space of dimension at least `3` there are, for
  every `r ≥ 2`, arbitrarily large finite sets `X` such that every closed halfspace that contains
  the origin has at least `r` points of `X`, but the origin is not `r`-divisible**.

The example consists of `2 r - 1` points `a_i = (1, i, i²)` and of many positive multiples of the
vectors `-(a_i + a_j)`, `i ≠ j`. The points `a_i` are the vertices of a convex polygon in the plane
`x_0 = 1`, and so a subset of `X` whose convex hull contains the origin contains at least two of
them. Hence there are no `r` disjoint subsets of this kind. On the other hand, a closed halfspace
`{φ ≥ 0}` contains `2 r - 2 ≥ r` of the points `a_i`, or all multiples of one of the vectors
`-(a_i + a_j)`. For `r = 2` one can take the three unit vectors instead of the points `a_i`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 8.3.
* D. Avis, *The m-core properly contains the m-divisible points in space*, Pattern Recognit. Lett.
  14 (1993), 703–705.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TopComb

section Map

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Divisible points correspond to each other under injective affine maps. -/
theorem isDivisiblePoint_map_iff {r : ℕ} {X : Finset V} {x : V} (f : V →ᵃ[ℝ] W)
    (hf : Function.Injective f) :
    IsDivisiblePoint r (X.map ⟨f, hf⟩) (f x) ↔ IsDivisiblePoint r X x := by
  have key (A : Finset V) :
      f x ∈ convexHull ℝ ((A.map ⟨f, hf⟩ : Finset W) : Set W) ↔ x ∈ convexHull ℝ (A : Set V) := by
    rw [coe_map, Function.Embedding.coeFn_mk, ← f.image_convexHull]
    exact hf.mem_set_image
  constructor
  · rintro ⟨A, hA, hdisj, hx⟩
    choose B hB hBA using fun k => subset_map_iff.1 (hA k)
    refine ⟨B, hB, fun k l hkl => ?_, fun k => (key _).1 (hBA k ▸ hx k)⟩
    have h1 := hdisj k l hkl
    rwa [hBA k, hBA l, disjoint_map] at h1
  · rintro ⟨A, hA, hdisj, hx⟩
    exact ⟨fun k => (A k).map ⟨f, hf⟩, fun k => map_subset_map.2 (hA k),
      fun k l hkl => (disjoint_map _).2 (hdisj k l hkl), fun k => (key _).2 (hx k)⟩

end Map

/-- The point `(1, i, i²)`. -/
private def parabolaPoint (i : ℕ) : Fin 3 → ℝ := ![1, i, (i : ℝ) ^ 2]

/-- The vector `-s (a_i + a_j)`. -/
private def oppositePoint (i j s : ℕ) : Fin 3 → ℝ :=
  -((s : ℝ) • (parabolaPoint i + parabolaPoint j))

private theorem parabolaPoint_injective : Function.Injective parabolaPoint := fun i j h => by
  have := congrFun h 1
  simpa [parabolaPoint] using this

/-- The points `a_i`, `i < n`, and the vectors `-s (a_i + a_j)`, `i < j < n`, `1 ≤ s ≤ M`. -/
private def deepSet (n M : ℕ) : Finset (Fin 3 → ℝ) := by
  classical
  exact (range n).image parabolaPoint ∪ (range n ×ˢ range n ×ˢ range M).biUnion fun p =>
    if p.1 < p.2.1 then {oppositePoint p.1 p.2.1 (p.2.2 + 1)} else ∅

private theorem mem_deepSet {n M : ℕ} {y : Fin 3 → ℝ} : y ∈ deepSet n M ↔
    (∃ i < n, y = parabolaPoint i) ∨
      ∃ i j s, i < j ∧ j < n ∧ s < M ∧ y = oppositePoint i j (s + 1) := by
  classical
  simp only [deepSet, mem_union, mem_image, mem_range, mem_biUnion, mem_product, Prod.exists]
  refine or_congr (exists_congr fun i => and_congr_right fun _ => eq_comm) ?_
  constructor
  · rintro ⟨i, j, s, ⟨-, hj, hs⟩, h⟩
    split_ifs at h with hij
    · exact ⟨i, j, s, hij, hj, hs, mem_singleton.1 h⟩
    · simp at h
  · rintro ⟨i, j, s, hij, hj, hs, rfl⟩
    exact ⟨i, j, s, ⟨hij.trans hj, hj, hs⟩, by simp [hij]⟩

/-- A subset of the example whose convex hull contains the origin has two of the points `a_i`. -/
private theorem exists_two {n M : ℕ} {A : Finset (Fin 3 → ℝ)}
    (hA : A ⊆ deepSet n M) (h0 : (0 : Fin 3 → ℝ) ∈ convexHull ℝ (A : Set (Fin 3 → ℝ))) :
    ∃ i < n, ∃ j < n, i ≠ j ∧ parabolaPoint i ∈ A ∧ parabolaPoint j ∈ A := by
  classical
  by_contra! hcon
  -- at most one of the points occurs
  obtain ⟨k, hk⟩ : ∃ k, ∀ i < n, parabolaPoint i ∈ A → i = k := by
    by_cases h : ∃ k < n, parabolaPoint k ∈ A
    · obtain ⟨k, hkn, hk⟩ := h
      exact ⟨k, fun i hi hiA => by
        by_contra hne
        exact hcon i hi k hkn hne hiA hk⟩
    · push Not at h
      exact ⟨0, fun i hi hiA => (h i hi hiA).elim⟩
  -- a linear functional that is negative on all points of `A`
  let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := 3 • (LinearMap.proj 2 - (2 * k : ℝ) • LinearMap.proj 1 +
    ((k : ℝ) ^ 2) • LinearMap.proj 0) - LinearMap.proj 0
  have hφ : ∀ i, φ (parabolaPoint i) = 3 * ((i : ℝ) - k) ^ 2 - 1 := fun i => by
    simp only [φ, parabolaPoint, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.proj_apply, Matrix.cons_val, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have hneg : ∀ y ∈ (A : Set (Fin 3 → ℝ)), φ y < 0 := by
    intro y hy
    rcases mem_deepSet.1 (hA hy) with ⟨i, hi, rfl⟩ | ⟨i, j, s, hij, hj, -, rfl⟩
    · rw [hφ, hk i hi hy]
      simp
    · have h1 : 1 ≤ ((i : ℝ) - k) ^ 2 + ((j : ℝ) - k) ^ 2 := by
        have h2 : (1 : ℤ) ≤ ((i : ℤ) - k) ^ 2 + ((j : ℤ) - k) ^ 2 := by
          by_contra! h3
          have h4 : ((i : ℤ) - k) = 0 := by nlinarith [sq_nonneg ((j : ℤ) - k)]
          have h5 : ((j : ℤ) - k) = 0 := by nlinarith [sq_nonneg ((i : ℤ) - k)]
          omega
        exact_mod_cast h2
      rw [oppositePoint, map_neg, map_smul, map_add, hφ, hφ, smul_eq_mul, neg_lt_zero]
      refine mul_pos (by positivity) (by linarith)
  have h1 : φ 0 < 0 := convexHull_min (t := {y | φ y < 0}) hneg
    (convex_halfSpace_lt φ.isLinear 0) h0
  simp at h1

/-- Every closed halfspace with the origin on the boundary contains many points of the example. -/
private theorem le_card_deepSet {r M : ℕ} (hr : 2 ≤ r) (hM : r ≤ M) (φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) :
    r ≤ #{y ∈ deepSet (2 * r - 1) M | 0 ≤ φ y} := by
  classical
  by_cases h : ∃ i j, i < j ∧ j < 2 * r - 1 ∧ φ (parabolaPoint i) < 0 ∧ φ (parabolaPoint j) < 0
  · -- all multiples of one of the opposite vectors
    obtain ⟨i, j, hij, hj, hi0, hj0⟩ := h
    refine hM.trans ?_
    have hinj : Function.Injective fun s : ℕ => oppositePoint i j (s + 1) := fun s t hst => by
      have h1 := congrFun hst 0
      simp only [oppositePoint, parabolaPoint, Pi.neg_apply, Pi.smul_apply, Pi.add_apply,
        Matrix.cons_val, smul_eq_mul, neg_inj, Nat.cast_add_one] at h1
      have h2 : (s : ℝ) = t := by linarith
      exact_mod_cast h2
    calc M = #((range M).image fun s : ℕ => oppositePoint i j (s + 1)) := by
          rw [card_image_of_injective _ hinj, card_range]
      _ ≤ _ := card_le_card fun y hy => by
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
        refine mem_filter.2 ⟨mem_deepSet.2 (.inr ⟨i, j, s, hij, hj, mem_range.1 hs, rfl⟩), ?_⟩
        simp only [oppositePoint, map_neg, map_smul, map_add, smul_eq_mul, Left.nonneg_neg_iff]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  · -- all but at most one of the points `a_i`
    push Not at h
    have h1 : #{i ∈ range (2 * r - 1) | φ (parabolaPoint i) < 0} ≤ 1 := by
      refine card_le_one.2 fun i hi j hj => ?_
      rw [mem_filter, mem_range] at hi hj
      rcases lt_trichotomy i j with hij | hij | hij
      · exact absurd hj.2 (not_lt.2 (h i j hij hj.1 hi.2))
      · exact hij
      · exact absurd hi.2 (not_lt.2 (h j i hij hi.1 hj.2))
    have h2 := card_filter_add_card_filter_not (s := range (2 * r - 1))
      fun i => φ (parabolaPoint i) < 0
    rw [card_range] at h2
    have h3 : r ≤ #{i ∈ range (2 * r - 1) | ¬ φ (parabolaPoint i) < 0} := by omega
    rw [← card_image_of_injective _ parabolaPoint_injective] at h3
    refine h3.trans (card_le_card fun y hy => ?_)
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    rw [mem_filter, mem_range] at hi
    exact mem_filter.2 ⟨mem_deepSet.2 (.inl ⟨i, hi.1, rfl⟩), not_lt.1 hi.2⟩

private theorem not_isDivisiblePoint_deepSet {r M : ℕ} (hr : 2 ≤ r) :
    ¬ IsDivisiblePoint r (deepSet (2 * r - 1) M) 0 := by
  classical
  rintro ⟨A, hA, hdisj, h0⟩
  choose i hi j hj hij hiA hjA using fun k => exists_two (hA k) (h0 k)
  -- the points of the parts are different
  let B : Fin r → Finset ℕ := fun k => {i k, j k}
  have hB : ∀ k, ∀ a ∈ B k, parabolaPoint a ∈ A k := fun k a ha => by
    rcases mem_insert.1 ha with rfl | ha
    · exact hiA k
    · exact mem_singleton.1 ha ▸ hjA k
  have h1 : #(univ.biUnion B) = 2 * r := by
    rw [card_biUnion fun k _ l _ hkl => Finset.disjoint_left.2 fun a ha ha' =>
      Finset.disjoint_left.1 (hdisj k l hkl) (hB k a ha) (hB l a ha'),
      sum_congr rfl fun k _ => card_pair (hij k), sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  have h2 : univ.biUnion B ⊆ range (2 * r - 1) := fun a ha => by
    obtain ⟨k, -, hk⟩ := mem_biUnion.1 ha
    rcases mem_insert.1 hk with rfl | hk
    · exact mem_range.2 (hi k)
    · exact mem_singleton.1 hk ▸ mem_range.2 (hj k)
  have h3 := card_le_card h2
  rw [h1, card_range] at h3
  omega

/-- **Deep points that are not divisible.** Let `V` be a real vector space of dimension at least
`3`, and let `r ≥ 2`. For every `N` there is a finite set `X ⊆ V` with at least `N` points such that
every closed halfspace that contains the origin has at least `r` points of `X`, but there are no `r`
pairwise disjoint subsets of `X` whose convex hulls contain the origin. For `V = ℝ³` such a set is
due to D. Avis. -/
theorem exists_deep_not_isDivisiblePoint {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hV : 3 ≤ finrank ℝ V) {r : ℕ} (hr : 2 ≤ r) (N : ℕ) :
    ∃ X : Finset V, N ≤ #X ∧
      (∀ (φ : V →ₗ[ℝ] ℝ) (b : ℝ), b ≤ φ 0 → r ≤ #{y ∈ X | b ≤ φ y}) ∧
      ¬ IsDivisiblePoint r X 0 := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : (Fin 3 → ℝ) →ₗ[ℝ] V, Function.Injective f := by
    obtain ⟨g, hg⟩ := exists_linearIndependent_of_le_finrank hV
    exact ⟨Fintype.linearCombination ℝ g, LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2
      fun c hc => funext (Fintype.linearIndependent_iff.1 hg c hc))⟩
  have key : ∀ (M : ℕ) (φ : V →ₗ[ℝ] ℝ), #{y ∈ (deepSet (2 * r - 1) M).map ⟨f, hf⟩ | 0 ≤ φ y} =
      #{y ∈ deepSet (2 * r - 1) M | 0 ≤ (φ ∘ₗ f) y} := fun M φ => by
    rw [filter_map, card_map]
    rfl
  have hcard : N ≤ #(deepSet (2 * r - 1) (max r N)) := by
    have h1 : Function.Injective fun s : ℕ => oppositePoint 0 1 (s + 1) := fun s t hst => by
      have h1 := congrFun hst 0
      simp only [oppositePoint, parabolaPoint, Pi.neg_apply, Pi.smul_apply, Pi.add_apply,
        Matrix.cons_val, smul_eq_mul, neg_inj, Nat.cast_add_one] at h1
      have h2 : (s : ℝ) = t := by linarith
      exact_mod_cast h2
    calc N ≤ #((range (max r N)).image fun s : ℕ => oppositePoint 0 1 (s + 1)) := by
          rw [card_image_of_injective _ h1, card_range]
          exact le_max_right _ _
      _ ≤ _ := card_le_card fun y hy => by
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
        exact mem_deepSet.2 (.inr ⟨0, 1, s, one_pos, by omega, mem_range.1 hs, rfl⟩)
  refine ⟨(deepSet (2 * r - 1) (max r N)).map ⟨f, hf⟩, by rwa [card_map], fun φ b hb => ?_,
    fun h => ?_⟩
  · rw [map_zero] at hb
    refine ((le_card_deepSet hr (le_max_left r N) (φ ∘ₗ f)).trans_eq (key _ φ).symm).trans ?_
    exact card_le_card (monotone_filter_right _ fun y _ hy => hb.trans hy)
  · rw [← map_zero f] at h
    exact not_isDivisiblePoint_deepSet hr ((isDivisiblePoint_map_iff f.toAffineMap hf).1 h)

end TopComb

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Combination

/-!
# The size of the color classes in the colored Tverberg theorem of type B

The colored Tverberg theorem of type B, for `k ≤ d` colors, finds `r` disjoint sets with at most one
point of each color whose convex hulls have a common point if each color class has at least `2 r -
1` points in `ℝᵈ` and `r (d - k + 1) ≤ d`; it is due to S. T. Vrećica and R. T. Živaljević, *New
cases of the colored Tverberg theorem*, Contemp. Math. 178 (1994), for primes `r`. They show that
the number `2 r - 1` is best possible, see the introduction of their paper *Chessboard complexes
indomitable*, arXiv:0911.3512.

`exists_typeB_coloring_of_card` is this statement: for `k ≤ d` there are `k` color classes of
`2 r - 2` different points without such sets. It holds for all `r`, and without the condition
`r (d - k + 1) ≤ d`.

The points are on the coordinate axes. The axis `i < k` has the points of color `i`, of which `r -
1` have a positive and `r - 1` a negative coordinate. A set with at most one point of each color
spans a face of a crosspolytope, up to scaling of the vertices, so the origin is not in its convex
hull. If `x` is a common point of the hulls and `x i ≠ 0`, then each of the `r` sets has a point on
the axis `i` with a coordinate of the sign of `x i`, but there are only `r - 1` such points.
-/

@[expose] public section

open Set
open scoped BigOperators

namespace TopComb.ColoredTverberg

/-- The coordinates of the points on one axis: `r - 1` positive and `r - 1` negative ones. -/
private def axisCoord (r s : ℕ) : ℝ := if s < r - 1 then s + 1 else -(s + 1)

private theorem axisCoord_injective (r : ℕ) : Function.Injective (axisCoord r) := by
  intro s t h
  have hs : (0 : ℝ) ≤ s := s.cast_nonneg
  have ht : (0 : ℝ) ≤ t := t.cast_nonneg
  unfold axisCoord at h
  split_ifs at h
  · exact_mod_cast add_right_cancel h
  · linarith
  · linarith
  · exact_mod_cast add_right_cancel (neg_injective h)

private theorem axisCoord_pos_iff {r s : ℕ} : 0 < axisCoord r s ↔ s < r - 1 := by
  have hs : (0 : ℝ) ≤ s := s.cast_nonneg
  unfold axisCoord
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => by linarith⟩
  · exact ⟨fun h' => by linarith, fun h' => absurd h' h⟩

private theorem one_le_abs_axisCoord (r s : ℕ) : 1 ≤ |axisCoord r s| := by
  have hs : (0 : ℝ) ≤ s := s.cast_nonneg
  unfold axisCoord
  split_ifs
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_neg, abs_of_nonneg (by linarith)]; linarith

/-- **The number `2 r - 1` in the colored Tverberg theorem of type B is best possible** (S. T.
Vrećica and R. T. Živaljević, *New cases of the colored Tverberg theorem* (1994)). For `k ≤ d` there
are `k` color classes of `2 r - 2` points each, all different, in `ℝᵈ` such that `r` pairwise
disjoint sets with at most one point of each color never have convex hulls with a common point. -/
theorem exists_typeB_coloring_of_card (r : ℕ) (hr : 0 < r) {k d : ℕ} (hkd : k ≤ d) :
    ∃ p : Fin k × Fin (2 * r - 2) → EuclideanSpace ℝ (Fin d), Function.Injective p ∧
      ∀ A : Fin r → Finset (Fin k × Fin (2 * r - 2)), (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
        (∀ i, InjOn Prod.fst (A i : Set (Fin k × Fin (2 * r - 2)))) →
          ⋂ i, convexHull ℝ (p '' (A i : Set (Fin k × Fin (2 * r - 2)))) = ∅ := by
  classical
  let e : Fin k → Fin d := Fin.castLE hkd
  have he : Function.Injective e := Fin.castLE_injective hkd
  let p : Fin k × Fin (2 * r - 2) → EuclideanSpace ℝ (Fin d) := fun v =>
    EuclideanSpace.single (e v.1) (axisCoord r v.2)
  have hself (v) : p v (e v.1) = axisCoord r v.2 := by simp [p]
  have hother {v} {i} (h : v.1 ≠ i) : p v (e i) = 0 := by
    simp [p, he.ne h.symm]
  have hne (v : Fin k × Fin (2 * r - 2)) : axisCoord r v.2 ≠ 0 := fun h => by
    have := one_le_abs_axisCoord r v.2
    rw [h, abs_zero] at this
    linarith
  refine ⟨p, fun v w h => ?_, fun A hA hcol => ?_⟩
  · have h1 : v.1 = w.1 := by
      by_contra h1
      have := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x (e w.1)) h
      simp only [hself, hother h1] at this
      exact hne w this.symm
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x (e v.1)) h
    simp only [hself] at h2
    rw [h1, hself] at h2
    exact Prod.ext h1 (Fin.ext (axisCoord_injective r h2))
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_iInter] at hx
  -- some coordinate of `x` on the first `k` axes is not zero
  obtain ⟨i, hi⟩ : ∃ i, x (e i) ≠ 0 := by
    by_contra! h0
    let j : Fin r := ⟨0, hr⟩
    let ε : Fin k → ℝ := fun i => if ∃ v ∈ A j, v.1 = i ∧ 0 < axisCoord r v.2 then 1 else -1
    have hsub : convexHull ℝ (p '' (A j : Set (Fin k × Fin (2 * r - 2)))) ⊆
        {y | 1 ≤ ∑ i, ε i * y (e i)} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        change 1 ≤ ∑ i, ε i * p v (e i)
        rw [Finset.sum_eq_single v.1 (fun i _ hi => by rw [hother hi.symm, mul_zero])
          (fun h => absurd (Finset.mem_univ _) h), hself]
        have h1 := one_le_abs_axisCoord r v.2
        by_cases hpos : 0 < axisCoord r v.2
        · have : ε v.1 = 1 := ite_eq_left ⟨v, hv, rfl, hpos⟩
          rwa [this, one_mul, ← abs_of_pos hpos]
        · have : ε v.1 = -1 := ite_eq_right fun ⟨w, hw, hwv, hw0⟩ => hpos (hcol j hw hv hwv ▸ hw0)
          rwa [this, neg_one_mul, ← abs_of_nonpos (not_lt.1 hpos)]
      · refine fun y hy z hz a b ha hb hab => ?_
        have h1 : 1 ≤ ∑ i, ε i * y (e i) := hy
        have h2 : 1 ≤ ∑ i, ε i * z (e i) := hz
        change 1 ≤ ∑ i, ε i * (a • y + b • z) (e i)
        have h3 : ∑ i, ε i * (a • y + b • z) (e i) =
            a * ∑ i, ε i * y (e i) + b * ∑ i, ε i * z (e i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp; ring
        rw [h3]
        nlinarith
    have := hsub (hx j)
    simp only [mem_ofPred_eq, h0, mul_zero, Finset.sum_const_zero] at this
    linarith
  -- each set has a point on this axis on the same side as `x`
  have key (σ : ℝ) (hσ : 0 < σ * x (e i)) (j : Fin r) :
      ∃ s : Fin (2 * r - 2), (i, s) ∈ A j ∧ 0 < σ * axisCoord r s := by
    by_contra! hno
    have hsub : convexHull ℝ (p '' (A j : Set (Fin k × Fin (2 * r - 2)))) ⊆
        {y | σ * y (e i) ≤ 0} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        change σ * p v (e i) ≤ 0
        by_cases h : v.1 = i
        · subst h
          rw [hself]
          exact hno v.2 hv
        · rw [hother h, mul_zero]
      · refine fun y hy z hz a b ha hb _ => ?_
        have h1 : σ * y (e i) ≤ 0 := hy
        have h2 : σ * z (e i) ≤ 0 := hz
        change σ * (a • y + b • z) (e i) ≤ 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith [mul_nonneg ha (neg_nonneg.2 h1), mul_nonneg hb (neg_nonneg.2 h2)]
    exact absurd (hsub (hx j)) (not_le.2 hσ)
  have hcount (σ : ℝ) (hσ : 0 < σ * x (e i))
      (hS : (Finset.univ.filter fun s : Fin (2 * r - 2) => 0 < σ * axisCoord r s).card < r) :
      False := by
    choose s hs hpos using key σ hσ
    have hinj : Function.Injective s := fun j j' h => by
      by_contra hjj'
      exact Finset.disjoint_left.1 (hA j j' hjj') (hs j) (h ▸ hs j')
    have := Finset.card_le_card_of_injOn s (s := Finset.univ)
      (t := Finset.univ.filter fun s : Fin (2 * r - 2) => 0 < σ * axisCoord r s)
      (fun j _ => by simpa using hpos j) hinj.injOn
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hpos : (Finset.univ.filter fun s : Fin (2 * r - 2) => (s : ℕ) < r - 1).card = r - 1 := by
    rw [Fin.card_filter_val_lt]
    omega
  rcases lt_or_gt_of_ne hi with h | h
  · refine hcount (-1) (by linarith) ?_
    have h1 : (Finset.univ.filter fun s : Fin (2 * r - 2) => 0 < -1 * axisCoord r s) =
        Finset.univ.filter fun s : Fin (2 * r - 2) => ¬ (s : ℕ) < r - 1 := by
      refine Finset.filter_congr fun s _ => ?_
      rw [← axisCoord_pos_iff, neg_one_mul, neg_pos, not_lt]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hne (i, s))⟩
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun s : Fin (2 * r - 2) => (s : ℕ) < r - 1)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    rw [h1]
    omega
  · refine hcount 1 (by linarith) ?_
    simp only [one_mul, axisCoord_pos_iff, hpos]
    omega

end TopComb.ColoredTverberg

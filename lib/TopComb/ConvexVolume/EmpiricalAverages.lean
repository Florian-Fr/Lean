module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Data.Sym.Card

import Mathlib.MeasureTheory.Measure.Real
import TopComb.Subdivisions.Representation

/-!
# Empirical averages and the volume of convex hulls

Let `v` be a finite family of points of norm at most `R` in a real inner product space. Every point
of the convex hull of `v` is at distance at most `R / √k` from the mean of some `k` members of the
family, with repetitions allowed. This is Maurey's lemma on empirical averages, an approximate form
of the theorem of Carathéodory in which the number of points does not depend on the dimension.

The convex hull of `N` points of the unit ball is therefore covered by balls of radius `1 / √k`,
one for each multiset of `k` of the points, and this bounds its volume.

## Main results

* `TopComb.exists_norm_sub_average_le`: Maurey's lemma.
* `TopComb.convexHull_range_subset_iUnion_closedBall`: the covering by balls.
* `TopComb.volume_convexHull_range_le`: the bound `binom(N + k - 1, k) k^(-n/2)` for the volume of
  the hull of `N` points of the unit ball of an `n`-dimensional space, relative to the ball.
* `TopComb.volume_convexHull_eq_zero_of_card_le`: the hull of at most `n` points has volume `0`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 13.2.
* G. Pisier, *Remarques sur un résultat non publié de B. Maurey*, Séminaire d'analyse fonctionnelle
  1980–1981.
-/

public section

open MeasureTheory Metric Module Set

open scoped RealInnerProductSpace ENNReal

namespace TopComb

section InnerProduct

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One step of the selection: if `x` is the mean of the points `v i` of norm at most `R` with the
weights `w`, then to every vector `S` some `v i - x` can be added so that the square of the norm
grows by at most `R²`. -/
theorem exists_norm_add_sub_sq_le [Fintype ι] {v : ι → E} {R : ℝ} (hv : ∀ i, ‖v i‖ ≤ R)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (S : E) :
    ∃ i, ‖S + (v i - ∑ j, w j • v j)‖ ^ 2 ≤ ‖S‖ ^ 2 + R ^ 2 := by
  set x := ∑ j, w j • v j
  by_contra! h
  have hsum : ∑ i, w i * ‖S + (v i - x)‖ ^ 2 ≤ ‖S‖ ^ 2 + R ^ 2 := by
    have hi (i : ι) : w i * ‖S + (v i - x)‖ ^ 2 =
        w i * (‖S‖ ^ 2 - 2 * ⟪S, x⟫ + ‖x‖ ^ 2) + 2 * ⟪S - x, w i • v i⟫ + w i * ‖v i‖ ^ 2 := by
      rw [show S + (v i - x) = (S - x) + v i by abel, norm_add_sq_real, norm_sub_sq_real,
        inner_smul_right]
      ring
    have hx : ∑ i, 2 * ⟪S - x, w i • v i⟫ = 2 * ⟪S, x⟫ - 2 * ‖x‖ ^ 2 := by
      rw [← Finset.mul_sum, ← inner_sum, inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    have hv2 : ∑ i, w i * ‖v i‖ ^ 2 ≤ R ^ 2 := by
      calc ∑ i, w i * ‖v i‖ ^ 2 ≤ ∑ i, w i * R ^ 2 := by
            gcongr with i
            · exact hw i
            · exact hv i
        _ = R ^ 2 := by rw [← Finset.sum_mul, hw1, one_mul]
    simp only [hi, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, hx]
    nlinarith [sq_nonneg ‖x‖]
  have hlt : ∑ i, w i * (‖S‖ ^ 2 + R ^ 2) < ∑ i, w i * ‖S + (v i - x)‖ ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
      by_contra! h0
      have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ h0 i
      linarith
    exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (h i).le (hw i))
      ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (h i) hi⟩
  rw [← Finset.sum_mul, hw1, one_mul] at hlt
  exact absurd hsum (not_le.2 hlt)

/-- **Maurey's lemma** on empirical averages. Let the points `v i` have norm at most `R`, and let
`x` be in their convex hull. For every `k ≥ 1` there is a sequence of `k` of the points, with
repetitions allowed, whose mean is at distance at most `R / √k` from `x`. -/
theorem exists_norm_sub_average_le [Finite ι] {v : ι → E} {R : ℝ} (hv : ∀ i, ‖v i‖ ≤ R)
    {x : E} (hx : x ∈ convexHull ℝ (range v)) {k : ℕ} (hk : 0 < k) :
    ∃ f : Fin k → ι, ‖x - (k : ℝ)⁻¹ • ∑ j, v (f j)‖ ≤ R / √k := by
  have := Fintype.ofFinite ι
  obtain ⟨w, hw, hw1, hwx⟩ := Subdivisions.mem_convexHull_range_iff.1 hx
  have key (k : ℕ) : ∃ f : Fin k → ι, ‖∑ j, (v (f j) - x)‖ ^ 2 ≤ k * R ^ 2 := by
    induction k with
    | zero => exact ⟨Fin.elim0, by simp⟩
    | succ k ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨i, hi⟩ := exists_norm_add_sub_sq_le hv hw hw1 (∑ j, (v (f j) - x))
      rw [hwx] at hi
      refine ⟨Fin.snoc f i, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      push_cast
      linarith
  obtain ⟨f, hf⟩ := key k
  refine ⟨f, ?_⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hR : 0 ≤ R := by
    obtain ⟨i⟩ : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp at hw1
    exact (norm_nonneg _).trans (hv i)
  have h1 : x - (k : ℝ)⁻¹ • ∑ j, v (f j) = -((k : ℝ)⁻¹ • ∑ j, (v (f j) - x)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hk'.ne']
    abel
  rw [h1, norm_neg, norm_smul, norm_inv, Real.norm_natCast]
  have h2 : ‖∑ j, (v (f j) - x)‖ ≤ √k * R := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rwa [mul_pow, Real.sq_sqrt hk'.le]
  calc (k : ℝ)⁻¹ * ‖∑ j, (v (f j) - x)‖ ≤ (k : ℝ)⁻¹ * (√k * R) := by gcongr
    _ = R / √k := by
      rw [eq_div_iff (Real.sqrt_pos.2 hk').ne']
      calc (k : ℝ)⁻¹ * (√k * R) * √k = (k : ℝ)⁻¹ * (√k * √k) * R := by ring
        _ = R := by rw [Real.mul_self_sqrt hk'.le, inv_mul_cancel₀ hk'.ne', one_mul]

/-- The convex hull of finitely many points of norm at most `R` is covered by the balls of radius
`R / √k` around the means of the multisets of `k` of the points. -/
theorem convexHull_range_subset_iUnion_closedBall [Finite ι] {v : ι → E} {R : ℝ}
    (hv : ∀ i, ‖v i‖ ≤ R) {k : ℕ} (hk : 0 < k) :
    convexHull ℝ (range v) ⊆
      ⋃ s : Sym ι k, closedBall ((k : ℝ)⁻¹ • ((s : Multiset ι).map v).sum) (R / √k) := by
  intro x hx
  obtain ⟨f, hf⟩ := exists_norm_sub_average_le hv hx hk
  refine mem_iUnion.2 ⟨⟨Finset.univ.val.map f, by simp⟩, ?_⟩
  rw [mem_closedBall_iff_norm]
  simpa [Function.comp_def, List.sum_ofFn] using hf

end InnerProduct

section Volume

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The volume of the convex hull** of `N` points of norm at most `R` in an `n`-dimensional space
is at most `binom(N + k - 1, k) (R / √k)^n` times the volume of the unit ball, for every `k ≥ 1`. -/
theorem volume_convexHull_range_le [Finite ι] {v : ι → E} {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ i, ‖v i‖ ≤ R) {k : ℕ} (hk : 0 < k) :
    volume.real (convexHull ℝ (range v)) ≤
      (Nat.card ι).multichoose k * (R / √k) ^ finrank ℝ E * volume.real (closedBall (0 : E) 1) := by
  have := Fintype.ofFinite ι
  classical
  calc volume.real (convexHull ℝ (range v))
      ≤ volume.real (⋃ s : Sym ι k,
          closedBall ((k : ℝ)⁻¹ • ((s : Multiset ι).map v).sum) (R / √k)) := by
        refine measureReal_mono (convexHull_range_subset_iUnion_closedBall hv hk) ?_
        exact ((measure_iUnion_fintype_le _ _).trans_lt
          (ENNReal.sum_lt_top.2 fun _ _ ↦ measure_closedBall_lt_top)).ne
    _ ≤ ∑ s : Sym ι k, volume.real
          (closedBall ((k : ℝ)⁻¹ • ((s : Multiset ι).map v).sum) (R / √k)) :=
        measureReal_iUnion_fintype_le _
    _ = _ := by
        simp_rw [Measure.addHaar_real_closedBall' volume _ (div_nonneg hR (Real.sqrt_nonneg _))]
        rw [Finset.sum_const, Finset.card_univ, Sym.card_sym_eq_multichoose, nsmul_eq_mul,
          Nat.card_eq_fintype_card, mul_assoc]

/-- The convex hull of at most `n` points of an `n`-dimensional space has volume `0`. -/
theorem volume_convexHull_eq_zero_of_card_le {V : Set E} (hV : V.Finite)
    (h : V.ncard ≤ finrank ℝ E) : volume (convexHull ℝ V) = 0 := by
  refine measure_mono_null (convexHull_subset_affineSpan V)
    (Measure.addHaar_affineSubspace volume _ fun htop ↦ ?_)
  have := hV.fintype
  have hr : affineSpan ℝ (range ((↑) : V → E)) = ⊤ := by rw [Subtype.range_coe, htop]
  have h1 : finrank ℝ (vectorSpan ℝ (range ((↑) : V → E))) = finrank ℝ E := by
    rw [← direction_affineSpan, hr, AffineSubspace.direction_top, finrank_top]
  rcases Nat.eq_zero_or_pos V.ncard with h2 | h2
  · rw [(Set.ncard_eq_zero hV).1 h2] at htop
    simp at htop
  · have h3 := _root_.finrank_vectorSpan_range_le ℝ ((↑) : V → E) (n := V.ncard - 1) (by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; omega)
    omega

end Volume

end TopComb

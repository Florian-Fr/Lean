module

public import Mathlib.Algebra.Order.Chebyshev
public import TopComb.GeometryOfNumbers.InteriorIntegerPoints
public import TopComb.GeometryOfNumbers.LatticePointInequality
public import TopComb.GeometryOfNumbers.PlanarProductBound

/-!
# Lattice points in the interior, volume and successive minima

Let `K` be a compact convex set with interior points in an `n`-dimensional Euclidean space, let `Λ`
be a lattice, and let `λ_1 ≤ ⋯ ≤ λ_n` be the successive minima of `(K - K) / 2` with respect to `Λ`.
The number of points of `Λ` in the interior of `K` is at least

* `ncard_interior_inter_lattice_ge`: `vol K / det Λ * (1 - n / 4 * ∑ i < n, λ_i - n / 2 * λ_n)`;
* `ncard_interior_inter_lattice_ge_sum`: `vol K / det Λ * (1 - 1 / 2 * ∑ i, i * λ_i)`;
* `ncard_interior_inter_lattice_ge_planar`: `vol K / det Λ * (1 - λ_1 / 2) * (1 - λ_2)` if `n = 2`
  and `λ_2 ≤ 1`.

The successive minima `λ_1, …, λ_n` are `successiveMin Λ (halfDifference K) j` for
`j = 0, …, n - 1`.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), Theorem 1.2, Corollary 1.3 and Theorem 1.4.
-/

@[expose] public section

open Finset Function MeasureTheory Module
open scoped Pointwise NNReal

namespace TopComb.GeometryOfNumbers

/-- The section of an anti-blocking body with the hyperplane `x i = 0` has at most the volume
`n * vol B / b_i`. -/
theorem IsAntiBlocking.sectionVolume_erase_le {n : ℕ} {B : Set (Fin n → ℝ)}
    (hB : IsAntiBlocking B) (i : Fin n) :
    sectionVolume (univ.erase i) B ≤ n * volume.real B / intercept B i := by
  have h1 := hB.sectionVolume_mul_prod_le (univ.erase i)
  have h2 : (univ.erase i)ᶜ = {i} := by ext j; simp
  have hn : n ≠ 0 := by rintro rfl; exact i.elim0
  have h3 : n.factorial = (n - 1).factorial * n := by
    rw [mul_comm, Nat.mul_factorial_pred hn]
  rw [h2, prod_singleton, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, h3,
    mul_assoc, Nat.cast_mul, mul_assoc] at h1
  rw [le_div_iff₀ (hB.intercept_pos i)]
  exact le_of_mul_le_mul_left h1 (by exact_mod_cast (n - 1).factorial_pos)

/-- **The linear bound for a fully shifted body** with the intercepts `a_1 ≥ ⋯ ≥ a_n`, `n ≥ 1`. -/
theorem IsFullyShifted.volume_mul_le_ncard_interior {k : ℕ} {A : Set (Fin (k + 1) → ℝ)}
    (hA : IsFullyShifted A) :
    volume.real A * (1 - (k + 1) / intercept A (Fin.last k) -
      (k + 1) / 2 * ∑ i : Fin k, 1 / intercept A i.castSucc) ≤
        (integerPoints (interior A)).ncard := by
  have h1 := hA.volume_le_ncard_interior (l := Fin.last k) Fin.le_last
  have h2 : ∑ i ∈ univ.erase (Fin.last k), sectionVolume (univ.erase i) A ≤
      (k + 1) * volume.real A * ∑ i : Fin k, 1 / intercept A i.castSucc := by
    have h3 : univ.erase (Fin.last k) = univ.map Fin.castSuccEmb := by
      ext i
      simp only [mem_erase, mem_univ, and_true, mem_map, true_and, Fin.coe_castSuccEmb]
      exact Fin.exists_castSucc_eq.symm
    rw [h3, sum_map, mul_sum]
    refine sum_le_sum fun i _ => (hA.sectionVolume_erase_le _).trans_eq ?_
    push_cast
    rw [mul_one_div]
  have h3 := hA.sectionVolume_erase_le (Fin.last k)
  push_cast at h3
  have h4 : volume.real A * (1 - (k + 1) / intercept A (Fin.last k) -
      (k + 1) / 2 * ∑ i : Fin k, 1 / intercept A i.castSucc) = volume.real A -
        (k + 1) * volume.real A / intercept A (Fin.last k) - 1 / 2 *
          ((k + 1) * volume.real A * ∑ i : Fin k, 1 / intercept A i.castSucc) := by ring
  rw [h4]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : Set E} {n : ℕ}
  (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty)
include hc hK hi

/-- **The lower bound for the lattice points in the interior.** -/
theorem ncard_interior_inter_lattice_ge (hn : finrank ℝ E = n) (Λ : Submodule ℤ E)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    volume.real K / ZLattice.covolume Λ *
      (1 - n / 4 * ∑ j ∈ range (n - 1), (successiveMin Λ (halfDifference K) j : ℝ) -
        n / 2 * successiveMin Λ (halfDifference K) (n - 1)) ≤ (interior K ∩ Λ).ncard := by
  obtain ⟨A, hA, hV, -, hG, ha⟩ := exists_isFullyShifted_reduction hc hK hi hn Λ
  rw [← hV]
  refine le_trans ?_ (Nat.cast_le.2 hG)
  cases n with
  | zero =>
    have h1 : volume.real A ≤ 1 := by
      rw [← sectionVolume_univ hA.isCompact.measurableSet,
        show (univ : Finset (Fin 0)) = ∅ from rfl,
        sectionVolume_empty hA.zero_mem]
    have h2 : 0 < (integerPoints (interior A)).ncard := by
      refine (Set.ncard_pos (finite_integerPoints
        (hA.isCompact.isBounded.subset interior_subset))).2 ⟨0, ?_⟩
      obtain ⟨x, hx⟩ := hA.interior_nonempty
      change _ ∈ interior A
      convert hx using 1
    have h3 : (1 : ℝ) ≤ (integerPoints (interior A)).ncard := by exact_mod_cast h2
    simpa using h1.trans h3
  | succ k =>
    refine le_trans (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
        hA.volume_mul_le_ncard_interior
    have hinv (j : Fin (k + 1)) :
        1 / intercept A j ≤ (successiveMin Λ (halfDifference K) j : ℝ) / 2 := by
      exact (one_div_le_one_div_of_le (two_div_successiveMin_pos hc hK hi hn j) (ha j)).trans_eq
        (one_div_div _ _)
    have h1 : ∑ i : Fin k, 1 / intercept A i.castSucc ≤
        1 / 2 * ∑ j ∈ range k, (successiveMin Λ (halfDifference K) j : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => (successiveMin Λ (halfDifference K) j : ℝ)),
        mul_sum]
      refine sum_le_sum fun i _ => (hinv i.castSucc).trans_eq ?_
      rw [Fin.val_castSucc]; ring
    have h2 := hinv (Fin.last k)
    rw [Fin.val_last] at h2
    have h3 : (0 : ℝ) ≤ k + 1 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 (div_nonneg h3 zero_le_two)
    have h5 := mul_le_mul_of_nonneg_left h2 h3
    rw [mul_one_div] at h5
    rw [Nat.add_sub_cancel]
    push_cast
    linarith

/-- **The lower bound with the linear part of the product** `∏ i, (1 - i * λ_i / 2)`. -/
theorem ncard_interior_inter_lattice_ge_sum (hn : finrank ℝ E = n) (Λ : Submodule ℤ E)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    volume.real K / ZLattice.covolume Λ *
      (1 - 1 / 2 * ∑ j ∈ range n, ((j : ℝ) + 1) * successiveMin Λ (halfDifference K) j) ≤
        (interior K ∩ Λ).ncard := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg measureReal_nonneg
    (ZLattice.covolume_pos Λ volume).le)) (ncard_interior_inter_lattice_ge hc hK hi hn Λ)
  cases n with
  | zero => simp
  | succ k =>
    rw [sum_range_succ, Nat.add_sub_cancel]
    set l : ℕ → ℝ := fun j => successiveMin Λ (halfDifference K) j
    -- Chebyshev's inequality for `λ_i` and `i - n / 2`
    have h1 : MonovaryOn (fun j : ℕ => (j : ℝ) + 1 - (k + 1) / 2) l (range k) :=
      MonotoneOn.monovaryOn (fun i _ j _ hij => by
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        linarith) fun i _ j hj hij => by
          have := mem_range.1 (mem_coe.1 hj)
          exact_mod_cast successiveMin_halfDifference_mono (Λ := Λ) hc hK hi hij (by omega)
    have h2 := h1.sum_mul_sum_le_card_mul_sum
    have h3 : ∑ j ∈ range k, ((j : ℝ) + 1 - (k + 1) / 2) = 0 := by
      have h4 (m : ℕ) : ∑ j ∈ range m, ((j : ℝ) + 1 - (k + 1) / 2) = m * (m - k) / 2 := by
        induction m with
        | zero => simp
        | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
      rw [h4, sub_self]; simp
    rw [h3, zero_mul, card_range] at h2
    have h4 : 0 ≤ ∑ j ∈ range k, ((j : ℝ) + 1 - (k + 1) / 2) * l j := by
      rcases k.eq_zero_or_pos with rfl | hk
      · simp
      · exact nonneg_of_mul_nonneg_right h2 (by exact_mod_cast hk)
    have h5 : ∑ j ∈ range k, ((j : ℝ) + 1 - (k + 1) / 2) * l j =
        ∑ j ∈ range k, ((j : ℝ) + 1) * l j - (k + 1) / 2 * ∑ j ∈ range k, l j := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [h5] at h4
    push_cast
    change 1 - 1 / 2 * (∑ j ∈ range k, ((j : ℝ) + 1) * l j + (k + 1) * l k) ≤
      1 - (k + 1) / 4 * ∑ j ∈ range k, l j - (k + 1) / 2 * l k
    linarith

/-- **The product bound in the plane**: if `λ_2 ≤ 1`, then the interior of `K` has at least
`vol K / det Λ * (1 - λ_1 / 2) * (1 - λ_2)` lattice points. -/
theorem ncard_interior_inter_lattice_ge_planar (hn : finrank ℝ E = 2) (Λ : Submodule ℤ E)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (h : successiveMin Λ (halfDifference K) 1 ≤ 1) :
    volume.real K / ZLattice.covolume Λ * (1 - successiveMin Λ (halfDifference K) 0 / 2) *
      (1 - successiveMin Λ (halfDifference K) 1) ≤ (interior K ∩ Λ).ncard := by
  obtain ⟨A, hA, hV, -, hG, ha⟩ := exists_isFullyShifted_reduction hc hK hi hn Λ
  rw [← hV]
  refine le_trans ?_ (Nat.cast_le.2 hG)
  have h0 := two_div_successiveMin_pos (Λ := Λ) hc hK hi hn
  have hinv (j : Fin 2) :
      1 / intercept A j ≤ (successiveMin Λ (halfDifference K) j : ℝ) / 2 := by
    exact (one_div_le_one_div_of_le (h0 j) (ha j)).trans_eq (one_div_div _ _)
  have h1 := hinv 0
  have h2 := hinv 1
  have h1' := ha 1
  have h01 : (successiveMin Λ (halfDifference K) 0 : ℝ) ≤ successiveMin Λ (halfDifference K) 1 := by
    exact_mod_cast successiveMin_halfDifference_mono (Λ := Λ) hc hK hi zero_le_one (by omega)
  have hpos : (0 : ℝ) < successiveMin Λ (halfDifference K) 1 := by
    exact_mod_cast successiveMin_halfDifference_pos (Λ := Λ) hc hK hi (by omega)
  have h' : (successiveMin Λ (halfDifference K) 1 : ℝ) ≤ 1 := by exact_mod_cast h
  simp only [Fin.val_zero, Fin.val_one] at h1 h2 h1'
  have hq : 2 ≤ intercept A 1 := le_trans ((le_div_iff₀ hpos).2 (by linarith)) h1'
  refine le_trans ?_ (hA.volume_mul_le_ncard_interior_of_planar hq)
  have h3 : (2 : ℝ) / intercept A 1 = 2 * (1 / intercept A 1) := by ring
  refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) measureReal_nonneg)
    (by rw [h3]; linarith) (by linarith) (mul_nonneg measureReal_nonneg (by linarith))

end TopComb.GeometryOfNumbers

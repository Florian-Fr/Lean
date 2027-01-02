module

public import LatticePointBounds.MainTheorems

/-!
# Lattice points in the interior

Sections 7 and 8 of arXiv:2610.41125.

* `lemma_7_1`: the lower bound for a fully shifted body in terms of the sections of codimension one;
* `interior_simplex_count`: the interior of `m Δ_n` has `(m - 1).choose n` integer points;
* `coefficient_one_half_optimal`: the coefficient `1 / 2` in Corollary 1.3 cannot be decreased;
* `lemma_8_1`: the lower bound for a right triangle;
* `planar_product_bound`: the product bound for planar fully shifted bodies.
-/

@[expose] public section

open MeasureTheory Module Finset TopComb.GeometryOfNumbers
open scoped Pointwise

namespace LatticePointBounds

/-- **Lemma 7.1 of arXiv:2610.41125** for a fully shifted body `A` in `ℝ^n`, `n = k + 1`:
`G(int A) ≥ vol A - V_{[n] ∖ {n}} - 1 / 2 * ∑ i < n, V_{[n] ∖ {i}}`. -/
theorem lemma_7_1 {k : ℕ} {A : Set (Fin (k + 1) → ℝ)} (hA : IsFullyShifted A) :
    volume.real A - sectionVolume (univ.erase (Fin.last k)) A -
        1 / 2 * ∑ i : Fin k, sectionVolume (univ.erase i.castSucc) A ≤
      (integerPoints (interior A)).ncard := by
  have h1 := hA.volume_le_ncard_interior (l := Fin.last k) Fin.le_last
  have h2 : univ.erase (Fin.last k) = univ.map Fin.castSuccEmb := by
    ext i
    simp only [mem_erase, mem_univ, and_true, mem_map, true_and, Fin.coe_castSuccEmb]
    exact Fin.exists_castSucc_eq.symm
  have h3 : ∑ i ∈ univ.erase (Fin.last k), sectionVolume (univ.erase i) A =
      ∑ i : Fin k, sectionVolume (univ.erase i.castSucc) A := by
    rw [h2, sum_map]; rfl
  rw [h3] at h1
  linarith

/-- The interior of the simplex `{x ≥ 0 | ∑ i, x i ≤ m}` in `ℝ^n` has `(m - 1).choose n` integer
points (Section 7 of arXiv:2610.41125). -/
theorem interior_simplex_count (n : ℕ) {m : ℕ} (hm : 0 < m) :
    (integerPoints (interior (cornerSimplex (Fin n) m))).ncard = (m - 1).choose n := by
  rw [ncard_integerPoints_interior_cornerSimplex _ hm, Fintype.card_fin]

/-- The inequality `∏ i, (1 - x i) ≤ 1 - s + s ^ 2` for numbers `x i ∈ [0, 1]` with the sum `s`. -/
private theorem prod_one_sub_le {ι : Type*} (S : Finset ι) {x : ι → ℝ} (h0 : ∀ i ∈ S, 0 ≤ x i)
    (h1 : ∀ i ∈ S, x i ≤ 1) :
    ∏ i ∈ S, (1 - x i) ≤ 1 - ∑ i ∈ S, x i + (∑ i ∈ S, x i) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have h2 := ih (fun j hj => h0 j (mem_insert_of_mem hj)) fun j hj => h1 j (mem_insert_of_mem hj)
    have h3 := h0 i (mem_insert_self i S)
    have h4 := h1 i (mem_insert_self i S)
    have h5 : 0 ≤ ∑ j ∈ S, x j := sum_nonneg fun j hj => h0 j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi]
    set s := ∑ j ∈ S, x j
    have h6 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h4)
    nlinarith [mul_nonneg h3 h5, mul_nonneg h3 (sq_nonneg s)]

/-- **The coefficient `1 / 2` in Corollary 1.3 of arXiv:2610.41125 cannot be decreased**: for
`n ≥ 1`, every lattice `Λ` in `ℝ^n` and every `c < 1 / 2` there is a convex body `K` with
`G(int K, Λ) < vol K / det Λ * (1 - c * ∑ i, i λ_i)`. -/
theorem coefficient_one_half_optimal {n : ℕ} (hn : 1 ≤ n)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] {c : ℝ}
    (hc : c < 1 / 2) : ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsConvexBody K ∧
      ((interior K ∩ Λ).ncard : ℝ) <
        volume.real K / ZLattice.covolume Λ * (1 - c * ∑ i ∈ Icc 1 n, i * succMin Λ K i) := by
  have hrank : finrank ℤ Λ = n := by rw [ZLattice.rank ℝ Λ, finrank_euclideanSpace_fin]
  let b : Basis (Fin n) ℤ Λ := finBasisOfFinrankEq ℤ Λ hrank
  let N : ℝ := ∑ i ∈ Icc 1 n, (i : ℝ)
  have hN : 0 < N := sum_pos (fun i hi => by
    have := (mem_Icc.1 hi).1
    exact_mod_cast this) ⟨1, mem_Icc.2 ⟨le_rfl, hn⟩⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max (n : ℝ) (N / (1 - 2 * c)))
  have hmn : n < m := by exact_mod_cast (le_max_left _ _).trans_lt hm
  have hm0 : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmN : N / m < 1 - 2 * c := by
    have h1 := (div_lt_iff₀ (by linarith)).1 ((le_max_right _ _).trans_lt hm)
    rw [div_lt_iff₀ hm', mul_comm]; exact h1
  refine ⟨_, isConvexBody_simplex b 0 hm0, ?_⟩
  rw [volume_simplex b 0 hm0, ncard_interior_simplex b (zero_mem Λ) hm0]
  have h1 : ∑ i ∈ Icc 1 n, (i : ℝ) * succMin Λ ((0 : EuclideanSpace ℝ (Fin n)) +ᵥ (m : ℝ) •
      convexHull ℝ (insert 0 (Set.range fun i => (b i : EuclideanSpace ℝ (Fin n))))) i =
        2 * (N / m) := by
    have h2 : 2 * (N / m) = ∑ i ∈ Icc 1 n, (i : ℝ) * (2 / m) := by rw [← sum_mul]; ring
    rw [h2]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨h3, h4⟩ := mem_Icc.1 hi
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h3
    rw [succMin_add_one]
    exact congrArg _ (successiveMin_simplex b 0 hm0 ⟨i, h4⟩)
  have h2 : (((m - 1).choose n : ℕ) : ℝ) =
      (m : ℝ) ^ n / n.factorial * ∏ i ∈ Icc 1 n, (1 - (i : ℝ) / m) := by
    have h3 : (((m - 1).choose n : ℕ) : ℝ) * n.factorial = ∏ i ∈ Icc 1 n, ((m : ℝ) - i) := by
      rw [mul_comm]
      have h4 : n.factorial * (m - 1).choose n = ∏ i ∈ range n, (m - 1 - i) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      have h5 : ((n.factorial * (m - 1).choose n : ℕ) : ℝ) =
          ∏ i ∈ range n, ((m - 1 - i : ℕ) : ℝ) := by
        rw [h4]; push_cast; rfl
      rw [prod_Icc_eq fun i => (m : ℝ) - i,
        Fin.prod_univ_eq_prod_range (fun j => (m : ℝ) - (j + 1 : ℕ))]
      push_cast at h5 ⊢
      rw [h5]
      refine prod_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have h4 : ∏ i ∈ Icc 1 n, ((m : ℝ) - i) = m ^ n * ∏ i ∈ Icc 1 n, (1 - (i : ℝ) / m) := by
      have h5 : (m : ℝ) ^ n = ∏ _i ∈ Icc 1 n, (m : ℝ) := by simp
      rw [h5, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by field_simp
    have h5 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [div_mul_eq_mul_div, eq_div_iff h5, h3, h4]
  rw [h1, h2]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have h3 := prod_one_sub_le (Icc 1 n) (x := fun i => (i : ℝ) / m) (fun i _ => by positivity)
    fun i hi => by
      rw [div_le_one hm']
      exact_mod_cast (mem_Icc.1 hi).2.trans hmn.le
  have h4 : ∑ i ∈ Icc 1 n, (i : ℝ) / m = N / m := by rw [← sum_div]
  rw [h4] at h3
  have h5 : 0 < N / m := div_pos hN hm'
  nlinarith

/-- **Lemma 8.1 of arXiv:2610.41125**: let `p ≥ q ≥ 2` and `δ = q - ⌈q⌉ + 1`. The interior of the
triangle `conv {0, p e_1, q e_2}` has at least `(q - 2) (p - δ) / 2` integer points. -/
theorem lemma_8_1 {p q : ℝ} (hq : 2 ≤ q) (hpq : q ≤ p) :
    (q - 2) * (p - (q - (⌈q⌉ - 1))) / 2 ≤
      (integerPoints (interior (convexHull ℝ {0, ![p, 0], ![0, q]}))).ncard := by
  have ha : ∀ i : Fin 2, 0 < ![p, q] i := by
    intro i; fin_cases i <;> simp <;> linarith
  have h1 : convexHull ℝ {0, ![p, 0], ![0, q]} = axialSimplex ![p, q] := by
    rw [← convexHull_eq_axialSimplex ha]
    congr 2
    ext x
    have h2 : (Pi.single 0 p : Fin 2 → ℝ) = ![p, 0] := by ext i; fin_cases i <;> simp
    have h3 : (Pi.single 1 q : Fin 2 → ℝ) = ![0, q] := by ext i; fin_cases i <;> simp
    simp [Fin.exists_fin_two, h2, h3, eq_comm]
  rw [h1]
  have hS := isAntiBlocking_axialSimplex ha
  have h2 : intercept (axialSimplex ![p, q]) 0 = p := intercept_axialSimplex ha 0
  have h3 : intercept (axialSimplex ![p, q]) 1 = q := intercept_axialSimplex ha 1
  have h4 : 1 ≤ ⌈q⌉ := Int.ceil_pos.2 (by linarith)
  obtain ⟨h, hh⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h4)
  have h5 : (h : ℝ) = ⌈q⌉ - 1 := by
    have : ((h : ℤ) : ℝ) = ((⌈q⌉ - 1 : ℤ) : ℝ) := by rw [hh]
    push_cast at this; exact this
  have h6 := hS.triangle_le_ncard_interior (h := h) (δ := q - (⌈q⌉ - 1))
    (by linarith [Int.ceil_lt_add_one q]) (by linarith [Int.le_ceil q]) (by rw [h3, h5]; ring)
    (by rw [h2, h3]; exact hpq)
  rwa [h2, h3] at h6

/-- **The product bound for planar fully shifted bodies**, from the proof of Theorem 1.4 of
arXiv:2610.41125: if the axial intercepts are `p ≥ q ≥ 2`, then
`G(int A) ≥ vol A * (1 - 1 / p) * (1 - 2 / q)`. -/
theorem planar_product_bound {A : Set (Fin 2 → ℝ)} (hA : IsFullyShifted A)
    (hq : 2 ≤ intercept A 1) :
    volume.real A * (1 - 1 / intercept A 0) * (1 - 2 / intercept A 1) ≤
      (integerPoints (interior A)).ncard :=
  hA.volume_mul_le_ncard_interior_of_planar hq

end LatticePointBounds

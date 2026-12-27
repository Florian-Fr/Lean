module

public import TopComb.Incidences.SzemerediTrotter

/-!
# Incidences on lines with many points

Let `P` be a set of `n` points in the plane and let `k ≥ 2`. The lines that contain at least `k`
points of `P` have altogether at most `256 n² / k² + 8 n` incidences with `P`.

* `TopComb.Incidences.card_incidences_le_of_forall_le`: the bound for every finite set of such
  lines, for natural numbers; `TopComb.Incidences.card_incidences_le_div_add` for real numbers.
* `TopComb.Incidences.ncard_incidences_richLines_le`: the bound for the set of all these lines.

The number of these lines is bounded in `TopComb.Incidences.card_richLines_le`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Exercise 4.1.6(b).
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TopComb.Incidences

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable (P : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) {k : ℕ}

open scoped Classical in
/-- If each of the lines of `L` contains at least `k ≥ 2` of the `n` points of `P`, then the number
`I` of incidences satisfies `I ≤ 8 n` or `k² I ≤ 256 n²`. -/
theorem card_incidences_le_of_forall_le (hL : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) (hk : 2 ≤ k)
    (h : ∀ ℓ ∈ L, k ≤ #{x ∈ P | x ∈ ℓ}) :
    #{q ∈ P ×ˢ L | q.1 ∈ q.2} ≤ 8 * #P ∨
      k ^ 2 * #{q ∈ P ×ˢ L | q.1 ∈ q.2} ≤ 256 * #P ^ 2 := by
  have h0 : #{q ∈ P ×ˢ L | q.1 ∈ q.2} = ∑ ℓ ∈ L, #{x ∈ P | x ∈ ℓ} := by
    simp_rw [card_filter]
    rw [sum_product_right]
  rw [h0]
  have hST := sum_card_sub_one_pow_three_le_lines P L hL
  set e := ∑ ℓ ∈ L, (#{x ∈ P | x ∈ ℓ} - 1) with he
  have h1 : ∑ ℓ ∈ L, #{x ∈ P | x ∈ ℓ} ≤ 2 * e := by
    rw [he, mul_sum]
    exact sum_le_sum fun ℓ hℓ => by have := h ℓ hℓ; omega
  have h2 : #L * k ≤ 2 * e := (card_nsmul_le_sum L _ k h).trans h1
  rcases hST with h3 | h3
  · exact .inl (by omega)
  rcases e.eq_zero_or_pos with h4 | h4
  · exact .inl (by omega)
  right
  have h5 : 2 * (#L).choose 2 ≤ #L ^ 2 := by
    rw [Nat.choose_two_right, sq]
    exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h6 : e ^ 2 * (k ^ 2 * e) ≤ e ^ 2 * (128 * #P ^ 2) := by
    calc
      _ = e ^ 3 * k ^ 2 := by ring
      _ ≤ 64 * #P ^ 2 * (#L).choose 2 * k ^ 2 := Nat.mul_le_mul_right _ h3
      _ = 32 * #P ^ 2 * (2 * (#L).choose 2) * k ^ 2 := by ring
      _ ≤ 32 * #P ^ 2 * #L ^ 2 * k ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h5)
      _ = 32 * #P ^ 2 * (#L * k) ^ 2 := by ring
      _ ≤ 32 * #P ^ 2 * (2 * e) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2)
      _ = _ := by ring
  have h7 : k ^ 2 * e ≤ 128 * #P ^ 2 := Nat.le_of_mul_le_mul_left h6 (by positivity)
  calc
    _ ≤ k ^ 2 * (2 * e) := Nat.mul_le_mul_left _ h1
    _ = 2 * (k ^ 2 * e) := by ring
    _ ≤ 2 * (128 * #P ^ 2) := Nat.mul_le_mul_left _ h7
    _ = _ := by ring

open scoped Classical in
/-- **Incidences on rich lines**: if each of the lines of `L` contains at least `k ≥ 2` of the `n`
points of `P`, then there are at most `256 n² / k² + 8 n` incidences between `P` and `L`. -/
theorem card_incidences_le_div_add (hL : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) (hk : 2 ≤ k)
    (h : ∀ ℓ ∈ L, k ≤ #{x ∈ P | x ∈ ℓ}) :
    (#{q ∈ P ×ˢ L | q.1 ∈ q.2} : ℝ) ≤ 256 * (#P : ℝ) ^ 2 / k ^ 2 + 8 * #P := by
  rcases card_incidences_le_of_forall_le P L hL hk h with h1 | h1
  · refine le_trans (by exact_mod_cast h1) (le_add_of_nonneg_left (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast h1

/-- **Incidences on rich lines** (J. Matoušek, *Lectures on Discrete Geometry*, Exercise 4.1.6(b)):
for `k ≥ 2` the lines that contain at least `k` points of a set `P` of `n` points have altogether
at most `256 n² / k² + 8 n` incidences with `P`. -/
theorem ncard_incidences_richLines_le (hk : 2 ≤ k) :
    ({q : ℝ² × AffineSubspace ℝ ℝ² | q.1 ∈ P ∧ q.2 ∈ richLines P k ∧ q.1 ∈ q.2}.ncard : ℝ) ≤
      256 * (#P : ℝ) ^ 2 / k ^ 2 + 8 * #P := by
  classical
  have hmem {ℓ} : ℓ ∈ (finite_richLines P hk).toFinset ↔ ℓ ∈ richLines P k :=
    (finite_richLines P hk).mem_toFinset
  convert card_incidences_le_div_add P (finite_richLines P hk).toFinset
    (fun ℓ hℓ => (hmem.1 hℓ).1) hk fun ℓ hℓ => ?_ using 2
  · rw [← Set.ncard_coe_finset]
    congr 2
    ext q
    simp [and_assoc]
  · refine (hmem.1 hℓ).2.trans_eq ?_
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp

end TopComb.Incidences

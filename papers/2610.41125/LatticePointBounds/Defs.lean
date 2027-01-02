module

public import TopComb.GeometryOfNumbers.LatticeCoordinates

/-!
# Convex bodies and successive minima

The definitions of Section 1 of arXiv:2610.41125.

* `IsConvexBody K`: `K` is compact and convex and has interior points;
* `succMin Λ K i`: the successive minimum `λ_i(K_s, Λ)` of `K_s = (K - K) / 2`, for `1 ≤ i ≤ n`;
* `isLeast_succMin`: the successive minimum is the least `ρ > 0` such that the lattice points of
  `ρ K_s` span a space of dimension at least `i`.

The body `K_s` is `TopComb.GeometryOfNumbers.halfDifference K`. The number of lattice points
`G(S, Λ)` is the cardinality `(S ∩ Λ).ncard`, and `det Λ` is `ZLattice.covolume Λ`.
-/

@[expose] public section

open MeasureTheory Module TopComb.GeometryOfNumbers
open scoped Pointwise

namespace LatticePointBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Convex bodies** are compact convex sets with interior points. -/
def IsConvexBody (K : Set E) : Prop := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- **The successive minimum** `λ_i(K_s, Λ)` of `K_s = (K - K) / 2`, for `1 ≤ i ≤ n`. -/
noncomputable def succMin (Λ : Submodule ℤ E) (K : Set E) (i : ℕ) : ℝ :=
  successiveMin Λ (halfDifference K) (i - 1)

theorem succMin_add_one (Λ : Submodule ℤ E) (K : Set E) (i : ℕ) :
    succMin Λ K (i + 1) = successiveMin Λ (halfDifference K) i := rfl

/-- The successive minimum `λ_i(K_s, Λ)` is the least `ρ > 0` such that the vectors of `Λ` in
`ρ K_s` span a space of dimension at least `i`. -/
theorem isLeast_succMin [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {K : Set E} (hK : IsConvexBody K) {i : ℕ} (h1 : 1 ≤ i)
    (hi : i ≤ finrank ℝ E) :
    IsLeast {ρ : ℝ | 0 < ρ ∧ i ≤ finrank ℝ (Submodule.span ℝ (ρ • halfDifference K ∩ Λ))}
      (succMin Λ K i) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
  exact isLeast_successiveMin_halfDifference hK.1 hK.2.1 hK.2.2 hi

theorem succMin_pos [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {K : Set E} (hK : IsConvexBody K) {i : ℕ} (h1 : 1 ≤ i)
    (hi : i ≤ finrank ℝ E) : 0 < succMin Λ K i :=
  (isLeast_succMin hK h1 hi).1.1

theorem succMin_mono [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {K : Set E} (hK : IsConvexBody K) {i j : ℕ} (hij : i ≤ j) (h1 : 1 ≤ j)
    (hj : j ≤ finrank ℝ E) : succMin Λ K i ≤ succMin Λ K j := by
  have h := successiveMin_halfDifference_mono (Λ := Λ) hK.1 hK.2.1 hK.2.2
    (Nat.sub_le_sub_right hij 1) (by omega)
  exact_mod_cast h

/-- Products over `1 ≤ i ≤ n` as products over `Fin n`. -/
theorem prod_Icc_eq {n : ℕ} (f : ℕ → ℝ) : ∏ i ∈ Finset.Icc 1 n, f i = ∏ j : Fin n, f (j + 1) := by
  rw [Fin.prod_univ_eq_prod_range (fun j => f (j + 1)), Finset.range_eq_Ico,
    Finset.prod_Ico_add' f 0 n 1]
  rfl

/-- Sums over `1 ≤ i ≤ n` as sums over `0 ≤ j < n`. -/
theorem sum_Icc_eq {n : ℕ} (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ j ∈ Finset.range n, f (j + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 n 1]
  rfl

end LatticePointBounds

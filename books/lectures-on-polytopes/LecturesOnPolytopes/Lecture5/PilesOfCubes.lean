module

public import TopComb.Polytopes.PilesOfCubes

/-!
# Lecture 5: piles of cubes

G. M. Ziegler, *Lectures on Polytopes*, Example 5.4, pp. 131–132.

The pile of cubes `P_d(z₁, …, z_d)` is `TopComb.Polytopes.pileOfCubes z` with `z : Fin d → ℕ`. In
the definition of the box the index `i` runs over `1 ≤ i ≤ d`. The functions `fᵢ` that define the
lifting have to be strictly convex at the integers `k ≥ 0`, which is written as
`2 fᵢ(k + 1) < fᵢ(k) + fᵢ(k + 2)`.
-/

public section

open Set Convex TopComb TopComb.Polytopes

namespace LecturesOnPolytopes

variable {d : ℕ} (z : Fin d → ℕ)

/-- **The pile of cubes** (Example 5.4, p. 131) is the complex of the cubes
`C(k) = {x | kᵢ ≤ xᵢ ≤ kᵢ + 1}` with `0 ≤ kᵢ < zᵢ` and of all their nonempty faces. It subdivides
the box `B(z) = {x | 0 ≤ xᵢ ≤ zᵢ}`. -/
theorem example_5_4 (hz : ∀ i, 1 ≤ z i) :
    (pileOfCubes z).cells = {P | ∃ k : Fin d → ℕ, (∀ i, k i < z i) ∧
      IsFace {x : Fin d → ℝ | ∀ i, k i ≤ x i ∧ x i ≤ k i + 1} P ∧ P.Nonempty} ∧
    (pileOfCubes z).cells.Finite ∧
    ⋃₀ (pileOfCubes z).cells = {x : Fin d → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ z i} :=
  ⟨Set.ext fun _ => mem_cells_pileOfCubes_iff, finite_cells_pileOfCubes z,
    sUnion_cells_pileOfCubes hz⟩

/-- **The vertices of the pile of cubes** (Example 5.4, p. 131) are the integer points of the box;
their number is `∏ (zᵢ + 1)`. -/
theorem example_5_4_vertices (hz : ∀ i, 1 ≤ z i) :
    (pileOfCubes z).vertices = {x : Fin d → ℝ | (∀ i, 0 ≤ x i ∧ x i ≤ z i) ∧
      ∀ i, ∃ m : ℤ, x i = m} ∧
    (pileOfCubes z).vertices.ncard = ∏ i, (z i + 1) := by
  refine ⟨?_, ncard_vertices_pileOfCubes hz⟩
  rw [vertices_pileOfCubes hz]
  ext x
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> obtain ⟨m, hm, hx⟩ := h i
    · rw [hx]
      exact ⟨Nat.cast_nonneg m, Nat.cast_le.2 hm⟩
    · exact ⟨m, by rw [hx, Int.cast_natCast]⟩
  · rintro ⟨h, h'⟩ i
    obtain ⟨m, hm⟩ := h' i
    have h1 := h i
    rw [hm] at h1
    have h2 : 0 ≤ m := Int.cast_nonneg_iff.1 h1.1
    lift m to ℕ using h2
    rw [Int.cast_natCast] at h1 hm
    exact ⟨m, Nat.cast_le.1 h1.2, hm⟩

/-- **The number of cubes** (Example 5.4, p. 131): the pile is pure of dimension `d` and consists of
`∏ zᵢ` cubes. -/
theorem example_5_4_cubes : (pileOfCubes z).IsPureOfDim d ∧
    {P | P ∈ (pileOfCubes z).cells ∧ affineDim P = d}.ncard = ∏ i, z i := by
  have h1 := isPureOfDim_pileOfCubes z
  have h2 := ncard_cubes_pileOfCubes z
  rw [Fintype.card_fin] at h1 h2
  exact ⟨h1, h2⟩

/-- **The pile of cubes is a regular subdivision** (Example 5.4, pp. 131–132): it consists of the
projections of the lower faces of `conv {(v, f v)}`, where `v` runs through the integer points of
the box and `f x = f₁(x₁) + ⋯ + f_d(x_d)` for functions `fᵢ` that are strictly convex at the
integers. -/
theorem example_5_4_regular (hz : ∀ i, 1 ≤ z i) {f : Fin d → ℝ → ℝ}
    (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2)) :
    ∃ hP : IsPolytope (convexHull ℝ
        ((fun v : Fin d → ℝ => (v, ∑ i, f i (v i))) '' (pileOfCubes z).vertices)),
      lowerComplex hP = pileOfCubes z :=
  ⟨_, lowerComplex_pileOfCubes hz hf⟩

/-- **The pile of cubes is a regular subdivision** (Example 5.4, pp. 131–132), with a sum
`f x = f₁(x₁) + ⋯ + f_d(x_d)` of strictly convex functions on `ℝ` as heights. -/
theorem example_5_4_strictConvexOn (hz : ∀ i, 1 ≤ z i) {f : Fin d → ℝ → ℝ}
    (hf : ∀ i, StrictConvexOn ℝ univ (f i)) :
    ∃ hP : IsPolytope (convexHull ℝ
        ((fun v : Fin d → ℝ => (v, ∑ i, f i (v i))) '' (pileOfCubes z).vertices)),
      lowerComplex hP = pileOfCubes z :=
  example_5_4_regular z hz fun i => (hf i).two_mul_lt

/-- **The canonical choice** `f x = x₁² + ⋯ + x_d²` (Example 5.4, p. 132). -/
theorem example_5_4_squares (hz : ∀ i, 1 ≤ z i) :
    ∃ hP : IsPolytope (convexHull ℝ
        ((fun v : Fin d → ℝ => (v, ∑ i, v i ^ 2)) '' (pileOfCubes z).vertices)),
      lowerComplex hP = pileOfCubes z :=
  example_5_4_regular z hz (f := fun _ x => x ^ 2) fun _ => two_mul_sq_lt

end LecturesOnPolytopes

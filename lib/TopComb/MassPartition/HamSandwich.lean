module

public import TopComb.MassPartition.Masses

/-!
# The ham sandwich theorem

* `exists_hyperplane_bisecting`: `d ≥ 1` finite Borel measures on `ℝ^d` for which every affine
  hyperplane is null are bisected by one affine hyperplane.
* `exists_hyperplane_bisecting_of_absolutelyContinuous`: the case of finite measures absolutely
  continuous with respect to Lebesgue measure.

The proof is `massEquipartPropK_ham_sandwich` (`MassPartition/Masses.lean`), the case `k = 1` of the
Grünbaum–Hadwiger–Ramos problem. For finite point sets see `exists_bisecting_hyperplane`
(`Convex/HyperplaneTransversal.lean`).
-/

@[expose] public section

open MeasureTheory Set

namespace TopComb.MassPartition

open TopComb.Products

variable {d : ℕ}

/-- **The ham sandwich theorem.** Let `μ₁, …, μ_d` be finite Borel measures on `ℝ^d`, `d ≥ 1`, for
which every affine hyperplane is null. Then there is an affine hyperplane `{y | ⟪u, y⟫ = a}`, `u ≠ 0`,
such that each of its two open half-spaces has half of each measure. -/
theorem exists_hyperplane_bisecting (hd : d ≠ 0) (μ : Fin d → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ i, ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 → ∀ a : ℝ, μ i {y | inner ℝ u y = a} = 0) :
    ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ ∃ a : ℝ, ∀ i,
      μ i {y | a < inner ℝ u y} = μ i univ / 2 ∧ μ i {y | inner ℝ u y < a} = μ i univ / 2 := by
  obtain ⟨u, a, h⟩ := massEquipartPropK_ham_sandwich (Nat.one_le_iff_ne_zero.2 hd) μ
    fun i => ⟨inferInstance, hμ i⟩
  have hu : u 0 ≠ 0 := (h ⟨0, Nat.pos_of_ne_zero hd⟩).1 0
  refine ⟨u 0, hu, a 0, fun i => ?_⟩
  have heq : μ i {y | a 0 < inner ℝ (u 0) y} = μ i {y | inner ℝ (u 0) y < a 0} := by
    simpa [affineOrthant, walshSign] using (h i).2 (fun _ => 0) (fun _ => 1)
  have hm : Measurable fun y : EuclideanSpace ℝ (Fin d) => (inner ℝ (u 0) y : ℝ) := by fun_prop
  have hsum : μ i {y | a 0 < inner ℝ (u 0) y} + μ i {y | inner ℝ (u 0) y < a 0} = μ i univ := by
    rw [← measure_union (disjoint_left.2 fun y h1 h2 => lt_asymm h1 h2)
      (measurableSet_lt hm measurable_const)]
    refine measure_congr (Filter.eventuallyEqSet_univ.2 ?_)
    refine measure_mono_null (fun y hy => ?_) (hμ i (u 0) hu (a 0))
    by_contra hne
    exact hy ((lt_or_gt_of_ne hne).symm)
  rw [← heq] at hsum ⊢
  rw [← hsum, ← two_mul, mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  exact ⟨rfl, rfl⟩

/-- **The ham sandwich theorem** for finite measures on `ℝ^d`, `d ≥ 1`, absolutely continuous with
respect to Lebesgue measure. -/
theorem exists_hyperplane_bisecting_of_absolutelyContinuous (hd : d ≠ 0)
    (μ : Fin d → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ i, μ i ≪ volume) :
    ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ ∃ a : ℝ, ∀ i,
      μ i {y | a < inner ℝ u y} = μ i univ / 2 ∧ μ i {y | inner ℝ u y < a} = μ i univ / 2 :=
  exists_hyperplane_bisecting hd μ fun i _ hu a => hμ i (volume_setOf_inner_eq hu a)

end TopComb.MassPartition

module

public import MetricReconstruction.RationalIndecomposableProducts

@[expose] public section

/-! # Betti-number recurrences from exact multiplication -/

noncomputable section

open CategoryTheory Module TauCeti
open scoped MonoidalCategory

namespace MetricReconstruction

/-- If multiplication by `a` is exact in every degree, its image ranks in two
consecutive degrees of the complex add up to the rational Betti number. -/
theorem exists_finrank_fieldHomology_add_of_cup_exact
    {X : TopCat.{0}} [∀ j, Module.Finite ℚ (fieldHomology ℚ X j)] {p : ℕ}
    (a : ratCoh X p)
    (hpreimage : ∀ (q : ℕ) (b : ratCoh X q), cup X rfl a b = 0 →
      b = 0 ∨ ∃ (i : ℕ) (hi : p + i = q) (c : ratCoh X i), cup X hi a c = b)
    (hsq : ∀ (q : ℕ) (b : ratCoh X q), cup X rfl a (cup X rfl a b) = 0) :
    ∃ r : ℕ → ℕ, ∀ j,
      finrank ℚ (fieldHomology ℚ X j) = r j + (if p ≤ j then r (j - p) else 0) := by
  let d (j : ℕ) : ratCoh X j →ₗ[ℚ] ratCoh X (p + j) := cup X rfl a
  refine ⟨fun j => finrank ℚ (d j).range, fun j => ?_⟩
  let : Module.Finite ℚ (ratCoh X j) := (X.finite_singularCohomology_iff j).2 inferInstance
  rw [← X.finrank_singularCohomology j]
  change finrank ℚ (ratCoh X j) =
    finrank ℚ (d j).range + (if p ≤ j then finrank ℚ (d (j - p)).range else 0)
  rw [← (d j).finrank_range_add_finrank_ker]
  by_cases hj : p ≤ j
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [ite_eq_left (Nat.le_add_right p q), Nat.add_sub_cancel_left]
    have hker : (d (p + q)).ker = (d q).range := by
      ext b
      constructor
      · intro hb
        rcases hpreimage (p + q) b hb with rfl | ⟨i, hi, c, hc⟩
        · exact Submodule.zero_mem _
        · obtain rfl : i = q := Nat.add_left_cancel hi
          exact ⟨c, hc⟩
      · rintro ⟨c, rfl⟩
        exact hsq q c
    rw [hker]
  · rw [ite_eq_right hj]
    have hker : (d j).ker = ⊥ := by
      ext b
      rw [Submodule.mem_bot ℚ]
      constructor
      · intro hb
        rcases hpreimage j b hb with h | ⟨i, hi, _⟩
        · exact h
        · omega
      · rintro rfl
        exact LinearMap.map_zero _
    rw [hker, finrank_bot]

/-- The image ranks of multiplication by a nonzero odd primitive class give
a two-term decomposition of each rational Betti number. -/
theorem exists_finrank_fieldHomology_add_of_nonzero_primitive
    {X : TopCat.{0}} [PathConnectedSpace X] [∀ j, Module.Finite ℚ (fieldHomology ℚ X j)]
    (e : X) (m : X ⊗ X ⟶ X) (hm₁ : leftInclusion X e ≫ m = 𝟙 X)
    (hm₂ : rightInclusion X e ≫ m = 𝟙 X) {p : ℕ} (hp : Odd p) (a : ratCoh X p)
    (ha : a ≠ 0) (hma : pull m p a = leftPull X p a + rightPull X p a) :
    ∃ r : ℕ → ℕ, ∀ j,
      finrank ℚ (fieldHomology ℚ X j) = r j + (if p ≤ j then r (j - p) else 0) :=
  exists_finrank_fieldHomology_add_of_cup_exact a
    (fun _ b hb => exists_cup_of_primitive_cup_eq_zero e m hm₁ hm₂ a ha hma b hb)
    (fun _ b => cup_primitive_twice_eq_zero X hp a b)

end MetricReconstruction

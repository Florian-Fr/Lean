module

public import TopComb.ClassifyingSpaces.PeriodicCells.InfiniteSphereChains

/-!
# Chapter III, Section 2: the periodic complex as a cellular chain complex

T. tom Dieck, *Transformation Groups*, III.(2.7), Exercise 5, p. 189.

The first part of the exercise asks for a cell structure on `Eℤ/m`, in the model `S^∞` of
Exercise 2, whose cellular chain complex is the periodic complex
`ℤG ←T- ℤG ←N- ℤG ←T- ⋯` with `T = 1 - g`, `N = 1 + g + ⋯ + g^{m-1}`. The group `G = ℤ/m` is the
group `circleRoots m` of the `m`-th roots of unity, `m ≥ 1`, and `g = exp(2πi/m)`. That `S^∞` is a
model of `EG` is part of Exercise 2, and the cohomology groups `Hⁱ(BG; L)` are determined in
`TomDieck.exercise_III_2_7_5`.
-/

@[expose] public section

noncomputable section

open Set TopComb TopComb.Cech

namespace TomDieck

/-- **Exercise (2.7).5**, cell structure (p. 189): the infinite sphere `S^∞` with the action of the
group `G` of the `m`-th roots of unity is a `G`-complex with one free cell in every dimension, and
its cellular chain complex is the periodic complex: there are isomorphisms `ℤG ≅ Cₙ(S^∞)` that carry
`1` to the basis vector of a cell, up to sign, and under which the boundary `Cₙ → Cₙ₋₁` is
`T = 1 - g` for odd `n` and `N = 1 + g + ⋯ + g^{m-1}` for even `n > 0`, `g = exp(2πi/m)`. -/
theorem exercise_III_2_7_5_cells (m : ℕ) [NeZero m] :
    ∃ K : GCWComplex (circleRoots m) (univ : Set InfiniteScalarSphere),
      (∀ n, Nonempty (Unique (K.cell n)) ∧ ∀ j, K.isotropy n j = ⊥) ∧
      ∃ φ : ∀ n, (Representation.leftRegular ℤ (circleRoots m)).Equiv ((K.cellularChains ℤ).X n).ρ,
        (∀ n, ∃ (o : K.OrdCell n) (s : ℤˣ),
          φ n (MonoidAlgebra.single 1 1) = (s : ℤ) • K.cellularBasis ℤ n o) ∧
        (∀ j v, ((K.cellularChains ℤ).d (2 * j + 1) (2 * j)).hom.toLinearMap (φ (2 * j + 1) v) =
          φ (2 * j) (cyclicDifference (Representation.leftRegular ℤ (circleRoots m))
            (rootGenerator m) v)) ∧
        ∀ j v, ((K.cellularChains ℤ).d (2 * j + 2) (2 * j + 1)).hom.toLinearMap
            (φ (2 * j + 2) v) =
          φ (2 * j + 1) (cyclicNorm (Representation.leftRegular ℤ (circleRoots m))
            (rootGenerator m) m v) := by
  obtain ⟨φ, h₁, h₂⟩ := InfiniteScalarSphere.exists_iso_periodicComplex m ℤ
  refine ⟨InfiniteScalarSphere.gcwComplex m,
    InfiniteScalarSphere.nonempty_unique_cell_and_isotropy_eq_bot m, φ, fun n ↦ ?_,
    fun j v ↦ ?_, fun j v ↦ ?_⟩
  · obtain ⟨o, s, h⟩ := h₁ n
    exact ⟨o, s, h.trans (int_smul_eq_zsmul _ _ _)⟩
  · rw [h₂, periodicOperator_two_mul]
  · have h := h₂ (2 * j + 1) v
    rw [periodicOperator_two_mul_add_one, natCard_circleRoots] at h
    exact h

end TomDieck

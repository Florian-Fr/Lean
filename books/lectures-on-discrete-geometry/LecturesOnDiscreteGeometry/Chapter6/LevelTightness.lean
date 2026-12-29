module

public import TopComb.KSets.MomentCurveLevels

/-!
# Chapter 6: The bound for the vertices of level at most `k` is tight

J. Matoušek, *Lectures on Discrete Geometry*, Section 6.3, p. 141.

The dimension is `D = d + 1`, and the last coordinate is the height. `Vertical.IsAbove x h` means
that the point `x` lies strictly above the hyperplane `h`. The number `Nat.multichoose a k` is the
number of the multisets with `k` elements in a set with `a` elements, that is, `C(a + k - 1, k)`
for `a ≥ 1`.
-/

public section

open Finset Module TopComb TopComb.AffineArrangement TopComb.KSets
open scoped Nat

namespace LecturesOnDiscreteGeometry

variable {n d : ℕ}

/-- **Theorem 6.3.1 is tight** (p. 141). For `D = d + 1` and every `n` there is a set `H` of `n`
nonvertical hyperplanes in `ℝ^D` such that for all `k` with `0 ≤ k ≤ n - D` the number of the
vertices of level at most `k` is at least `c n ^ ⌊D/2⌋ (k + 1) ^ ⌈D/2⌉`, where
`c = 1 / ((D + 1) ^ ⌊D/2⌋ 2 ^ ⌈D/2⌉ ⌊D/2⌋! ⌈D/2⌉!)` depends only on `D`. The arrangement is simple:
any `D` of the hyperplanes have exactly one common point, and any `D + 1` have none. The same set
`H` serves for all `k`. -/
theorem page_141_tightness (d n : ℕ) :
    ∃ H : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1)))), #H = n ∧
      (∀ h ∈ H, Vertical.IsNonvertical h) ∧
      (∀ T ⊆ H, #T = d + 1 →
        ∃ x, ⋂ h ∈ T, (h : Set (EuclideanSpace ℝ (Fin (d + 1)))) = {x}) ∧
      (∀ T ⊆ H, #T = d + 2 → ⋂ h ∈ T, (h : Set (EuclideanSpace ℝ (Fin (d + 1)))) = ∅) ∧
      ∀ k, k + (d + 1) ≤ n → n ^ ((d + 1) / 2) * (k + 1) ^ ((d + 2) / 2) ≤
        (d + 2) ^ ((d + 1) / 2) * 2 ^ ((d + 2) / 2) * ((d + 1) / 2)! * ((d + 2) / 2)! *
          {x | (∃ T ⊆ H, ⋂ h ∈ T, (h : Set (EuclideanSpace ℝ (Fin (d + 1)))) = {x}) ∧
            {h | h ∈ H ∧ Vertical.IsAbove x h}.ncard ≤ k}.ncard :=
  Vertical.exists_pow_mul_pow_le_ncard_vertices_level_le d n

/-- **An arrangement with known numbers of vertices of every level** (p. 141). For `D = d + 1` and
every `n` there is a simple arrangement of `n` nonvertical hyperplanes in `ℝ^D` in which exactly
`multichoose ⌈D/2⌉ k * multichoose (⌊D/2⌋ + 1) m` vertices have the level `k`, whenever
`n = D + k + m`. The hyperplanes are dual to the points `(s, s², …, s^d, -s^D)`, `s = 0, …, n - 1`,
of a moment curve. For `k = 0` these are the `C(n - ⌈D/2⌉, ⌊D/2⌋)` vertices of the lowest cell. -/
theorem page_141_numbers_of_levels (d n : ℕ) :
    ∃ f : Fin n → EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ, IsGeneralPosition f ∧
      (∀ i, (f i).linear (Vertical.up d) ≠ 0) ∧
      ∀ k m, n = d + 1 + k + m →
        {x | (zeroIndices f x).card = d + 1 ∧ level f (Vertical.up d) x = k}.ncard =
          Nat.multichoose ((d + 2) / 2) k * Nat.multichoose ((d + 1) / 2 + 1) m := by
  have ht : Function.Injective fun i : Fin n => (i : ℝ) := fun i j h =>
    Fin.ext (Nat.cast_injective (R := ℝ) h)
  exact ⟨dualForms fun i : Fin n => reflectedMomentPt d (i : ℝ),
    isGeneralPosition_dualForms_reflectedMomentPt ht d, Vertical.isNonvertical_verticalForm _,
    fun k m h => ncard_vertices_level_reflectedMomentPt ht d k m (by rwa [Fintype.card_fin])⟩

end LecturesOnDiscreteGeometry

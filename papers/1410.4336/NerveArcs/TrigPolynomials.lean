module

public import TopComb.Circle.TrigPoly

/-!
# Homogeneous trigonometric polynomials

Theorem 5.6 (Gilbert–Smyth, cited), Corollary 5.7 and Theorem 5.12 of arXiv:1410.4336, from
`TopComb.Circle.TrigPoly`. Theorem 5.12 is proved from the second part of Theorem 5.6, by
translation and the intermediate value theorem. The trigonometric moment curve `γ̃_{2d}`
(Definition 5.3) is `TopComb.Circle.trigMomentCurve d`, with values in
`EuclideanSpace ℝ (Fin (2 * d))`, and the homogeneous trigonometric polynomial
`p_z(t) = ⟪z, γ̃_{2d}(t)⟫` (Definition 5.5) is `TopComb.Circle.homTrigPoly z`.
-/

@[expose] public section

noncomputable section

open Set TopComb.Circle

namespace NerveArcs

/-- Theorem 5.6 of arXiv:1410.4336 (Gilbert–Smyth, cited): for every `θ < d/(d+1)` there is a
homogeneous trigonometric polynomial of degree `d` positive on `[0, θ]`, and no homogeneous
trigonometric polynomial of degree `d` is positive on `[0, d/(d+1)]`. -/
theorem theorem_5_6 {d : ℕ} (hd : 1 ≤ d) :
    (∀ θ : ℝ, θ < d / (d + 1) → ∃ z : EuclideanSpace ℝ (Fin (2 * d)), z ≠ 0 ∧
      ∀ t ∈ Icc 0 θ, 0 < homTrigPoly z t) ∧
    ¬ ∃ z : EuclideanSpace ℝ (Fin (2 * d)), z ≠ 0 ∧
      ∀ t ∈ Icc (0 : ℝ) (d / (d + 1)), 0 < homTrigPoly z t :=
  ⟨fun _ hθ => exists_homTrigPoly_pos hd hθ,
    fun ⟨z, _, hz⟩ => not_forall_pos_homTrigPoly z hz⟩

/-- Corollary 5.7 of arXiv:1410.4336: for a closed interval `[x, y]` of length less than
`d/(d+1)` there is a hyperplane `H = z^⊥` (`z ≠ 0`) with `γ̃_{2d}([x, y])` strictly on one side,
`⟪z, γ̃_{2d}(t)⟫ > 0` for `t ∈ [x, y]`. -/
theorem corollary_5_7 {d : ℕ} (hd : 1 ≤ d) {x y : ℝ} (hxy : y - x < d / (d + 1)) :
    ∃ z : EuclideanSpace ℝ (Fin (2 * d)), z ≠ 0 ∧
      ∀ t ∈ Icc x y, 0 < inner ℝ z (trigMomentCurve d t) :=
  exists_homTrigPoly_pos_Icc hd hxy

/-- Theorem 5.12 of arXiv:1410.4336: the distance between two successive roots `x < y` of a
homogeneous trigonometric polynomial `p_z` of degree `d` is at most `d/(d+1)`. The proof uses
only that `p_z` has no zero between them (`TopComb.Circle.sub_le_of_ne_zero_on_Ioo`). -/
theorem theorem_5_12 {d : ℕ} {z : EuclideanSpace ℝ (Fin (2 * d))} (_hz : z ≠ 0) {x y : ℝ}
    (_hxy : x < y) (_hx : homTrigPoly z x = 0) (_hy : homTrigPoly z y = 0)
    (hgap : ∀ t ∈ Ioo x y, homTrigPoly z t ≠ 0) : y - x ≤ d / (d + 1) :=
  sub_le_of_ne_zero_on_Ioo z hgap

end NerveArcs

module

public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import TopComb.Polytope.Product

/-!
# Lecture 0: pyramids and products

G. M. Ziegler, *Lectures on Polytopes*, Example 0.5, pp. 9–10.

`Convex.pyramid P x₀` is the convex hull of `P` and the point `x₀`. A face (`Convex.IsFace`) is an
exposed subset; the empty set and the polytope itself are faces. `Convex.faceCount P k` is the
number of the `k`-dimensional faces.
-/

public section

open Set Convex TopComb.Polytope

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Pyramids** (Example 0.5, p. 9). The pyramid over a nonempty polytope `P` with an apex outside
the affine hull of `P` is a polytope whose dimension is `dim P + 1`. -/
theorem example_0_5_pyramid {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) {x₀ : E}
    (hx₀ : x₀ ∉ affineSpan ℝ P) :
    IsPolytope (pyramid P x₀) ∧ affineDim (pyramid P x₀) = affineDim P + 1 :=
  ⟨isPolytope_pyramid hP x₀, affineDim_pyramid hne hx₀⟩

/-- **The faces of a pyramid** (Example 0.5, p. 9): the faces of the base and the pyramids over the
faces of the base. The apex is the pyramid over the empty face. -/
theorem example_0_5_pyramid_faces {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) {x₀ : E}
    (hx₀ : x₀ ∉ affineSpan ℝ P) {G : Set E} :
    IsFace (pyramid P x₀) G ↔ IsFace P G ∨ ∃ F, IsFace P F ∧ G = pyramid F x₀ :=
  isFace_pyramid_iff hP.convex hne hx₀

/-- **The face numbers of a pyramid** (Example 0.5, p. 9): a pyramid has `f₀ + 1` vertices and
`f_k + f_(k-1)` faces of dimension `k ≥ 1`. -/
theorem example_0_5_pyramid_faceCount {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) {x₀ : E}
    (hx₀ : x₀ ∉ affineSpan ℝ P) (k : ℕ) :
    faceCount (pyramid P x₀) k = faceCount P k + if k = 0 then 1 else faceCount P (k - 1) :=
  faceCount_pyramid hP hne hx₀ k

/-- **Products** (Example 0.5, p. 10). The product of two nonempty polytopes is a polytope, and the
dimensions add up. -/
theorem example_0_5_product {P : Set E} {Q : Set F} (hP : IsPolytope P) (hQ : IsPolytope Q)
    (hPne : P.Nonempty) (hQne : Q.Nonempty) :
    IsPolytope (P ×ˢ Q) ∧ affineDim (P ×ˢ Q) = affineDim P + affineDim Q :=
  ⟨isPolytope_prod hP hQ, affineDim_prod hPne hQne⟩

end LecturesOnPolytopes

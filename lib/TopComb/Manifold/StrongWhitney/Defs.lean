module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

/-!
# Self-transverse immersions

`IsSelfTransverseImmersion p f`, for a map `f : M → ℝ^d` on a manifold modelled on `ℝ^p`, is the
output of Whitney's generic projection into `ℝ^{2p}` (and the input of the Whitney trick): `f` is
a smooth immersion, it has finitely many double points, the two branches at each double point
are transverse (their tangent images span `ℝ^d`), and there are no triple points. Everything is
stated with Mathlib's `ContMDiff`, `mfderiv` and the vector-valued derivative `mvfderiv`.

`IsWhitneyPaired p f` is the input of the Whitney trick for `p ≥ 3`: the double points of `f` come
in pairs joined by disjoint Whitney arcs, with opposite signs relative to the arcs. All arcs are
straight segments in one chart `φ = extChartAt x₀`, so the local orientation transported along an
arc is the chart orientation, and the sign of a double point `(φ⁻¹ a, φ⁻¹ b)` is the sign of
`det [D(f ∘ φ⁻¹)(a), D(f ∘ φ⁻¹)(b)]`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace TopComb.StrongWhitney

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- **Self-transverse immersions.** `f : M → ℝ^d` is a smooth immersion with finitely many double
points `f x = f y`, `x ≠ y`, at each of which the two branches are transverse
(`df_x(T_xM) + df_y(T_yM) = ℝ^d`), and without triple points. -/
structure IsSelfTransverseImmersion (p : ℕ) {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E p) M] (f : M → E d) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, E p) 𝓘(ℝ, E d) ∞ f
  injective_mfderiv : ∀ x, Injective (mfderiv 𝓘(ℝ, E p) 𝓘(ℝ, E d) f x)
  finite_doublePoints : {q : M × M | q.1 ≠ q.2 ∧ f q.1 = f q.2}.Finite
  transverse : ∀ x y, x ≠ y → f x = f y → ∀ v : E d, ∃ (a : TangentSpace 𝓘(ℝ, E p) x)
    (b : TangentSpace 𝓘(ℝ, E p) y), mvfderiv 𝓘(ℝ, E p) f x a + mvfderiv 𝓘(ℝ, E p) f y b = v
  no_triplePoints : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → f x = f y → f x ≠ f z

/-- **Whitney pairs.** The double points of `f : M → ℝ^{2p}` are paired for the Whitney trick,
in the chart `φ = extChartAt x₀`: there are chart points `a i, b i, c i, d i` (`i < n`) with
* the double points of `f` exactly the pairs `(φ⁻¹ (a i), φ⁻¹ (b i))`, `(φ⁻¹ (c i), φ⁻¹ (d i))`
  and their swaps;
* Whitney arcs `φ⁻¹ [a i, c i]` and `φ⁻¹ [b i, d i]` (segments in the chart target, with distinct
  endpoints) that are pairwise disjoint and meet the preimages of double points only at their
  endpoints;
* opposite signs relative to the arcs: the maps `(s, t) ↦ D(f ∘ φ⁻¹)(c i) s + D(f ∘ φ⁻¹)(d i) t`
  and `(s, t) ↦ D(f ∘ φ⁻¹)(a i) s + D(f ∘ φ⁻¹)(b i) t` differ by an automorphism `S` of
  `ℝ^p × ℝ^p` of negative determinant. -/
def IsWhitneyPaired (p : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (E p) M]
    (f : M → E (2 * p)) : Prop :=
  ∃ (x₀ : M) (n : ℕ) (a b c d : Fin n → E p),
    (∀ i, segment ℝ (a i) (c i) ⊆ (extChartAt 𝓘(ℝ, E p) x₀).target ∧
      segment ℝ (b i) (d i) ⊆ (extChartAt 𝓘(ℝ, E p) x₀).target ∧ a i ≠ c i ∧ b i ≠ d i) ∧
    {q : M × M | q.1 ≠ q.2 ∧ f q.1 = f q.2} =
      ⋃ i, {((extChartAt 𝓘(ℝ, E p) x₀).symm (a i), (extChartAt 𝓘(ℝ, E p) x₀).symm (b i)),
        ((extChartAt 𝓘(ℝ, E p) x₀).symm (b i), (extChartAt 𝓘(ℝ, E p) x₀).symm (a i)),
        ((extChartAt 𝓘(ℝ, E p) x₀).symm (c i), (extChartAt 𝓘(ℝ, E p) x₀).symm (d i)),
        ((extChartAt 𝓘(ℝ, E p) x₀).symm (d i), (extChartAt 𝓘(ℝ, E p) x₀).symm (c i))} ∧
    Pairwise (Disjoint on Sum.elim (fun i => segment ℝ (a i) (c i))
      (fun i => segment ℝ (b i) (d i))) ∧
    (∀ i, ∀ u ∈ segment ℝ (a i) (c i), (∃ y, (extChartAt 𝓘(ℝ, E p) x₀).symm u ≠ y ∧
      f ((extChartAt 𝓘(ℝ, E p) x₀).symm u) = f y) → u = a i ∨ u = c i) ∧
    (∀ i, ∀ u ∈ segment ℝ (b i) (d i), (∃ y, (extChartAt 𝓘(ℝ, E p) x₀).symm u ≠ y ∧
      f ((extChartAt 𝓘(ℝ, E p) x₀).symm u) = f y) → u = b i ∨ u = d i) ∧
    ∀ i, ∃ S : (E p × E p) →L[ℝ] (E p × E p),
      LinearMap.det (S : (E p × E p) →ₗ[ℝ] (E p × E p)) < 0 ∧
      (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E p) x₀).symm) (c i)).coprod
          (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E p) x₀).symm) (d i)) =
        ((fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E p) x₀).symm) (a i)).coprod
          (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E p) x₀).symm) (b i))).comp S

end TopComb.StrongWhitney

module

public import TopComb.CarnotCaratheodory.Distance
public import TopComb.CarnotCaratheodory.ManifoldPaths
public import TopComb.CarnotCaratheodory.SmoothPaths
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Chapter 5, Section 4: the theorem of Chow and Rashevsky

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.4.2, pp. 183–184:
connectedness by admissible paths.

A path `γ` is admissible for the fields `V₁, …, V_k` if `γ'(t) = Σ vᵢ(t) Vᵢ(γ(t))`. The fields on a
region `Ω` of a finite-dimensional space `E` are maps `E → E` that are smooth on `Ω`.
`IsBracketGenerating V Ω` says that the values of the iterated brackets of the fields span `E` at
each point of `Ω`; `IsMBracketGenerating I V` is the condition on a manifold.
`controlDistance V Ω` and `mcontrolDistance I V` are the Carnot–Carathéodory distances with values
in `[0, ∞]`.
-/

@[expose] public section

open Set VectorField Manifold TopComb.CarnotCaratheodory TopComb.LengthStructures
open scoped ENNReal

namespace MetricGeometry

/-! ### Two fields in dimension three -/

section Dimension3

variable {Ω : Set (EuclideanSpace ℝ (Fin 3))}
  {V₁ V₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- If `V₁(p)`, `V₂(p)` and `[V₁, V₂](p)` form a basis at each point of `Ω`, then the iterated
brackets span the space. -/
theorem isBracketGenerating_of_linearIndependent (hV₁ : ContDiffOn ℝ (⊤ : ℕ∞) V₁ Ω)
    (hV₂ : ContDiffOn ℝ (⊤ : ℕ∞) V₂ Ω)
    (h : ∀ p ∈ Ω, LinearIndependent ℝ ![V₁ p, V₂ p, lieBracket ℝ V₁ V₂ p]) :
    IsBracketGenerating ![V₁, V₂] Ω := by
  intro p hp
  have h1 := (h p hp).span_eq_top_of_card_eq_finrank (by simp)
  rw [eq_top_iff, ← h1]
  refine Submodule.span_mono ?_
  have hd1 : DifferentiableOn ℝ (![V₁, V₂] 0) Ω := hV₁.differentiableOn (by simp)
  have hd2 : DifferentiableOn ℝ (![V₁, V₂] 1) Ω := hV₂.differentiableOn (by simp)
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨_, .of 0, rfl⟩
  · exact ⟨_, .of 1, rfl⟩
  · exact ⟨_, .bracket (.of 0) (.of 1) hd1 hd2, rfl⟩

/-- **Exercise 5.4.7** (p. 184): under the hypotheses of Theorem 5.4.6 any two points of `Ω` are
joined by a smooth admissible path. The coefficients `v₁`, `v₂` are smooth as well. -/
theorem exercise_5_4_7 (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hV₁ : ContDiffOn ℝ (⊤ : ℕ∞) V₁ Ω) (hV₂ : ContDiffOn ℝ (⊤ : ℕ∞) V₂ Ω)
    (h : ∀ p ∈ Ω, LinearIndependent ℝ ![V₁ p, V₂ p, lieBracket ℝ V₁ V₂ p]) {p q}
    (hp : p ∈ Ω) (hq : q ∈ Ω) :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (v₁ v₂ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) γ ∧
      ContDiff ℝ (⊤ : ℕ∞) v₁ ∧ ContDiff ℝ (⊤ : ℕ∞) v₂ ∧ γ 0 = p ∧ γ 1 = q ∧
      ∀ t, γ t ∈ Ω ∧ HasDerivAt γ (v₁ t • V₁ (γ t) + v₂ t • V₂ (γ t)) t := by
  have hV : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (![V₁, V₂] i) Ω := by
    intro i
    fin_cases i
    exacts [hV₁, hV₂]
  obtain ⟨γ, J, u, h1, h2, h3, h4, h5, η, hη, h6, h7⟩ :=
    joinedByControls_of_isBracketGenerating (n := ⊤) hΩ hconn le_top hV
      (isBracketGenerating_of_linearIndependent hV₁ hV₂ h) hp hq
  refine ⟨γ, u 0, u 1, h1, h2 0, h2 1, (h6 0 hη.le).1, (h7 1 (by linarith)).1,
    fun t => ⟨h4 t, (h5 t).congr_deriv ?_⟩⟩
  rw [Finset.sum_subset (Finset.subset_univ J) fun i _ hi => by simp [h3 i hi]]
  simp [Fin.sum_univ_two]

/-- **Theorem 5.4.6** (p. 183), the theorem of Chow and Rashevsky in dimension three: let `V₁`, `V₂`
be smooth vector fields on the connected region `Ω ⊂ ℝ³` such that `V₁(p)`, `V₂(p)` and
`[V₁, V₂](p)` form a basis for each `p ∈ Ω`. Then any two points of `Ω` are joined by a piecewise
smooth admissible path. By Exercise 5.4.7 the path can be taken smooth. -/
theorem theorem_5_4_6 (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hV₁ : ContDiffOn ℝ (⊤ : ℕ∞) V₁ Ω) (hV₂ : ContDiffOn ℝ (⊤ : ℕ∞) V₂ Ω)
    (h : ∀ p ∈ Ω, LinearIndependent ℝ ![V₁ p, V₂ p, lieBracket ℝ V₁ V₂ p]) {p q}
    (hp : p ∈ Ω) (hq : q ∈ Ω) :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (v₁ v₂ : ℝ → ℝ) (a b : ℝ), IsPiecewiseC1 γ a b ∧
      γ a = p ∧ γ b = q ∧
      ∀ t ∈ Icc a b, γ t ∈ Ω ∧ HasDerivAt γ (v₁ t • V₁ (γ t) + v₂ t • V₂ (γ t)) t := by
  obtain ⟨γ, v₁, v₂, h1, -, -, h2, h3, h4⟩ := exercise_5_4_7 hΩ hconn hV₁ hV₂ h hp hq
  exact ⟨γ, v₁, v₂, 0, 1, .of zero_le_one (h1.contDiffOn.of_le (by simp)), h2, h3, fun t _ => h4 t⟩

end Dimension3

/-! ### The general theorem -/

/-- **Exercise 5.4.9** (p. 184), the general theorem of Chow and Rashevsky for vector fields: let
`V i`, `i ∈ ι`, be smooth vector fields on a connected manifold `M` of finite dimension without
boundary, and let the values of the fields and of their iterated brackets span the tangent space at
each point. Then any two points are joined by a smooth admissible path. The path is constant near
its ends, the coefficients `u i` are smooth, and they vanish for all `i` outside a finite set `J`.
The family of the fields may be infinite. -/
theorem exercise_5_4_9 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [PreconnectedSpace M]
    {ι : Type*} {V : ι → (x : M) → TangentSpace I x} (hV : ∀ i, CMDiff (⊤ : ℕ∞) (T% (V i)))
    (hspan : IsMBracketGenerating I V) (p q : M) :
    ∃ (γ : ℝ → M) (J : Finset ι) (u : ι → ℝ → ℝ), ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) γ ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (u i)) ∧ (∀ t ≤ 0, γ t = p) ∧ (∀ t ≥ 1, γ t = q) ∧
      ∀ t, velocity I γ t = ∑ i ∈ J, u i t • V i (γ t) := by
  obtain ⟨γ, J, u, h1, h2, -, h5, η, hη, h6, h7⟩ :=
    mjoinedByControls_of_isMBracketGenerating (n := ⊤) le_top hV hspan p q
  exact ⟨γ, J, u, h1, h2, fun t ht => (h6 t (ht.trans hη.le)).1,
    fun t ht => (h7 t (by linarith)).1, fun t => velocity_of_hasMFDerivAt (h5 t)⟩

/-- **Exercise 5.4.9** (p. 184), the theorem of Chow and Rashevsky for a distribution `D` of linear
subspaces of the tangent spaces of a connected manifold `M`: if the iterated brackets of the smooth
fields with values in `D` span the tangent space at each point, then any two points are joined by a
smooth path whose velocity vectors belong to `D`. -/
theorem exercise_5_4_9_distribution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (⊤ : ℕ∞) M] [PreconnectedSpace M]
    {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hspan : IsMBracketGenerating I fun X :
      {X : (x : M) → TangentSpace I x // CMDiff (⊤ : ℕ∞) (T% X) ∧ ∀ x, X x ∈ D x} => X.1)
    (p q : M) : ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) γ ∧ (∀ t ≤ 0, γ t = p) ∧
      (∀ t ≥ 1, γ t = q) ∧ ∀ t, velocity I γ t ∈ D (γ t) :=
  exists_contMDiff_horizontal hspan p q

/-- **Exercise 5.4.9** (p. 184), the distances: under the hypotheses of the theorem of Chow and
Rashevsky for finitely many fields on a connected Hausdorff manifold, the Carnot–Carathéodory
distances are finite, and they induce the topology of the manifold. -/
theorem exercise_5_4_9_distance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (⊤ : ℕ∞) M] [PreconnectedSpace M] [T2Space M] {ι : Type*} [Fintype ι]
    {V : ι → (x : M) → TangentSpace I x} (hV : ∀ i, CMDiff (⊤ : ℕ∞) (T% (V i)))
    (hspan : IsMBracketGenerating I V) :
    (∀ p q, mcontrolDistance I V p q ≠ ∞) ∧ IsHomeomorph (mcontrolStructure I V).toSpace :=
  ⟨mcontrolDistance_ne_top (fun i => (hV i).of_le (by simp)) hspan,
    (mcontrolHomeomorph (fun i => (hV i).of_le (by simp)) hspan).isHomeomorph⟩

end MetricGeometry

module

public import TopComb.PeriodicMetrics.IntegerLattice
public import TopComb.PointedConvergence.Overview

/-!
# Chapter 8, Section 2: tangent and asymptotic cones

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 8.2, pp. 275–277.

The rescaled space `λX` is `ScaledSpace c X`, and `toScaled c p` is the point `p` in it. The pointed
space `(C, o)` is the tangent cone of `X` at `p` if `IsTangentCone p o`, and the asymptotic cone of
`X` if `IsAsymptoticCone p o`; these are the pointed limits for the real parameter `c → ∞`
and `c → 0`.
-/

@[expose] public section

open Bundle Filter Manifold Metric Module Set Topology TauCeti TopComb.MetricConvergence
  TopComb.PointedConvergence TopComb.PeriodicMetrics
open scoped ContDiff ENNReal Pointwise

namespace MetricGeometry

variable {X C D : Type*} [MetricSpace X] [MetricSpace C] [MetricSpace D] {p : X} {o : C} {o' : D}

/-- **Definition 8.2.1** (p. 275): the pointed space `(C, o)` is a cone if `(λC, o)` is isometric to
`(C, o)` for every `λ > 0`. -/
theorem definition_8_2_1 : IsScaleInvariant o ↔
    ∀ c : ℝ, 0 < c → ∃ e : ScaledSpace c C ≃ᵢ C, e (toScaled c o) = o := Iff.rfl

/-- **Definition 8.2.2** (p. 275): the pointed space `(C, o)` is the tangent cone of `X` at `p` if
it is the limit of `(λX, p)` for every sequence of factors `λ` that tends to infinity. -/
theorem definition_8_2_2 : IsTangentCone p o ↔ ∀ u : ℕ → ℝ, Tendsto u atTop atTop →
    TendstoPointed (fun n ↦ toScaled (u n) p) atTop o :=
  isTangentCone_iff_seq

/-- **After Definition 8.2.2** (p. 275): the tangent cone is a cone. -/
theorem section_8_2_1_isScaleInvariant [ProperSpace C] (h : IsTangentCone p o) :
    IsScaleInvariant o :=
  h.isScaleInvariant

/-- **After Definition 8.2.2** (p. 275): the tangent cone is unique up to a pointed isometry. -/
theorem section_8_2_1_unique [ProperSpace C] [CompleteSpace D] (h : IsTangentCone p o)
    (h' : IsTangentCone p o') : PointedIsometric o o' :=
  h.pointedIsometric h'

/-- **After Definition 8.2.2** (p. 275): the tangent cones of a neighbourhood of `p` at `p` are the
tangent cones of `X`. -/
theorem section_8_2_1_local {U : Set X} (hp : p ∈ U) (hU : U ∈ 𝓝 p) :
    IsTangentCone (⟨p, hp⟩ : U) o ↔ IsTangentCone p o :=
  isTangentCone_subtype_iff hp hU

/-- **Exercise 8.2.3** (p. 275): if `(X n, p n)` converges to `(C, o)`, then `(λX n, p n)` converges
to `(λC, o)` for every `λ > 0`. -/
theorem exercise_8_2_3 {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {p : ∀ n, X n}
    (h : TendstoPointed p atTop o) {c : ℝ} (hc : 0 < c) :
    TendstoPointed (fun n ↦ toScaled c (p n)) atTop (toScaled c o) :=
  h.scaled hc.ne'

/-- **Exercise 8.2.4** (p. 275): the tangent cone of a Riemannian manifold of dimension `n` at any
point is `ℝⁿ`. -/
theorem exercise_8_2_4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] {n : ℕ} (hn : finrank ℝ E = n) (p : M) :
    IsTangentCone p (0 : EuclideanSpace ℝ (Fin n)) :=
  isTangentCone_euclideanSpace I hn p

/-- **Exercise 8.2.5** (p. 276): the tangent cone of a convex set `K` in `ℝⁿ` at `p`, defined in
Subsection 7.1.1 as the closure of the union of the sets `λ (K - p)`, `λ > 0`, is the
Gromov–Hausdorff tangent cone of `K` at `p`. -/
theorem exercise_8_2_5 {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ K) :
    ∃ h0, IsTangentCone (⟨p, hp⟩ : K)
      (⟨0, h0⟩ : closure (⋃ c > (0 : ℝ), (fun x ↦ c • (x - p)) '' K)) :=
  ⟨_, isTangentCone_convex hK hp⟩

/-- **Definition 8.2.7** (p. 276): the pointed space `(C, o)` is the asymptotic cone of `X` if it is
the limit of `(λX, p)` for every sequence of factors `λ > 0` that tends to zero. -/
theorem definition_8_2_7 : IsAsymptoticCone p o ↔ ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) →
    (∀ n, 0 < u n) → TendstoPointed (fun n ↦ toScaled (u n) p) atTop o :=
  isAsymptoticCone_iff_seq

/-- **Definition 8.2.7** (p. 276): the asymptotic cone is a cone. -/
theorem definition_8_2_7_isScaleInvariant [ProperSpace C] (h : IsAsymptoticCone p o) :
    IsScaleInvariant o :=
  h.isScaleInvariant

/-- **Proposition 8.2.8** (p. 276): the asymptotic cone does not depend on the reference point. -/
theorem proposition_8_2_8 (p p' : X) : IsAsymptoticCone p o ↔ IsAsymptoticCone p' o :=
  isAsymptoticCone_iff_base p p'

/-- **Exercise 8.2.9** (p. 276): the asymptotic cone of a closed convex set `K` in `ℝⁿ`, defined in
Subsection 7.1.2 as the intersection of the sets `λ (K - p)`, `λ > 0`, is the Gromov–Hausdorff
asymptotic cone of `K`. -/
theorem exercise_8_2_9 {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hKc : IsClosed K) {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ K) :
    ∃ h0, IsAsymptoticCone (⟨p, hp⟩ : K)
      (⟨0, h0⟩ : ↥(⋂ c > (0 : ℝ), (fun x ↦ c • (x - p)) '' K)) :=
  ⟨_, isAsymptoticCone_convex hK hKc hp⟩

/-- **Exercise 8.2.10** (p. 276): let the Gromov–Hausdorff distance of `X` and `Y` be finite. If `X`
has an asymptotic cone `(C, o)`, then `(C, o)` is also the asymptotic cone of `Y`; and every
complete asymptotic cone of `Y` is isometric to `(C, o)` if `C` is boundedly compact. -/
theorem exercise_8_2_10 {Y : Type*} [MetricSpace Y] (h : correspondenceEGHDist X Y ≠ ⊤) {q : Y}
    (hX : IsAsymptoticCone p o) : IsAsymptoticCone q o ∧
      (ProperSpace C → CompleteSpace D → IsAsymptoticCone q o' → PointedIsometric o o') :=
  have h1 := (isAsymptoticCone_iff_of_correspondenceEGHDist_ne_top h p q).1 hX
  ⟨h1, fun _ _ h2 ↦ h1.pointedIsometric h2⟩

/-- **Exercise 8.2.10, the special case** (p. 276): a cone at finite Gromov–Hausdorff distance from
`X` is the asymptotic cone of `X`. -/
theorem exercise_8_2_10_cone (ho : IsScaleInvariant o) (h : correspondenceEGHDist X C ≠ ⊤) :
    IsAsymptoticCone p o :=
  ho.isAsymptoticCone_of_correspondenceEGHDist_ne_top h p

/-- **Exercise 8.2.11** (p. 276): the asymptotic cone of the grid of Subsection 7.1.3, with its
intrinsic metric, is the plane with the norm `|x₀| + |x₁|`. -/
theorem exercise_8_2_11 (x : GridSpace) : IsAsymptoticCone x (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
  isAsymptoticCone_gridSpace x

/-- **Exercise 8.2.12** (p. 276): let `S` be a finite symmetric set of generators of `ℤⁿ`, let `d`
be the word metric of `S`, and let `W` be `ℝⁿ` with the norm whose unit ball is the convex hull of
`S`. Then there is a constant `C` with `‖x - y‖ ≤ d (x, y) ≤ ‖x - y‖ + C`, the Gromov–Hausdorff
distance of `(ℤⁿ, d)` and `W` is at most `C`, and `W` is the asymptotic cone of `(ℤⁿ, d)`. The space
`(ℤⁿ, d)` is given as a metric space `X` with a bijection `φ` to the integral points of `ℝⁿ`, and
`W` as a normed space with a linear bijection `e` from `ℝⁿ`. -/
theorem exercise_8_2_12 {n : ℕ} {S : Set (integerLattice n)} (hS : AddSubgroup.closure S = ⊤)
    (hfin : S.Finite) (hsymm : -S = S) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : (Fin n → ℝ) ≃ₗ[ℝ] W) (he : {v | ‖e v‖ ≤ 1} = convexHull ℝ ((↑) '' S)) {X : Type*}
    [MetricSpace X] (φ : X ≃ integerLattice n)
    (hφ : ∀ x y, dist x y = wordSeminorm S hS (φ x - φ y)) :
    (∃ C : ℝ, (∀ x y : X, ‖e (φ x) - e (φ y)‖ ≤ dist x y ∧
      dist x y ≤ ‖e (φ x) - e (φ y)‖ + C) ∧ correspondenceEGHDist X W ≤ ENNReal.ofReal C) ∧
      ∀ x : X, IsAsymptoticCone x (0 : W) :=
  ⟨exists_wordMetric_bounds hS hfin hsymm e he φ hφ,
    isAsymptoticCone_wordMetric hS hfin hsymm e he φ hφ⟩

/-- The norm of **Exercise 8.2.12** (p. 276) exists: for a finite symmetric nonempty set `S` of
generators of `ℤⁿ` there is a norm on `ℝⁿ` whose unit ball is the convex hull of `S`. -/
theorem exercise_8_2_12_norm {n : ℕ} {S : Set (integerLattice n)}
    (hS : AddSubgroup.closure S = ⊤) (hfin : S.Finite) (hne : S.Nonempty) (hsymm : -S = S) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (e : (Fin n → ℝ) ≃ₗ[ℝ] W),
      {v | ‖e v‖ ≤ 1} = convexHull ℝ ((↑) '' S) :=
  exists_normedSpace_unitBall_eq_convexHull hS hfin hne hsymm

/-- **Exercise 8.2.13** (p. 277): the hyperbolic plane does not have an asymptotic cone. -/
theorem exercise_8_2_13 (p : UpperHalfPlane) (o : C) : ¬ IsAsymptoticCone p o :=
  not_isAsymptoticCone_upperHalfPlane p o

end MetricGeometry

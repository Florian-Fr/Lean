module

public import TopComb.AlexandrovSpaces.Overview

/-!
# Chapter 10, Section 2: quotients by groups of isometries

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Subsection 10.2.2, pp. 355–356.

A group `G` acts by isometries on `X`. The quotient `MulAction.orbitRel.Quotient G X` is the set of
orbits with the distance of orbits, formula (10.2). If the orbits are closed, it is a metric space,
`TopComb.AlexandrovSpaces.quotientMetricSpace`. The bound for the curvature is
`TopComb.LengthSpaces.CurvatureGE`, and `TopComb.AlexandrovSpaces.IsAlexandrov` for the comparison
of all triangles.
-/

@[expose] public section

open Real Set Module TauCeti MulAction TopComb.LengthSpaces TopComb.AlexandrovSpaces
  TopComb.Discontinuity
open scoped Topology

namespace MetricGeometry

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X] {κ : ℝ}

/-- **Formula (10.2)** (p. 356): the distance of two orbits is the infimum of the distances from a
point of the first orbit to the points of the second one. -/
theorem formula_10_2 (x y : X) :
    dist (⟦x⟧ : orbitRel.Quotient G X) ⟦y⟧ = ⨅ g : G, dist x (g • y) :=
  orbitRel.Quotient.dist_mk_mk x y

/-- **Proposition 10.2.4** (p. 356): let `X` be a locally compact length space of curvature at least
`κ`, and let a group `G` act on `X` by isometries with closed orbits. Then the quotient is a length
space of curvature at least `κ`. -/
theorem proposition_10_2_4 [LocallyCompactSpace X] [IsLengthSpace X] [CurvatureGE κ X]
    (h : ∀ x : X, IsClosed (orbit G x)) :
    IsLengthSpace (orbitRel.Quotient G X) ∧ CurvatureGE κ (orbitRel.Quotient G X) :=
  ⟨inferInstance, curvatureGE_quotient h⟩

/-- **Proposition 10.2.4** (p. 356) for spaces that need not be locally compact, with the quadruple
condition of Proposition 10.1.1 as definition of the bound: if the condition holds near every point
of `X`, then it holds near every point of the quotient. -/
theorem proposition_10_2_4_quadruple (h : ∀ x : X, ∃ U ∈ 𝓝 x, QuadrupleOn κ U)
    (q : orbitRel.Quotient G X) : ∃ V ∈ 𝓝 q, QuadrupleOn κ V :=
  exists_quadrupleOn_quotient G h q

/-- **Proposition 10.2.4** (p. 356) for locally compact Alexandrov spaces: the quotient of a locally
compact Alexandrov space of curvature at least `κ` by a group of isometries with closed orbits is an
Alexandrov space of curvature at least `κ`. -/
theorem proposition_10_2_4_alexandrov [LocallyCompactSpace X] [hX : IsAlexandrov κ X]
    (h : ∀ x : X, IsClosed (orbit G x)) :
    letI := quotientMetricSpace h
    IsAlexandrov κ (orbitRel.Quotient G X) :=
  have := hX.properSpace
  isAlexandrov_quotient h

/-- **Quotients of spheres** (p. 356): the quotient of the unit sphere `Sⁿ`, `n ≥ 1`, with the
angular metric by a group of isometries with closed orbits is an Alexandrov space of curvature at
least `1`. -/
theorem statement_sphere_quotient {n : ℕ} (hn : 1 ≤ n) {G : Type*} [Group G]
    [MulAction G (AngSphere (EuclideanSpace ℝ (Fin (n + 1))))]
    [IsIsometricSMul G (AngSphere (EuclideanSpace ℝ (Fin (n + 1))))]
    (h : ∀ x : AngSphere (EuclideanSpace ℝ (Fin (n + 1))), IsClosed (orbit G x)) :
    letI := quotientMetricSpace h
    IsAlexandrov 1 (orbitRel.Quotient G (AngSphere (EuclideanSpace ℝ (Fin (n + 1))))) :=
  isAlexandrov_quotient_angSphere (by simpa using hn) h

/-- **The quotient `Q² = ℝ³ / {1, -1}`** (p. 356), where `-1` acts by `x ↦ -x`, is a space of
nonnegative curvature. -/
theorem statement_antipodal_quotient :
    letI := quotientMetricSpace
      (isClosed_orbit_of_finite (G := ℤˣ) (X := EuclideanSpace ℝ (Fin 3)))
    IsAlexandrov 0 (orbitRel.Quotient ℤˣ (EuclideanSpace ℝ (Fin 3))) :=
  isAlexandrov_antipodalQuotient

/-- **Exercise 10.2.5** (p. 356), first part: the quotient of `ℝ³` by `x ↦ -x` is not a manifold.
The class of the origin has no neighbourhood homeomorphic to a Euclidean space of any dimension. -/
theorem exercise_10_2_5_not_manifold (m : ℕ) : ¬ TopComb.IsLocallyEuclideanAt
    (⟦0⟧ : orbitRel.Quotient ℤˣ (EuclideanSpace ℝ (Fin 3))) m :=
  not_isLocallyEuclideanAt_antipodalQuotient (by simp) m

/-- **Exercise 10.2.5** (p. 356), second part: the quotient of `ℝ³` by `x ↦ -x` is the cone over the
projective plane `P²`, the quotient of the unit sphere with the angular metric by the antipodal map.
The map `Φ` sends the pair of a radius `r ≥ 0` and a point `p` of `P²` to a point of the quotient.
It is surjective, it identifies exactly the pairs with radius `0`, and the distances are those of
the cone: `d² = r² + s² - 2 r s cos (d(p, q))`, where all distances in `P²` are at most `π / 2`. -/
theorem exercise_10_2_5_cone :
    ∃ Φ : ℝ → orbitRel.Quotient ℤˣ (AngSphere (EuclideanSpace ℝ (Fin 3))) →
        orbitRel.Quotient ℤˣ (EuclideanSpace ℝ (Fin 3)),
      (∀ z, ∃ r, 0 ≤ r ∧ ∃ p, Φ r p = z) ∧
      (∀ r s, 0 ≤ r → 0 ≤ s → ∀ p q, Φ r p = Φ s q ↔ r = s ∧ (r = 0 ∨ p = q)) ∧
      (∀ r s, 0 ≤ r → 0 ≤ s → ∀ p q,
        dist (Φ r p) (Φ s q) ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * cos (dist p q)) ∧
      ∀ p q : orbitRel.Quotient ℤˣ (AngSphere (EuclideanSpace ℝ (Fin 3))), dist p q ≤ π / 2 :=
  ⟨coneMap, coneMap_surjective, fun _ _ hr hs p q => coneMap_eq_iff hr hs p q,
    fun _ _ hr hs p q => dist_coneMap_sq hr hs p q, dist_projective_le⟩

/-- The metric of the projective plane in Exercise 10.2.5: the distance of the lines through two
unit vectors is the smaller one of the two angles between the lines. It is an Alexandrov space of
curvature at least `1`. -/
theorem exercise_10_2_5_projective_plane :
    (∀ x y : AngSphere (EuclideanSpace ℝ (Fin 3)),
      dist (⟦x⟧ : orbitRel.Quotient ℤˣ (AngSphere (EuclideanSpace ℝ (Fin 3)))) ⟦y⟧ =
        min (dist x y) (π - dist x y)) ∧
    letI := quotientMetricSpace (isClosed_orbit_of_finite (G := ℤˣ)
      (X := AngSphere (EuclideanSpace ℝ (Fin 3))))
    IsAlexandrov 1 (orbitRel.Quotient ℤˣ (AngSphere (EuclideanSpace ℝ (Fin 3)))) :=
  ⟨dist_projective, isAlexandrov_projective (by rw [← finrank_eq_rank]; simp)⟩

end MetricGeometry

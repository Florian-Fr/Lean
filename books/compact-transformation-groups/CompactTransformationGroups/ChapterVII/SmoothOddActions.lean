module

public import CompactTransformationGroups.Basic
public import TopComb.KTheory.IsolatedFixedPoints.OrderThreeSpheres
public import TopComb.TransformationGroups.OrderThreeSphereProducts

/-!
# Chapter VII, Section 9: smooth actions of `ℤ₃` on products of two spheres

Bredon, *Introduction to Compact Transformation Groups*, Theorems VII.9.2 and VII.9.3
(p. 420).

* The group `ℤ₃` is a discrete group `G` with `Nat.card G = 3`, with a structure of a smooth
  manifold of dimension zero, and a smooth action is `ContMDiffSMul`, as in Section VI.11.
* `Sⁿ` is the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))`, and `Sⁿ × Sᵐ` is the product
  manifold.
* `F` is `MulAction.fixedPoints G X`, and `F ∼₃ point + P²(q)` is expressed as in Theorem VII.9.1:
  `F` has an open and closed subset `D` whose complement has the mod 3 Čech cohomology of a point
  (`Cech.IsModCohomologyDisk 3 _ ∅ 0`) and which has the mod 3 cohomology ring of `P²(q)`
  (`Cech.IsCohomologyProjectiveSpace (ZMod 3) _ 2 q`), with `q ≥ 1`. In the same way
  `F ∼₃ point + S^q` is expressed with the mod 3 cohomology of `S^q`
  (`Cech.IsModCohomologySphere 3 _ q`), with `q ≥ 0`.
* The proof of Theorem VII.9.3 differs from the book in the case of three isolated fixed points:
  the order of the class of a free action in the bordism group is replaced by an integrality theorem
  of equivariant K-theory (`TopComb.StableFrame.exists_signs_isolated_fixedPoints`).
-/

@[expose] public section

open MulAction Metric TopComb TopComb.Cech
open scoped Manifold ContDiff

namespace CompactTransformationGroups

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [ChartedSpace HG G]
  [LieGroup J ∞ G]

include J in
/-- **Theorem VII.9.2** (p. 420). There does not exist a smooth `ℤ₃`-action on `Sⁿ × Sᵐ` with
`F ∼₃ point + P²(q)`. The numbers `n, m ≥ 0` are arbitrary, and `q ≥ 1`. -/
theorem theorem_VII_9_2 (hG : Nat.card G = 3) {n m : ℕ}
    [MulAction G (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)]
    [ContMDiffSMul J ((𝓡 n).prod (𝓡 m)) ∞ G (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)] :
    ¬ ∃ q, 1 ≤ q ∧ ∃ D : Set (fixedPoints G (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)),
      IsClopen D ∧ IsModCohomologyDisk 3 ↥Dᶜ ∅ 0 ∧ IsCohomologyProjectiveSpace (ZMod 3) D 2 q :=
  fun ⟨_, hq, _, hD, h1, h2⟩ => not_point_add_projectivePlane_sphere_prod J hG hq hD h1 h2

include J in
/-- **Theorem VII.9.3** (p. 420). Let `ℤ₃` act smoothly on `Sⁿ × Sⁿ` with `F ∼₃ point + S^q`. Then
`q = n - 1`. The conclusion is stated as `q + 1 = n`. -/
theorem theorem_VII_9_3 (hG : Nat.card G = 3) {n : ℕ}
    [MulAction G (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    [ContMDiffSMul J ((𝓡 n).prod (𝓡 n)) ∞ G (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)] {q : ℕ}
    (h : ∃ D : Set (fixedPoints G (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)),
      IsClopen D ∧ IsModCohomologyDisk 3 ↥Dᶜ ∅ 0 ∧ IsModCohomologySphere 3 D q) :
    q + 1 = n := by
  obtain ⟨D, hD, h1, h2⟩ := h
  have := point_add_sphere_sphere_prod_eq J hG hD h1 h2
  omega

end CompactTransformationGroups

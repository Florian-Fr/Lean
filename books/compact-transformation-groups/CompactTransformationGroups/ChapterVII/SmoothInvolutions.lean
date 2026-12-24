module

public import TopComb.TransformationGroups.InvolutionSphereProducts

/-!
# Chapter VII, Section 8: smooth involutions on `Sⁿ × Sᵐ`

The statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Theorems VII.8.3 (p. 414) and VII.8.4 (p. 415).

Encodings.

* The spheres are the unit spheres of the Euclidean spaces with their standard smooth structures.
  The group `ℤ₂` is a discrete Lie group `G` of order two with a smooth action on the product.
* The relation `F ∼₂ Y` (p. 378) is expressed as in
  `CompactTransformationGroups/ChapterVII/DualitySpaces.lean`: a disjoint union is a decomposition
  of `F` into an open and closed subset `D` and its complement, `IsCohomologyProjectiveSpace` with
  `h = 2` stands for `P²(q)`, `IsModCohomologySphere` for a sphere, and
  `IsModCohomologyDisk 2 _ ∅ 0` for a point.
* The number `Φ(n)` of the integers `i ≡ 0, 1, 2, 4 mod 8` with `1 ≤ i ≤ n` (p. 363) is
  `TauCeti.adamsCliffordExp n`.

The results:

* Theorem VII.8.3: `theorem_VII_8_3`, and `theorem_VII_8_3_ne` for the last sentence.
* Theorem VII.8.4: `theorem_VII_8_4`.
-/

@[expose] public section

noncomputable section

open TauCeti (adamsCliffordExp)
open Metric MulAction TopComb TopComb.Cech TopComb.CechBorel
open scoped Manifold ContDiff

namespace CompactTransformationGroups

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [ChartedSpace HG G]
  [LieGroup J ∞ G] (hG : Nat.card G = 2) {n m : ℕ} (hnm : n ≤ m)
  [MulAction G (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)]
  [ContMDiffSMul J ((𝓡 n).prod (𝓡 m)) ∞ G (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)]
  {D : Set (fixedPoints G (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))} (hD : IsClopen D)

include J hG hnm hD

/-- **Theorem VII.8.3** (p. 414). Suppose that `ℤ₂` acts smoothly on `Sⁿ × Sᵐ`, `n ≤ m`, with
`F ∼₂ (point + P²(q))`. Then only the following cases are possible: `q = 2` and `(n, m) = (3, 4)`;
`q = 4` and `(n, m)` is one of `(5, 8)`, `(6, 8)`, `(6, 9)`, `(7, 8)`, `(7, 9)`, `(7, 10)`. -/
theorem theorem_VII_8_3 {q : ℕ} (hpt : IsModCohomologyDisk 2 ↥Dᶜ ∅ 0)
    (hP : IsCohomologyProjectiveSpace (ZMod 2) D 2 q) :
    q = 2 ∧ n = 3 ∧ m = 4 ∨ q = 4 ∧ (n = 5 ∧ m = 8 ∨ n = 6 ∧ m = 8 ∨ n = 6 ∧ m = 9 ∨
      n = 7 ∧ m = 8 ∨ n = 7 ∧ m = 9 ∨ n = 7 ∧ m = 10) :=
  sphere_prod_projectivePlane J hG hnm hD hpt hP

/-- **Theorem VII.8.3, last sentence** (p. 414): in particular `q ≠ 1` and `q ≠ 8`. -/
theorem theorem_VII_8_3_ne {q : ℕ} (hpt : IsModCohomologyDisk 2 ↥Dᶜ ∅ 0)
    (hP : IsCohomologyProjectiveSpace (ZMod 2) D 2 q) : q ≠ 1 ∧ q ≠ 8 := by
  have := theorem_VII_8_3 J hG hnm hD hpt hP
  omega

/-- **Theorem VII.8.4** (p. 415). Suppose that `ℤ₂` acts smoothly on `Sⁿ × Sᵐ`, `n ≤ m`, with
`F ∼₂ S^q + S^r`, `q, r ≥ 0`. Then `r - q` is divisible by `2 ^ Φ(n)`. -/
theorem theorem_VII_8_4 {q r : ℕ} (hq : IsModCohomologySphere 2 D q)
    (hr : IsModCohomologySphere 2 ↥Dᶜ r) : (2 : ℤ) ^ adamsCliffordExp n ∣ (r : ℤ) - q :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  two_pow_dvd_sub_of_isModCohomologySphere J hG hnm hD hq hr

end CompactTransformationGroups

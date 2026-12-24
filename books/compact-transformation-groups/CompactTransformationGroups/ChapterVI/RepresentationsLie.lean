module

public import CompactTransformationGroups.Basic
public import TopComb.TransformationGroups.RepresentationObstruction.CyclicFiveExample
public import TopComb.TransformationGroups.RepresentationObstruction.FiniteGroups

/-!
# Representations at two fixed points: Theorem VI.10.2 for compact Lie groups

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Section VI.10 (pp. 354-359).

Encodings.

* **The universal bundle** `E_G → B_G`, whose classifying space is a CW complex with finite
  skeletons (p. 354), is a contractible free `G`-complex `E` with finitely many cells in every
  dimension, `K : GCWComplex G (Set.univ : Set E)`: its cells are `G × Dⁿ`, and `B_G = E/G` has one
  `n`-cell for each of them. The inverse image `E^(m)` of the `m`-skeleton of `B_G` is the skeleton
  of dimension `m` of `E`; as a `G`-space it is `K.skeletonAction m`. Such a complex exists for
  every compact Lie group: `remark_VI_10_universal_complex`.
* **The groups `H^i(B_G; π_i(M))`**, `i ≥ 2`, with the system of local coefficients `π_i(M)`: the
  group `K.homotopyCohomology hG x (i - 2)` is the cohomology of the cellular chain complex of
  `E/G₀`, a complex of modules over the group ring of `G/G₀`, with coefficients in `π_i(M, x)`. The
  coset of `g` acts on `π_i(M, x)` by the homomorphism induced by the translation `z ↦ g z`
  (`TopComb.homotopyCoefficients_ρ_fixed`). The manifold `M` is simply connected, so that there is
  no condition for `i = 1`. For a finite group these are the groups `H^i(G; π_i(M))`:
  `remark_VI_10_2_finite`.
* The representation `Θ_x` is `TopComb.tangentRep J IM hx`, and the homomorphism
  `α_m : R(G) → K_G(E^(m))` is `TopComb.EquivariantVectorBundle.pointPullback 𝕜 G (E^(m))`, `𝕜 = ℝ`
  or `ℂ`, as in `CompactTransformationGroups/ChapterVI/Representations.lean`, which contains the
  forms of the theorem for `G = S¹` and `G = ℤ_p` with the spheres as skeletons of `E_G`.

Results.

* Theorem VI.10.2: `theorem_VI_10_2` for real and `theorem_VI_10_2_complex` for complex K-theory;
  `theorem_VI_10_2_skeletons` for the skeletons of an arbitrary free `G`-complex.
* The form for finite groups, with the cohomology of the group: `theorem_VI_10_2_finite`,
  `theorem_VI_10_2_finite_complex`.
* The example of `ℤ₅` in the Remarks after Corollary VI.10.4: `example_VI_10_4_algebra`,
  `example_VI_10_4_action`.
-/

@[expose] public section

open Function Set TopComb TopComb.EquivariantVectorBundle TopComb.KTheory
open Algebra (GrothendieckAddGroup)
open scoped Manifold ContDiff

namespace CompactTransformationGroups

/-- **The universal bundle** (p. 354). For every compact Lie group `G` there is a contractible free
`G`-complex with finitely many cells in every dimension. -/
theorem remark_VI_10_universal_complex (G : Type) [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : ContinuousSMul G E)
      (K : GCWComplex G (univ : Set E)), ContractibleSpace E ∧
        (∀ (g : G) (z : E), g • z = z → g = 1) ∧ ∀ n, Finite (K.cell n) := by
  obtain ⟨E, i₁, i₂, i₃, K, h, hfree, -, hfin, -⟩ := exists_contractible_free_complex_lie G hG
  exact ⟨E, i₁, i₂, i₃, K, h, hfree, fun n => (hfin n).1⟩

/-- **The groups `H^i(B_G; π_i(M))` for finite groups** (proof of Theorem VI.10.2, p. 355). If `G`
is finite, these cohomology groups are the cohomology groups `H^i(G; π_i(M))` of the group `G` with
coefficients in the `G`-module `π_i(M)`; here `i + 2` stands for the degree `i` of the book. -/
theorem remark_VI_10_2_finite {G E : Type} [Group G] [TopologicalSpace G] [Finite G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [TopologicalSpace E] [MulAction G E]
    [ContinuousSMul G E] (K : GCWComplex G (univ : Set E)) [ContractibleSpace E]
    (hfree : ∀ (g : G) (z : E), g • z = z → g = 1) {M : Type} [TopologicalSpace M]
    [SimplyConnectedSpace M] [MulAction G M] [ContinuousSMul G M] {x : M}
    (hx : ∀ g : G, g • x = x) (i : ℕ) :
    Nonempty (K.homotopyCohomology hG x i ≅ groupCohomology (homotopyRep hx i) (i + 2)) :=
  (nonempty_homotopyCohomology_iso hG K hfree hx i).map CategoryTheory.Iso.symm

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [SimplyConnectedSpace M]
  [MulAction G M] [ContMDiffSMul J IM ∞ G M] {x y : M}
  (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)

section Lie

variable [CompactSpace G] [ContinuousSMul G M]
  {E : Type} [TopologicalSpace E] [ContractibleSpace E] [MulAction G E] [ContinuousSMul G E]
  (K : GCWComplex G (univ : Set E)) (hfree : ∀ (g : G) (z : E), g • z = z → g = 1)

include hfree

/-- **Theorem VI.10.2** (p. 355). Let the compact Lie group `G` act smoothly on the simply connected
manifold `M` with fixed points `x` and `y`. Let `E_G` be a contractible free `G`-complex with
finitely many cells in every dimension, `B_G = E_G/G`, and let `H^i(B_G; π_i(M)) = 0` for
`1 ≤ i ≤ m`. Then `α_m(Θ_x - Θ_y) = 0`, where `α_m : R(G) → KO_G(E_G^(m))`. -/
theorem theorem_VI_10_2 (hfin : ∀ n, Finite (K.cell n)) {m : ℕ}
    (hM : ∀ i, i + 2 ≤ m → Subsingleton
      (K.homotopyCohomology (isFiniteDimRealLieGroup_of_lieGroup J G) x i)) :
    pointPullback ℝ G (K.skeletonAction m) (GrothendieckAddGroup.of (tangentRep J IM hx).cls -
      GrothendieckAddGroup.of (tangentRep J IM hy).cls) = 0 :=
  pointPullback_tangentRep_skeleton_eq_zero_of_cohomology J IM hx hy K hfree hM K hfree
    fun n _ => hfin n

/-- **Theorem VI.10.2 for complex K-theory** (p. 355). In the situation of Theorem VI.10.2 the
difference of the complexifications of `Θ_x` and `Θ_y` is in the kernel of
`α_m : RU(G) → KU_G(E_G^(m))`. -/
theorem theorem_VI_10_2_complex (hfin : ∀ n, Finite (K.cell n)) {m : ℕ}
    (hM : ∀ i, i + 2 ≤ m → Subsingleton
      (K.homotopyCohomology (isFiniteDimRealLieGroup_of_lieGroup J G) x i)) :
    pointPullback ℂ G (K.skeletonAction m) (tangentDifference J IM hx hy) = 0 :=
  pointPullback_tangentDifference_skeleton_eq_zero_of_cohomology J IM hx hy K hfree hM K hfree
    fun n _ => hfin n

/-- **Theorem VI.10.2, independence of the choice of `E_G`** (p. 355). If the hypothesis of
Theorem VI.10.2 holds for one contractible free `G`-complex `E_G`, then `Θ_x - Θ_y` is in the kernel
of `R(G) → KO_G(X^(m))` for the skeleton of dimension `m` of every free `G`-complex `X` with
finitely many cells in the dimensions `≤ m`. -/
theorem theorem_VI_10_2_skeletons {m : ℕ}
    (hM : ∀ i, i + 2 ≤ m → Subsingleton
      (K.homotopyCohomology (isFiniteDimRealLieGroup_of_lieGroup J G) x i))
    {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (L : GCWComplex G (univ : Set X)) (hL : ∀ (g : G) (z : X), g • z = z → g = 1)
    (hfin : ∀ n ≤ m, Finite (L.cell n)) :
    pointPullback ℝ G (L.skeletonAction m) (GrothendieckAddGroup.of (tangentRep J IM hx).cls -
      GrothendieckAddGroup.of (tangentRep J IM hy).cls) = 0 :=
  pointPullback_tangentRep_skeleton_eq_zero_of_cohomology J IM hx hy K hfree hM L hL hfin

end Lie

section Finite

variable [Finite G] {m : ℕ} {E : Type} [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]
  (K : GCWComplex G (univ : Set E)) (hfree : ∀ (g : G) (z : E), g • z = z → g = 1)
  (hfin : ∀ n ≤ m, Finite (K.cell n))

include hfree hfin

/-- **Theorem VI.10.2 for finite groups** (p. 355). Let the finite group `G` act smoothly on the
simply connected manifold `M` with fixed points `x` and `y`, and let `H^i(G; π_i(M)) = 0` for
`1 ≤ i ≤ m`. Then `Θ_x - Θ_y` is in the kernel of `R(G) → KO_G(E^(m))` for every free `G`-complex
`E` with finitely many cells in the dimensions `≤ m`, in particular for `E = E_G`. -/
theorem theorem_VI_10_2_finite [ContinuousSMul G M]
    (hM : ∀ i, i + 2 ≤ m → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    pointPullback ℝ G (K.skeletonAction m) (GrothendieckAddGroup.of (tangentRep J IM hx).cls -
      GrothendieckAddGroup.of (tangentRep J IM hy).cls) = 0 :=
  pointPullback_tangentRep_skeleton_eq_zero_of_finite J IM hx hy hM K hfree hfin

/-- **Theorem VI.10.2 for finite groups and complex K-theory** (p. 355). In the situation of
`theorem_VI_10_2_finite` the difference of the complexifications of `Θ_x` and `Θ_y` is in the kernel
of `RU(G) → KU_G(E^(m))`. -/
theorem theorem_VI_10_2_finite_complex [ContinuousSMul G M]
    (hM : ∀ i, i + 2 ≤ m → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    pointPullback ℂ G (K.skeletonAction m) (tangentDifference J IM hx hy) = 0 :=
  pointPullback_tangentDifference_skeleton_eq_zero_of_finite J IM hx hy hM K hfree hfin

end Finite

/-- **The example in the Remarks after Corollary VI.10.4** (pp. 358-359), the computations in
`R(ℤ₅) = ℤ[t]/(1 - t⁵)`. For `φ = (8 + t² + t³) - (6 + 2t² + 2t³) = 2 - t² - t³` one has
`φ = (1 - t)(2 + 2t + t²)`, `(1 - t)³ φ = -5t + 5t²`, which is divisible by `5`, and
`φ = (1 - t)²(1 + 2t + 2t² + t³)`. Moreover `(1 - t)² φ = 1 - 4t + t² + t³ + t⁴` is not divisible by
`5`, and `φ` is not divisible by `(1 - t)³`. -/
theorem example_VI_10_4_algebra :
    let t := CyclicRepRing.gen 5
    let φ := (8 + t ^ 2 + t ^ 3) - (6 + 2 * t ^ 2 + 2 * t ^ 3)
    φ = 2 - t ^ 2 - t ^ 3 ∧ φ = (1 - t) * (2 + 2 * t + t ^ 2) ∧
      (1 - t) ^ 3 * φ = -5 * t + 5 * t ^ 2 ∧
      φ = (1 - t) ^ 2 * (1 + 2 * t + 2 * t ^ 2 + t ^ 3) ∧
      (1 - t) ^ 2 * φ = 1 - 4 * t + t ^ 2 + t ^ 3 + t ^ 4 ∧
      ¬ 5 ∣ 1 - 4 * t + t ^ 2 + t ^ 3 + t ^ 4 ∧ ¬ (1 - t) ^ 3 ∣ φ := by
  intro t φ
  have h : φ = 2 - t ^ 2 - t ^ 3 := by ring
  rw [h]
  exact ⟨rfl, CyclicRepRing.five_eq_mul, CyclicRepRing.five_cube_mul,
    CyclicRepRing.five_eq_sq_mul, CyclicRepRing.five_sq_mul, CyclicRepRing.not_five_dvd,
    CyclicRepRing.not_five_cube_dvd⟩

/-- **The example in the Remarks after Corollary VI.10.4** (pp. 358-359), the action. Let `ℤ₅` act
smoothly on the 4-connected manifold `M` with fixed points `x` and `y`. Then the representations at
`x` and `y` are not `Θ_x = 8 + t² + t³` and `Θ_y = 6 + 2t² + 2t³`: their difference is not
`2 - t² - t³`. -/
theorem example_VI_10_4_action [Finite G] [ContinuousConstSMul G M] {χ : G →ₜ* Circle}
    (hp : Nat.card G = 5) (hχ : Injective χ)
    (hM : ∀ i, 2 ≤ i → i ≤ 4 → Subsingleton (HomotopyGroup (Fin i) M x)) :
    (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy) ≠
      2 - CyclicRepRing.gen (Nat.card G) ^ 2 - CyclicRepRing.gen (Nat.card G) ^ 3 :=
  tangentDifference_ne_of_card_eq_five J IM hx hy hp hχ hM

end CompactTransformationGroups

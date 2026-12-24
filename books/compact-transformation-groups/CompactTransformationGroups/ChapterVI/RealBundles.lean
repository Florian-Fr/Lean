module

public import CompactTransformationGroups.Basic
public import TopComb.TransformationGroups.InvolutionRepresentationKernel

/-!
# Representations at two fixed points of a smooth involution: Theorem VI.11.6

The statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Theorem VI.11.6 (p. 363).

Encodings. The group `ℤ₂` is a finite Lie group `G` of order two with an injective character
`χ : G → S¹`. The representations `Θ_x`, the difference `Θ_x - Θ_y` in `R(G) = ℤ[t]/(1 - t²)`, the
groups `H^i(ℤ₂; π_i(M))` and the skeletons of `M` are given as in the files
`CompactTransformationGroups/ChapterVI/Representations.lean` and
`CompactTransformationGroups/ChapterVI/RepresentationsStable.lean`. As there, `i` in the hypothesis
`hM` stands for `i + 2`, since `M` is simply connected.

* The number `Φ(n)` of the integers `i ≡ 0, 1, 2, 4 mod 8` with `1 ≤ i ≤ n` is
  `TauCeti.adamsCliffordExp n`.
* The difference of the dimensions of the fixed point set at `x` and at `y` is the difference of the
  dimensions of the spaces of the fixed tangent vectors, `TauCeti.fixedTangentSubspace IM G x`.
  Since `Θ_x - Θ_y` is a multiple of `1 - t`, its divisibility by `2 ^ e` is the divisibility of
  this difference by `2 ^ e`.

Results.

* Theorem VI.11.6: `theorem_VI_11_6_first` for the first and `theorem_VI_11_6_second` for the second
  statement; `theorem_VI_11_6_first_dimension` and `theorem_VI_11_6_second_dimension` are the forms
  for the dimensions of the fixed point set.
* The kernel of `RO(ℤ₂) → KO_{ℤ₂}(Sⁿ)`: `theorem_VI_11_6_kernel`. This is the fact on real vector
  bundles which the proof uses; `Sⁿ` is `E^{n}` for `ℤ₂`, with the antipodal action. The kernel is
  described by its image in `R(ℤ₂)` under the complexification.
-/

@[expose] public section

open TauCeti (adamsCliffordExp)
open Function Metric Module TopComb TopComb.EquivariantVectorBundle TopComb.KTheory
open scoped Manifold ContDiff

namespace CompactTransformationGroups

/-- **The kernel of `RO(ℤ₂) → KO_{ℤ₂}(Sⁿ)`** (p. 363). Let the group `G` of order two act on the
unit sphere `Sⁿ` of a real normed space `E` of dimension `n + 1` by the antipodal map. The image of
the kernel of `RO(G) → KO_G(Sⁿ)` in `R(G) = ℤ[t]/(1 - t²)` consists of the multiples of
`2 ^ Φ(n) (1 - t)`. -/
theorem theorem_VI_11_6_kernel {G : Type} [Group G] [TopologicalSpace G] [Finite G]
    {χ : G →ₜ* Circle} (hG : Nat.card G = 2) (hχ : Injective χ) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MulAction G (sphere (0 : E) 1)]
    [ContinuousSMul G (sphere (0 : E) 1)] {n : ℕ} (hE : finrank ℝ E = n + 1)
    (hact : ∀ g : G, g ≠ 1 → ∀ x : sphere (0 : E) 1, g • x = -x) (b : CyclicRepRing (Nat.card G)) :
    (∃ a : KGroup.{0, 0, 0, 0} ℝ G PUnit, pointPullback ℝ G (sphere (0 : E) 1) a = 0 ∧
      (cyclicRepEquiv χ hχ).symm (complexGroup G a) = b) ↔
        2 ^ adamsCliffordExp n * (1 - CyclicRepRing.gen (Nat.card G)) ∣ b :=
  exists_pointPullback_eq_zero_iff hG hχ hE hact b

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  {χ : G →ₜ* Circle}
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul J IM ∞ G M] {x y : M}
  (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)

/-- **Theorem VI.11.6, first statement** (p. 363). Let the group `G` of order two act smoothly on
the simply connected manifold `M` with `H^i(G; π_i(M)) = 0` for `1 ≤ i ≤ k - 1`. Then for any fixed
points `x` and `y` the element `Θ_x - Θ_y` of `R(G) = ℤ[t]/(1 - t²)` is divisible by
`2 ^ Φ(k - 1)`, where `Φ(n)` is the number of the integers `i ≡ 0, 1, 2, 4 mod 8` with
`1 ≤ i ≤ n`. -/
theorem theorem_VI_11_6_first [FiniteDimensional ℝ EG] [J.Boundaryless] [Finite G]
    [SimplyConnectedSpace M] [ContinuousConstSMul G M] (hG : Nat.card G = 2)
    (hχ : Injective χ) (k : ℕ)
    (hM : ∀ i, i + 2 ≤ k - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    (2 : CyclicRepRing (Nat.card G)) ^ adamsCliffordExp (k - 1) ∣
      (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy) :=
  two_pow_dvd_tangentDifference IM J hx hy hG hχ k hM

/-- **Theorem VI.11.6, second statement** (p. 363). Let the group `G` of order two act smoothly on
the simply connected manifold `M` with the fixed points `x` and `y`, and let `H^i(G; π_i(M)) = 0`
for `1 ≤ i ≤ k - 1`. If the tangent bundle of `M` is stably divisible by `2` over the `k`-skeleton
of a CW-structure of `M`, then `Θ_x - Θ_y` is divisible by `2 ^ Φ(k)`. -/
theorem theorem_VI_11_6_second [Finite G] [SimplyConnectedSpace M] [ContinuousConstSMul G M]
    [T2Space M] [Topology.CWComplex (Set.univ : Set M)] (hG : Nat.card G = 2) (hχ : Injective χ)
    (k : ℕ) (hM : ∀ i, i + 2 ≤ k - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2)))
    (hT : ((tangentBundleOf IM M).pullback
      (Y := (Topology.CWComplex.skeleton (Set.univ : Set M) k : Set M))
        ⟨Subtype.val, continuous_subtype_val⟩).IsStablyDivisible 2) :
    (2 : CyclicRepRing (Nat.card G)) ^ adamsCliffordExp k ∣
      (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy) :=
  two_pow_dvd_of_isStablyDivisible IM J hx hy hG hχ k hM hT

include J hy in
/-- **Theorem VI.11.6, first statement, for the dimensions** (p. 363). In the situation of
`theorem_VI_11_6_first` the difference of the dimensions of the fixed point set at `x` and at `y` is
divisible by `2 ^ Φ(k - 1)`. -/
theorem theorem_VI_11_6_first_dimension [FiniteDimensional ℝ EG] [J.Boundaryless] [Finite G]
    [SimplyConnectedSpace M] [ContinuousConstSMul G M] (hG : Nat.card G = 2)
    (hχ : Injective χ) (k : ℕ)
    (hM : ∀ i, i + 2 ≤ k - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    (2 : ℤ) ^ adamsCliffordExp (k - 1) ∣ (finrank ℝ (TauCeti.fixedTangentSubspace IM G x) : ℤ) -
      finrank ℝ (TauCeti.fixedTangentSubspace IM G y) :=
  two_pow_dvd_finrank_sub IM J hx hy hG hχ k hM

include J hy in
/-- **Theorem VI.11.6, second statement, for the dimensions** (p. 363). In the situation of
`theorem_VI_11_6_second` the difference of the dimensions of the fixed point set at `x` and at `y`
is divisible by `2 ^ Φ(k)`. -/
theorem theorem_VI_11_6_second_dimension [Finite G] [SimplyConnectedSpace M]
    [ContinuousConstSMul G M] [T2Space M] [Topology.CWComplex (Set.univ : Set M)]
    (hG : Nat.card G = 2) (hχ : Injective χ) (k : ℕ)
    (hM : ∀ i, i + 2 ≤ k - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2)))
    (hT : ((tangentBundleOf IM M).pullback
      (Y := (Topology.CWComplex.skeleton (Set.univ : Set M) k : Set M))
        ⟨Subtype.val, continuous_subtype_val⟩).IsStablyDivisible 2) :
    (2 : ℤ) ^ adamsCliffordExp k ∣ (finrank ℝ (TauCeti.fixedTangentSubspace IM G x) : ℤ) -
      finrank ℝ (TauCeti.fixedTangentSubspace IM G y) :=
  two_pow_dvd_finrank_sub_of_isStablyDivisible IM J hx hy hG hχ k hM hT

end CompactTransformationGroups

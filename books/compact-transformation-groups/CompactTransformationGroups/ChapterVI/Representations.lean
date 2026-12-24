module

public import CompactTransformationGroups.Basic
public import TopComb.TransformationGroups.EquivariantJoinMapsFiniteHomotopy
public import TopComb.TransformationGroups.EquivariantJoinMapsFixedDimension

/-!
# Representations at two fixed points: Theorems VI.10.2 and VI.10.3, Corollary VI.10.4 and the first
halves of Corollaries VI.11.4, VI.11.5 and of Theorem VI.11.8

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Sections VI.10 and VI.11 (pp. 355-366).

Encodings. The group `G` is `ℤ_p` or `S¹`. It is given as a compact Lie group with a continuous
homomorphism `χ : G → S¹` which is injective, for `G = ℤ_p`, where `p` is the order of the finite
group `G`, or bijective, for `G = S¹`. The manifold `M` has a smooth action of `G` with fixed points
`x` and `y`.

* The representation `Θ_x` of `G` on `T_x M` is `TopComb.tangentRep J IM hx`, a real `G`-vector
  bundle over a point: the element `g` acts by the differential of `z ↦ g z` at `x`
  (`TopComb.tangentRepEquiv_smul`). The element `Θ_x - Θ_y` of the complex representation ring
  `R(G) = K_G(pt)`, the difference of the complexifications, is
  `TopComb.tangentDifference J IM hx hy`.
* `R(S¹) = ℤ[t, t⁻¹]` by `TopComb.KTheory.circleRepEquiv χ hχ`, and `R(ℤ_p) = ℤ[t]/(1 - tᵖ)` by
  `TopComb.KTheory.cyclicRepEquiv χ hχ`, where `tᵐ` corresponds to the representation `χᵐ`.
* The skeletons of the universal space `E_G` are the following free `G`-spaces, where `G` acts on
  `ℂⁿ` through `χ`: the space `E^{2n-1}` is the unit sphere of `ℂⁿ`. For `G = S¹` the skeletons of
  dimension `2n - 2` and `2n - 1` of `B_G = ℂP^∞` are equal, so this is also `E^{2n-2}`. For
  `G = ℤ_p` the space `E^{2m}` is `TopComb.CyclicSkeleton χ m`, the set of the points `(w, v)` of
  the unit sphere of `ℂ × ℂᵐ` for which `w` is a nonnegative multiple of a value of `χ`.
* For `G = ℤ_p` the group `H^i(B_G; π_i(M))` is the group cohomology `H^i(G; π_i(M))`. The
  `G`-module `π_{i+2}(M, x)` is `TopComb.homotopyRep hx i`; the manifold `M` is simply connected, so
  that there is no condition for the group `π₁(M)`. For `G = S¹` the group `H^i(B_G; π_i(M))` is
  `π_i(M)` for even `i` and zero for odd `i` (p. 357), so that the condition is `π_{2j}(M) = 0`; it
  is enough that `M` is connected.

Results.

* Theorem VI.10.2 for these two groups: `theorem_VI_10_2_circle`, `theorem_VI_10_2_cyclic`,
  `theorem_VI_10_2_cyclic_even`.
* Theorem VI.10.3: `theorem_VI_10_3_circle`, `theorem_VI_10_3_cyclic`.
* Corollary VI.10.4 and the Remarks after it: `corollary_VI_10_4`, `remark_VI_10_4_dimension`,
  `remark_VI_10_4_dimension_odd`, `remark_VI_10_4_chart`.
* The first halves of Corollaries VI.11.4, VI.11.5 and of Theorem VI.11.8:
  `corollary_VI_11_4_first`, `corollary_VI_11_5_first`, `theorem_VI_11_8_first`.
-/

@[expose] public section

open Function Metric Module TopComb TopComb.EquivariantVectorBundle TopComb.KTheory
open Algebra (GrothendieckAddGroup)
open scoped Manifold ContDiff

namespace CompactTransformationGroups

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  (χ : G →ₜ* Circle)
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul J IM ∞ G M] {x y : M}
  (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)

section Circle

variable [CompactSpace G]

/-- **Theorem VI.10.2 for `G = S¹`** (p. 355). Let the circle group `G` act smoothly on the
connected manifold `M` with fixed points `x` and `y`, and let `π_{2j}(M) = 0` for `1 ≤ j < n`. Then
`Θ_x - Θ_y` is in the kernel of `KO_G(pt) → KO_G(E^{2n-1})`, where `E^{2n-1} = E^{2n-2}` is the unit
sphere of `ℂⁿ`. -/
theorem theorem_VI_10_2_circle [PathConnectedSpace M] (hχ : Bijective χ) {n : ℕ}
    [MulAction G (sphere (0 : EuclideanSpace ℂ (Fin n)) 1)]
    [ContinuousSMul G (sphere (0 : EuclideanSpace ℂ (Fin n)) 1)]
    (hact : ∀ (g : G) (z : sphere (0 : EuclideanSpace ℂ (Fin n)) 1),
      ((g • z : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) : EuclideanSpace ℂ (Fin n)) =
        (χ g : ℂ) • (z : EuclideanSpace ℂ (Fin n)))
    (hM : ∀ j, 1 ≤ j → j < n → Subsingleton (HomotopyGroup (Fin (2 * j)) M x)) :
    pointPullback ℝ G (sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
      (GrothendieckAddGroup.of (tangentRep J IM hx).cls -
        GrothendieckAddGroup.of (tangentRep J IM hy).cls) = 0 :=
  pointPullback_tangentRep_eq_zero_of_bijective J χ IM hx hy
    (fun g z => Subtype.ext (hact g z)) hχ hM

/-- **Theorem VI.10.3 for `G = S¹`** (p. 357). Let the circle group `G` act smoothly on the
connected manifold `M` with fixed points `x` and `y`, and let `π_{2j}(M) = 0` for `1 ≤ j < n`, that
is for the even numbers `2j` with `2 ≤ 2j ≤ 2n - 2`. Then `Θ_x - Θ_y` is divisible by `(1 - t)ⁿ` in
`R(G) = ℤ[t, t⁻¹]`. -/
theorem theorem_VI_10_3_circle [PathConnectedSpace M] [IsTopologicalGroup G] (hχ : Bijective χ)
    (n : ℕ) (hM : ∀ j, 1 ≤ j → j < n → Subsingleton (HomotopyGroup (Fin (2 * j)) M x)) :
    (1 - LaurentPolynomial.T 1) ^ n ∣
      (circleRepEquiv χ hχ).symm (tangentDifference J IM hx hy) :=
  one_sub_pow_dvd_of_bijective J χ IM hx hy hχ n hM

/-- **Theorem VI.11.8, first half** (p. 366). Let the circle group `G` act smoothly on the connected
manifold `M` with fixed points `x` and `y`, and let `π_i(M)` be finite for all even `i` with
`2 ≤ i ≤ 2n - 2`. Then `Θ_x - Θ_y` is divisible by `(1 - t)^{ω(n-1)}` in `R(G) = ℤ[t, t⁻¹]`, where
`ω(n) = 2[n/2] + 2`. -/
theorem theorem_VI_11_8_first [PathConnectedSpace M] [IsTopologicalGroup G] (hχ : Bijective χ)
    (n : ℕ) (hM : ∀ i, Even i → 2 ≤ i → i ≤ 2 * n - 2 → Finite (HomotopyGroup (Fin i) M x)) :
    (1 - LaurentPolynomial.T 1) ^ (2 * ((n - 1) / 2) + 2) ∣
      (circleRepEquiv χ hχ).symm (tangentDifference J IM hx hy) :=
  one_sub_pow_dvd_of_finite J IM hx hy hχ n fun j h1 h2 =>
    hM _ (even_two_mul j) (by omega) (by omega)

end Circle

section Cyclic

variable [Finite G] [SimplyConnectedSpace M] [ContinuousConstSMul G M]

/-- **Theorem VI.10.2 for `G = ℤ_p`, skeletons of odd dimension** (p. 355). Let the finite cyclic
group `G` act smoothly on the simply connected manifold `M` with fixed points `x` and `y`, and let
`H^i(G; π_i(M)) = 0` for `1 ≤ i ≤ 2n - 1`. Then `Θ_x - Θ_y` is in the kernel of
`KO_G(pt) → KO_G(E^{2n-1})`, where `E^{2n-1}` is the unit sphere of `ℂⁿ`. -/
theorem theorem_VI_10_2_cyclic (hχ : Injective χ) {n : ℕ}
    [MulAction G (sphere (0 : EuclideanSpace ℂ (Fin n)) 1)]
    [ContinuousSMul G (sphere (0 : EuclideanSpace ℂ (Fin n)) 1)]
    (hact : ∀ (g : G) (z : sphere (0 : EuclideanSpace ℂ (Fin n)) 1),
      ((g • z : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) : EuclideanSpace ℂ (Fin n)) =
        (χ g : ℂ) • (z : EuclideanSpace ℂ (Fin n)))
    (hM : ∀ i, i + 2 ≤ 2 * n - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    pointPullback ℝ G (sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
      (GrothendieckAddGroup.of (tangentRep J IM hx).cls -
        GrothendieckAddGroup.of (tangentRep J IM hy).cls) = 0 :=
  have : CompactSpace G := Finite.compactSpace
  pointPullback_tangentRep_eq_zero_of_injective J χ IM hx hy
    (fun g z => Subtype.ext (hact g z)) hχ hM

/-- **Theorem VI.10.2 for `G = ℤ_p`, skeletons of even dimension** (p. 355). Let the finite cyclic
group `G` act smoothly on the simply connected manifold `M` with fixed points `x` and `y`, and let
`H^i(G; π_i(M)) = 0` for `1 ≤ i ≤ 2m`. Then `Θ_x - Θ_y` is in the kernel of
`KO_G(pt) → KO_G(E^{2m})`. -/
theorem theorem_VI_10_2_cyclic_even (hχ : Injective χ) (m : ℕ)
    (hM : ∀ i, i + 2 ≤ 2 * m → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    pointPullback ℝ G (CyclicSkeleton χ m) (GrothendieckAddGroup.of (tangentRep J IM hx).cls -
      GrothendieckAddGroup.of (tangentRep J IM hy).cls) = 0 :=
  pointPullback_tangentRep_skeleton_eq_zero J IM hx hy hχ m hM

variable {χ}

/-- **Theorem VI.10.3 for `G = ℤ_p`** (p. 357). Let the cyclic group `G` of order `p` act smoothly
on the simply connected manifold `M` with fixed points `x` and `y`, and let `H^i(G; π_i(M)) = 0` for
`1 ≤ i ≤ 2n - 2`. Then `Θ_x - Θ_y` is divisible by `(1 - t)ⁿ` in `R(G) = ℤ[t]/(1 - tᵖ)`. -/
theorem theorem_VI_10_3_cyclic (hχ : Injective χ) (n : ℕ)
    (hM : ∀ i, i + 2 ≤ 2 * n - 2 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    (1 - CyclicRepRing.gen (Nat.card G)) ^ n ∣
      (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy) :=
  one_sub_pow_dvd_of_injective J IM hx hy hχ n hM

/-- **Corollary VI.10.4** (p. 358). In the situation of Theorem VI.10.3 for `G = ℤ_p`, `p` a prime
number, `Θ_x - Θ_y` is divisible by `pʰ` in `R(G) = ℤ[t]/(1 - tᵖ)`, where `h = [(n - 1)/(p - 1)]`.
-/
theorem corollary_VI_10_4 (hp : (Nat.card G).Prime) (hχ : Injective χ) (n : ℕ)
    (hM : ∀ i, i + 2 ≤ 2 * n - 2 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    (Nat.card G : CyclicRepRing (Nat.card G)) ^ ((n - 1) / (Nat.card G - 1)) ∣
      (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy) :=
  prime_pow_dvd_tangentDifference J IM hx hy hp hχ n hM

include J hy in
/-- **The Remarks after Corollary VI.10.4** (p. 358), the dimension of the fixed point set. In the
situation of Corollary VI.10.4 the difference of the dimensions of the fixed point set at `x` and at
`y` is divisible by `pʰ`. The dimension at `x` is the dimension of the space `(T_x M)^G` of the
fixed tangent vectors, see `remark_VI_10_4_chart`. -/
theorem remark_VI_10_4_dimension (hp : (Nat.card G).Prime) (hχ : Injective χ) (n : ℕ)
    (hM : ∀ i, i + 2 ≤ 2 * n - 2 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    (Nat.card G : ℤ) ^ ((n - 1) / (Nat.card G - 1)) ∣
      (finrank ℝ (TauCeti.fixedTangentSubspace IM G x) : ℤ) -
        finrank ℝ (TauCeti.fixedTangentSubspace IM G y) :=
  prime_pow_dvd_finrank_sub J IM hx hy hp hχ n hM

include J hy in
/-- **The Remarks after Corollary VI.10.4** (p. 358), odd primes. If moreover `p` is odd, then the
difference of the dimensions of the fixed point set at `x` and at `y` is divisible by `2 pʰ`. -/
theorem remark_VI_10_4_dimension_odd (hp : (Nat.card G).Prime) (hp2 : Nat.card G ≠ 2)
    (hχ : Injective χ) (n : ℕ)
    (hM : ∀ i, i + 2 ≤ 2 * n - 2 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    2 * (Nat.card G : ℤ) ^ ((n - 1) / (Nat.card G - 1)) ∣
      (finrank ℝ (TauCeti.fixedTangentSubspace IM G x) : ℤ) -
        finrank ℝ (TauCeti.fixedTangentSubspace IM G y) :=
  two_mul_prime_pow_dvd_finrank_sub J IM hx hy hp hp2 hχ n hM

/-- **Corollary VI.11.4, first half** (p. 362). Let the cyclic group `G` of odd order `p` act
smoothly on the simply connected manifold `M` with fixed points `x` and `y`, and let
`H^i(G; π_i(M)) = 0` for `1 ≤ i ≤ k - 1`. Then `Θ_x - Θ_y` is divisible by `(1 - t)^{μ(k-1)}` in
`R(G) = ℤ[t]/(1 - tᵖ)`, where `μ(k) = 2[k/4] + 2`. -/
theorem corollary_VI_11_4_first (hp : Odd (Nat.card G)) (hχ : Injective χ) (k : ℕ)
    (hM : ∀ i, i + 2 ≤ k - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    (1 - CyclicRepRing.gen (Nat.card G)) ^ (2 * ((k - 1) / 4) + 2) ∣
      (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy) :=
  one_sub_pow_dvd_of_odd J IM hx hy hp hχ k hM

/-- **Corollary VI.11.5, first half** (p. 362). In the situation of Corollary VI.11.4 with an odd
prime number `p`, `Θ_x - Θ_y` is divisible by `p^{λ(k-1)}` in `R(G) = ℤ[t]/(1 - tᵖ)`, where
`λ(k) = [k/(2p - 2)]`. -/
theorem corollary_VI_11_5_first (hp : (Nat.card G).Prime) (hp2 : Nat.card G ≠ 2)
    (hχ : Injective χ) (k : ℕ)
    (hM : ∀ i, i + 2 ≤ k - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    (Nat.card G : CyclicRepRing (Nat.card G)) ^ ((k - 1) / (2 * Nat.card G - 2)) ∣
      (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy) :=
  prime_pow_dvd_of_odd J IM hx hy hp hp2 hχ k hM

end Cyclic

omit [FiniteDimensional ℝ EG] in
include J hx in
/-- **The fixed point set near a fixed point.** For a smooth action of a compact Lie group on a
manifold without boundary there is a smooth chart at the fixed point `x` which sends the fixed
points in its domain to the vectors in `(T_x M)^G`: the dimension of the fixed point set at `x` is
the dimension of this space. -/
theorem remark_VI_10_4_chart [IM.Boundaryless] [IsTopologicalGroup G] [CompactSpace G] :
    ∃ e : OpenPartialHomeomorph M EM, x ∈ e.source ∧ e x = 0 ∧
      ContMDiffOn IM 𝓘(ℝ, EM) ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ, EM) IM ∞ e.symm e.target ∧
      ∀ z ∈ e.source, (∀ g : G, g • z = z) ↔
        e z ∈ (TauCeti.fixedTangentSubspace IM G x : Submodule ℝ EM) :=
  exists_chart_fixedPoints J IM hx

end CompactTransformationGroups

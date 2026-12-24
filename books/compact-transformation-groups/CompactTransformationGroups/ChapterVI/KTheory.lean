module

public import CompactTransformationGroups.Basic
public import TopComb.TransformationGroups.SuspensionKTheory
public import TopComb.KTheory.LensSpaceKernelCharacters

/-!
# Equivariant K-theory: Proposition VI.10.1, the kernels of p. 357 and the algebra of
Corollary VI.10.4

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Section VI.10 (pp. 353-358).

Encodings. For a compact `G`-space `X` the group `K_G(X)` is
`TopComb.EquivariantVectorBundle.KGroup 𝕜 G X`, the Grothendieck group of the isomorphism classes of
`G`-vector bundles over `X`, for `𝕜 = ℝ` (the group `KO_G(X)`) or `𝕜 = ℂ` (the group `KU_G(X)`).
The group `R(G)` is `K_G` of a point, `KGroup 𝕜 G PUnit`; the class of a representation `V` is
`(trivial 𝕜 G PUnit V).cls`. The homomorphism `ε* : R(G) → K_G(X)`, `V ↦ X × V`, is
`TopComb.EquivariantVectorBundle.pointPullback 𝕜 G X`. The suspension `SX` is `TopComb.Suspension X`
with the vertices `bot` and `top`, and `β = b₁* - b₀* : K_G(SX) → R(G)` is
`TopComb.EquivariantVectorBundle.suspensionBeta 𝕜 G X`.

The space `E^{2k+1}` of the book for `G = S¹` and for `G = ℤ_p` is the unit sphere of `ℂ^{k+1}`,
where `G` acts by the multiplication by complex numbers of absolute value one, `g z = χ(g) z`. For
`G = S¹` the homomorphism `χ : G → S¹` is an isomorphism, for `G = ℤ_p` it is injective. The
representation `χᵐ` on `ℂ` is `TopComb.KTheory.CharacterSpace χ m`.

* Proposition VI.10.1: `proposition_VI_10_1`; the remark before it: `remark_VI_10_comp`.
* The kernels of `R(G) → K_G(E^{2k+1})` (p. 357): `remark_VI_10_kernel_circle`,
  `remark_VI_10_kernel_cyclic`.
* The algebraic part of Corollary VI.10.4 and of the Remarks after it: `corollary_VI_10_4_algebra`,
  `remark_VI_10_4_algebra`.
-/

@[expose] public section

open Function Metric TopComb TopComb.EquivariantVectorBundle TopComb.KTheory
open Algebra (GrothendieckAddGroup)
open scoped Manifold ContDiff

namespace CompactTransformationGroups

section Suspension

universe u v t

variable (𝕜 : Type) [RCLike 𝕜] {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [FiniteDimensional ℝ EG] {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  [J.Boundaryless] (G : Type t) [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [LieGroup J ∞ G] [CompactSpace G] (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousSMul G X]

include J

/-- **Proposition VI.10.1** (p. 354). Let `G` be a compact Lie group and `X` a compact Hausdorff
`G`-space. For real and for complex vector bundles the sequence `K_G(SX) → R(G) → K_G(X)` of
`β = b₁* - b₀*` and `ε*` is exact. -/
theorem proposition_VI_10_1 :
    Exact (suspensionBeta.{u, v, t} 𝕜 G X) (pointPullback.{u, v, t} 𝕜 G X) :=
  have : T2Space G := J.t2Space_of_lieGroup ∞
  exact_suspensionBeta_pointPullback J

omit J [J.Boundaryless] [FiniteDimensional ℝ EG] [LieGroup J ∞ G] [CompactSpace G]
  [ChartedSpace HG G] in
/-- **The remark before Proposition VI.10.1** (p. 354). The composition of `β : K_G(SX) → R(G)` with
the homomorphism `R(G) → K_G(SX)` is zero. -/
theorem remark_VI_10_comp (a : KGroup.{0, v, 0, t} 𝕜 G PUnit) :
    suspensionBeta.{u, v, t} 𝕜 G X (pointPullback.{u, v, t} 𝕜 G (Suspension X) a) = 0 :=
  suspensionBeta_pointPullback a

end Suspension

section Kernels

variable {k : ℕ}

/-- **The kernel of `R(S¹) → K_{S¹}(E^{2k+1})`** (p. 357). Let `G` be the circle group, given as a
compact Lie group with a continuous isomorphism `χ : G → S¹`, and let `G` act on the unit sphere
`E^{2k+1}` of `ℂ^{k+1}` by `g z = χ(g) z`. As a group, `R(G)` is the ring `ℤ[t, t⁻¹]`, where `tᵐ`
corresponds to the representation `χᵐ`, and the kernel of `R(G) → K_G(E^{2k+1})` consists of the
multiples of `(1 - t)^{k+1}`. -/
theorem remark_VI_10_kernel_circle {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [FiniteDimensional ℝ EG] {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
    {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G] [CompactSpace G]
    [MulAction G (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1)]
    [ContinuousSMul G (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1)] (χ : G →ₜ* Circle)
    (hχ : Bijective χ)
    (hact : ∀ (g : G) (z : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1),
      ((g • z : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) : EuclideanSpace ℂ (Fin (k + 1))) =
        (χ g : ℂ) • (z : EuclideanSpace ℂ (Fin (k + 1)))) :
    ∃ e : LaurentPolynomial ℤ ≃+ KGroup.{0, 0, 0, 0} ℂ G PUnit,
      (∀ m : ℤ, e (LaurentPolynomial.T m) = GrothendieckAddGroup.of
        (trivial ℂ G PUnit (CharacterSpace χ m)).cls) ∧
      ∀ a, pointPullback ℂ G (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) (e a) = 0 ↔
        (1 - LaurentPolynomial.T 1) ^ (k + 1) ∣ a :=
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  ⟨circleRepEquiv χ hχ, laurentRep_T χ, fun a =>
    pointPullback_circleRepEquiv_eq_zero_iff χ (fun g z => Subtype.ext (hact g z)) J hχ a⟩

open Polynomial in
/-- **The kernel of `R(ℤ_p) → K_{ℤ_p}(E^{2k+1})`** (p. 357). Let the group `G` of order `p` act on
the unit sphere `E^{2k+1}` of `ℂ^{k+1}` by `g z = χ(g) z` for an injective homomorphism
`χ : G → S¹`. As a group, `R(G)` is the ring `ℤ[t]/(1 - tᵖ)`, where `tᵐ` corresponds to the
representation `χᵐ`, and the kernel of `R(G) → K_G(E^{2k+1})` consists of the multiples of
`(1 - t)^{k+1}`: it is the power `I^{k+1}` of the augmentation ideal `I = (1 - t)`. -/
theorem remark_VI_10_kernel_cyclic {G : Type} [Group G] [TopologicalSpace G] [Finite G] {p : ℕ}
    (hG : Nat.card G = p) [MulAction G (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1)]
    [ContinuousSMul G (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1)] (χ : G →ₜ* Circle)
    (hχ : Injective χ)
    (hact : ∀ (g : G) (z : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1),
      ((g • z : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) : EuclideanSpace ℂ (Fin (k + 1))) =
        (χ g : ℂ) • (z : EuclideanSpace ℂ (Fin (k + 1)))) :
    ∃ e : (ℤ[X] ⧸ Ideal.span {(1 - X ^ p : ℤ[X])}) ≃+ KGroup.{0, 0, 0, 0} ℂ G PUnit,
      (∀ m : ℕ, e (Ideal.Quotient.mk _ (X ^ m)) = GrothendieckAddGroup.of
        (trivial ℂ G PUnit (CharacterSpace χ m)).cls) ∧
      ∀ a, pointPullback ℂ G (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) (e a) = 0 ↔
        (1 - Ideal.Quotient.mk _ X) ^ (k + 1) ∣ a := by
  subst hG
  refine ⟨cyclicRepEquiv χ hχ, fun m => ?_, fun a =>
    pointPullback_cyclicRepEquiv_eq_zero_iff χ (fun g z => Subtype.ext (hact g z)) hχ a⟩
  rw [← laurentRep_T, ← toLaurent_X_pow]
  exact cyclicRepEquiv_mk χ hχ _

end Kernels

section Algebra

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- **The algebraic part of Corollary VI.10.4** (p. 358). Let `p` be a prime number. If an element
`φ` of `ℤ[t]/(1 - tᵖ)` is divisible by `(1 - t)ⁿ`, it is divisible by `pʰ` for
`h = [(n - 1)/(p - 1)]`. -/
theorem corollary_VI_10_4_algebra {n : ℕ} {φ : ℤ[X] ⧸ Ideal.span {(1 - X ^ p : ℤ[X])}}
    (h : (1 - Ideal.Quotient.mk _ X) ^ n ∣ φ) :
    (p : ℤ[X] ⧸ Ideal.span {(1 - X ^ p : ℤ[X])}) ^ ((n - 1) / (p - 1)) ∣ φ :=
  prime_pow_dvd_of_one_sub_pow_dvd (CyclicRepRing.gen_pow p) h

/-- **The criterion of the Remarks after Corollary VI.10.4** (p. 358). Let `p` be a prime number,
`φ` an element of `ℤ[t]/(1 - tᵖ)` which is divisible by `1 - t`, let `n ≥ 1` and
`n + i = h (p - 1) + 1`. Then `φ` is divisible by `(1 - t)ⁿ` if and only if `(1 - t)ⁱ φ` is
divisible by `pʰ`. -/
theorem remark_VI_10_4_algebra {φ : ℤ[X] ⧸ Ideal.span {(1 - X ^ p : ℤ[X])}}
    (hφ : 1 - Ideal.Quotient.mk _ X ∣ φ) {n i h : ℕ} (hn : 1 ≤ n)
    (hni : n + i = h * (p - 1) + 1) :
    (1 - Ideal.Quotient.mk _ X) ^ n ∣ φ ↔
      (p : ℤ[X] ⧸ Ideal.span {(1 - X ^ p : ℤ[X])}) ^ h ∣
        (1 - Ideal.Quotient.mk _ X) ^ i * φ :=
  CyclicRepRing.one_sub_pow_dvd_iff ((CyclicRepRing.one_sub_gen_dvd_iff φ).1 hφ) hn hni

end Algebra

end CompactTransformationGroups

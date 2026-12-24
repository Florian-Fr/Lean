module

public import TopComb.TransformationGroups.KnotManifoldKnot

/-!
# Knot manifolds: the cohomology of `M^{2n+k}(Σ)`, Section V.11

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Theorem V.11.2 (p. 288) and Theorem V.11.5 (p. 291).

Encodings. As in `theorem_V_11_1`, the submanifold `Σ ⊂ S^{k+2}` is a closed subset `A` of the unit
sphere of `ℝ^{k+3}` which is a `k`-manifold in the induced topology, with a homological orientation;
it may be wild. The space `M^{2n+k}(Σ)` is an amenable `O(n)`-space `M` over `D^{k+3}` with the
orbit structure `TopComb.knotStructure n S^{k+2} Σ`: `O(n)/O(n)` on `Σ`, `O(n)/O(n - 1)` on
`S^{k+2} - Σ` and `O(n)/O(n - 2)` in the interior. The set `W` of wild points is
`TopComb.wildPoints k A`. For `k ≥ 1` a mod 2 cohomology `k`-sphere is connected, so the
connectedness of `Σ` is not a separate hypothesis.

Cohomology is Čech cohomology. A mod 2 cohomology `m`-sphere is `TopComb.Cech.IsModCohomologySphere
2 Y m`, and an integral cohomology `m`-sphere is `TopComb.Cech.IsIntCohomologySphere Y m`.

In Theorem V.11.5 the knot `Σ` is homeomorphic to the unit circle of `ℝ²`, and "tame" is "locally
flat at every point". The space `M³(Σ)` is a compact space `N` with a map `q : N → S³` that is a
double covering branched along `Σ` (`TopComb.IsBranchedDoubleCover`): `q` is a covering with two
sheets and connected total space over `S³ - Σ`, and there is one point of `N` over each point of
`Σ`. By `theorem_V_11_5_branched_covering` there is such a space, a closed 3-manifold, and it is
unique up to homeomorphisms over `S³`.

* Theorem V.11.2: `theorem_V_11_2_mod_two`, `theorem_V_11_2_integral`.
* Theorem V.11.5: `theorem_V_11_5`.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric TopComb TauCeti

namespace CompactTransformationGroups

/-- **Theorem V.11.2** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.11.2
(p. 288)), mod 2 coefficients. Let `Σ ⊂ S^{k+2}` be a closed connected oriented `k`-manifold,
possibly wild, `k ≥ 1`, let `n ≥ 2`, and let `M = M^{2n+k}(Σ)` be the amenable `O(n)`-space over
`D^{k+3}`. Let the set `W` of wild points be different from `Σ`. If `Σ` is a mod 2 cohomology
`k`-sphere, then `M` is a mod 2 cohomology `(2n + k)`-sphere. -/
theorem theorem_V_11_2_mod_two {k : ℕ} (hk : k ≠ 0)
    (oB : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)
      (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)} (hA : IsClosed A)
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) {n : ℕ} (hn : 2 ≤ n)
    {M : Type} [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
    (s : SpaceOver (knotStructure n (range (closedBallCollar (EuclideanSpace ℝ
      (Fin (k + 2 + 1)))).bottom) ((closedBallCollar _).bottom '' A)) M)
    (hs : (closedBallCollar _).IsAmenable hA oB oA hn s) (hw : wildPoints k A ≠ A)
    (hAs : Cech.IsModCohomologySphere 2 A k) : Cech.IsModCohomologySphere 2 M (2 * n + k) :=
  isModCohomologySphere_knotSpace oB hA oA hn s hs hw hk hAs

/-- **Theorem V.11.2** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.11.2
(p. 288)), integral coefficients. In the situation of `theorem_V_11_2_mod_two` let `n` be even. If
`Σ` is an integral cohomology `k`-sphere, then `M^{2n+k}(Σ)` is an integral cohomology
`(2n + k)`-sphere. -/
theorem theorem_V_11_2_integral {k : ℕ} (hk : k ≠ 0)
    (oB : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)
      (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)} (hA : IsClosed A)
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) {n : ℕ} (hn : 2 ≤ n)
    (he : Even n)
    {M : Type} [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
    (s : SpaceOver (knotStructure n (range (closedBallCollar (EuclideanSpace ℝ
      (Fin (k + 2 + 1)))).bottom) ((closedBallCollar _).bottom '' A)) M)
    (hs : (closedBallCollar _).IsAmenable hA oB oA hn s) (hw : wildPoints k A ≠ A)
    (hAs : Cech.IsIntCohomologySphere A k) : Cech.IsIntCohomologySphere M (2 * n + k) :=
  isIntCohomologySphere_knotSpace oB hA oA hn s hs hw hk he hAs

/-- **The space `M³(Σ)` of Theorem V.11.5** (Bredon, *Introduction to Compact Transformation
Groups*, p. 291): for a tame knot `Σ ⊂ S³` there is a double covering of `S³` branched along `Σ`
which is a closed 3-manifold, and any two compact double coverings of `S³` branched along `Σ` are
homeomorphic over `S³`. -/
theorem theorem_V_11_5_branched_covering
    (oB : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (1 + 2 + 1))) 1)
      (EuclideanSpace ℝ (Fin (1 + 2))) (1 + 2))
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin (1 + 2 + 1))) 1)} (hA : IsClosed A)
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin 1)) 1)
    (eA : A ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)
    (hflat : ∀ a ∈ A, IsLocallyFlatAt 1 A a) :
    (∃ (N : Type) (_ : TopologicalSpace N)
      (q : N → sphere (0 : EuclideanSpace ℝ (Fin (1 + 2 + 1))) 1),
      CompactSpace N ∧ T2Space N ∧ Cech.IsLocallyEuclidean 3 N ∧ IsBranchedDoubleCover q A) ∧
    ∀ {N N' : Type} [TopologicalSpace N] [TopologicalSpace N'] [CompactSpace N] [CompactSpace N']
      {q : N → sphere (0 : EuclideanSpace ℝ (Fin (1 + 2 + 1))) 1}
      {q' : N' → sphere (0 : EuclideanSpace ℝ (Fin (1 + 2 + 1))) 1},
      IsBranchedDoubleCover q A → IsBranchedDoubleCover q' A →
        ∃ F : N ≃ₜ N', ∀ x, q' (F x) = q x :=
  ⟨exists_isBranchedDoubleCover oB hA oA hflat eA, fun hq hq' =>
    homeomorph_of_isBranchedDoubleCover oB hA oA eA hq hq'⟩

/-- **Theorem V.11.5** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.11.5
(p. 291)). Let `Σ ⊂ S³` be a tame knot, let `n ≥ 2` be odd, let `M = M^{2n+1}(Σ)` be the amenable
`O(n)`-space over `D⁴`, and let `N = M³(Σ)` be the double covering of `S³` branched along `Σ`. Then
`Hⁱ(M; ℤ) = 0` for `i ≠ 0, n + 1, 2n + 1`, and `Hⁿ⁺¹(M; ℤ) ≅ H²(N; ℤ)`. Moreover
`H²ⁿ⁺¹(M; ℤ) ≅ ℤ`. -/
theorem theorem_V_11_5
    (oB : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (1 + 2 + 1))) 1)
      (EuclideanSpace ℝ (Fin (1 + 2))) (1 + 2))
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin (1 + 2 + 1))) 1)} (hA : IsClosed A)
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin 1)) 1)
    (eA : A ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)
    (hflat : ∀ a ∈ A, IsLocallyFlatAt 1 A a) {n : ℕ} (hn : 2 ≤ n) (ho : Odd n)
    {M : Type} [TopologicalSpace M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
    (s : SpaceOver (knotStructure n (range (closedBallCollar (EuclideanSpace ℝ
      (Fin (1 + 2 + 1)))).bottom) ((closedBallCollar _).bottom '' A)) M)
    (hs : (closedBallCollar _).IsAmenable hA oB oA hn s)
    {N : Type} [TopologicalSpace N] [CompactSpace N]
    {q : N → sphere (0 : EuclideanSpace ℝ (Fin (1 + 2 + 1))) 1} (hq : IsBranchedDoubleCover q A) :
    (∀ i, i ≠ 0 → i ≠ n + 1 → i ≠ 2 * n + 1 →
      Subsingleton (Cech.cohomology PUnit.{1} M ∅ Cech.intCoeff.{0} i)) ∧
    Nonempty (Cech.cohomology PUnit.{1} M ∅ Cech.intCoeff.{0} (n + 1) ≃ₗ[ℤ]
      Cech.cohomology PUnit.{1} N ∅ Cech.intCoeff.{0} 2) ∧
    Nonempty (Cech.cohomology PUnit.{1} M ∅ Cech.intCoeff.{0} (2 * n + 1) ≃ₗ[ℤ] ℤ) :=
  cohomology_knotSpace_of_odd oB hA oA hn hflat eA s hs ho hq

end CompactTransformationGroups

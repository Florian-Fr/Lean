module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.SpecialExceptionalAbsent
public import TopComb.TransformationGroups.ReflectionFixed

/-!
# Theorems IV.2.6 and IV.3.12

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): Theorem IV.2.6 (p. 179) and Theorem IV.3.12 (p. 185).

Encodings. `M` is a topological `n`-manifold: a Hausdorff, second countable space with charts to
`ℝⁿ` (`ChartedSpace (EuclideanSpace ℝ (Fin n)) M`). Cohomology is Čech cohomology. An integral
cohomology `n`-sphere is `TopComb.Cech.IsIntCohomologySphere M n` (`Ȟⁱ(M; ℤ) ≅ ℤ` for `i = 0, n`
and `0` otherwise, `ℤ²` in degree `0` if `n = 0`); "acyclic over the integers" is
`TopComb.Cech.IsAcyclic` (nonempty, and `M → pt` induces isomorphisms in integral Čech
cohomology). `M* = M/G` is `MulAction.orbitRel.Quotient G M`, and a global cross section in `M`
is a map `s : M* → M` with `π ∘ s = 1` for the orbit map `π`.

In Theorem IV.2.6, `G ≈ ℤ₂` is a group of order `2` acting continuously and locally smoothly
(`TopComb.IsLocallySmooth`), and "`Σ^G` of dimension `n − 1`" is: `Σ^G` is nonempty and locally
Euclidean of dimension `n − 1` (`TopComb.Cech.IsLocallyEuclidean (n - 1)`); it is stated for
`n > 0`. In Theorem IV.3.12, `G` is a compact Lie group (a compact group with a smooth structure
`LieGroup I ∞ G` modelled on a finite-dimensional real space `E`) acting locally smoothly with
`M/G` connected (the standing assumption of Section IV.3). The hypothesis `H₁(M; ℤ₂) = 0` is
stated in the form the proof uses, `Ȟⁿ⁻¹(M⁺, ∞; ℤ₂) = 0`: `Subsingleton` of the Čech cohomology
`TopComb.Cech.cohomology PUnit.{1} (OnePoint M) {∞} (TopComb.Smith.fieldCoeff (ZMod 2)) (n - 1)`
of the one-point compactification relative to the point at infinity. A special exceptional orbit
(p. 185) is `TopComb.IsSpecialExceptionalOrbit`, `E` is the set of points on exceptional orbits,
its dimension is the covering dimension `coveringDim`, and `dim E ≤ n − 2` is stated as
`dim E + 2 ≤ n`.
-/

@[expose] public section

open Set MulAction TopComb

open scoped ContDiff

namespace CompactTransformationGroups

universe u

/-- **Theorem IV.2.6** (p. 179). Let `G ≈ ℤ₂` act locally smoothly on a compact integral
cohomology `n`-sphere `Σ` (an `n`-manifold) with `Σ^G` of dimension `n − 1`. Then `Σ^G` is an
integral cohomology `(n − 1)`-sphere, and `Σ*` is acyclic over the integers and has a global
cross section in `Σ`. Stated for `n > 0`. -/
theorem theorem_IV_2_6 {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] {G : Type*} [Group G] [TopologicalSpace G] [MulAction G M]
    [ContinuousSMul G M] (hG : Nat.card G = 2) (hn : 0 < n) (hM : IsLocallySmooth G M)
    (hS : Cech.IsIntCohomologySphere M n)
    (hF : Cech.IsLocallyEuclidean (n - 1) (fixedPoints G M)) (hFne : (fixedPoints G M).Nonempty) :
    Cech.IsIntCohomologySphere (fixedPoints G M) (n - 1) ∧
      Cech.IsAcyclic (orbitRel.Quotient G M) ∧
      ∃ s : orbitRel.Quotient G M → M, Continuous s ∧
        ∀ q, Quotient.mk (orbitRel G M) (s q) = q := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hF ⊢
  exact isIntCohomologySphere_fixedPoints_of_card_eq_two hG hM
    Cech.isLocallyEuclidean_of_chartedSpace hS hF hFne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

include I in
/-- **Theorem IV.3.12** (p. 185). Let the compact Lie group `G` act locally smoothly on the
`n`-manifold `M` with `M/G` connected. If `H₁(M; ℤ₂) = 0` (stated as `Ȟⁿ⁻¹(M⁺, ∞; ℤ₂) = 0`) and
if a principal orbit is connected (and hence all orbits are connected), then there are no special
exceptional orbits (i.e., `dim E ≤ n − 2`). -/
theorem theorem_IV_3_12 {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)]
    (hH1 : Subsingleton (Cech.cohomology PUnit.{1} (OnePoint M) {OnePoint.infty}
      (Smith.fieldCoeff.{0, u} (ZMod 2)) (n - 1)))
    (hconn : ∃ y : M, IsPrincipalOrbit G y ∧ IsConnected (orbit G y)) :
    (∀ x : M, IsConnected (orbit G x)) ∧
      (∀ x : M, ¬IsSpecialExceptionalOrbit G x) ∧
      coveringDim {x : M | IsExceptionalOrbit G x} + 2 ≤ n := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have hMe : Cech.IsLocallyEuclidean n M := Cech.isLocallyEuclidean_of_chartedSpace
  have : Nonempty M := let ⟨q⟩ := (inferInstance : Nonempty (orbitRel.Quotient G M)); ⟨q.out⟩
  obtain ⟨y₀, hy₀, hc₀⟩ := hconn
  have horb : ∀ x : M, IsConnected (orbit G x) := fun x =>
    ⟨⟨x, mem_orbit_self x⟩, isPreconnected_orbit_of_isPrincipalOrbit hy₀ hc₀.isPreconnected x⟩
  have hconn' : ∃ y : M, IsPrincipalOrbit G y ∧ IsPreconnected (orbit G y) :=
    ⟨y₀, hy₀, hc₀.isPreconnected⟩
  obtain ⟨K, hK, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hM
  have hE : {x : M | IsExceptionalOrbit G x} = exceptionalSet G K :=
    (ext fun x => mem_exceptionalSet_iff hG hM hK x).symm
  refine ⟨horb, not_isSpecialExceptionalOrbit I hM hMe hH1 hconn', ?_⟩
  rw [hE]
  exact coveringDim_exceptionalSet_add_two_le I hM hMe hH1 hconn' hK

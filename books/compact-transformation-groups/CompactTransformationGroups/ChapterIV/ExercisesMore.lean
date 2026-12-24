module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.ExercisesIVConnectedFixedSets
public import TopComb.TransformationGroups.ExercisesIVDimensionBound
public import TopComb.TransformationGroups.ExercisesIVEvenSpheresFixed
public import TopComb.TransformationGroups.ExercisesIVRotationProjectivePlanes
public import TopComb.TransformationGroups.OrientableOrbitsExceptional
public import TopComb.TransformationGroups.OrientableOrbitsSingular

/-!
# Chapter IV: further exercises

Bredon, *Introduction to Compact Transformation Groups*, pp. 222–223.

* Exercise IV.2: `exercise_IV_2` for `Sⁿ⁻¹` and `exercise_IV_2_euclideanSpace` for `ℝⁿ`.
* Exercise IV.8: `exercise_IV_8`.
* Exercise IV.12: `exercise_IV_12`, and `exercise_IV_12_singular` with singular homology.
* Exercise IV.13: `exercise_IV_13` for `Sⁿ` and `exercise_IV_13_euclideanSpace` for `ℝⁿ`.

Encodings. As in `ChapterIV/PrincipalOrbits.lean`: a compact Lie group `G` (a compact group with a
smooth structure `LieGroup I ∞ G` modelled on a finite-dimensional real space) acts continuously and
locally smoothly (`TopComb.IsLocallySmooth`) on a topological `n`-manifold `M`, with connected
orbit space `M/G`, as throughout Section IV.3; `K` is a principal isotropy group.

In Exercise IV.2 the action is assumed to be effective (`FaithfulSMul`), as otherwise a factor of
`G` which acts trivially makes `dim G` arbitrarily large; `rank` is `TopComb.lieRank`, the largest
dimension of a torus. In addition to the bound, `r ≤ n` is stated, so that `n - r` is the difference
of integers. `dim G` is the dimension of the model space of `G`.

In Exercise IV.8, `SO(3)` is `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, and `S⁴` is a space `S` with
a homeomorphism to the unit sphere of `ℝ⁵`. "Principal orbits of dimension 3" is covering dimension
`3` of `SO(3)/H`, `H` a principal isotropy group; singular orbits are those of smaller dimension
than the principal ones (`TopComb.IsSingularOrbit`), and there are precisely two of them as points
of the orbit space. The projective plane is `TauCeti.RealProjectiveSpace 2`.

In Exercise IV.12 the hypothesis `H₁(M; ℤ₂) = 0` is stated in two forms, as in
`ChapterIV/OrientableOrbits.lean`: as `Ȟ¹(M; ℤ₂) = 0` in Čech cohomology, and in singular homology.
"The principal orbit is `S²ᵏ`" is a homeomorphism of `G/K` with the unit sphere of `ℝ²ᵏ⁺¹`, and `k`
is assumed to be at least `1`: for `k = 0` the reflection `x ↦ -x` of `ℝ³` has the principal orbit
`S⁰` and the fixed set `{0}` of dimension `0 ≠ n - 1`. A stationary point is a point of
`fixedPoints G M`.

In Exercise IV.13, `Sⁿ` is the unit sphere of `ℝⁿ⁺¹ = EuclideanSpace ℝ (Fin (n + 1))`; "`T` is a
maximal torus of `H`" is `TopComb.IsMaximalTorusOf H T`, and `Q^T`, for the orbit `Q = G(x)`, is
`orbit G x ∩ fixedPoints T M`. "Connected" is `IsConnected`: nonempty and preconnected. The orbit
space is connected except for `S⁰`; no hypothesis on it is needed.
-/

@[expose] public section

open Set MulAction Module TopComb CategoryTheory CategoryTheory.Limits

open scoped ContDiff

namespace CompactTransformationGroups

section DimensionBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H' : Type*} [TopologicalSpace H'] (I : ModelWithCorners ℝ E H')
  {G : Type*} [TopologicalSpace G] [ChartedSpace H' G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {n : ℕ}

include I

/-- **Exercise IV.2, spheres** (p. 222). Suppose that the compact Lie group `G` acts (effectively
and) locally smoothly on `Sⁿ⁻¹` with principal isotropy group `H`. Let `r = rank G - rank H`. Then
`dim G ≤ (n - r) (n - r + 1) / 2`. -/
theorem exercise_IV_2 [MulAction G (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)]
    [ContinuousSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)]
    [FaithfulSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)]
    (hM : IsLocallySmooth G (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) H) {r : ℕ}
    (hr : r = lieRank (⊤ : Subgroup G) - lieRank H) :
    r ≤ n ∧ finrank ℝ E ≤ (n - r) * (n - r + 1) / 2 := by
  subst hr
  have h := lieRank_le_and_coveringDim_le_sphere (isFiniteDimRealLieGroup_of_lieGroup I G) hM hH
  rw [coveringDim_eq_finrank_of_lieGroup I] at h
  exact_mod_cast h

/-- **Exercise IV.2, Euclidean spaces** (p. 222). Suppose that the compact Lie group `G` acts
(effectively and) locally smoothly on `ℝⁿ` with principal isotropy group `H`. Let
`r = rank G - rank H`. Then `dim G ≤ (n - r) (n - r + 1) / 2`. -/
theorem exercise_IV_2_euclideanSpace [MulAction G (EuclideanSpace ℝ (Fin n))]
    [ContinuousSMul G (EuclideanSpace ℝ (Fin n))] [FaithfulSMul G (EuclideanSpace ℝ (Fin n))]
    (hM : IsLocallySmooth G (EuclideanSpace ℝ (Fin n))) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G (EuclideanSpace ℝ (Fin n)) H) {r : ℕ}
    (hr : r = lieRank (⊤ : Subgroup G) - lieRank H) :
    r ≤ n ∧ finrank ℝ E ≤ (n - r) * (n - r + 1) / 2 := by
  subst hr
  have h := lieRank_le_and_coveringDim_le_euclideanSpace (isFiniteDimRealLieGroup_of_lieGroup I G)
    hM hH
  rw [coveringDim_eq_finrank_of_lieGroup I] at h
  exact_mod_cast h

end DimensionBound

/-- **Exercise IV.8** (p. 222). Let `SO(3)` act locally smoothly on `S⁴` with principal orbits of
dimension 3. Then the principal isotropy group is `ℤ₂ ⊕ ℤ₂`, and there are precisely two singular
orbits, both projective planes. -/
theorem exercise_IV_8 {S : Type} [TopologicalSpace S]
    (e : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
    [MulAction (Matrix.specialOrthogonalGroup (Fin 3) ℝ) S]
    [ContinuousSMul (Matrix.specialOrthogonalGroup (Fin 3) ℝ) S]
    (hS : IsLocallySmooth (Matrix.specialOrthogonalGroup (Fin 3) ℝ) S)
    {H : Subgroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ)}
    (hH : IsPrincipalIsotropy (Matrix.specialOrthogonalGroup (Fin 3) ℝ) S H)
    (hd : coveringDim (Matrix.specialOrthogonalGroup (Fin 3) ℝ ⧸ H) = 3) :
    Nonempty (H ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
      {q : orbitRel.Quotient (Matrix.specialOrthogonalGroup (Fin 3) ℝ) S |
        ∃ x, Quotient.mk _ x = q ∧
          IsSingularOrbit (Matrix.specialOrthogonalGroup (Fin 3) ℝ) x}.ncard = 2 ∧
      ∀ x : S, IsSingularOrbit (Matrix.specialOrthogonalGroup (Fin 3) ℝ) x →
        Nonempty (orbit (Matrix.specialOrthogonalGroup (Fin 3) ℝ) x ≃ₜ
          TauCeti.RealProjectiveSpace 2) :=
  nonempty_mulEquiv_and_singular_of_homeomorph_sphere e hS hH hd

section EvenSpheres

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]

include I

/-- **Exercise IV.12** (p. 223). Let `G`, compact Lie, act locally smoothly on `Mⁿ`, where
`Ȟ¹(Mⁿ; ℤ₂) = 0`, with principal orbit `S²ᵏ`, `k ≥ 1`. Then any nonprincipal orbit is a stationary
point and each component of `M^G` has dimension `n - 2k - 1`. -/
theorem exercise_IV_12 (hM : IsLocallySmooth G M) [ConnectedSpace (orbitRel.Quotient G M)]
    (hH1 : Subsingleton (Cech.cohomology PUnit.{1} M ∅ (Smith.fieldCoeff.{0, 0} (ZMod 2)) 1))
    {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {k : ℕ} (hk : 1 ≤ k)
    (e : G ⧸ K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1) :
    (∀ x : M, ¬IsPrincipalOrbit G x → x ∈ fixedPoints G M) ∧
      ∀ x : fixedPoints G M, 2 * k + 1 ≤ n ∧
        Cech.IsLocallyEuclidean (n - (2 * k + 1)) (connectedComponent x) ∧
          coveringDim (connectedComponent x) = (n - (2 * k + 1) : ℕ) := by
  have hMn : Cech.IsLocallyEuclidean n M := Cech.isLocallyEuclidean_of_chartedSpace
  have hT := trivialDoubleCoversOn_univ_of_isLocallySmooth I hM hH1
  obtain ⟨z, rfl⟩ := hK.1
  have e' := (quotientStabilizerHomeomorphOrbit z).symm.trans e
  refine ⟨fun x hx => forall_smul_eq_of_not_isPrincipalOrbit I hM hMn hT hK hk e' hx, fun x => ?_⟩
  obtain ⟨r, hr, -, h1, h2⟩ :=
    exists_eq_add_connectedComponent_fixedPoints I hM hMn hT hK hk e' x
  obtain rfl : n - (2 * k + 1) = r := by omega
  exact ⟨by omega, h1, h2⟩

/-- **Exercise IV.12, singular form** (p. 223). Let `G`, compact Lie, act locally smoothly on `Mⁿ`,
where `H₁(Mⁿ; ℤ₂) = 0`, with principal orbit `S²ᵏ`, `k ≥ 1`. Then any nonprincipal orbit is a
stationary point and each component of `M^G` has dimension `n - 2k - 1`. -/
theorem exercise_IV_12_singular (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)]
    (hH1 : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)))
    {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {k : ℕ} (hk : 1 ≤ k)
    (e : G ⧸ K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1) :
    (∀ x : M, ¬IsPrincipalOrbit G x → x ∈ fixedPoints G M) ∧
      ∀ x : fixedPoints G M, 2 * k + 1 ≤ n ∧
        Cech.IsLocallyEuclidean (n - (2 * k + 1)) (connectedComponent x) ∧
          coveringDim (connectedComponent x) = (n - (2 * k + 1) : ℕ) :=
  exercise_IV_12 I hM ((Cech.subsingleton_cohomology_one_iff_isZero_singularHomology
    (Cech.isLocallyEuclidean_of_chartedSpace (n := n))).2 hH1) hK hk e

end EvenSpheres

section ConnectedFixedSets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H' : Type*} [TopologicalSpace H'] (I : ModelWithCorners ℝ E H')
  {G : Type*} [TopologicalSpace G] [ChartedSpace H' G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {n : ℕ}

include I

/-- **Exercise IV.13, spheres** (p. 223). Let `G`, compact Lie, act locally smoothly on `Sⁿ` and let
`H` be a principal isotropy group. Let `T` be a maximal torus of `H` and suppose that `(G/H)^T` is
connected. Then for any orbit `Q`, `Q^T` is also connected. -/
theorem exercise_IV_13 [MulAction G (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    [ContinuousSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    (hM : IsLocallySmooth G (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    {H T : Subgroup G}
    (hH : IsPrincipalIsotropy G (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) H)
    (hT : IsMaximalTorusOf H T) (hconn : IsConnected (fixedPoints T (G ⧸ H)))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    IsConnected (orbit G x ∩
      fixedPoints T (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
  isConnected_orbit_inter_fixedPoints_sphere (isFiniteDimRealLieGroup_of_lieGroup I G) hM hH hT
    hconn x

/-- **Exercise IV.13, Euclidean spaces** (p. 223). Let `G`, compact Lie, act locally smoothly on
`ℝⁿ` and let `H` be a principal isotropy group. Let `T` be a maximal torus of `H` and suppose that
`(G/H)^T` is connected. Then for any orbit `Q`, `Q^T` is also connected. -/
theorem exercise_IV_13_euclideanSpace [MulAction G (EuclideanSpace ℝ (Fin n))]
    [ContinuousSMul G (EuclideanSpace ℝ (Fin n))]
    (hM : IsLocallySmooth G (EuclideanSpace ℝ (Fin n))) {H T : Subgroup G}
    (hH : IsPrincipalIsotropy G (EuclideanSpace ℝ (Fin n)) H) (hT : IsMaximalTorusOf H T)
    (hconn : IsConnected (fixedPoints T (G ⧸ H))) (x : EuclideanSpace ℝ (Fin n)) :
    IsConnected (orbit G x ∩ fixedPoints T (EuclideanSpace ℝ (Fin n))) :=
  isConnected_orbit_inter_fixedPoints_euclideanSpace (isFiniteDimRealLieGroup_of_lieGroup I G) hM hH
    hT hconn x

end ConnectedFixedSets

end CompactTransformationGroups

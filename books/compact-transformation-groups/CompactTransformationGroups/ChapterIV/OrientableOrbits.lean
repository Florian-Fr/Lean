module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.OrientableOrbitsExceptional
public import TopComb.TransformationGroups.OrientableOrbitsSingular

/-!
# Orientability of the orbits: Theorem IV.4.4, Corollary IV.4.5, Exercise IV.10

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): Theorem IV.4.4 (p. 188), Corollary IV.4.5 (p. 188) and Exercise IV.10 (p. 223).

Encodings. As in `ChapterIV/ManifoldPart.lean`: a compact Lie group `G` acts continuously and
locally smoothly on a topological `n`-manifold `M`, with connected orbit space `M* = M/G`; `K` is a
principal isotropy group, `d = dim G/K` is the dimension of the principal orbits, and `C* ⊆ M*` is
the set of Theorem IV.4.3, the union of the components of dimension at most `n - d - 3` of the sets
`M*_(L)`.

The hypothesis `H₁(M; ℤ₂) = 0` and the conclusion `H₁(M* - C*; ℤ₂) = 0` are stated in two forms:
as `Ȟ¹ = 0` in Čech cohomology, and (the theorems with the suffix `_singular`, for `M` in the lowest
universe) as printed, in singular homology.

Orientability of an `m`-manifold is `TopComb.Cech.IsOrientable ℤ m`. The space `M* - C*` is a
manifold with boundary of dimension `n - d = k + 1`; it is orientable when its interior is, the
complement of `TopComb.manifoldBoundary`. For `n = d` it is discrete by Theorem IV.4.3.
-/

@[expose] public section

open Set MulAction TopComb Topology CategoryTheory CategoryTheory.Limits

open scoped ContDiff

namespace CompactTransformationGroups

universe u

section Cech

private theorem setOf_eq_lowDimComponents {G M : Type*} [TopologicalSpace G] [Group G]
    [TopologicalSpace M] [MulAction G M] (n d : ℕ) :
    {q : orbitRel.Quotient G M | ∃ L : Subgroup G, q ∈ quotientPointsOfType G L ∧
      coveringDim (connectedComponentIn (quotientPointsOfType G L) q) + d + 3 ≤ n} =
      lowDimComponents G M (d + 3) n := by
  ext q
  simp only [lowDimComponents, mem_ofPred_eq, Nat.cast_add, add_assoc]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]

omit [T2Space M] [SecondCountableTopology M] in
private theorem isLocallyEuclidean_of_chartedSpace' : Cech.IsLocallyEuclidean n M :=
  Cech.isLocallyEuclidean_iff.2 fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x

include I

/-- **Theorem IV.4.4** (p. 188). If `Ȟ¹(M; ℤ₂) = 0` and if all orbits are connected, then (with the
notation of Theorem IV.4.3) `Ȟ¹(M* - C*; ℤ₂) = 0` and `M* - C*` is orientable. -/
theorem theorem_IV_4_4 (hM : IsLocallySmooth G M) [ConnectedSpace (orbitRel.Quotient G M)]
    {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d)
    (horb : ∀ x : M, IsConnected (orbit G x))
    (hH1 : Subsingleton (Cech.cohomology PUnit.{1} M ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) 1)) :
    let C : Set (orbitRel.Quotient G M) := {q | ∃ L : Subgroup G,
      q ∈ quotientPointsOfType G L ∧
        coveringDim (connectedComponentIn (quotientPointsOfType G L) q) + d + 3 ≤ n}
    Subsingleton (Cech.cohomology PUnit.{1} (Cᶜ : Set _) ∅
        (Smith.fieldCoeff.{0, u} (ZMod 2)) 1) ∧
      ∀ k : ℕ, n = d + k + 1 → IsManifoldWithBoundaryOfDim (Cᶜ : Set _) k ∧
        Cech.IsOrientable ℤ (k + 1) ((manifoldBoundary (Cᶜ : Set _) k)ᶜ : Set _) := by
  intro C
  have hC : C = lowDimComponents G M (d + 3) n := setOf_eq_lowDimComponents n d
  rw [hC]
  have hMn := isLocallyEuclidean_of_chartedSpace' (n := n) (M := M)
  have : Nonempty M := let ⟨x, _⟩ := hK.1; ⟨x⟩
  have horb' := fun x => (horb x).isPreconnected
  exact ⟨subsingleton_cohomology_compl_lowDimComponents I hM hMn hK hd horb' hH1, fun k hk =>
    ⟨isManifoldWithBoundaryOfDim_compl_lowDimComponents_of_eq I hM hMn hK hd hk,
      isOrientable_interior_compl_lowDimComponents I hM hMn hK hd horb'
        (trivialDoubleCoversOn_univ_of_isLocallySmooth I hM hH1) hk⟩⟩

include n

/-- **Corollary IV.4.5** (p. 188). If `Ȟ¹(M; ℤ₂) = 0` and if all orbits are connected, then every
orbit of (maximal) dimension `d` is orientable. -/
theorem corollary_IV_4_5 (hM : IsLocallySmooth G M) [ConnectedSpace (orbitRel.Quotient G M)]
    {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d)
    (horb : ∀ x : M, IsConnected (orbit G x))
    (hH1 : Subsingleton (Cech.cohomology PUnit.{1} M ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) 1))
    (x : M) (hx : coveringDim (orbit G x) = d) :
    Cech.IsLocallyEuclidean d (orbit G x) ∧ Cech.IsOrientable ℤ d (orbit G x) :=
  isOrientable_orbit_of_coveringDim_eq I hM (isLocallyEuclidean_of_chartedSpace' (n := n))
    (fun x => (horb x).isPreconnected) (trivialDoubleCoversOn_univ_of_isLocallySmooth I hM hH1)
    hK hd hx

/-- **Exercise IV.10** (p. 223). If `G` is a compact, connected Lie group acting locally smoothly on
the `n`-manifold `M` and if `Ȟ¹(M; ℤ₂) = 0`, then `n - dim E` is even, where `E`, assumed to be
nonempty, is the set of points on exceptional orbits. -/
theorem exercise_IV_10 [ConnectedSpace G] (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)]
    (hH1 : Subsingleton (Cech.cohomology PUnit.{1} M ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) 1))
    (hE : {x : M | IsExceptionalOrbit G x}.Nonempty) :
    ∃ e : ℕ, coveringDim {x : M | IsExceptionalOrbit G x} = e ∧ e ≤ n ∧ Even (n - e) :=
  exists_coveringDim_isExceptionalOrbit_eq I hM (isLocallyEuclidean_of_chartedSpace' (n := n))
    (fun _ => isPreconnected_range (continuous_id.smul continuous_const))
    (trivialDoubleCoversOn_univ_of_isLocallySmooth I hM hH1) hE

end Cech

section Singular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]

include I

/-- **Theorem IV.4.4, singular form** (p. 188). If `H₁(M; ℤ₂) = 0` and if all orbits are connected,
then (with the notation of Theorem IV.4.3) `H₁(M* - C*; ℤ₂) = 0` and `M* - C*` is orientable. -/
theorem theorem_IV_4_4_singular (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)] {K : Subgroup G} (hK : IsPrincipalIsotropy G M K)
    {d : ℕ} (hd : coveringDim (G ⧸ K) = d) (horb : ∀ x : M, IsConnected (orbit G x))
    (hH1 : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M))) :
    let C : Set (orbitRel.Quotient G M) := {q | ∃ L : Subgroup G,
      q ∈ quotientPointsOfType G L ∧
        coveringDim (connectedComponentIn (quotientPointsOfType G L) q) + d + 3 ≤ n}
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (Cᶜ : Set _))) ∧
      ∀ k : ℕ, n = d + k + 1 → IsManifoldWithBoundaryOfDim (Cᶜ : Set _) k ∧
        Cech.IsOrientable ℤ (k + 1) ((manifoldBoundary (Cᶜ : Set _) k)ᶜ : Set _) := by
  intro C
  have hMn := isLocallyEuclidean_of_chartedSpace' (n := n) (M := M)
  refine ⟨?_, (theorem_IV_4_4 I hM hK hd horb
    ((Cech.subsingleton_cohomology_one_iff_isZero_singularHomology hMn).2 hH1)).2⟩
  have hC : C = lowDimComponents G M (d + 3) n := setOf_eq_lowDimComponents n d
  rw [hC]
  exact isZero_singularHomology_one_compl_lowDimComponents I hM hMn hK hd
    (fun x => (horb x).isPreconnected) hH1

include n

/-- **Corollary IV.4.5, singular form** (p. 188). If `H₁(M; ℤ₂) = 0` and if all orbits are
connected, then every orbit of (maximal) dimension `d` is orientable. -/
theorem corollary_IV_4_5_singular (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)] {K : Subgroup G} (hK : IsPrincipalIsotropy G M K)
    {d : ℕ} (hd : coveringDim (G ⧸ K) = d) (horb : ∀ x : M, IsConnected (orbit G x))
    (hH1 : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)))
    (x : M) (hx : coveringDim (orbit G x) = d) :
    Cech.IsLocallyEuclidean d (orbit G x) ∧ Cech.IsOrientable ℤ d (orbit G x) :=
  corollary_IV_4_5 I (n := n) hM hK hd horb
    ((Cech.subsingleton_cohomology_one_iff_isZero_singularHomology
      (isLocallyEuclidean_of_chartedSpace' (n := n))).2 hH1) x hx

/-- **Exercise IV.10, singular form** (p. 223). If `G` is a compact, connected Lie group acting
locally smoothly on the `n`-manifold `M` and if `H₁(M; ℤ₂) = 0`, then `n - dim E` is even, where
`E`, assumed to be nonempty, is the set of points on exceptional orbits. -/
theorem exercise_IV_10_singular [ConnectedSpace G] (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)]
    (hH1 : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)))
    (hE : {x : M | IsExceptionalOrbit G x}.Nonempty) :
    ∃ e : ℕ, coveringDim {x : M | IsExceptionalOrbit G x} = e ∧ e ≤ n ∧ Even (n - e) :=
  exercise_IV_10 I hM ((Cech.subsingleton_cohomology_one_iff_isZero_singularHomology
    (isLocallyEuclidean_of_chartedSpace' (n := n))).2 hH1) hE

end Singular

end CompactTransformationGroups

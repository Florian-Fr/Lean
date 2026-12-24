module

public import TopComb.CompactLie.LieBridge
public import TopComb.Cech.ManifoldSingularAcyclic
public import TopComb.Cech.TorsorMonodromy
public import TopComb.TransformationGroups.SpecialExceptionalTorsion
public import TopComb.TransformationGroups.SurfaceOrbitSpaceDisk
public import TopComb.TransformationGroups.SurfaceOrbitSpaceEuclidean
public import TopComb.TransformationGroups.SurfaceOrbitSpaceHomology
public import TopComb.TransformationGroups.SurfaceOrbitSpaceThree

/-!
# Orbit spaces in low codimension: IV.4.6, IV.4.7, IV.8.5, IV.8.6 and IV.8.7

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): Theorem IV.4.6 (p. 189), Corollary IV.4.7 (p. 190), Theorem IV.8.5 (p. 208),
Theorem IV.8.6 (p. 211) and Theorem IV.8.7 (p. 212) with the remark in its statement.

Encodings. As in `ChapterIV/OrientableOrbits.lean`: a compact Lie group `G` acts continuously and
locally smoothly on a topological `n`-manifold `M`, with connected orbit space `M* = M/G`; `K` is a
principal isotropy group and `d = dim G/K` is the dimension of the principal orbits. An
`(n - d)`-manifold with boundary is `TopComb.IsManifoldWithBoundaryOfDim _ k` for `n - d = k + 1`,
and a discrete space for `n = d`; it is orientable when its interior is. The hypothesis and the
conclusion on `H₁(·; ℤ₂)` are stated as `Ȟ¹ = 0` in Čech cohomology and, in the theorems with the
suffix `_singular`, for `M` in the lowest universe, as printed. In the same way `H₁(M; ℤ) = 0` is
printed in Theorem IV.8.6 and is stated as `Ȟ¹(M; ℤ_p) = 0` for all prime numbers `p` in the Čech
form; the 2-disk is the closed unit disk of `ℂ`. In Theorem IV.8.5, `M` is acyclic over the integers
in Čech cohomology (`TopComb.Cech.IsAcyclic`) or in singular cohomology
(`TopComb.Cech.IsSingularAcyclic`), and an orthogonal action is the action `orthogonalOp ρ` of a
continuous homomorphism `ρ : G →* O(n)`. Theorem IV.8.7 is on singular homology with integer
coefficients. Its part (i) is stated for all codimensions of the principal orbits and without the
printed hypotheses that `M` is compact and orientable, which that part does not need. Part (ii) is
stated without orientability, which its proof does not use; the number `kᵢ` of sheets of the
covering `P → Qᵢ` is the index of a principal isotropy group in the isotropy group of a point of
`Qᵢ`.
-/

@[expose] public section

open Set MulAction TopComb Topology CategoryTheory CategoryTheory.Limits

open scoped ContDiff DirectSum

namespace CompactTransformationGroups

universe u

section Cech

private theorem setOf_add_four_eq_lowDimComponents {G M : Type*} [TopologicalSpace G] [Group G]
    [TopologicalSpace M] [MulAction G M] (n d : ℕ) :
    {q : orbitRel.Quotient G M | ∃ L : Subgroup G, q ∈ quotientPointsOfType G L ∧
      coveringDim (connectedComponentIn (quotientPointsOfType G L) q) + d + 4 ≤ n} =
      lowDimComponents G M (d + 4) n := by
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
private theorem isLocallyEuclidean_of_charts : Cech.IsLocallyEuclidean n M :=
  Cech.isLocallyEuclidean_iff.2 fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x

include I

/-- **Theorem IV.4.6** (p. 189). Suppose that `Ȟ¹(M; ℤ₂) = 0` and that all orbits are
connected. Let `C*` be the union of all components of dimension at most `n - d - 4` of `M*_(L)` for
all `L ⊆ G`. Then `C*` is a closed set, `dim C* ≤ n - d - 4`, `M* - C*` is an orientable
`(n - d)`-manifold with boundary and `Ȟ¹(M* - C*; ℤ₂) = 0`. -/
theorem theorem_IV_4_6 (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)] {K : Subgroup G} (hK : IsPrincipalIsotropy G M K)
    {d : ℕ} (hd : coveringDim (G ⧸ K) = d) (horb : ∀ x : M, IsConnected (orbit G x))
    (hH1 : Subsingleton (Cech.cohomology PUnit.{1} M ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) 1)) :
    let C : Set (orbitRel.Quotient G M) := {q | ∃ L : Subgroup G,
      q ∈ quotientPointsOfType G L ∧
        coveringDim (connectedComponentIn (quotientPointsOfType G L) q) + d + 4 ≤ n}
    IsClosed C ∧ coveringDim C + d + 4 ≤ n ∧
      Subsingleton (Cech.cohomology PUnit.{1} (Cᶜ : Set _) ∅
        (Smith.fieldCoeff.{0, u} (ZMod 2)) 1) ∧
      (n = d → DiscreteTopology (Cᶜ : Set _)) ∧
      ∀ k : ℕ, n = d + k + 1 → IsManifoldWithBoundaryOfDim (Cᶜ : Set _) k ∧
        Cech.IsOrientable ℤ (k + 1) ((manifoldBoundary (Cᶜ : Set _) k)ᶜ : Set _) := by
  intro C
  have hMn := isLocallyEuclidean_of_charts (n := n) (M := M)
  have hC : C = lowDimComponents G M (d + 4) n := setOf_add_four_eq_lowDimComponents n d
  rw [hC]
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have horb' := fun x => (horb x).isPreconnected
  have hT := trivialDoubleCoversOn_univ_of_isLocallySmooth I hM hH1
  refine ⟨isClosed_lowDimComponents hG hM _ _, ?_,
    (trivialDoubleCoversOn_compl_lowDimComponents_add I hM hMn hK hd horb' hT
      (by norm_num)).subsingleton_cohomology_one, fun hn => ?_, fun k hk =>
    ⟨isManifoldWithBoundaryOfDim_compl_lowDimComponents_four I hM hMn hK hd horb' hT hk,
      isOrientable_interior_compl_lowDimComponents_four I hM hMn hK hd horb' hT hk⟩⟩
  · simpa [add_assoc] using coveringDim_lowDimComponents_add_le hG hM (d + 4) n
  · have : Nonempty M := let ⟨x, _⟩ := hK.1; ⟨x⟩
    have hD := dense_isLocallyEuclideanAt_orbitSpace hG hM (Cech.isLocallyEuclidean_iff.1 hMn)
      hK hd
    rw [hn, Nat.sub_self] at hD
    have := discreteTopology_orbitSpace_of_dense hM hD
    infer_instance

omit [SecondCountableTopology M] in
include n in
/-- **Corollary IV.4.7** (p. 190). Suppose that `d = n - 3`, that `M` is compact and simply
connected and that all orbits are connected. Then `M*` is a simply connected `3`-manifold with or
without boundary. -/
theorem corollary_IV_4_7 [CompactSpace M] [SimplyConnectedSpace M] (hM : IsLocallySmooth G M)
    {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d)
    (hn : n = d + 3) (horb : ∀ x : M, IsConnected (orbit G x)) :
    SimplyConnectedSpace (orbitRel.Quotient G M) ∧
      IsManifoldWithBoundaryOfDim (orbitRel.Quotient G M) 2 := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  have : ConnectedSpace (orbitRel.Quotient G M) :=
    Quotient.mk_surjective.connectedSpace continuous_quotient_mk'
  obtain ⟨x, -⟩ := hK.1
  exact ⟨simplyConnectedSpace_orbitRel_quotient (isFiniteDimRealLieGroup_of_lieGroup I G)
    ⟨x, horb x⟩, isManifoldWithBoundaryOfDim_orbitSpace_codimThree I hM
      (isLocallyEuclidean_of_charts (n := n)) hK hd (fun x => (horb x).isPreconnected)
      (Cech.trivialDoubleCoversOn_univ_of_simplyConnected M) hn⟩

/-- **Theorem IV.8.5** (p. 208). Suppose that `d = n - 2` and that `M` is acyclic over the integers.
Then `M ≅ ℝⁿ` and the action is equivalent to an orthogonal action. -/
theorem theorem_IV_8_5 (hM : IsLocallySmooth G M) {K : Subgroup G}
    (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d) (hn : n = d + 2)
    (hacyc : Cech.IsAcyclic M) :
    ∃ (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (Ψ : M ≃ₜ EuclideanSpace ℝ (Fin n)),
      Continuous ρ ∧ ∀ (g : G) (x : M), Ψ (g • x) = orthogonalOp ρ g (Ψ x) :=
  exists_homeomorph_euclideanSpace_of_isModCohomologyDisk
    (isFiniteDimRealLieGroup_of_lieGroup I G) hM hacyc.forall_isModCohomologyDisk hK hd hn

/-- **Theorem IV.8.6** (p. 211). Suppose that `G` is connected and that `d = n - 2`. Also suppose
that `M` is compact and connected with `Ȟ¹(M; ℤ_p) = 0` for all prime numbers `p`, and that a
singular orbit exists. Then `E* = ∅` and `M*` is a 2-disk with boundary `B*`. -/
theorem theorem_IV_8_6 [ConnectedSpace G] [CompactSpace M]
    [ConnectedSpace M] (hM : IsLocallySmooth G M) {K : Subgroup G}
    (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d) (hn : n = d + 2)
    (hH1 : ∀ p : ℕ, p.Prime →
      Subsingleton (Cech.cohomology PUnit.{1} M ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) 1))
    (hs : ∃ x : M, IsSingularOrbit G x) :
    (∀ x : M, ¬IsExceptionalOrbit G x) ∧
      ∃ e : orbitRel.Quotient G M ≃ₜ Metric.closedBall (0 : ℂ) 1,
        e '' (Quotient.mk (orbitRel G M) '' {x | IsSingularOrbit G x}) =
          {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} :=
  exists_homeomorph_disk_of_trivialTorsorsOn I hM (isLocallyEuclidean_of_charts (n := n)) hK hd hn
    (fun p hp => have := hH1 p hp
      Cech.trivialTorsorsOn_of_subsingleton_cohomology_one this) hs

end Cech

section Singular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]

include I

/-- **Theorem IV.4.6, singular form** (p. 189). Suppose that `H₁(M; ℤ₂) = 0` and that all orbits are
connected. Let `C*` be the union of all components of dimension at most `n - d - 4` of `M*_(L)` for
all `L ⊆ G`. Then `C*` is a closed set, `dim C* ≤ n - d - 4`, `M* - C*` is an orientable
`(n - d)`-manifold with boundary and `H₁(M* - C*; ℤ₂) = 0`. -/
theorem theorem_IV_4_6_singular (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)] {K : Subgroup G} (hK : IsPrincipalIsotropy G M K)
    {d : ℕ} (hd : coveringDim (G ⧸ K) = d) (horb : ∀ x : M, IsConnected (orbit G x))
    (hH1 : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M))) :
    let C : Set (orbitRel.Quotient G M) := {q | ∃ L : Subgroup G,
      q ∈ quotientPointsOfType G L ∧
        coveringDim (connectedComponentIn (quotientPointsOfType G L) q) + d + 4 ≤ n}
    IsClosed C ∧ coveringDim C + d + 4 ≤ n ∧
      IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (Cᶜ : Set _))) ∧
      (n = d → DiscreteTopology (Cᶜ : Set _)) ∧
      ∀ k : ℕ, n = d + k + 1 → IsManifoldWithBoundaryOfDim (Cᶜ : Set _) k ∧
        Cech.IsOrientable ℤ (k + 1) ((manifoldBoundary (Cᶜ : Set _) k)ᶜ : Set _) := by
  intro C
  have hMn := isLocallyEuclidean_of_charts (n := n) (M := M)
  obtain ⟨h1, h2, -, h3, h4⟩ := theorem_IV_4_6 I (n := n) hM hK hd horb
    ((Cech.subsingleton_cohomology_one_iff_isZero_singularHomology hMn).2 hH1)
  refine ⟨h1, h2, ?_, h3, h4⟩
  have hC : C = lowDimComponents G M (d + 4) n := setOf_add_four_eq_lowDimComponents n d
  rw [hC]
  exact isZero_singularHomology_one_compl_lowDimComponents_add I hM hMn hK hd
    (fun x => (horb x).isPreconnected) (by norm_num) hH1

/-- **Theorem IV.8.5, singular form** (p. 208). Suppose that `d = n - 2` and that `M` is acyclic
over the integers in singular cohomology. Then `M ≅ ℝⁿ` and the action is equivalent to an
orthogonal action. -/
theorem theorem_IV_8_5_singular (hM : IsLocallySmooth G M) {K : Subgroup G}
    (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d) (hn : n = d + 2)
    (hacyc : Cech.IsSingularAcyclic M) :
    ∃ (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (Ψ : M ≃ₜ EuclideanSpace ℝ (Fin n)),
      Continuous ρ ∧ ∀ (g : G) (x : M), Ψ (g • x) = orthogonalOp ρ g (Ψ x) :=
  theorem_IV_8_5 I hM hK hd hn
    ((Cech.isAcyclic_iff_isSingularAcyclic_of_chartedSpace (EuclideanSpace ℝ (Fin n))).2 hacyc)

/-- **Theorem IV.8.6, singular form** (p. 211). Suppose that `G` is connected and that `d = n - 2`.
Also suppose that `M` is compact and connected with `H₁(M; ℤ) = 0`, and that a singular orbit
exists. Then `E* = ∅` and `M*` is a 2-disk with boundary `B*`. -/
theorem theorem_IV_8_6_singular [ConnectedSpace G] [CompactSpace M]
    [ConnectedSpace M] (hM : IsLocallySmooth G M) {K : Subgroup G}
    (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d) (hn : n = d + 2)
    (hH1 : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)))
    (hs : ∃ x : M, IsSingularOrbit G x) :
    (∀ x : M, ¬IsExceptionalOrbit G x) ∧
      ∃ e : orbitRel.Quotient G M ≃ₜ Metric.closedBall (0 : ℂ) 1,
        e '' (Quotient.mk (orbitRel G M) '' {x | IsSingularOrbit G x}) =
          {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
  have hMn := isLocallyEuclidean_of_charts (n := n) (M := M)
  have := hMn.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact exists_homeomorph_disk_of_trivialTorsorsOn I hM hMn hK hd hn
    (fun p _ => Cech.trivialTorsorsOn_of_isZero_singularHomology_one hH1) hs

variable (n) in
include n in
/-- **Theorem IV.8.7 (i)** (p. 212). Let `G` be connected and let `M` be connected. Suppose that the
inclusion of a principal orbit `P` in `M` induces the trivial homomorphism
`H₁(P; ℤ) → H₁(M; ℤ)`. If `H₁(M; ℤ)` has no 2-torsion, then there are no special exceptional
orbits. -/
theorem theorem_IV_8_7_i [ConnectedSpace G] [ConnectedSpace M] (hM : IsLocallySmooth G M)
    {p : M} (hp : IsPrincipalOrbit G p)
    (hP : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom ⟨((↑) : orbit G p → M), continuous_subtype_val⟩) = 0)
    (h2 : ∀ c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M), (2 : ℕ) • c = 0 → c = 0) (x : M) :
    ¬IsSpecialExceptionalOrbit G x :=
  not_isSpecialExceptionalOrbit_of_homology I hM (isLocallyEuclidean_of_charts (n := n)) hp hP h2 x

variable (n) in
include n in
/-- **Theorem IV.8.7 (ii)** (p. 212). Let `G` be connected and let `M` be compact and connected.
Suppose that the inclusion of a principal orbit `P` in `M` induces the trivial homomorphism
`H₁(P; ℤ) → H₁(M; ℤ)`, and that `d = n - 2`. If there is a singular orbit but no special exceptional
orbits, then there are finitely many exceptional orbits, `H₁(M; ℤ)` is finitely generated of rank
`dim H₁(M*; ℤ₂)`, and the torsion subgroup of `H₁(M; ℤ)` is isomorphic to the direct sum of the
groups `ℤ/k(Q)` over the exceptional orbits `Q`. Here `k(Q)` is the number of sheets of the covering
`P → Q`: the index `[G_x : L]` of a principal isotropy group `L ⊆ G_x` in the isotropy group of a
point `x` of `Q`. The printed hypothesis that `M` is orientable is not used and is left out. -/
theorem theorem_IV_8_7_ii [ConnectedSpace G] [CompactSpace M] [ConnectedSpace M]
    (hM : IsLocallySmooth G M) {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {d : ℕ}
    (hd : coveringDim (G ⧸ K) = d) (hn : n = d + 2) {p : M} (hp : IsPrincipalOrbit G p)
    (hP : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom ⟨((↑) : orbit G p → M), continuous_subtype_val⟩) = 0)
    (hs : ∃ x : M, IsSingularOrbit G x) (hSE : ∀ x : M, ¬IsSpecialExceptionalOrbit G x) :
    let H₁M := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)
    let Estar : Set (orbitRel.Quotient G M) :=
      Quotient.mk (orbitRel G M) '' {x | IsExceptionalOrbit G x}
    Estar.Finite ∧ Module.Finite ℤ H₁M ∧
      Module.finrank ℤ H₁M = Module.finrank (ZMod 2)
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
          (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (orbitRel.Quotient G M))) ∧
      ∃ k : Estar → ℕ,
        (∀ (x : M) (hx : IsExceptionalOrbit G x) (L : Subgroup G), IsPrincipalIsotropy G M L →
          L ≤ stabilizer G x → L.relIndex (stabilizer G x) = k ⟨Quotient.mk _ x, x, hx, rfl⟩) ∧
        Nonempty (Submodule.torsion ℤ H₁M ≃+ ⨁ Q : Estar, ZMod (k Q)) :=
  exists_torsion_equiv_of_isSingularOrbit I hM (isLocallyEuclidean_of_charts (n := n)) hK hd hn hp
    hP hs hSE

variable (n) in
include n in
/-- **Theorem IV.8.7, the remark in the statement** (p. 212). Let `G` be connected and let `M` be
connected. If `H₁(Q; ℤ) = 0` for some orbit `Q`, then the inclusion of a principal orbit `P` in `M`
induces the trivial homomorphism `H₁(P; ℤ) → H₁(M; ℤ)`. -/
theorem theorem_IV_8_7_remark [ConnectedSpace G] [ConnectedSpace M] (hM : IsLocallySmooth G M)
    {x : M} (hx : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (orbit G x)))) {p : M} (hp : IsPrincipalOrbit G p) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom ⟨((↑) : orbit G p → M), continuous_subtype_val⟩) = 0 :=
  singularHomologyMap_orbit_eq_zero I hM (isLocallyEuclidean_of_charts (n := n)) hx hp

variable (n) in
include n in
/-- **Theorem IV.8.7, the example in the remark** (p. 212): the inclusion of a principal orbit `P`
in `M` induces the trivial homomorphism `H₁(P; ℤ) → H₁(M; ℤ)` if `M^G ≠ ∅`. -/
theorem theorem_IV_8_7_remark_fixedPoints [ConnectedSpace G] [ConnectedSpace M]
    (hM : IsLocallySmooth G M) (hx : (fixedPoints G M).Nonempty) {p : M}
    (hp : IsPrincipalOrbit G p) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom ⟨((↑) : orbit G p → M), continuous_subtype_val⟩) =
        0 := by
  obtain ⟨x, hx⟩ := hx
  have h1 : orbit G x = {x} := by
    ext y
    exact ⟨fun ⟨g, hg⟩ => hg ▸ hx g, fun h => by rw [mem_singleton_iff.1 h]; exact mem_orbit_self x⟩
  have : Unique (orbit G x) := by rw [h1]; infer_instance
  exact theorem_IV_8_7_remark I n hM (x := x)
    (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace _ _ one_ne_zero) hp

end Singular

end CompactTransformationGroups

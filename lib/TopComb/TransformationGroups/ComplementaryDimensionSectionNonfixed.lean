module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Cohomology
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TopComb.TransformationGroups.ComplementaryDimensionSectionBase
public import TopComb.TransformationGroups.ComplementaryDimensionSectionOrbit

/-!
# The space of nonfixed orbits is acyclic

In the situation of Theorem V.2.1 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 230, the nonfixed points `M - M^G` form a space with the one orbit type
`G/H`, so its orbit map is a bundle with fibre `G/H ≅ Sᵈ`. The inclusion of a fibre is an
isomorphism in integral homology, so the base `(M - M^G)/G` is acyclic.

## Main results

* `TopComb.NonfixedSphere`: the facts on the nonfixed points used below, and
  `TopComb.nonfixedSphere_of_complementaryDimension`, which derives them.
* `TopComb.NonfixedSphere.exists_localTrivialization`,
  `TopComb.NonfixedSphere.pathConnectedSpace_quotient`,
  `TopComb.NonfixedSphere.isSingularAcyclic_quotient`: the orbit space `(M - M^G)/G` is locally the
  base of a product, path connected and acyclic.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Set Topology MulAction Module TauCeti

namespace TopComb

theorem isClosed_fixedPoints_of_continuousSMul (G M : Type*) [Group G] [TopologicalSpace G]
    [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M] [T2Space M] :
    IsClosed (fixedPoints G M) := by
  have : fixedPoints G M = ⋂ g : G, {x : M | g • x = x} := by
    ext x
    simp [MulAction.mem_fixedPoints]
  rw [this]
  exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g) continuous_id

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MulAction G M]
  [ContinuousSMul G M]

/-- **The nonfixed points in the situation of Theorem V.2.1**: all nonfixed orbits have type `G/H`,
the orbit space of the nonfixed points is connected, the orbit `G/H` is the unit sphere of an
orthogonal representation of dimension `d + 1`,
every nonfixed orbit has a Euclidean neighbourhood in `M/G`, there are
split charts at all fixed points, the fixed set is an integral Čech cohomology `m`-sphere, `m ≥ 1`,
locally Euclidean of dimension `m`, and the inclusion of the orbits near the fixed points into
`M - M^G` is an isomorphism in integral singular homology. -/
structure NonfixedSphere (G M : Type) [Group G] [TopologicalSpace G] [TopologicalSpace M]
    [MulAction G M] (H : Subgroup G) (d m : ℕ) : Prop where
  isFiniteDimRealLieGroup : TopologicalGroup.IsFiniteDimRealLieGroup G
  isOrbitOfType : ∀ y : nonFixed G M, IsOrbitOfType (orbit G y) H
  connectedSpace : ConnectedSpace (orbitRel.Quotient G (nonFixed G M))
  representation : ∃ ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ, Continuous ρ ∧
    ∃ e : G ⧸ H ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ∀ (g : G) (q : G ⧸ H),
      (e (g • q) : EuclideanSpace ℝ (Fin (d + 1))) = orthogonalOp ρ g (e q)
  isLocallyEuclideanAt : ∀ y ∈ nonFixed G M,
    ∃ b, IsLocallyEuclideanAt (Quotient.mk (orbitRel G M) y) b
  splitChart : ∀ x ∈ fixedPoints G M, Nonempty (SplitChart G M d m x)
  nonempty_fixedPoints : (fixedPoints G M).Nonempty
  isIso : ∀ x (c : SplitChart G M d m x)
    (u₀ : HalfRadiusSphere (EuclideanSpace ℝ (Fin (d + 1)))) (q : ℕ),
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (fiberInclusion (nonFixedProj G M) (nonFixedProj G M (c.orbitMap u₀)))))

/-- A point of the sphere of radius `1/2`. -/
theorem nonempty_halfRadiusSphere (d : ℕ) :
    Nonempty (HalfRadiusSphere (EuclideanSpace ℝ (Fin (d + 1)))) := by
  refine ⟨⟨EuclideanSpace.single 0 (1 / 2), ?_⟩⟩
  rw [PiLp.norm_single]
  norm_num

/-- **The facts on the nonfixed points hold in the situation of Theorem V.2.1.** -/
theorem nonfixedSphere_of_complementaryDimension {d m : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + d + 1))) M]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M)
    (hS : Cech.IsIntCohomologySphere M (m + d + 1)) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) (hd : coveringDim (G ⧸ H) = d) (hm : m ≠ 0) {x₀ : M}
    (hx₀ : x₀ ∈ fixedPoints G M)
    (hloc : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : fixedPoints G M) m) : NonfixedSphere G M H d m := by
  have := hG.isTopologicalGroup
  have hnm : m + d + 1 - d - 1 = m := by omega
  have hloc' : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : fixedPoints G M) (m + d + 1 - d - 1) := by
    rwa [hnm]
  obtain ⟨hprin, hfix, hrep⟩ := complementaryDimension_principal hG hM hS hH hd (by omega)
    hx₀ hloc'
  have hBS := complementaryDimension_sphere hG hM hS hH hd (by omega) hx₀ hloc'
  rw [hnm] at hfix hBS
  have : PreconnectedSpace M := hS.preconnectedSpace (by omega)
  have : Nonempty M := ⟨x₀⟩
  have : ConnectedSpace M := { toNonempty := ⟨x₀⟩ }
  have : PreconnectedSpace (orbitRel.Quotient G M) :=
    inferInstanceAs (PreconnectedSpace (Quotient (orbitRel G M)))
  obtain ⟨-, hHd⟩ := hH.isOpen_dense_pointsOfType hG hM
  have hchart : ∀ x ∈ fixedPoints G M, Nonempty (SplitChart G M d m x) := fun x hx =>
    nonempty_splitChart hG hM hHd hd rfl hx (hfix x hx)
  have hmem : ∀ y : M, y ∈ nonFixed G M ↔ IsPrincipalOrbit G y := by
    intro y
    rw [← SetLike.mem_coe, coe_nonFixed, mem_compl_iff]
    refine ⟨hprin y, fun hy hfy => ?_⟩
    obtain ⟨c⟩ := hchart x₀ hx₀
    obtain ⟨u₀⟩ := nonempty_halfRadiusSphere d
    have hz : (c.orbitMap u₀ : M) ∉ fixedPoints G M := by
      have := (c.orbitMap u₀).2
      rwa [← SetLike.mem_coe, coe_nonFixed] at this
    have hyz : orbitTypeOf G y = orbitTypeOf G (c.orbitMap u₀ : M) :=
      ((isPrincipalOrbit_iff_mem_pointsOfType hH).1 hy).trans
        ((isPrincipalOrbit_iff_mem_pointsOfType hH).1 (hprin _ hz)).symm
    exact hz (mem_fixedPoints_iff_orbitTypeOf.2
      (hyz.symm.trans (mem_fixedPoints_iff_orbitTypeOf.1 hfy)))
  refine ⟨hG, fun y => ?_, ?_, hrep, fun y hy => ?_, hchart, ⟨x₀, hx₀⟩, fun x c u₀ q =>
    c.isIso_singularHomology_fiber hS hm (isClosed_fixedPoints_of_continuousSMul G M)
      (Cech.isLocallyEuclidean_iff.2 fun x => hfix x.1 x.2) hBS u₀ q⟩
  · rw [← orbitTypeOf_eq_mk_iff_isOrbitOfType, orbitTypeOf_nonFixed]
    exact (isPrincipalOrbit_iff_mem_pointsOfType hH).1 ((hmem y).1 y.2)
  · obtain ⟨H', hH', -, -, hc⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hM
    have hr : subMulActionQuotientMap (nonFixed G M) '' univ =
        Quotient.mk (orbitRel G M) '' pointsOfType G H' := by
      ext q
      constructor
      · rintro ⟨p, -, rfl⟩
        induction p using Quotient.inductionOn with | h y =>
        exact ⟨y, (isPrincipalOrbit_iff_mem_pointsOfType hH').1 ((hmem y).1 y.2), rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨Quotient.mk _ ⟨y, (hmem y).2 ((isPrincipalOrbit_iff_mem_pointsOfType hH').2 hy)⟩,
          mem_univ _, rfl⟩
    rw [← hr] at hc
    exact connectedSpace_iff_univ.2 ⟨hc.nonempty.of_image,
      (isEmbedding_subMulActionQuotientMap (nonFixed G M)).isInducing.isPreconnected_image.1
        hc.isPreconnected⟩
  · obtain ⟨S, hS⟩ := hM y
    obtain ⟨b, hS⟩ := isLinearSlice_iff_exists_isLinearSliceOfDim.1 hS
    exact ⟨b, isLocallyEuclideanAt_mk_of_isPrincipalOrbit ((hmem y).1 hy) hS⟩

omit [CompactSpace G] [CompactSpace M] [SecondCountableTopology M] in
/-- The nonfixed points are open. -/
theorem isOpen_nonFixed : IsOpen (nonFixed G M : Set M) := by
  rw [coe_nonFixed]
  exact (isClosed_fixedPoints_of_continuousSMul G M).isOpen_compl

omit [CompactSpace G] [CompactSpace M] [SecondCountableTopology M] in
/-- **The orbit space of the nonfixed points is locally path connected.** -/
theorem locallyPathConnectedSpace_nonFixed_quotient {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    LocallyPathConnectedSpace (orbitRel.Quotient G (nonFixed G M)) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  have : LocallyPathConnectedSpace (nonFixed G M) :=
    (isOpen_nonFixed (G := G) (M := M)).locallyPathConnectedSpace
  exact isQuotientMap_quotient_mk'.locallyPathConnectedSpace

namespace NonfixedSphere

variable {H : Subgroup G} {d m : ℕ} (h : NonfixedSphere G M H d m)
include h

/-- **The orbit map of the nonfixed points is locally trivial** with fibre `G/H`. -/
theorem exists_localTrivialization (q : orbitRel.Quotient G (nonFixed G M)) :
    ∃ (A : Set (orbitRel.Quotient G (nonFixed G M)))
      (φ : (G ⧸ H) × A ≃ₜ nonFixedProj G M ⁻¹' A), IsOpen A ∧ q ∈ A ∧
      (∀ p, nonFixedProj G M (φ p) = p.2) ∧
        ∀ (g : G) (p : (G ⧸ H) × A), (φ (g • p.1, p.2) : nonFixed G M) = g • (φ p) := by
  have := h.isFiniteDimRealLieGroup.isTopologicalGroup
  exact exists_localTrivialization_of_isSlice h.isOrbitOfType
    (exists_isSlice_of_isFiniteDimRealLieGroup h.isFiniteDimRealLieGroup) q

omit [CompactSpace G] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  [ContinuousSMul G M] in
theorem nonempty_nonFixed : Nonempty (nonFixed G M) := by
  obtain ⟨x, hx⟩ := h.nonempty_fixedPoints
  obtain ⟨c⟩ := h.splitChart x hx
  obtain ⟨u₀⟩ := nonempty_halfRadiusSphere d
  exact ⟨c.orbitMap u₀⟩

omit [CompactSpace G] [CompactSpace M] [SecondCountableTopology M] in
/-- **The orbit space of the nonfixed points is path connected.** -/
theorem pathConnectedSpace_quotient {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    PathConnectedSpace (orbitRel.Quotient G (nonFixed G M)) := by
  have := h.connectedSpace
  have : LocallyPathConnectedSpace (orbitRel.Quotient G (nonFixed G M)) :=
    locallyPathConnectedSpace_nonFixed_quotient (n := n)
  exact PathConnectedSpace.of_locallyPathConnectedSpace

/-- **The orbit space of the nonfixed points is acyclic** over the integers, in singular cohomology
and in singular homology. -/
theorem isSingularAcyclic_quotient {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    Cech.IsSingularAcyclic (orbitRel.Quotient G (nonFixed G M)) ∧ ∀ q : ℕ, 0 < q →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (orbitRel.Quotient G (nonFixed G M)))) := by
  have := h.pathConnectedSpace_quotient (n := n)
  have : LocallyPathConnectedSpace (orbitRel.Quotient G (nonFixed G M)) :=
    locallyPathConnectedSpace_nonFixed_quotient (n := n)
  have := h.nonempty_nonFixed
  obtain ⟨x, hx⟩ := h.nonempty_fixedPoints
  obtain ⟨c⟩ := h.splitChart x hx
  obtain ⟨u₀⟩ := nonempty_halfRadiusSphere d
  obtain ⟨-, -, e, -⟩ := h.representation
  have : FiniteCWType (G ⧸ H) := e.toHomotopyEquiv.finiteCWType
  refine isSingularAcyclic_base (q := nonFixedProj G M) (F := G ⧸ H) (fun q => ?_)
    (fun k _ p => finite_singularCohomology_of_finiteCWType (G ⧸ H) k p) _ (h.isIso x c u₀)
  obtain ⟨A, φ, hA, hq, hφ, -⟩ := h.exists_localTrivialization q
  exact ⟨A, φ, hA, hq, hφ⟩

end NonfixedSphere

end TopComb

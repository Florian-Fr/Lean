module

public import TopComb.Cech.OrientationProduct
public import TopComb.Manifold.TopologicalSurface.Orientable
public import TopComb.TransformationGroups.CodimensionOne
public import TopComb.TransformationGroups.OrientableOrbitsSingular
public import TopComb.TransformationGroups.SurfaceOrbitSpaceCone
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

@[expose] public section

/-!
# Orbit spaces near strata of codimension three

Theorem IV.4.6 and Corollary IV.4.7 of Bredon, *Introduction to Compact Transformation Groups*
(pp. 189-190). Let a compact Lie group `G` act locally smoothly on an `n`-manifold `M` with
connected orbit space and connected orbits, let `d` be the dimension of the principal orbits, and
let `M` have only trivial double covers. By Theorem IV.4.3 the orbit space `M/G` is a manifold with
boundary off the components of the strata of dimension at most `n - d - 3`; here the components of
dimension exactly `n - d - 3` are included in the manifold part.

* `TopComb.isManifoldWithBoundaryOfDim_orthogonalSphere_one`,
  `TopComb.isManifoldWithBoundaryOfDim_orthogonal_two`: an orbit space `ℝᵐ/K` of an orthogonal
  representation which is generically of dimension `3` is the cone on the surface `S/K`; if the
  interior of `S/K` is orientable, then `S/K` is a sphere or a disk and `ℝᵐ/K` is `ℝ³` or a
  half-space. The projective plane is excluded with principal `ℤ`-bundles in place of the
  classification of the surfaces with `H₁(S/K; ℚ) = 0`.
* `TopComb.exists_isOpen_isManifoldWithBoundaryOfDim_orbitSpace_of_isOrientable`: the local form.
* `TopComb.isManifoldWithBoundaryOfDim_compl_lowDimComponents_four`,
  `TopComb.isOrientable_interior_compl_lowDimComponents_four`,
  `TopComb.trivialDoubleCoversOn_compl_lowDimComponents_add`,
  `TopComb.isZero_singularHomology_one_compl_lowDimComponents_add`: Theorem IV.4.6.
* `TopComb.isManifoldWithBoundaryOfDim_orbitSpace_codimThree`: Corollary IV.4.7.
-/

noncomputable section

open Set Filter Topology MulAction Function Module CategoryTheory CategoryTheory.Limits
open scoped ContDiff

namespace TopComb

universe u

/-- A homomorphism from a compact group to `ℤ` with open kernel is trivial. -/
theorem eq_one_of_isOpen_ker {K : Type*} [Group K] [TopologicalSpace K] [ContinuousMul K]
    [CompactSpace K] (χ : K →* Multiplicative ℤ) (h : IsOpen (χ.ker : Set K)) : χ = 1 := by
  have := (Subgroup.quotient_finite_of_isOpen χ.ker h)
  have h1 : χ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  ext k
  have h2 := χ.ker.pow_index_mem k
  rw [MonoidHom.mem_ker, map_pow] at h2
  have h3 : χ.ker.index • (χ k).toAdd = 0 := by
    rw [← toAdd_pow, h2, toAdd_one]
  exact (smul_eq_zero.1 h3).resolve_left h1.index_ne_zero

section Orthogonal

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] {m : ℕ}
  (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- **Links of codimension two.** Let a compact Lie group `K` act orthogonally and nontrivially on
`ℝᵐ`, and let the points of `ℝᵐ/K` with a neighbourhood homeomorphic to `ℝ³` be dense. Then the
orbit space `S/K` of the unit sphere is a compact connected surface with boundary, and `m ≥ 3`. -/
theorem isManifoldWithBoundaryOfDim_orthogonalSphere_one
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    ∀ (k : K) (v : EuclideanSpace ℝ (Fin m)), k • v ≠ v →
      Dense {q : orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)) | IsLocallyEuclideanAt q 3} →
      IsManifoldWithBoundaryOfDim (orbitRel.Quotient K
        (isLinearIsometricAction_orthogonalMulAction ρ).sphere) 1 ∧ 3 ≤ m := by
  let _ := orthogonalMulAction ρ
  have := hK.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  set h := isLinearIsometricAction_orthogonalMulAction ρ
  intro k₀ v₀ hk₀ hD
  have hv₀ : v₀ ≠ 0 := fun hv => hk₀ (by rw [hv, h.smul_zero])
  have : Nonempty h.sphere := ⟨⟨_, h.inv_norm_smul_mem_sphere hv₀⟩⟩
  have : Nonempty (orbitRel.Quotient K h.sphere) := ⟨Quotient.mk _ (Classical.arbitrary _)⟩
  have hDS := dense_isLocallyEuclideanAt_of_isOpenEmbedding_prod
    (isLocallySmooth_orthogonalSphere ρ hK hρ)
    (dense_isPrincipalOrbit_orthogonalSphere ρ hK hρ k₀ v₀ hk₀) (A := ℝ) (j := 1)
    (fun a => by simpa using isLocallyEuclideanAt_finiteDimensional a)
    (isOpenEmbedding_orthogonal_ray ρ hρ) hD
  have hDS1 : Dense {q : orbitRel.Quotient K h.sphere | IsLocallyEuclideanAt q (1 + 1)} :=
    hDS.mono fun q hq => by
      obtain ⟨e, he, he1⟩ := hq
      obtain rfl : e = 1 + 1 := by omega
      exact he
  refine ⟨isManifoldWithBoundaryOfDim_orbitSpace_of_dense hK
    (isLocallySmooth_orthogonalSphere ρ hK hρ) le_rfl hDS1, ?_⟩
  have hX := isLocallySmooth_orthogonalMulAction_of_isFiniteDimRealLieGroup hK ρ hρ
  obtain ⟨H, hH, -, -, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hK hX
  obtain ⟨d, hd, -⟩ := exists_coveringDim_quotient_eq hK hH.isClosed
  have hD' := dense_isLocallyEuclideanAt_orbitSpace hK hX isLocallyEuclideanAt_euclideanSpace
    hH hd
  obtain ⟨q, hq, hq'⟩ := hD.inter_open_nonempty _ (isOpen_setOf_isLocallyEuclideanAt _) hD'.nonempty
  have : m - d = 3 := hq.eq hq'
  omega

/-- **Cones on orientable links of codimension two.** Let a compact Lie group `K` act
orthogonally and nontrivially on `ℝᵐ`, let the points of `ℝᵐ/K` with a neighbourhood homeomorphic
to `ℝ³` be dense, and let the interior of the surface `S/K` be orientable. Then `ℝᵐ/K` is `ℝ³` or a
closed half-space: `S/K` has only trivial principal `ℤ`-bundles, as the sphere `S` is simply
connected and `K` is compact, so `S/K` is a sphere or a disk (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem IV.4.6, p. 189). -/
theorem isManifoldWithBoundaryOfDim_orthogonal_two
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    ∀ (k : K) (v : EuclideanSpace ℝ (Fin m)), k • v ≠ v →
      Dense {q : orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)) | IsLocallyEuclideanAt q 3} →
      Cech.IsOrientable ℤ 2 ((manifoldBoundary (ULift.{u} (orbitRel.Quotient K
        (isLinearIsometricAction_orthogonalMulAction ρ).sphere)) 1)ᶜ : Set _) →
      IsManifoldWithBoundaryOfDim (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) 2 := by
  let _ := orthogonalMulAction ρ
  have := hK.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  intro k₀ v₀ hk₀ hD ho
  obtain ⟨hS, hm⟩ := isManifoldWithBoundaryOfDim_orthogonalSphere_one ρ hK hρ k₀ v₀ hk₀ hD
  set h := isLinearIsometricAction_orthogonalMulAction ρ
  have hv₀ : v₀ ≠ 0 := fun hv => hk₀ (by rw [hv, h.smul_zero])
  have : Nonempty h.sphere := ⟨⟨_, h.inv_norm_smul_mem_sphere hv₀⟩⟩
  have : Nonempty (orbitRel.Quotient K h.sphere) := ⟨Quotient.mk _ (Classical.arbitrary _)⟩
  have := preconnectedSpace_sphere_quotient ρ k₀ v₀ hk₀
  have : ConnectedSpace (orbitRel.Quotient K h.sphere) :=
    { toPreconnectedSpace := inferInstance, toNonempty := inferInstance }
  have : SecondCountableTopology (orbitRel.Quotient K h.sphere) :=
    MulAction.isOpenQuotientMap_quotientMk.secondCountableTopology
  obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  have hsc : SimplyConnectedSpace h.sphere :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := m) (by omega)
  have hlp : LocallyPathConnectedSpace h.sphere := by
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨by simp⟩
    exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin m))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
  have hT : Cech.TrivialTorsorsOn ℤ (univ : Set (orbitRel.Quotient K h.sphere)) :=
    Cech.trivialTorsorsOn_orbitSpace (Cech.trivialTorsorsOn_univ_of_simplyConnected ℤ h.sphere)
      fun χ hχ _ => eq_one_of_isOpen_ker χ hχ
  have hu := (Homeomorph.ulift.{u} (X := orbitRel.Quotient K h.sphere)).symm
  have : ConnectedSpace (ULift.{u} (orbitRel.Quotient K h.sphere)) :=
    hu.surjective.connectedSpace hu.continuous
  have : SecondCountableTopology (ULift.{u} (orbitRel.Quotient K h.sphere)) :=
    hu.symm.secondCountableTopology
  have hS' := (isManifoldWithBoundaryOfDim_congr hu).1 hS
  rcases Surface.disk_or_sphere_of_trivialDoubleCovers hS'
    (Surface.trivialDoubleCoversOn_of_isOrientable hS' ho (hT.homeomorph hu)) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact (isManifoldWithBoundaryOfDim_congr h.coneHomeomorph).2
      (isManifoldWithBoundaryOfDim_openCone_of_homeomorph_disk (hu.trans e))
  · exact (isManifoldWithBoundaryOfDim_congr h.coneHomeomorph).2
      (isManifoldWithBoundaryOfDim_openCone_of_homeomorph_sphere (hu.trans e))

end Orthogonal

section Split

variable {K : Type*} [Group K] {m : ℕ} (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- A vector `w + a` with `w` orthogonal to the fixed vectors and `a` fixed is fixed only if
`w = 0`. -/
theorem eq_zero_of_orthogonalFixedSplit_mem
    {p : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)) ×
      EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)))}
    (hp : orthogonalFixedSplit ρ p ∈ orthogonalFixed ρ) : p.1 = 0 := by
  rw [orthogonalFixedSplit_apply] at hp
  have h1 := ((orthogonalFixed ρ).add_mem_iff_left (Submodule.coe_mem _)).1 hp
  have h2 := (Submodule.mem_bot ℝ).1 ((orthogonalFixed ρ).isCompl_orthogonal.disjoint.le_bot
    ⟨h1, Submodule.coe_mem _⟩)
  exact (map_eq_zero_iff _ (LinearIsometryEquiv.injective _)).1 (Subtype.ext h2)

end Split

section Slice

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {X : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [SecondCountableTopology X]

/-- **The orbit space near a stratum of codimension three** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem IV.4.6, p. 189). Let the points of `X/G` with a
neighbourhood homeomorphic to `ℝᵇ⁺³` be dense, let `C ⊆ X/G` be a closed set that avoids all
components of strata of dimension at least `b + 1`, and let `X/G - C` be a manifold with boundary
with orientable interior. If the component of the stratum of `G(z)` through `G(z)` has dimension
`b`, then `G(z)` has an open neighbourhood in `X/G` which is a manifold with boundary: it is
`ℝᵇ × W/G_z`, where `W/G_z` is the cone on the sphere or the disk `S(W)/G_z`. -/
theorem exists_isOpen_isManifoldWithBoundaryOfDim_orbitSpace_of_isOrientable
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) {b : ℕ}
    (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q (b + 3)})
    {C : Set (orbitRel.Quotient G X)} (hCc : IsClosed C)
    (hC : ∀ y : X, ((b + 1 : ℕ) : WithBot ℕ∞) ≤ coveringDim (connectedComponentIn
      (quotientPointsOfType G (stabilizer G y)) (Quotient.mk (orbitRel G X) y)) →
        Quotient.mk (orbitRel G X) y ∉ C)
    (hCo : Cech.IsOrientable ℤ (b + 2 + 1)
      ((manifoldBoundary ((Cᶜ : Set (orbitRel.Quotient G X))) (b + 2))ᶜ : Set _))
    (hCM : IsManifoldWithBoundaryOfDim (Cᶜ : Set (orbitRel.Quotient G X)) (b + 2)) {z : X}
    (hz : coveringDim (connectedComponentIn
      (quotientPointsOfType G (stabilizer G z)) (Quotient.mk (orbitRel G X) z)) = b) :
    ∃ U : Set (orbitRel.Quotient G X), IsOpen U ∧ Quotient.mk _ z ∈ U ∧
      IsManifoldWithBoundaryOfDim U (b + 2) := by
  have := hG.isTopologicalGroup
  have := hX.metrizableSpace hG
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  obtain ⟨S, hSl, m, ρ, ψ, hρ, hψ⟩ := hX z
  have hK := isFiniteDimRealLieGroup_stabilizer hG z
  have := hK.isTopologicalGroup
  have := compactSpace_stabilizer (G := G) z
  let _ := orthogonalMulAction ρ
  let _ := orthogonalMulAction (orthogonalFixedComplRep ρ)
  have := continuousSMul_orthogonalMulAction ρ hρ
  have hρW := continuous_orthogonalFixedComplRep ρ hρ
  have := continuousSMul_orthogonalMulAction _ hρW
  set σ := orthogonalFixedComplRep ρ
  obtain ⟨f, hf, hfs⟩ := hSl.exists_isOpenEmbedding_orbitSpace ψ hψ
  obtain ⟨c, -, hc⟩ := exists_coveringDim_quotient_eq hG
    (TauCeti.isClosed_stabilizer (x := z) (continuous_id.smul continuous_const))
  have hloc := (isLocallyEuclideanAt_pointsOfType_of_slice hX hSl hψ hc).2
  rw [coveringDim_connectedComponentIn_quotientPointsOfType hG hX hloc] at hz
  have hrb : finrank ℝ (orthogonalFixed ρ) = b := by exact_mod_cast hz
  -- `ℝᵐ/K = W/K × V^K`
  let e := orthogonalFixedHomeomorph ρ hρ
  have hXW := isLocallySmooth_orthogonalMulAction_of_isFiniteDimRealLieGroup hK σ hρW
  obtain ⟨H, hH, -, hHd, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hK hXW
  have hDW : Dense {q : orbitRel.Quotient (stabilizer G z)
      (EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ))) | IsLocallyEuclideanAt q 3} :=
    (dense_isLocallyEuclideanAt_of_isOpenEmbedding_prod hXW
      (hHd.mono fun s hs => (isPrincipalOrbit_iff_mem_pointsOfType hH).2 hs)
      (A := EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ))))
      (j := finrank ℝ (orthogonalFixed ρ)) isLocallyEuclideanAt_euclideanSpace
      (e.isOpenEmbedding.comp (Homeomorph.prodComm _ _).isOpenEmbedding)
      (dense_isLocallyEuclideanAt_of_isOpenEmbedding hD hf)).mono fun q hq => by
        obtain ⟨e'', he'', h1⟩ := hq
        obtain rfl : e'' = 3 := by omega
        exact he''
  -- `K` acts nontrivially on `W`
  obtain ⟨k₀, w₀, hk₀⟩ : ∃ (k : stabilizer G z)
      (w : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ))), k • w ≠ w := by
    by_contra! htriv
    have : Nonempty (orbitRel.Quotient (stabilizer G z)
      (EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)))) := ⟨Quotient.mk _ 0⟩
    obtain ⟨q, hq⟩ := hDW.nonempty
    have hqm : 3 = finrank ℝ (orthogonalFixed ρ)ᗮ := by
      refine IsLocallyEuclideanAt.eq hq ?_
      simpa using (isLocallyEuclideanAt_euclideanSpace
        (homeomorphOrbitRelQuotientOfTrivial htriv q)).map
          (homeomorphOrbitRelQuotientOfTrivial htriv).symm.isOpenEmbedding
    have h1 : ∀ w : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)), w = 0 := fun w =>
      eq_zero_of_orthogonalFixedSplit_mem ρ (p := (w, 0)) (mem_orthogonalFixed.2 fun g => by
        rw [orthogonalOp_orthogonalFixedSplit]
        exact congrArg (fun u => orthogonalFixedSplit ρ (u, 0)) (htriv g w))
    have h2 : Subsingleton (EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ))) :=
      ⟨fun a b => (h1 a).trans (h1 b).symm⟩
    have h3 := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := finrank ℝ (orthogonalFixed ρ)ᗮ)
    rw [finrank_zero_of_subsingleton] at h3
    omega
  -- the link `S(W)/K`, as a space in the universe of `X`
  set h := isLinearIsometricAction_orthogonalMulAction σ
  have hw₀ : w₀ ≠ 0 := fun hv => hk₀ (by rw [hv, h.smul_zero])
  have : Nonempty h.sphere := ⟨⟨_, h.inv_norm_smul_mem_sphere hw₀⟩⟩
  have : SecondCountableTopology (orbitRel.Quotient (stabilizer G z) h.sphere) :=
    MulAction.isOpenQuotientMap_quotientMk.secondCountableTopology
  obtain ⟨hS, -⟩ := isManifoldWithBoundaryOfDim_orthogonalSphere_one σ hK hρW k₀ w₀ hk₀ hDW
  let hu := (Homeomorph.ulift.{u} (X := orbitRel.Quotient (stabilizer G z) h.sphere))
  have : SecondCountableTopology (ULift.{u} (orbitRel.Quotient (stabilizer G z) h.sphere)) :=
    hu.secondCountableTopology
  have hY := (isManifoldWithBoundaryOfDim_congr hu.symm).1 hS
  set Y₀ : Set (ULift.{u} (orbitRel.Quotient (stabilizer G z) h.sphere)) :=
    (manifoldBoundary _ 1)ᶜ with hY₀
  have hY₀E : Cech.IsLocallyEuclidean 2 Y₀ := Cech.isLocallyEuclidean_compl_manifoldBoundary hY
  -- the points off the fixed vectors do not lie in `C`
  have hvC : ∀ v, v ∉ orthogonalFixed ρ → f (Quotient.mk _ v) ∉ C := fun v hv => by
    have h1 := hfs (ψ.symm v)
    rw [ψ.apply_symm_apply] at h1
    rw [h1]
    obtain ⟨A, hAc, hvA, hAt, hA, -⟩ := hSl.exists_cone_le_coveringDim hG hψ (ψ.symm v)
      (by rwa [ψ.apply_symm_apply])
    refine hC _ ?_
    rw [← hrb]
    exact hA _ (hAc.subset_connectedComponentIn hvA hAt)
  -- the open embedding of `(int S(W)/K) × V^K × ℝ` in `X/G - C`
  let ray : ℝ × orbitRel.Quotient (stabilizer G z) h.sphere → _ := fun p =>
    h.coneHomeomorph.symm (OpenCone.mk p.2 (Real.exp p.1).toNNReal)
  have hray : IsOpenEmbedding ray := isOpenEmbedding_orthogonal_ray σ hρW
  let Φ : (Y₀ × EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)))) × ℝ →
      orbitRel.Quotient G X := fun p => f (e (ray (p.2, p.1.1.1.down), p.1.2))
  have hΦ : IsOpenEmbedding Φ := by
    have h1 : IsOpenEmbedding fun y : Y₀ => hu y.1 :=
      hu.isOpenEmbedding.comp (isClosed_manifoldBoundary hY).isOpen_compl.isOpenEmbedding_subtypeVal
    exact (hf.comp e.isOpenEmbedding).comp (((hray.prodMap .id).comp
      ((Homeomorph.prodComm _ _).trans (Homeomorph.prodAssoc _ _ _).symm).isOpenEmbedding).comp
        ((h1.prodMap .id).prodMap .id))
  have hΦC : ∀ p, Φ p ∈ Cᶜ := by
    rintro ⟨⟨y, a⟩, t⟩
    obtain ⟨w, hw⟩ := Quotient.exists_rep (ray (t, y.1.down))
    have hw0 : w ≠ 0 := by
      rintro rfl
      have h2 := congrArg (fun q => OpenCone.radius (h.coneHomeomorph q)) hw
      simp only [ray, Homeomorph.apply_symm_apply, OpenCone.radius_mk, h.coneHomeomorph_mk,
        nnNorm_zero] at h2
      exact (Real.toNNReal_pos.2 (Real.exp_pos t)).ne h2
    change f (e (ray (t, y.1.down), a)) ∉ C
    rw [← hw]
    exact hvC (orthogonalFixedSplit ρ (w, a)) fun h3 =>
      hw0 (eq_zero_of_orthogonalFixedSplit_mem ρ h3)
  have hdim : 2 + finrank ℝ (orthogonalFixed ρ) + 1 = b + 2 + 1 := by omega
  have hE := (hY₀E.prod (finrank ℝ (orthogonalFixed ρ)))
  have hΦB : ∀ p, (⟨Φ p, hΦC p⟩ : (Cᶜ : Set (orbitRel.Quotient G X))) ∈
      (manifoldBoundary (Cᶜ : Set (orbitRel.Quotient G X)) (b + 2))ᶜ := fun p => by
    refine IsLocallyEuclideanAt.notMem_manifoldBoundary ?_
    refine .of_map hCc.isOpen_compl.isOpenEmbedding_subtypeVal ?_
    rw [← hdim]
    exact (Cech.isLocallyEuclidean_iff.1 hE.prod_real p).map hΦ
  let Ψ : (Y₀ × EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)))) × ℝ →
      ((manifoldBoundary (Cᶜ : Set (orbitRel.Quotient G X)) (b + 2))ᶜ : Set _) :=
    fun p => ⟨⟨Φ p, hΦC p⟩, hΦB p⟩
  have hΨ : IsOpenEmbedding Ψ := .of_comp Ψ (hCc.isOpen_compl.isOpenEmbedding_subtypeVal.comp
    (isClosed_manifoldBoundary hCM).isOpen_compl.isOpenEmbedding_subtypeVal) hΦ
  have hor : Cech.IsOrientable ℤ 2 Y₀ := by
    have := (Cech.isLocallyEuclidean_compl_manifoldBoundary hCM).locallyCompactSpace
    have h1 := (hCo.subtype hΨ.isOpen_range).of_homeomorph hΨ.isEmbedding.toHomeomorph
    rw [← hdim, Cech.isOrientable_prod_real_iff hE, Cech.isOrientable_prod_iff hY₀E] at h1
    exact h1
  have hM := (isManifoldWithBoundaryOfDim_congr e).1
    (isManifoldWithBoundaryOfDim_orthogonal_two σ hK hρW k₀ w₀ hk₀ hDW hor).prod_euclideanSpace
  rw [show 2 + finrank ℝ (orthogonalFixed ρ) = b + 2 by omega] at hM
  exact ⟨range f, hf.isOpen_range, ⟨_, hfs ⟨z, hSl.mem⟩⟩,
    (isManifoldWithBoundaryOfDim_congr hf.isEmbedding.toHomeomorph).1 hM⟩

end Slice

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {M : Type u} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]

include I

/-- **The union of the components of low dimension is conical**: the preimage in `M` of the union
of the components of dimension at most `n - d - j` of the strata of `M/G` has conical charts of
codimension at least `j`. -/
theorem conicalCharts_preimage_lowDimComponents_add (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M)
    {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d)
    (j : ℕ) :
    Cech.ConicalCharts (EuclideanSpace ℝ (Fin n)) (stratumCodim G n)
      (Quotient.mk (orbitRel G M) ⁻¹' lowDimComponents G M (d + j) n) j := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  refine conicalCharts_of_forall_isStrataChart (exists_strataChart I hM hMn) fun z hz => ?_
  obtain ⟨c, b, hc, hb, hcb, hn⟩ := exists_stratumDim_eq_add I hM hMn z
  rw [mem_preimage, mk_mem_lowDimComponents_iff, hb] at hz
  have hz' : b + (d + j) ≤ n := by exact_mod_cast hz
  have := hG.isTopologicalGroup
  have hcd : c ≤ d := by
    have := coveringDim_orbit_le_of_isPrincipalIsotropy hG hK z
    rw [coveringDim_orbit, hc, hd] at this
    exact_mod_cast this
  refine ⟨by rw [stratumCodim, hcb]; omega, fun e F h a ha => ?_⟩
  obtain ⟨c', b', hc', hb', hcb', hn'⟩ := exists_stratumDim_eq_add I hM hMn (e a)
  have h1 := h.stratumCodim_eq_of_mem ha
  rw [stratumCodim, stratumCodim, hcb, hcb'] at h1
  have h2 : c' = c := by
    have := coveringDim_quotient_eq_of_mk_eq (h.orbitType_eq_of_mem ha)
    rw [hc, hc'] at this
    exact_mod_cast this
  rw [mem_preimage, mk_mem_lowDimComponents_iff, hb']
  exact_mod_cast (by omega : b' + (d + j) ≤ n)

/-- **Double covers of `M/G - C*`** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.4.6, p. 189): let `C*` be the union of the components of dimension at most `n - d - j`
of the strata, `j ≥ 3`. If all orbits are connected and `M` has only trivial double covers, then
`M/G - C*` has only trivial double covers. -/
theorem trivialDoubleCoversOn_compl_lowDimComponents_add (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M)
    {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d)
    (horb : ∀ x : M, IsPreconnected (orbit G x))
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) {j : ℕ} (hj : 3 ≤ j) :
    Cech.TrivialDoubleCoversOn (univ : Set ↥(lowDimComponents G M (d + j) n)ᶜ) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have hq := MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := M)
  have hCc := isClosed_lowDimComponents hG hM (d + j) n
  have h1 := ((conicalCharts_preimage_lowDimComponents_add I hM hMn hK hd j).mono
    hj).trivialDoubleCoversOn_diff (hCc.preimage hq.continuous) isOpen_univ hT
  rw [univ_inter] at h1
  refine .of_image hCc.isOpen_compl.isOpenEmbedding_subtypeVal ?_
  rw [image_univ, Subtype.range_coe]
  refine .of_isOpenQuotientMap hq hCc.isOpen_compl (fun q _ => ?_) h1
  induction q using Quotient.inductionOn with | h x => ?_
  rw [preimage_quotient_mk_singleton]
  exact horb x

/-- **The orbit space off the strata of codimension at least four is a manifold with boundary**
(Bredon, *Introduction to Compact Transformation Groups*, Theorem IV.4.6, p. 189). Let all orbits
be connected and let `M` have only trivial double covers. Let `C*` be the union of the components
of dimension at most `n - d - 4` of the strata of `M/G`. If `n - d = k + 1`, then `M/G - C*` is a
manifold with boundary of dimension `k + 1`. -/
theorem isManifoldWithBoundaryOfDim_compl_lowDimComponents_four (hM : IsLocallySmooth G M)
    {n : ℕ} (hMn : Cech.IsLocallyEuclidean n M) [PreconnectedSpace (orbitRel.Quotient G M)]
    {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d)
    (horb : ∀ x : M, IsPreconnected (orbit G x))
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) {k : ℕ} (hk : n = d + k + 1) :
    IsManifoldWithBoundaryOfDim ↥(lowDimComponents G M (d + 4) n)ᶜ k := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  obtain ⟨x, -⟩ := hK.1
  have : Nonempty M := ⟨x⟩
  have hD := dense_isLocallyEuclideanAt_orbitSpace hG hM (Cech.isLocallyEuclidean_iff.1 hMn) hK hd
  rw [show n - d = k + 1 by omega] at hD
  refine isManifoldWithBoundaryOfDim_of_forall_mem_exists_isOpen
    (isClosed_lowDimComponents hG hM (d + 4) n).isOpen_compl fun q hq => ?_
  induction q using Quotient.inductionOn with | h z => ?_
  obtain ⟨c, b, -, hb, -, -⟩ := exists_stratumDim_eq_add I hM hMn z
  rw [mem_compl_iff, mk_mem_lowDimComponents_iff, hb] at hq
  have hq' : ¬ b + (d + 4) ≤ n := fun h => hq (by exact_mod_cast h)
  by_cases hkb : k ≤ b + 1
  · refine exists_isOpen_isManifoldWithBoundaryOfDim_orbitSpace hG hM hD ?_
    rw [hb]
    exact_mod_cast hkb
  · obtain rfl : k = b + 2 := by omega
    refine exists_isOpen_isManifoldWithBoundaryOfDim_orbitSpace_of_isOrientable hG hM hD
      (isClosed_lowDimComponents hG hM (d + 3) n) (fun y hy hyC => ?_)
      (isOrientable_interior_compl_lowDimComponents I hM hMn hK hd horb hT hk)
      (isManifoldWithBoundaryOfDim_compl_lowDimComponents_of_eq I hM hMn hK hd hk) hb
    obtain ⟨c', b', -, hb', -, -⟩ := exists_stratumDim_eq_add I hM hMn y
    rw [mk_mem_lowDimComponents_iff, hb'] at hyC
    rw [hb'] at hy
    have h1 : b' + (d + 3) ≤ n := by exact_mod_cast hyC
    have h2 : b + 1 ≤ b' := by exact_mod_cast hy
    omega

/-- **`M/G - C*` is orientable** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.4.6, p. 189), for `C*` the union of the components of dimension at most `n - d - 4`. -/
theorem isOrientable_interior_compl_lowDimComponents_four (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) [PreconnectedSpace (orbitRel.Quotient G M)]
    {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d)
    (horb : ∀ x : M, IsPreconnected (orbit G x))
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) {k : ℕ} (hk : n = d + k + 1) :
    Cech.IsOrientable ℤ (k + 1)
      ((manifoldBoundary ↥(lowDimComponents G M (d + 4) n)ᶜ k)ᶜ : Set _) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have := hM.metrizableSpace hG
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := M)
  exact (trivialDoubleCoversOn_compl_lowDimComponents_add I hM hMn hK hd horb hT
    (by omega)).isOrientable_compl_manifoldBoundary
      (isManifoldWithBoundaryOfDim_compl_lowDimComponents_four I hM hMn hK hd horb hT hk)

/-- **The orbit space in codimension three** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary IV.4.7, p. 190): if all orbits are connected, `M` has only trivial double
covers and `n - d = 3`, then `M/G` is a `3`-manifold with boundary. -/
theorem isManifoldWithBoundaryOfDim_orbitSpace_codimThree (hM : IsLocallySmooth G M)
    {n : ℕ} (hMn : Cech.IsLocallyEuclidean n M) [PreconnectedSpace (orbitRel.Quotient G M)]
    {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d)
    (horb : ∀ x : M, IsPreconnected (orbit G x))
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) (hn : n = d + 3) :
    IsManifoldWithBoundaryOfDim (orbitRel.Quotient G M) 2 := by
  have h1 := isManifoldWithBoundaryOfDim_compl_lowDimComponents_four I hM hMn hK hd horb hT
    (k := 2) (by omega)
  have h2 : lowDimComponents G M (d + 4) n = ∅ := by
    refine eq_empty_of_forall_notMem fun q hq => ?_
    induction q using Quotient.inductionOn with | h z => ?_
    obtain ⟨c, b, -, hb, -, -⟩ := exists_stratumDim_eq_add I hM hMn z
    rw [mk_mem_lowDimComponents_iff, hb] at hq
    have h3 : b + (d + 4) ≤ n := by exact_mod_cast hq
    omega
  exact (isManifoldWithBoundaryOfDim_congr ((Homeomorph.setCongr
    (by rw [h2, compl_empty])).trans (Homeomorph.Set.univ _))).1 h1

end Main

section Singular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {M : Type} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]
  [PreconnectedSpace (orbitRel.Quotient G M)]

include I

/-- **`H₁(M/G - C*; ℤ₂) = 0` in singular homology** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem IV.4.6, p. 189), for `C*` the union of the components of dimension
at most `n - d - j` of the strata, `j ≥ 3`: if `H₁(M; ℤ₂) = 0` and all orbits are connected, then
`H₁(M/G - C*; ℤ₂) = 0`. -/
theorem isZero_singularHomology_one_compl_lowDimComponents_add (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) {K : Subgroup G} (hK : IsPrincipalIsotropy G M K) {d : ℕ}
    (hd : coveringDim (G ⧸ K) = d) (horb : ∀ x : M, IsPreconnected (orbit G x)) {j : ℕ} (hj : 3 ≤ j)
    (hH1 : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M))) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj
        (TopCat.of ↥(lowDimComponents G M (d + j) n)ᶜ)) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have := hM.metrizableSpace hG
  have hq := MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := M)
  have hCc := isClosed_lowDimComponents hG hM (d + j) n
  set C := lowDimComponents G M (d + j) n
  have hcon := conicalCharts_preimage_lowDimComponents_add I hM hMn hK hd j
  have hPc := hCc.preimage hq.continuous
  have hT := trivialDoubleCoversOn_univ_of_isLocallySmooth I hM
    ((Cech.subsingleton_cohomology_one_iff_isZero_singularHomology hMn).2 hH1)
  -- the part `X` of `M` over the complement of `C*`
  let X := Cech.orbitPreimage (X := M) Cᶜ
  have hXo : IsOpen (X : Set M) := hPc.isOpen_compl
  have hXn : Cech.IsLocallyEuclidean n X := hMn.subtype hXo
  have hXT : Cech.TrivialDoubleCoversOn (univ : Set X) := by
    refine .of_image hXo.isOpenEmbedding_subtypeVal ?_
    rw [image_univ, Subtype.range_coe]
    have h1 := (hcon.mono hj).trivialDoubleCoversOn_diff hPc isOpen_univ hT
    rwa [univ_inter] at h1
  have : SecondCountableTopology X :=
    TopologicalSpace.Subtype.secondCountableTopology (X : Set M)
  have : TopologicalSpace.MetrizableSpace X := IsEmbedding.subtypeVal.metrizableSpace
  have : ParacompactSpace X := by
    let _ := TopologicalSpace.metrizableSpaceMetric X
    infer_instance
  have hMc : IsPreconnected (univ : Set M) := by
    refine isPreconnected_of_isOpenMap hq.isOpenMap isOpen_univ (fun a _ => ⟨?_, subset_univ _⟩) ?_
    · rw [preimage_quotient_mk_singleton]
      exact horb a
    · rw [image_univ, hq.surjective.range_eq]
      exact isPreconnected_univ
  have hXc : IsPreconnected (X : Set M) := by
    have h1 := (hcon.mono (by omega)).isPreconnected_diff hPc isOpen_univ hMc
    rwa [univ_inter] at h1
  obtain ⟨x₀, -⟩ := hK.1
  obtain ⟨V, -, -, -, ⟨x, -, hx⟩, -⟩ :=
    (hcon.mono (by omega)).exists_isConnected hPc x₀ univ_mem
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 ⟨⟨x, hx⟩, hXc⟩
  have := hXn.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have horbX : IsConnected (orbit G (⟨x, hx⟩ : X)) := by
    refine ⟨nonempty_orbit _, (IsInducing.subtypeVal.isPreconnected_image).1 ?_⟩
    convert horb x using 1
    ext y
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g • ⟨x, hx⟩, ⟨g, rfl⟩, rfl⟩
  have h2 := isZero_singularHomology_one_orbitRel_quotient hG ⟨_, horbX⟩
    ((Cech.subsingleton_cohomology_one_iff_isZero_singularHomology hXn).1
      hXT.subsingleton_cohomology_one)
  exact (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
    (ModuleCat.of (ZMod 2) (ZMod 2))).mapIso
      (TopCat.isoOfHomeo (Cech.orbitPreimageQuotientHomeomorph (X := M) Cᶜ))).isZero_iff.1 h2

end Singular

end TopComb

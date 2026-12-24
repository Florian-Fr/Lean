module

public import Mathlib.Topology.Separation.Connected
public import TopComb.TransformationGroups.BrieskornRoundSphere
public import TopComb.TransformationGroups.ExercisesIVTorusFixedPoints
public import TopComb.TransformationGroups.FixedTorusDimension
public import TopComb.TransformationGroups.OneOrbitTypeSphereTorus
public import TopComb.TransformationGroups.OrientableOrbitsExceptional
public import TopComb.TransformationGroups.OverHigherDisksSpheres
public import TopComb.TransformationGroups.PrincipalOrbitOrientation

/-!
# Actions whose principal orbits are even-dimensional spheres: the nonprincipal orbits

The first part of Exercise IV.12 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 223: if a compact Lie group acts locally smoothly on a manifold `M` with
`H₁(M; ℤ₂) = 0` and the principal orbits are spheres `S²ᵏ`, `k ≥ 1`, then the nonprincipal orbits
are stationary points.

Let `T` be a maximal torus of `G` contained in the principal isotropy group `H`. It has at most two
fixed points on `G/H ≅ S²ᵏ`. Let `H ⊆ K = G_x` and let `K' = K` if `K/H` is finite, and the union
`K₀H` of components of `K` otherwise. In both cases `K'/H` contains two fixed points of `T`, so that
`T` has just one fixed point on `G/K'`; since `G/K'` is orientable, it has dimension zero.

* `eq_top_of_forall_smul_mk_eq`: the last step;
* `forall_smul_eq_of_not_isPrincipalOrbit`: the nonprincipal orbits are stationary points.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace Metric Module

open scoped ContDiff

namespace TopComb

section Quotient

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]

omit [TopologicalSpace G] [CompactSpace G] in
/-- The projection `G/H → G/K` for `H ≤ K` is surjective. -/
theorem surjective_quotientMapOfLE {H K : Subgroup G} (h : H ≤ K) :
    Function.Surjective (Subgroup.quotientMapOfLE h) := fun y => by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨(g : G ⧸ H), rfl⟩

omit [CompactSpace G] in
/-- **The projection `G/H → G/K` is an open quotient map**, for `H ≤ K`. -/
theorem isOpenQuotientMap_quotientMapOfLE [IsTopologicalGroup G] {H K : Subgroup G} (h : H ≤ K) :
    IsOpenQuotientMap (Subgroup.quotientMapOfLE h) := by
  refine ⟨surjective_quotientMapOfLE h, continuous_quot_lift _ continuous_quot_mk,
    IsOpenMap.of_comp (f := (QuotientGroup.mk : G → G ⧸ H)) continuous_quot_mk
      QuotientGroup.mk_surjective ?_⟩
  exact QuotientGroup.isOpenMap_coe

omit [CompactSpace G] in
/-- **Cosets of an open subgroup.** For an open subgroup `N` of `K` and `L ≤ K`, the map
`N/(N ∩ L) → K/L` is an open embedding. -/
theorem isOpenEmbedding_subgroup_quotient [IsTopologicalGroup G] {N L : Subgroup G}
    (hN : IsOpen (N : Set G)) :
    IsOpenEmbedding (Quotient.map' (Subtype.val : N → G) (fun a b h => by
      rw [QuotientGroup.leftRel_apply] at h ⊢
      exact h) : N ⧸ L.subgroupOf N → G ⧸ L) := by
  refine .of_continuous_injective_isOpenMap (continuous_subtype_val.quotient_map' _) ?_ ?_
  · intro a b
    refine Quotient.inductionOn₂' a b fun a b h => ?_
    have h1 : ((a : G) : G ⧸ L) = ((b : G) : G ⧸ L) := h
    have h2 : ((a⁻¹ * b : N) : G) ∈ L := QuotientGroup.eq.1 h1
    exact Quotient.sound' (QuotientGroup.leftRel_apply.2 h2)
  · refine IsOpenMap.of_comp (f := (QuotientGroup.mk : N → N ⧸ L.subgroupOf N))
      continuous_quot_mk QuotientGroup.mk_surjective ?_
    exact QuotientGroup.isOpenMap_coe.comp hN.isOpenMap_subtype_val

/-- **Subgroups with two fixed points of a maximal torus.** Let `G` be a compact Lie group and
`T ⊆ H ⊆ K` closed subgroups, where `T` is a maximal torus of `G` and `G/H` is connected and an
integral Čech cohomology sphere of even dimension. If `G/K` is orientable and `K/H` contains a
fixed point `aH ≠ eH` of `T`, then `K = G`. -/
theorem eq_top_of_forall_smul_mk_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H K T : Subgroup G} (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) (hHK : H ≤ K)
    (hT : TauCeti.Lie.IsMaximalTorus T) (hTH : T ≤ H) [PreconnectedSpace (G ⧸ H)] {n : ℕ}
    (hS : Cech.IsIntCohomologySphere (G ⧸ H) n) (hn : Even n)
    (ho : ∀ b, Cech.IsLocallyEuclidean b (G ⧸ K) → Cech.IsOrientable ℤ b (G ⧸ K))
    {a : G} (ha : a ∈ K) (haH : a ∉ H) (haT : ∀ t ∈ T, t • (a : G ⧸ H) = a) : K = ⊤ := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : IsClosed (H : Set G) := hH
  have : IsClosed (K : Set G) := hK
  have hTK := (isMaximalTorusOf_of_isMaximalTorus hG hK hT (hTH.trans hHK)).1
  have hfin : Finite (fixedPoints T (G ⧸ H)) := finite_fixedPoints_quotient hG hH hT hTH
  have h2 := (nonempty_fixedPoints_and_natCard_le_two hG (isLocallySmooth_quotient hH) hS hn
    hT.isTorus).2 hfin
  have h1 : ∀ t ∈ T, t • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := fun t ht => by
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq, inv_one,
      one_mul]
    exact hTH ht
  let p : fixedPoints T (G ⧸ H) := ⟨((1 : G) : G ⧸ H), fun t => h1 t t.2⟩
  let q : fixedPoints T (G ⧸ H) := ⟨(a : G ⧸ H), fun t => haT t t.2⟩
  have hpq : p ≠ q := fun h => haH (by
    simpa using QuotientGroup.eq.1 (congrArg Subtype.val h))
  have hall : ∀ z : fixedPoints T (G ⧸ H), z = p ∨ z = q := by
    intro z
    by_contra hz
    push Not at hz
    have := Fintype.ofFinite (fixedPoints T (G ⧸ H))
    classical
    have h3 : ({p, q, z} : Finset (fixedPoints T (G ⧸ H))).card = 3 :=
      Finset.card_eq_three.2 ⟨p, q, z, hpq, hz.1.symm, hz.2.symm, rfl⟩
    have h4 := Finset.card_le_univ ({p, q, z} : Finset (fixedPoints T (G ⧸ H)))
    rw [h3, ← Nat.card_eq_fintype_card] at h4
    omega
  have hsing : fixedPoints T (G ⧸ K) = {((1 : G) : G ⧸ K)} := by
    refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 fun t => ?_)
    · obtain ⟨g, hg, rfl⟩ := exists_mk_eq_of_forall_smul_eq hG hK hTK hTH fun t ht => hy ⟨t, ht⟩
      rw [mem_singleton_iff, eq_comm, QuotientGroup.eq, inv_one, one_mul]
      rcases hall ⟨(g : G ⧸ H), fun t => hg t t.2⟩ with h | h
      · have h5 := hHK (QuotientGroup.eq.1 (congrArg Subtype.val h))
        simpa using h5
      · have h5 := hHK (QuotientGroup.eq.1 (congrArg Subtype.val h))
        simpa using K.mul_mem ha (K.inv_mem h5)
    · change (t : G) • ((1 : G) : G ⧸ K) = _
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq, inv_one,
        one_mul]
      exact hTH.trans hHK t.2
  obtain ⟨b, -, hb⟩ := exists_coveringDim_quotient_eq hG hK
  have hbM : Cech.IsLocallyEuclidean b (G ⧸ K) := Cech.isLocallyEuclidean_iff.2 hb
  have := hbM.secondCountableTopology_of_compactSpace
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · have hmap := (isOpenQuotientMap_quotientMapOfLE hHK).continuous
    have hconn : PreconnectedSpace (G ⧸ K) :=
      (surjective_quotientMapOfLE hHK).denseRange.preconnectedSpace hmap
    have hdisc : DiscreteTopology (G ⧸ K) :=
      discreteTopology_iff_isOpen_singleton.2 fun q => (hb q).isOpen_singleton
    exact QuotientGroup.subsingleton_iff.1 PreconnectedSpace.trivial_of_discrete
  · exact absurd hsing (fixedPoints_ne_singleton_of_isTorus hG (isLocallySmooth_quotient hK) hb0
      hbM (ho b hbM) hT.isTorus _)

end Quotient

section Slices

universe u

/-- **Principal orbits are homeomorphic.** -/
theorem nonempty_orbit_homeomorph {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X] {y z : X}
    (h : OrbitType.mk (stabilizer G y) = OrbitType.mk (stabilizer G z)) :
    Nonempty (orbit G y ≃ₜ orbit G z) := by
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 h
  have h1 : stabilizer G (a • y) = stabilizer G z := by
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact ha
  have e₁ := quotientStabilizerHomeomorphOrbit (G := G) (a • y)
  rw [h1, orbit_smul] at e₁
  exact ⟨e₁.symm.trans (quotientStabilizerHomeomorphOrbit z)⟩

/-- **A torus fixes the points of a finite invariant set.** If a connected subgroup `T ≤ K` acts
on `G/H`, where `H ≤ K` has finite index in `K`, then `T` fixes all cosets `aH`, `a ∈ K`. -/
theorem smul_mk_eq_of_finiteIndex {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H K T : Subgroup G} (hH : IsClosed (H : Set G))
    (hT : IsPreconnected (T : Set G)) (hTK : T ≤ K) (hfin : (H.subgroupOf K).FiniteIndex) {a : G}
    (ha : a ∈ K) {t : G} (ht : t ∈ T) : t • (a : G ⧸ H) = a := by
  have : IsClosed (H : Set G) := hH
  have h1 : IsPreconnected ((fun t : G => t • (a : G ⧸ H)) '' (T : Set G)) :=
    hT.image _ (continuous_quotient_mk'.comp
      (continuous_id.mul continuous_const)).continuousOn
  have h2 : ((fun t : G => t • (a : G ⧸ H)) '' (T : Set G)).Finite := by
    have := Subgroup.finite_quotient_of_finiteIndex (H := H.subgroupOf K)
    refine (finite_range (Quotient.map' (Subtype.val : K → G) (fun a b h => by
      rw [QuotientGroup.leftRel_apply] at h ⊢
      exact h) : K ⧸ H.subgroupOf K → G ⧸ H)).subset ?_
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨((⟨s * a, K.mul_mem (hTK hs) ha⟩ : K) : K ⧸ H.subgroupOf K), rfl⟩
  have h3 : ((fun t : G => t • (a : G ⧸ H)) '' (T : Set G)).Subsingleton := by
    by_contra hcon
    exact h1.infinite_of_nontrivial (not_subsingleton_iff.1 hcon) h2
  simpa using h3 ⟨t, ht, rfl⟩ ⟨1, T.one_mem, rfl⟩

/-- **A second fixed point of a torus on a principal orbit of an orthogonal action.** Let `K` be a
compact Lie group acting on `ℝᵐ` by `ρ : K → O(m)`, let `v` be a point on a principal orbit with
`K/K_v` infinite and let `T ⊆ K_v` be a torus. Then there is an `a` in the identity component of
`K`, `a ∉ K_v`, such that `T` fixes the coset `a K_v`. -/
theorem exists_mem_connectedComponentOfOne_smul_mk_eq {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    {m : ℕ}
    (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ) {v : EuclideanSpace ℝ (Fin m)}
    (hv : letI := orthogonalMulAction ρ; IsPrincipalOrbit K v)
    (hfin : letI := orthogonalMulAction ρ; ¬(stabilizer K v).FiniteIndex) {T : Subgroup K}
    (hT : TauCeti.Lie.IsTorus T) (hTv : letI := orthogonalMulAction ρ; T ≤ stabilizer K v) :
    letI := orthogonalMulAction ρ
    ∃ a ∈ Subgroup.connectedComponentOfOne K, a ∉ stabilizer K v ∧
      ∀ t ∈ T, t • (a : K ⧸ stabilizer K v) = a := by
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  have := hK.t2Space
  have := locallyConnectedSpace_of_isFiniteDimRealLieGroup hK
  set L := stabilizer K v with hL
  set N := Subgroup.connectedComponentOfOne K with hN
  have hLc : IsClosed (L : Set K) := isClosed_stabilizer_of_continuousSMul v
  have hNo : IsOpen (N : Set K) := isOpen_connectedComponent
  have hNc : IsClosed (N : Set K) := isClosed_connectedComponent
  have : IsClosed (L : Set K) := hLc
  obtain ⟨c, -, hc⟩ := exists_coveringDim_quotient_eq hK hLc
  have hcM : Cech.IsLocallyEuclidean c (K ⧸ L) := Cech.isLocallyEuclidean_iff.2 hc
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · have hdisc : DiscreteTopology (K ⧸ L) :=
        discreteTopology_iff_isOpen_singleton.2 fun q => (hc q).isOpen_singleton
      have : Finite (K ⧸ L) := finite_of_compact_of_discrete
      exact absurd Subgroup.finiteIndex_of_finite_quotient hfin
    · exact h
  have hor : Cech.IsOrientable ℤ c (K ⧸ L) :=
    .of_homeomorph (quotientStabilizerHomeomorphOrbit v)
      (isOrientable_orbit_orthogonal hK ρ hρ ℤ hv
        (hcM.homeomorph (quotientStabilizerHomeomorphOrbit v)))
  -- the action of the identity component `N` on `N/(N ∩ L)`
  have hemb := isOpenEmbedding_subgroup_quotient (L := L) hNo
  let φ := hemb.isEmbedding.toHomeomorph
  have hNL := isFiniteDimRealLieGroup_subgroup_of_isClosed hK N hNc
  have : CompactSpace N := isCompact_iff_compactSpace.1 hNc.isCompact
  have hLN : IsClosed (L.subgroupOf N : Set N) := hLc.preimage continuous_subtype_val
  have : IsClosed (L.subgroupOf N : Set N) := hLN
  have hXM : Cech.IsLocallyEuclidean c (N ⧸ L.subgroupOf N) :=
    (hcM.subtype hemb.isOpen_range).homeomorph φ.symm
  have hXo : Cech.IsOrientable ℤ c (N ⧸ L.subgroupOf N) :=
    (hor.subtype hemb.isOpen_range).of_homeomorph φ
  have := hXM.secondCountableTopology_of_compactSpace
  have hTN : T ≤ N := hT.isConnected.isPreconnected.subset_connectedComponent T.one_mem
  have hne := fixedPoints_ne_singleton_of_isTorus hNL (isLocallySmooth_quotient hLN) hc0 hXM hXo
    (hT.subgroupOf hTN) ((1 : N) : N ⧸ L.subgroupOf N)
  obtain ⟨y, hy, hy1⟩ : ∃ y ∈ fixedPoints (T.subgroupOf N) (N ⧸ L.subgroupOf N),
      y ≠ ((1 : N) : N ⧸ L.subgroupOf N) := by
    by_contra! hcon
    refine hne (Subset.antisymm hcon (singleton_subset_iff.2 fun t => ?_))
    change (t : N) • ((1 : N) : N ⧸ L.subgroupOf N) = _
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq, inv_one,
      one_mul]
    exact hTv t.2
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
  refine ⟨a, a.2, fun haL => hy1 ?_, fun t ht => ?_⟩
  · rw [eq_comm, QuotientGroup.eq, inv_one, one_mul]
    exact haL
  · have h1 : (⟨t, hTN ht⟩ : N) • (a : N ⧸ L.subgroupOf N) = a := hy ⟨⟨t, hTN ht⟩, ht⟩
    rw [MulAction.Quotient.smul_coe, QuotientGroup.eq] at h1 ⊢
    exact h1

end Slices

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [MulAction G M]
  [ContinuousSMul G M]

/-- **A maximal torus in the principal isotropy group.** If a compact Lie group `G` acts
transitively on `G/H`, `H` closed, and `G/H` is an integral Čech cohomology sphere of even
dimension, then `H` contains a maximal torus of `G`. -/
theorem exists_isMaximalTorus_le {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G} (hH : IsClosed (H : Set G))
    {n : ℕ} (hS : Cech.IsIntCohomologySphere (G ⧸ H) n) (hn : Even n) :
    ∃ T : Subgroup G, TauCeti.Lie.IsMaximalTorus T ∧ T ≤ H := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : IsClosed (H : Set G) := hH
  obtain ⟨T, hT, -⟩ := exists_isMaximalTorusOf_le_of_isTorus hG (K := ⊤) isClosed_univ
    TauCeti.Lie.isTorus_bot bot_le
  obtain ⟨y, hy⟩ := (nonempty_fixedPoints_and_natCard_le_two hG (isLocallySmooth_quotient hH) hS hn
    hT.isTorus).1
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  refine ⟨T.map (MulAut.conj g⁻¹).toMonoidHom, ?_, ?_⟩
  · have h1 := hT.map_conj g⁻¹
    rw [map_conj_top] at h1
    exact isMaximalTorusOf_top_iff.1 h1
  · rintro _ ⟨t, ht, rfl⟩
    have h1 : t • (g : G ⧸ H) = g := hy ⟨t, ht⟩
    rw [MulAction.Quotient.smul_coe, eq_comm, QuotientGroup.eq] at h1
    simpa [mul_assoc] using h1

include I

/-- **The nonprincipal orbits are stationary points** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise IV.12, p. 223, first part). Let a compact Lie group `G` act
locally smoothly on `M`, Hausdorff, second countable and locally Euclidean of dimension `n`, with
`M/G` connected, and suppose that `M` has only trivial double covers. If a principal orbit is
homeomorphic to the sphere `S²ᵏ`, `k ≥ 1`, then every point of `M` that is not on a principal orbit
is fixed by `G`. -/
theorem forall_smul_eq_of_not_isPrincipalOrbit (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) [PreconnectedSpace (orbitRel.Quotient G M)]
    (hT0 : Cech.TrivialDoubleCoversOn (univ : Set M)) {z : M} (hz : IsPrincipalOrbit G z) {k : ℕ}
    (hk : 1 ≤ k) (e : orbit G z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1) {x : M}
    (hx : ¬IsPrincipalOrbit G x) (g : G) : g • x = x := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have := hG.t2Space
  -- all principal orbits are spheres, and all orbits are connected
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1) :=
    simplyConnectedSpace_euclideanSphere (by omega)
  have horbP : ∀ {y : M}, IsPrincipalOrbit G y →
      Nonempty (G ⧸ stabilizer G y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1) := by
    intro y hy
    obtain ⟨e₁⟩ := nonempty_orbit_homeomorph (IsPrincipalIsotropy.mk_eq hy hz)
    exact ⟨((quotientStabilizerHomeomorphOrbit y).trans e₁).trans e⟩
  have hconn : ∀ {y : M}, IsPrincipalOrbit G y → PreconnectedSpace (G ⧸ stabilizer G y) := by
    intro y hy
    obtain ⟨e₁⟩ := horbP hy
    exact e₁.symm.surjective.denseRange.preconnectedSpace e₁.symm.continuous
  have horb : ∀ y : M, IsPreconnected (orbit G y) := by
    intro y
    obtain ⟨H', hH', hle⟩ := IsPrincipalIsotropy.exists_le hz y
    obtain ⟨y', rfl⟩ := hH'.1
    have := hconn hH'
    have h1 : PreconnectedSpace (G ⧸ stabilizer G y) :=
      (surjective_quotientMapOfLE hle).denseRange.preconnectedSpace
        (isOpenQuotientMap_quotientMapOfLE hle).continuous
    have h2 : PreconnectedSpace (orbit G y) :=
      (quotientStabilizerHomeomorphOrbit y).surjective.denseRange.preconnectedSpace
        (quotientStabilizerHomeomorphOrbit y).continuous
    exact isPreconnected_iff_preconnectedSpace.2 h2
  -- a principal point `y` in a linear slice at `x`
  obtain ⟨S, hS, m, ρ, ψ, hρ, hψ⟩ := hM x
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  have hKc : IsClosed (stabilizer G x : Set G) := isClosed_stabilizer_of_continuousSMul x
  have hKL := isFiniteDimRealLieGroup_stabilizer hG x
  have : CompactSpace (stabilizer G x) := compactSpace_stabilizer _
  obtain ⟨L, hL, -⟩ := exists_isPrincipalIsotropy_orthogonal ρ hKL hρ
  obtain ⟨v, rfl⟩ := hL.1
  have hyp : IsPrincipalOrbit G (ψ.symm v : M) :=
    (isPrincipalOrbit_coe_symm_iff ρ ψ hG hM hS hρ hψ v).1 hL
  have hstab := stabilizer_coe_symm ψ hS hψ v
  set y : M := (ψ.symm v : M) with hy
  have hHc : IsClosed (stabilizer G y : Set G) := isClosed_stabilizer_of_continuousSMul y
  have hle : stabilizer G y ≤ stabilizer G x := hstab ▸ Subgroup.map_subtype_le _
  have hsub : (stabilizer G y).subgroupOf (stabilizer G x) = stabilizer (stabilizer G x) v := by
    rw [hstab, subgroupOf_map_subtype_self]
  obtain ⟨eS⟩ := horbP hyp
  have := hconn hyp
  have hSph : Cech.IsIntCohomologySphere (G ⧸ stabilizer G y) (2 * k) :=
    (Cech.isIntCohomologySphere_sphere (by omega) (by simp)).of_homeomorph eS.symm
  obtain ⟨T, hT, hTH⟩ := exists_isMaximalTorus_le hG hHc hSph (even_two_mul k)
  suffices h : stabilizer G x = ⊤ from mem_stabilizer_iff.1 (h ▸ Subgroup.mem_top g)
  by_cases hfin : ((stabilizer G y).subgroupOf (stabilizer G x)).FiniteIndex
  · -- `K/H` is finite
    obtain ⟨a, ha, haH⟩ : ∃ a ∈ stabilizer G x, a ∉ stabilizer G y := by
      by_contra! hcon
      exact hx ((isPrincipalOrbit_iff_eq hyp hle).2 (le_antisymm hle hcon))
    refine eq_top_of_forall_smul_mk_eq hG hHc hKc hle hT hTH hSph (even_two_mul k) (fun b hb => ?_)
      ha haH fun t ht => smul_mk_eq_of_finiteIndex hHc hT.isTorus.isConnected.isPreconnected
        (hTH.trans hle) hfin ha ht
    have hfinq := Subgroup.finite_quotient_of_finiteIndex
      (H := (stabilizer G y).subgroupOf (stabilizer G x))
    obtain ⟨d, hd, -⟩ := exists_coveringDim_quotient_eq hG hHc
    have hdx : coveringDim (orbit G x) = d := by
      rw [coveringDim_orbit, ← (finite_quotient_iff_coveringDim_eq hG hHc hKc hle).1.1 hfinq, hd]
    obtain ⟨h1, h2⟩ := isOrientable_orbit_of_coveringDim_eq I hM hMn horb hT0 hyp hd hdx
    have h3 := h1.homeomorph (quotientStabilizerHomeomorphOrbit x).symm
    obtain rfl := hb.eq h3
    exact h2.of_homeomorph (quotientStabilizerHomeomorphOrbit x)
  · -- `K/H` is infinite
    rw [hsub] at hfin
    have hTT : TauCeti.Lie.IsTorus (T.subgroupOf (stabilizer G x)) :=
      hT.isTorus.subgroupOf (hTH.trans hle)
    obtain ⟨a, haN, haL, haT⟩ := exists_mem_connectedComponentOfOne_smul_mk_eq hKL ρ hρ hL hfin hTT
      (hsub ▸ Subgroup.comap_mono hTH)
    have hmem : ∀ k : stabilizer G x, k ∈ stabilizer (stabilizer G x) v ↔
        (k : G) ∈ stabilizer G y := fun k => by
      rw [← hsub]
      rfl
    have := locallyConnectedSpace_of_isFiniteDimRealLieGroup hKL
    set N := Subgroup.connectedComponentOfOne (stabilizer G x) with hN
    let P : Subgroup (stabilizer G x) := N ⊔ stabilizer (stabilizer G x) v
    have hPo : IsOpen (P : Set (stabilizer G x)) :=
      Subgroup.isOpen_mono (le_sup_left : N ≤ P) isOpen_connectedComponent
    have hPc : IsClosed ((P.map (stabilizer G x).subtype : Subgroup G) : Set G) :=
      hKc.isClosedEmbedding_subtypeVal.isClosedMap _ (P.isClosed_of_isOpen hPo)
    have hHP : stabilizer G y ≤ P.map (stabilizer G x).subtype := by
      rw [hstab]
      exact Subgroup.map_mono le_sup_right
    have hop := isOpenQuotientMap_quotientMapOfLE hHP
    have hcov : Cech.TrivialDoubleCoversOn (univ : Set (G ⧸ stabilizer G y)) := by
      refine .of_image eS.isOpenEmbedding ?_
      have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1) :=
        ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (2 * k))) _
      rw [image_univ, eS.surjective.range_eq]
      exact Cech.trivialDoubleCoversOn_univ_of_simplyConnected _
    have hfib : ∀ q : G ⧸ P.map (stabilizer G x).subtype,
        IsPreconnected (Subgroup.quotientMapOfLE hHP ⁻¹' {q}) := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have h1 : IsPreconnected ((fun k : stabilizer G x => ((g * k : G) : G ⧸ stabilizer G y)) ''
          (N : Set (stabilizer G x))) :=
        isPreconnected_connectedComponent.image _ (continuous_quotient_mk'.comp
          (continuous_const.mul continuous_subtype_val)).continuousOn
      convert h1 using 1
      ext q
      obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective q
      simp only [mem_preimage, Subgroup.quotientMapOfLE_apply_mk, mem_singleton_iff, mem_image,
        SetLike.mem_coe]
      constructor
      · intro h
        obtain ⟨p, hp, hpg⟩ := QuotientGroup.eq.1 h.symm
        obtain ⟨n, hn, l, hl, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hp
        refine ⟨n, hn, QuotientGroup.eq.2 ?_⟩
        have h2 : (g * n : G)⁻¹ * g' = l := by
          have h3 : ((n : G) * l) = g⁻¹ * g' := hpg
          rw [mul_inv_rev, mul_assoc, ← h3, inv_mul_cancel_left]
        rw [h2]
        exact (hmem l).1 hl
      · rintro ⟨n, hn, h⟩
        rw [← Subgroup.quotientMapOfLE_apply_mk hHP, ← h, Subgroup.quotientMapOfLE_apply_mk,
          eq_comm, QuotientGroup.eq, inv_mul_cancel_left]
        exact ⟨n, le_sup_left (a := N) hn, rfl⟩
    have hP : P.map (stabilizer G x).subtype = ⊤ := by
      refine eq_top_of_forall_smul_mk_eq hG hHc hPc hHP hT hTH hSph (even_two_mul k)
        (fun b hb => ?_) (a := a) ⟨a, le_sup_left (a := N) haN, rfl⟩ (fun h => haL ((hmem a).2 h))
        fun t ht => ?_
      · have : IsClosed ((P.map (stabilizer G x).subtype : Subgroup G) : Set G) := hPc
        exact (Cech.TrivialDoubleCoversOn.of_isOpenQuotientMap hop isOpen_univ (fun q _ => hfib q)
          (by rwa [preimage_univ])).isOrientable hb
      · have h1 := haT ⟨t, hle (hTH ht)⟩ ht
        rw [MulAction.Quotient.smul_coe, QuotientGroup.eq, hmem] at h1
        rw [MulAction.Quotient.smul_coe, QuotientGroup.eq]
        exact h1
    exact top_le_iff.1 (hP ▸ Subgroup.map_subtype_le P)

end Main

end TopComb

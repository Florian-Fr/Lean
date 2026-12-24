module

public import TopComb.TransformationGroups.CodimensionTwoCorners
public import TopComb.TransformationGroups.LocallySmoothRestrict
public import TopComb.TransformationGroups.NonprincipalConnected
public import TopComb.TransformationGroups.SurfaceOrbitSpaceDisk
public import TopComb.TransformationGroups.SurfaceOrbitSpaceSeparation

@[expose] public section

/-!
# Orbits of codimension two on acyclic manifolds: isotropy groups near a point

Preparations for Theorem IV.8.5 (p. 208) of G. E. Bredon, *Introduction to Compact Transformation
Groups*, on the actions of a compact Lie group `G` on an acyclic manifold `M` with orbits of
codimension two.

* `TopComb.trivialTorsorsOn_orbitSpace_of_isModCohomologyDisk`: principal `ℤ_p`-bundles over `M/G`
  are trivial.
* `TopComb.eventually_coveringDim_lt_or_stabilizer_le`: if `G` is connected, a point `y` near `z`
  with `G_y ⊆ G_z` has an orbit of larger dimension or the isotropy group `G_z`.
* `TopComb.eventually_coveringDim_lt_or_forall_connectedComponent`: the form of this for groups that
  need not be connected.
* `TopComb.coveringDim_orbit_connectedComponentOfOne`: `dim G₀(x) = dim G(x)`.
-/

noncomputable section

open Set Filter Topology MulAction Function Module TauCeti.Lie
open scoped ContDiff Manifold

namespace TopComb

universe u

section Group

variable {G : Type*} [Group G] [TopologicalSpace G]

variable [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
include hG

/-- **Orbits of the identity component** have the dimension of the orbits of the group. -/
theorem coveringDim_orbit_connectedComponentOfOne [IsTopologicalGroup G] {X : Type*}
    [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] (x : X) :
    coveringDim (orbit (Subgroup.connectedComponentOfOne G) x) = coveringDim (orbit G x) := by
  have := hG.t2Space
  set H := Subgroup.connectedComponentOfOne G
  have hHc : IsClosed (H : Set G) := isClosed_connectedComponent
  have : CompactSpace H := isCompact_iff_compactSpace.1 hHc.isCompact
  have hc := isClosed_stabilizer_of_continuousSMul (G := G) x
  obtain ⟨b, hb, hbe⟩ := exists_coveringDim_quotient_eq hG hc
  have hHo : IsOpen (H : Set G) := hG.isOpen_connectedComponent 1
  have he := isOpenEmbedding_subgroupCosetMap hHo (stabilizer G x)
  have h1 : ∀ q : H ⧸ (stabilizer G x).subgroupOf H, IsLocallyEuclideanAt q b := fun q =>
    .of_map he (hbe _)
  have := he.isEmbedding.t2Space
  have := (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt fun q => ⟨b, h1 q⟩).1
  rw [coveringDim_orbit, coveringDim_orbit, hb]
  have h2 : stabilizer H x = (stabilizer G x).subgroupOf H := Subgroup.ext fun _ => Iff.rfl
  rw [h2]
  exact coveringDim_eq_of_forall_isLocallyEuclideanAt h1

end Group

section TrivialTorsors

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {M : Type u} [TopologicalSpace M] [T2Space M]
  [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M) {n : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ParacompactSpace M]
include hG hM n

/-- **Principal bundles over the orbit space of an acyclic manifold.** Let a compact Lie group `G`,
connected or not, act locally smoothly on a manifold `M` that is mod `p` acyclic for every prime
`p`. Then `M/G` has only trivial principal `ℤ_p`-bundles. For the proof let `χ : G → ℤ_p` have an
open kernel that contains all isotropy groups. If `χ ≠ 1`, then for a maximal torus `T` some
extension `Q ⊆ N(T)` of a `q`-group by `T` is not contained in the kernel, but `Q` has a fixed point
by Smith theory. -/
theorem trivialTorsorsOn_orbitSpace_of_isModCohomologyDisk
    (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) {p : ℕ} (hp : p.Prime) :
    Cech.TrivialTorsorsOn (ZMod p) (univ : Set (orbitRel.Quotient G M)) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hdisk : ∀ {q : ℕ} (_ : q.Prime) {X : Type u} [TopologicalSpace X],
      Cech.IsModCohomologyDisk q X ∅ 0 → ConnectedSpace X := fun {q} hq {X} _ h => by
    have := Fact.mk hq
    exact h.connectedSpace
  have := hdisk hp (hacyc p hp)
  have hT : Cech.TrivialTorsorsOn (ZMod p) (univ : Set M) := by
    have := Fact.mk hp
    refine Cech.trivialTorsorsOn_of_subsingleton_cohomology_one (R := ZMod p) ?_
    have h := hacyc p hp 1
    rw [ite_eq_right one_ne_zero, Nat.cast_zero] at h
    exact rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp h)
  refine Cech.trivialTorsorsOn_orbitSpace hT fun χ hχ hle => ?_
  by_contra hne
  have h0 : ∀ g ∈ connectedComponent (1 : G), χ g = 1 := fun g hg =>
    IsClopen.connectedComponent_subset
      (⟨χ.ker.isClosed_of_isOpen hχ, hχ⟩ : IsClopen (χ.ker : Set G)) (one_mem χ.ker) hg
  obtain ⟨T, hTt, hTm⟩ : ∃ T : Subgroup G, IsTorus T ∧ IsMaximalTorus T := by
    obtain ⟨T, hT, h1, hd⟩ := exists_isTorus_coveringDim_eq_lieRank hG ⊤
    exact ⟨T, hT, isMaximalTorusOf_top_iff.1
      ((isMaximalTorusOf_iff_coveringDim_eq hG isClosed_univ).2 ⟨hT, le_top, hd⟩)⟩
  set N := Subgroup.normalizer (T : Set G)
  have hTχ : T ≤ χ.ker := fun g hg => h0 g
    (hTt.isConnected.isPreconnected.subset_connectedComponent (one_mem T) hg)
  have hN : ¬N ≤ χ.ker ⊓ N := fun h => hne (MonoidHom.ext fun g => by
    obtain ⟨c, hc, hcg⟩ := exists_mem_connectedComponent_map_conj_eq hG hTm g
    have h1 : c⁻¹ * g ∈ N := by
      refine (mem_normalizer_iff_forall_conj_mem hTt.isClosed).2 fun t ht => ?_
      have h2 : g * t * g⁻¹ ∈ T.map (MulAut.conj c).toMonoidHom := hcg ▸ ⟨t, ht, rfl⟩
      obtain ⟨t', ht', h3⟩ := h2
      have h4 : c * t' * c⁻¹ = g * t * g⁻¹ := h3
      have h5 : c⁻¹ * g * t * (c⁻¹ * g)⁻¹ = t' := by
        rw [show c⁻¹ * g * t * (c⁻¹ * g)⁻¹ = c⁻¹ * (g * t * g⁻¹) * c by group, ← h4]
        group
      rwa [h5]
    have h2 : χ (c⁻¹ * g) = 1 := (h h1).1
    rwa [map_mul, map_inv, h0 c hc, inv_one, one_mul] at h2)
  have hfin := (isMaximalTorusOf_top_iff.2 hTm).relIndex_inf_normalizer_ne_zero hG isClosed_univ
  rw [top_inf_eq] at hfin
  obtain ⟨q, k, hq, Q, hTQ, hQN, hk, hdvd⟩ := exists_relIndex_eq_pow_not_dvd
    (le_inf hTχ Subgroup.le_normalizer) inf_le_right le_rfl hfin hN
  have := Fact.mk hq
  have hQ : IsTorusByPGroup q Q T := ⟨hTt, hTQ, hQN, k, hk⟩
  have := hdisk hq (hQ.isModCohomologyDisk hG hM (n := n) (hacyc q hq))
  obtain ⟨x, hx⟩ := (inferInstance : Nonempty (fixedPoints Q M))
  have hQχ : Q ≤ χ.ker ⊓ N := le_inf (fun g hg => hle x (hx ⟨g, hg⟩)) hQN
  exact hdvd (hk ▸ Dvd.intro _ (Subgroup.relIndex_mul_relIndex T Q _ hTQ hQχ))

end TrivialTorsors

section Connected

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [ConnectedSpace G] {M : Type u} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [NoncompactSpace M] [MulAction G M] [ContinuousSMul G M]
  (hM : IsLocallySmooth G M) {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) {K : Subgroup G}
  (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d) (hn : n = d + 2)
include I hM n hacyc hK hd hn

/-- **Isotropy groups near a point.** Let a compact connected Lie group act locally smoothly on an
acyclic `n`-manifold with principal orbits of dimension `n - 2`. If `y` is near `z` and
`G_y ⊆ G_z`, then the orbit of `y` has larger dimension than that of `z`, or `G_y = G_z`. There are
no exceptional orbits, by `TopComb.exists_prime_not_trivialTorsorsOn`; at a corner of the boundary
of `M/G` this is Lemma IV.8.4 of Bredon, *Introduction to Compact Transformation Groups*. -/
theorem eventually_coveringDim_lt_or_stabilizer_le (z : M) :
    ∀ᶠ y in 𝓝 z, stabilizer G y ≤ stabilizer G z →
      coveringDim (orbit G z) < coveringDim (orbit G y) ∨ stabilizer G z ≤ stabilizer G y := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hMn : Cech.IsLocallyEuclidean n M := Cech.isLocallyEuclidean_iff.2 fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x
  have : ConnectedSpace M := by
    have := Fact.mk Nat.prime_two
    exact (hacyc 2 Nat.prime_two).connectedSpace
  have : ConnectedSpace (orbitRel.Quotient G M) :=
    Quotient.mk_surjective.connectedSpace continuous_quotient_mk'
  have : NoncompactSpace (orbitRel.Quotient G M) :=
    not_compactSpace_iff.1 fun h => not_compactSpace_iff.2 ‹NoncompactSpace M›
      (compactSpace_iff_orbitRel_quotient.2 h)
  have := hM.metrizableSpace hG
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := M)
  have hD := dense_isLocallyEuclideanAt_orbitSpace hG hM (Cech.isLocallyEuclidean_iff.1 hMn) hK hd
  rw [show n - d = 2 by omega] at hD
  have hX := isManifoldWithBoundaryOfDim_orbitSpace_codimTwo hG hM hD
  have horb : ∀ x : M, IsPreconnected (orbit G x) := fun x =>
    isPreconnected_range (continuous_id.smul continuous_const)
  have hT : ∀ p : ℕ, p.Prime → Cech.TrivialTorsorsOn (ZMod p) (univ : Set M) := fun p hp => by
    have := Fact.mk hp
    refine Cech.trivialTorsorsOn_of_subsingleton_cohomology_one (R := ZMod p) ?_
    have h := hacyc p hp 1
    rw [ite_eq_right one_ne_zero, Nat.cast_zero] at h
    exact rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp h)
  have hSE : {x : M | IsSpecialExceptionalOrbit G x} = ∅ :=
    eq_empty_of_forall_notMem (not_isSpecialExceptionalOrbit_of_trivialDoubleCovers I hM hMn horb
      (hT 2 Nat.prime_two))
  -- there are no exceptional orbits
  have hex : ∀ x : M, ¬IsExceptionalOrbit G x := fun x hx => by
    have hxb : Quotient.mk (orbitRel G M) x ∉ manifoldBoundary (orbitRel.Quotient G M) 1 := by
      intro h
      have h1 := mk_mem_closure_of_isExceptionalOrbit hG hM hD hx h
      rw [hSE, image_empty, closure_empty] at h1
      exact h1
    obtain ⟨p, hp, h⟩ := exists_prime_not_trivialTorsorsOn I hM hMn hK hd hn hx hxb (by
      rcases (manifoldBoundary (orbitRel.Quotient G M) 1).eq_empty_or_nonempty with hb | hb
      · obtain ⟨e⟩ := Surface.nonempty_homeomorph_complex_of_trivialDoubleCovers hX hb
          (trivialTorsorsOn_orbitSpace_of_isModCohomologyDisk hG hM (n := n) hacyc Nat.prime_two)
        exact Surface.exists_isWindingAt_of_homeomorph
          (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.trans e.symm) _
      · exact Surface.exists_isWindingAt hX hb hxb)
    exact h (hT p hp)
  have hcl : ∀ x : M, IsClosed (stabilizer G x : Set G) := isClosed_stabilizer_of_continuousSMul
  have heq : ∀ y, stabilizer G y ≤ stabilizer G z → orbitTypeOf G z = orbitTypeOf G y →
      stabilizer G z ≤ stabilizer G y := fun y h1 h2 => by
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 h2
    exact (eq_of_le_of_map_conj_eq (hcl y) h1 ha).le
  have hprinc : ∀ y, ¬IsPrincipalOrbit G y → IsSingularOrbit G y := fun y hy =>
    (hK.trichotomy hG y).elim (fun h => absurd h.1 hy) fun h =>
      h.elim (fun h => absurd h.2.1 (hex y)) fun h => h.2.2
  by_cases hz : IsPrincipalOrbit G z
  · refine .of_forall fun y hy => Or.inr (heq y hy ?_)
    exact orbitType_mk_eq_of_le_of_le (hcl z) (orbitType_mk_le_mk_iff.2 (hz.2 y))
      (orbitType_mk_le_mk_iff.2 ⟨1, by
        rintro _ ⟨g, hg, rfl⟩
        simpa using hy hg⟩)
  have hπ : Tendsto (Quotient.mk (orbitRel G M)) (𝓝 z) (𝓝 (Quotient.mk _ z)) :=
    continuous_quotient_mk'.continuousAt
  have hzb := mk_mem_manifoldBoundary_of_isSingularOrbit hG hM hD (hprinc z hz)
  by_cases hC : Quotient.mk (orbitRel G M) z ∈ orbitTypeCorners G M
  · obtain ⟨U, hU, hUy⟩ := coveringDim_orbit_lt_of_mem_orbitTypeCorners hG hM hD hC
      (by rw [hSE, image_empty, closure_empty]; exact notMem_empty _)
    filter_upwards [hπ hU] with y hy hyz
    by_cases hq : Quotient.mk (orbitRel G M) y = Quotient.mk _ z
    · exact Or.inr (heq y hyz (congrArg (orbitStructure G) hq.symm))
    · exact Or.inl (hUy y hy hq)
  · have h1 : ∀ᶠ q in 𝓝 (Quotient.mk (orbitRel G M) z),
        q ∈ manifoldBoundary (orbitRel.Quotient G M) 1 →
          orbitStructure G q = orbitStructure G (Quotient.mk _ z) := by
      have h2 : ¬∃ᶠ q in 𝓝 (Quotient.mk (orbitRel G M) z),
        q ∈ manifoldBoundary (orbitRel.Quotient G M) 1 ∧
          orbitStructure G q ≠ orbitStructure G (Quotient.mk _ z) := fun h => hC ⟨hzb, h⟩
      filter_upwards [not_frequently.1 h2] with q hq hqb
      by_contra h
      exact hq ⟨hqb, h⟩
    filter_upwards [hπ h1] with y hy hyz
    by_cases hyp : IsPrincipalOrbit G y
    · left
      rw [coveringDim_orbit, coveringDim_orbit]
      exact coveringDim_quotient_lt_of_not_finiteIndex hG (hcl z) (hcl y) hyz
        ((isSingularOrbit_iff hG hyp hyz).1 (hprinc z hz))
    · exact Or.inr (heq y hyz (hy (mk_mem_manifoldBoundary_of_isSingularOrbit hG hM hD
        (hprinc y hyp))).symm)

end Connected

section General

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {M : Type u} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [NoncompactSpace M] [MulAction G M] [ContinuousSMul G M]
  (hM : IsLocallySmooth G M) {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) {K : Subgroup G}
  (hK : IsPrincipalIsotropy G M K) {d : ℕ} (hd : coveringDim (G ⧸ K) = d) (hn : n = d + 2)
include hG hM n hacyc hK hd hn

/-- **Isotropy groups near a point, for groups that need not be connected.** In the situation of
`TopComb.eventually_coveringDim_lt_or_stabilizer_le` for a compact Lie group `G` with identity
component `G₀`: if `y` is near `z` and `G_y ⊆ G_z`, then the orbit of `y` has larger dimension than
that of `z`, or `G_y` and `G_z` have the same intersection with `G₀`. -/
theorem eventually_coveringDim_lt_or_forall_connectedComponent (z : M) :
    ∀ᶠ y in 𝓝 z, stabilizer G y ≤ stabilizer G z →
      coveringDim (G ⧸ stabilizer G z) < coveringDim (G ⧸ stabilizer G y) ∨
        ∀ g ∈ connectedComponent (1 : G), g • z = z → g • y = y := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hconn : ConnectedSpace M := by
    have := Fact.mk Nat.prime_two
    exact (hacyc 2 Nat.prime_two).connectedSpace
  set H := Subgroup.connectedComponentOfOne G
  have hHc : IsClosed (H : Set G) := isClosed_connectedComponent
  have : CompactSpace H := isCompact_iff_compactSpace.1 hHc.isCompact
  have : ConnectedSpace H := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hH := isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hHc
  have hHM := hM.subgroup hG H hHc
  have hπ : ∀ {G' : Type u} [Group G'] [MulAction G' M],
      PreconnectedSpace (orbitRel.Quotient G' M) := fun {G'} _ _ =>
    (Quotient.mk_surjective.connectedSpace continuous_quotient_mk').toPreconnectedSpace
  have := hπ (G' := H)
  have := hπ (G' := G)
  obtain ⟨K₀, hK₀, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hH hHM
  have hd₀ : coveringDim (H ⧸ K₀) = d := by
    obtain ⟨⟨x, rfl⟩, -⟩ := id hK
    obtain ⟨⟨x₀, rfl⟩, -⟩ := id hK₀
    refine le_antisymm ?_ ?_
    · rw [← coveringDim_orbit, coveringDim_orbit_connectedComponentOfOne hG, ← hd]
      exact coveringDim_orbit_le_of_isPrincipalIsotropy hG hK x₀
    · rw [← hd, ← coveringDim_orbit, ← coveringDim_orbit_connectedComponentOfOne hG]
      exact coveringDim_orbit_le_of_isPrincipalIsotropy hH hK₀ x
  obtain ⟨hT2, N, cs, hlie⟩ := id hH
  let _ := cs
  have : LieGroup (𝓡 N) ∞ H := hlie
  filter_upwards [eventually_coveringDim_lt_or_stabilizer_le (𝓡 N) hHM hacyc hK₀ hd₀ hn z]
    with y hy hyz
  rw [← coveringDim_orbit, ← coveringDim_orbit,
    ← coveringDim_orbit_connectedComponentOfOne hG, ← coveringDim_orbit_connectedComponentOfOne hG]
  exact (hy fun g hg => hyz hg).imp id fun h g hg hgz =>
    h (show (⟨g, hg⟩ : H) ∈ stabilizer H z from hgz)

end General

end TopComb

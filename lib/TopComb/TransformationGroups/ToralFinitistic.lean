module

public import TopComb.TransformationGroups.ToralOrbitTypes
public import TopComb.Dimension.OrbitSpace
public import TopComb.Cech.Acyclic

/-!
# Toral actions on acyclic manifolds are toral-finitistic

The finiteness hypotheses of Theorems III.10.2, III.10.3 and III.10.14 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), for the actions of
Corollary IV.1.5 (p. 174): a compact commutative Lie group `G` acting locally smoothly on a
paracompact Hausdorff manifold `M` modelled on `ℝⁿ` that is mod `p` acyclic for every prime `p`
(for instance integrally acyclic, `Cech.IsAcyclic M`).

* `finite_range_stabilizer_of_isModCohomologyDisk`: `G` has only finitely many isotropy groups
  (Theorem IV.1.3; in a commutative group an orbit type is a single subgroup), and so does every
  subgroup `S` of `G` (`finite_range_stabilizer_subgroup`, `G_x ∩ S = S_x`);
* `hasCoveringDimLE_orbitRel_quotient_of_isModCohomologyDisk`,
  `finitistic_orbitRel_quotient_of_isModCohomologyDisk`: for every closed subgroup `S` of `G`,
  the orbit space `M/S` is a paracompact Hausdorff space of covering dimension at most `n`
  (Exercise II.3: `M` is connected, hence second countable and metrizable, and `S` has finitely
  many orbit types), hence finitistic;
* the transport along an isomorphism `e : G ≃ K` of topological groups (for a torus, `K = Tᵏ`,
  `exists_continuousMulEquiv_pi_circle`): `mulActionOfMulEquiv e` is the action of `K` on `M`
  through `e⁻¹`, and for actions related by `e g • x = g • x` the fixed sets agree
  (`fixedPoints_eq_of_mulEquiv`), the isotropy groups correspond
  (`stabilizer_eq_map_of_mulEquiv`), and the orbit space of `S ⊆ K` is homeomorphic to that of
  `e⁻¹(S)` (`orbitRelQuotientHomeomorphOfMulEquiv`); `finitistic_orbitRel_quotient_of_mulEquiv`
  and `finite_range_stabilizer_of_mulEquiv` give the hypotheses for `K`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace

namespace TopComb

universe u

/-! ### Isotropy groups -/

section Isotropy

/-- In a commutative group, two subgroups have the same orbit type only when they are equal. -/
theorem orbitType_mk_injective_of_comm {G : Type*} [CommGroup G] :
    Function.Injective (OrbitType.mk : Subgroup G → OrbitType G) := by
  intro H K h
  obtain ⟨a, rfl⟩ := orbitType_mk_eq_mk_iff.1 h
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    mul_inv_cancel_comm, exists_eq_right]

/-- **Isotropy groups of a subgroup.** If a group `G` has only finitely many isotropy groups on
`M`, so has every subgroup `S`: the isotropy group of `x` in `S` is `G_x ∩ S`. -/
theorem finite_range_stabilizer_subgroup {G : Type*} [Group G] {M : Type*} [MulAction G M]
    (h : (range fun x : M => stabilizer G x).Finite) (S : Subgroup G) :
    (range fun x : M => stabilizer S x).Finite := by
  refine (h.image fun H => H.subgroupOf S).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨x, rfl⟩, stabilizer_subgroupOf S x⟩

/-- A group with finitely many isotropy groups has finitely many orbit types. -/
theorem finite_range_orbitTypeOf_of_finite_range_stabilizer {G : Type*} [Group G] {M : Type*}
    [MulAction G M] (h : (range fun x : M => stabilizer G x).Finite) :
    (range (orbitTypeOf G : M → OrbitType G)).Finite := by
  refine (h.image OrbitType.mk).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨x, rfl⟩, rfl⟩

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G] {M : Type u}
  [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M]

/-- **Finitely many isotropy groups** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.1.3, p. 173, for a commutative group). A locally smooth action of a compact
commutative Lie group `G` on a paracompact manifold `M` modelled on `ℝⁿ` which is mod `p` acyclic
for every prime `p` has only finitely many isotropy groups. -/
theorem finite_range_stabilizer_of_isModCohomologyDisk
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M) {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ParacompactSpace M]
    (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) :
    (range fun x : M => stabilizer G x).Finite := by
  have h := finite_image_orbitTypeOf_of_isModCohomologyDisk hG hM (n := n) hacyc
  refine Set.Finite.of_finite_image ?_ orbitType_mk_injective_of_comm.injOn
  refine h.subset ?_
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨x, mem_univ x, rfl⟩

end Isotropy

/-! ### Acyclic spaces -/

/-- An integrally acyclic space is mod `p` acyclic for every prime `p`. -/
theorem Cech.IsAcyclic.forall_isModCohomologyDisk {X : Type u} [TopologicalSpace X]
    (h : Cech.IsAcyclic X) : ∀ p, p.Prime → Cech.IsModCohomologyDisk p X ∅ 0 := fun p hp =>
  have := Fact.mk hp
  h.isModCohomologyDisk p

/-! ### Orbit spaces of closed subgroups -/

section OrbitSpaces

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]

/-- A connected paracompact Hausdorff manifold modelled on `ℝⁿ` is second countable. -/
theorem secondCountableTopology_of_chartedSpace_euclidean (n : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M] :
    SecondCountableTopology M := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have := sigmaCompactSpace_of_paracompactSpace M
  exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M

/-- A connected paracompact Hausdorff manifold modelled on `ℝⁿ` is metrizable. -/
theorem metrizableSpace_of_chartedSpace_euclidean (n : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M] : MetrizableSpace M := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have := secondCountableTopology_of_chartedSpace_euclidean (M := M) n
  exact metrizableSpace_of_t3_secondCountable M

/-- A connected paracompact Hausdorff manifold modelled on `ℝⁿ` has covering dimension at most
`n`. -/
theorem hasCoveringDimLE_of_chartedSpace_euclidean {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M] : HasCoveringDimLE M n := by
  have := secondCountableTopology_of_chartedSpace_euclidean (M := M) n
  have hdim : coveringDim M = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
    coveringDim_eq_of_chartedSpace
  rw [finrank_euclideanSpace_fin] at hdim
  exact coveringDim_le_iff.1 hdim.le

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G] [MulAction G M]
  [ContinuousSMul G M]

/-- **Dimension of the orbit spaces** (Bredon, *Introduction to Compact Transformation Groups*,
Chapter II, Exercise 3 (p. 112), as used for Corollary IV.1.5, p. 174). Let a compact commutative
Lie group `G` act locally smoothly on a paracompact manifold `M` modelled on `ℝⁿ` which is mod `p`
acyclic for every prime `p`. For every closed subgroup `S` of `G`, the orbit space `M/S` is
metrizable of covering dimension at most `n`. -/
theorem hasCoveringDimLE_orbitRel_quotient_of_isModCohomologyDisk
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M) {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) (S : Subgroup G)
    (hS : IsClosed (S : Set G)) :
    MetrizableSpace (orbitRel.Quotient S M) ∧ HasCoveringDimLE (orbitRel.Quotient S M) n := by
  have := hG.isTopologicalGroup
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  have := Fact.mk Nat.prime_two
  have := Cech.IsModCohomologyDisk.connectedSpace 2 (hacyc 2 Nat.prime_two)
  have := metrizableSpace_of_chartedSpace_euclidean (M := M) n
  have hfin := finite_range_orbitTypeOf_of_finite_range_stabilizer
    (finite_range_stabilizer_subgroup
      (finite_range_stabilizer_of_isModCohomologyDisk hG hM (n := n) hacyc) S)
  exact ⟨metrizableSpace_orbitRel_quotient_of_metrizableSpace,
    hasCoveringDimLE_orbitRel_quotient (isFiniteDimRealLieGroup_subgroup_of_isClosed hG S hS)
      hfin.countable hasCoveringDimLE_of_chartedSpace_euclidean⟩

/-- **The orbit spaces of closed subgroups are finitistic** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Corollary IV.1.5, p. 174). Let a compact commutative Lie group
`G` act locally smoothly on a paracompact manifold `M` modelled on `ℝⁿ` which is mod `p` acyclic
for every prime `p`. For every closed subgroup `S` of `G` (in particular every subtorus), the
orbit space `M/S` is paracompact, Hausdorff and finitistic. -/
theorem finitistic_orbitRel_quotient_of_isModCohomologyDisk
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M) {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) (S : Subgroup G)
    (hS : IsClosed (S : Set G)) :
    ParacompactSpace (orbitRel.Quotient S M) ∧ T2Space (orbitRel.Quotient S M) ∧
      Cech.Finitistic (orbitRel.Quotient S M) := by
  obtain ⟨hmet, hdim⟩ := hasCoveringDimLE_orbitRel_quotient_of_isModCohomologyDisk hG hM
    (n := n) hacyc S hS
  let _ := metrizableSpaceMetric (orbitRel.Quotient S M)
  exact ⟨inferInstance, inferInstance,
    Cech.finitistic_of_coveringDimLE (coveringDimLE_iff_hasCoveringDimLE.2 hdim)⟩

end OrbitSpaces

/-! ### Transport along an isomorphism of groups -/

section Transport

variable {G K : Type*} [Group G] [Group K] {M : Type*} [MulAction G M]

/-- The action of `K` on a `G`-space `M` through an isomorphism `e : G ≃ K`:
`k • x = e⁻¹(k) • x`. -/
abbrev mulActionOfMulEquiv (e : G ≃* K) : MulAction K M :=
  MulAction.compHom M (e.symm : K →* G)

/-- For the action `mulActionOfMulEquiv e`, `e g • x = g • x`. -/
theorem mulActionOfMulEquiv_smul_apply (e : G ≃* K) (g : G) (x : M) :
    (mulActionOfMulEquiv e).toSMul.smul (e g) x = g • x := by
  change (e.symm (e g)) • x = g • x
  rw [MulEquiv.symm_apply_apply]

/-- The action `mulActionOfMulEquiv e` along an isomorphism of topological groups is
continuous. -/
theorem continuousSMul_mulActionOfMulEquiv [TopologicalSpace G] [TopologicalSpace K]
    [TopologicalSpace M] [ContinuousSMul G M] (e : G ≃ₜ* K) :
    @ContinuousSMul K M (mulActionOfMulEquiv e.toMulEquiv).toSMul _ _ :=
  MulAction.continuousSMul_compHom (M := G) (N := K)
    (f := (e.toMulEquiv.symm : K →* G)) e.symm.continuous

variable [MulAction K M] (e : G ≃* K) (he : ∀ (g : G) (x : M), e g • x = g • x)
include he

/-- For actions related by an isomorphism `e : G ≃ K` (`e g • x = g • x`),
`k • x = e⁻¹(k) • x`. -/
theorem smul_eq_symm_smul_of_mulEquiv (k : K) (x : M) : k • x = e.symm k • x := by
  rw [← he, MulEquiv.apply_symm_apply]

/-- **Fixed sets along an isomorphism.** For actions related by an isomorphism `e : G ≃ K`
(`e g • x = g • x`), the fixed sets of `G` and `K` agree. -/
theorem fixedPoints_eq_of_mulEquiv : fixedPoints K M = fixedPoints G M := by
  ext x
  refine ⟨fun h g => by rw [← he]; exact h (e g), fun h k => ?_⟩
  rw [smul_eq_symm_smul_of_mulEquiv e he]
  exact h _

/-- **Isotropy groups along an isomorphism.** For actions related by an isomorphism
`e : G ≃ K` (`e g • x = g • x`), `K_x = e(G_x)`. -/
theorem stabilizer_eq_map_of_mulEquiv (x : M) :
    stabilizer K x = (stabilizer G x).map e.toMonoidHom := by
  ext k
  rw [Subgroup.mem_map_equiv, mem_stabilizer_iff, mem_stabilizer_iff,
    smul_eq_symm_smul_of_mulEquiv e he]

/-- **Finitely many isotropy groups along an isomorphism.** -/
theorem finite_range_stabilizer_of_mulEquiv (h : (range fun x : M => stabilizer G x).Finite) :
    (range fun x : M => stabilizer K x).Finite := by
  refine (h.image fun H => H.map e.toMonoidHom).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨x, rfl⟩, (stabilizer_eq_map_of_mulEquiv e he x).symm⟩

/-- For actions related by an isomorphism `e : G ≃ K`, the orbits of a subgroup `S` of `K` are
those of `e⁻¹(S)`. -/
theorem orbitRel_apply_iff_of_mulEquiv (S : Subgroup K) (x y : M) :
    orbitRel S M x y ↔ orbitRel (S.comap e.toMonoidHom) M x y := by
  rw [orbitRel_apply, orbitRel_apply]
  constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩
    refine ⟨⟨e.symm k, by simpa using hk⟩, ?_⟩
    change e.symm k • y = k • y
    rw [smul_eq_symm_smul_of_mulEquiv e he k y]
  · rintro ⟨⟨g, hg⟩, rfl⟩
    exact ⟨⟨e g, hg⟩, he g y⟩

variable [TopologicalSpace M]

/-- **Orbit spaces along an isomorphism.** For actions related by an isomorphism `e : G ≃ K`
(`e g • x = g • x`), the orbit space of a subgroup `S` of `K` is homeomorphic to that of
`e⁻¹(S)`; both are quotients of `M` by the same relation. -/
def orbitRelQuotientHomeomorphOfMulEquiv (S : Subgroup K) :
    orbitRel.Quotient S M ≃ₜ orbitRel.Quotient (S.comap e.toMonoidHom) M where
  toEquiv := Quotient.congr (Equiv.refl M) (orbitRel_apply_iff_of_mulEquiv e he S)
  continuous_toFun := continuous_coinduced_dom.2 continuous_quotient_mk'
  continuous_invFun := continuous_coinduced_dom.2 continuous_quotient_mk'

/-- **Dimension of orbit spaces along an isomorphism.** For actions related by an isomorphism
`e : G ≃ K` (`e g • x = g • x`), if the orbit space of `e⁻¹(S)` is metrizable of covering
dimension at most `n`, so is the orbit space of `S`. -/
theorem metrizableSpace_hasCoveringDimLE_orbitRel_quotient_of_mulEquiv (S : Subgroup K) {n : ℕ}
    (h : MetrizableSpace (orbitRel.Quotient (S.comap e.toMonoidHom) M) ∧
      HasCoveringDimLE (orbitRel.Quotient (S.comap e.toMonoidHom) M) n) :
    MetrizableSpace (orbitRel.Quotient S M) ∧ HasCoveringDimLE (orbitRel.Quotient S M) n := by
  obtain ⟨_, hdim⟩ := h
  let φ := orbitRelQuotientHomeomorphOfMulEquiv e he S
  exact ⟨φ.isEmbedding.metrizableSpace, (φ.hasCoveringDimLE n).2 hdim⟩

end Transport

/-! ### Transport of a toral action -/

section Toral

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G] {K : Type*} [Group K]
  [TopologicalSpace K] {M : Type u} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [MulAction G M] [ContinuousSMul G M] [MulAction K M]

/-- **The orbit spaces of closed subgroups are finitistic, after an isomorphism** (Bredon,
*Introduction to Compact Transformation Groups*, proof of Corollary IV.1.5, p. 174). Let a compact
commutative Lie group `G` act locally smoothly on a paracompact manifold `M` modelled on `ℝⁿ`
which is mod `p` acyclic for every prime `p`, and let `K` act on `M` through an isomorphism of
topological groups `e : G ≃ K` (`e g • x = g • x`; for a torus, `K = Tᵏ`). Then `K` has only
finitely many isotropy groups, and for every closed subgroup `S` of `K` the orbit space `M/S` is
paracompact, Hausdorff and finitistic. -/
theorem finitistic_orbitRel_quotient_of_mulEquiv
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M) {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) (e : G ≃ₜ* K)
    (he : ∀ (g : G) (x : M), e g • x = g • x) :
    (range fun x : M => stabilizer K x).Finite ∧
      ∀ S : Subgroup K, IsClosed (S : Set K) →
        ParacompactSpace (orbitRel.Quotient S M) ∧ T2Space (orbitRel.Quotient S M) ∧
          Cech.Finitistic (orbitRel.Quotient S M) := by
  refine ⟨finite_range_stabilizer_of_mulEquiv e.toMulEquiv he
    (finite_range_stabilizer_of_isModCohomologyDisk hG hM (n := n) hacyc), fun S hS => ?_⟩
  obtain ⟨hmet, hdim⟩ := metrizableSpace_hasCoveringDimLE_orbitRel_quotient_of_mulEquiv
    e.toMulEquiv he S (hasCoveringDimLE_orbitRel_quotient_of_isModCohomologyDisk hG hM
      (n := n) hacyc _ (hS.preimage e.continuous))
  let _ := metrizableSpaceMetric (orbitRel.Quotient S M)
  exact ⟨inferInstance, inferInstance,
    Cech.finitistic_of_coveringDimLE (coveringDimLE_iff_hasCoveringDimLE.2 hdim)⟩

end Toral

end TopComb

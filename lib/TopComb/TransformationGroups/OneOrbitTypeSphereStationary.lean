module

public import TopComb.TransformationGroups.OneOrbitTypeSphereSingular
public import TopComb.TransformationGroups.OneOrbitTypeSphereTorus

/-!
# Singular compact components of the set of nonprincipal orbits are stationary points

Let a compact Lie group `G` act effectively and locally smoothly on an acyclic `n`-manifold `M`, let
the principal orbits have dimension `d < n - 1`, and let `C` be a compact component of the union
`B ∪ E` of the nonprincipal orbits that contains a singular orbit `G(x)`.

* `TopComb.isSingularOrbit_of_lieRank_lt`: the orbits in `C` are singular if the rank of `G` is
  larger than the rank of the principal isotropy group.
* `TopComb.forall_smul_eq_of_isSingularOrbit`: `x` is a stationary point.
* `TopComb.free_of_isSingularOrbit`: `C = {x}`, `G` acts freely outside `x`, and `G` is isomorphic
  to `S¹`, to the normalizer of `S¹` in `S³` or to `S³`.

This is the second part of Theorem IV.7.3 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), p. 202.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti.Lie TopComb.RankOne

open scoped Pointwise Quaternion Manifold ContDiff

namespace TopComb

universe u

section Quaternion

/-- `s² = 1` for a unit quaternion `s` conjugate to its inverse by an element of order at most
two. -/
theorem mul_self_eq_one_of_conj_eq_inv {b u : unitary ℍ[ℝ]} (hb : b * b = 1)
    (h : b * u * b⁻¹ = u⁻¹) : u * u = 1 := by
  have h1 : (b : ℍ[ℝ]) * b = 1 := congrArg Subtype.val hb
  have hc : b * u = u * b := by
    rcases mul_self_eq_one_iff.1 h1 with h2 | h2
    · rw [show b = 1 from Subtype.ext h2, one_mul, mul_one]
    · refine Subtype.ext ?_
      change (b : ℍ[ℝ]) * u = u * b
      rw [h2, neg_one_mul, mul_neg_one]
  rw [hc, mul_inv_cancel_right] at h
  nth_rewrite 2 [h]
  exact mul_inv_cancel u

/-- The circle `S¹ ⊆ S³` is a torus. -/
theorem isTorus_circleSubgroup : IsTorus circleSubgroup where
  isCompact := by
    have : CompactSpace (unitary ℍ[ℝ]) := Quaternion.unitaryHomeomorphSphere.symm.compactSpace
    refine IsClosed.isCompact ?_
    exact (isClosed_eq (Quaternion.continuous_imJ.comp continuous_subtype_val)
      continuous_const).inter (isClosed_eq (Quaternion.continuous_imK.comp continuous_subtype_val)
        continuous_const)
  isConnected := by
    have : (circleSubgroup : Set (unitary ℍ[ℝ])) = range cisU := by
      ext q
      exact ⟨fun h => exists_cisU_eq h, by rintro ⟨s, rfl⟩; exact cisU_mem_circleSubgroup s⟩
    rw [this]
    exact isConnected_range continuous_cisU
  isMulCommutative := ⟨⟨by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨s, rfl⟩ := exists_cisU_eq ha
    obtain ⟨t, rfl⟩ := exists_cisU_eq hb
    exact Subtype.ext (by
      change cisU s * cisU t = cisU t * cisU s
      rw [cisU_mul, cisU_mul, add_comm])⟩⟩

end Quaternion

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {M : Type u} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
  {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) {x₀ : M}
  (hC : IsCompact (connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀))

/-- In a compact group, `g` normalizes a closed subgroup `S` if `g S g⁻¹ ⊆ S`. -/
theorem mem_normalizer_of_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {S : Subgroup G}
    (hS : IsCompact (S : Set G)) {g : G} (h : ∀ a ∈ S, g * a * g⁻¹ ∈ S) :
    g ∈ Subgroup.normalizer (S : Set G) := by
  refine mem_normalizer_of_map_conj_eq (eq_of_le_of_map_conj_eq (a := g) ?_ ?_ rfl).symm
  · rw [Subgroup.coe_map]
    exact (hS.image (continuous_conj_toMonoidHom g)).isClosed
  · rintro _ ⟨a, ha, rfl⟩
    exact h a ha

/-- The orbits of `x` and `g x` are singular at the same time. -/
theorem isSingularOrbit_smul {G X : Type*} [Group G] [MulAction G X] {x : X}
    (h : IsSingularOrbit G x) (g : G) : IsSingularOrbit G (g • x) := by
  obtain ⟨H, hH, hHx, hinf⟩ := h
  refine ⟨H.map (MulAut.conj g).toMonoidHom, hH.map_conj g, ?_, fun hfin => hinf ⟨?_⟩⟩
  · rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact Subgroup.map_mono hHx
  · have h1 := hfin.index_ne_zero
    rw [stabilizer_smul_eq_stabilizer_map_conj] at h1
    change (H.map _).relIndex ((stabilizer G x).map _) ≠ 0 at h1
    rwa [Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective] at h1

include hG hM n hacyc hC

/-- **Orbits of maximal rank are singular** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem IV.7.3 (p. 202)). If the rank of `G` is larger than the rank of the principal
isotropy group, all orbits in a compact component of the union of the nonprincipal orbits are
singular. -/
theorem isSingularOrbit_of_lieRank_lt {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    (hrk : lieRank H < lieRank (⊤ : Subgroup G)) {x : M}
    (hx : x ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀) : IsSingularOrbit G x := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨T, hT, hTx⟩ := exists_isMaximalTorus_le_stabilizer hG hM (n := n) hacyc hC hx
  obtain ⟨g, hg⟩ := hH.2 x
  refine ⟨_, hH.map_conj g, hg, fun hfin => ?_⟩
  set H' := H.map (MulAut.conj g).toMonoidHom
  -- a torus in `G_x` lies in every closed subgroup of finite index
  have hTH : T ≤ H' := by
    have : ConnectedSpace T := isConnected_iff_connectedSpace.1 hT.isTorus.isConnected
    have h1 : (H'.subgroupOf T).FiniteIndex :=
      inferInstanceAs ((H'.subgroupOf (stabilizer G x)).comap (Subgroup.inclusion hTx)).FiniteIndex
    have h3 : IsClosed (H'.subgroupOf T : Set T) :=
      (hH.map_conj g).isClosed.preimage continuous_subtype_val
    have h4 := Subgroup.isOpen_of_isClosed_of_finiteIndex _ h3
    have h5 := IsClopen.eq_univ ⟨h3, h4⟩ ⟨1, one_mem _⟩
    exact fun t ht => h5.symm.subset (mem_univ (⟨t, ht⟩ : T))
  have h1 := coveringDim_le_lieRank hG hT.isTorus hTH
  rw [(isMaximalTorusOf_top_iff.2 hT).coveringDim_eq_lieRank hG
    (Subgroup.coe_top (G := G) ▸ isClosed_univ), lieRank_map_conj hG] at h1
  exact absurd (show lieRank (⊤ : Subgroup G) ≤ lieRank H by exact_mod_cast h1) (not_le.2 hrk)

/-- **Tori at a singular point.** Let `H` be a principal isotropy group of rank zero. Every
nontrivial torus in `G_x`, for `x` in a compact component of the union of the nonprincipal orbits,
has `x` as its only fixed point. -/
theorem fixedPoints_eq_singleton_of_lieRank_eq_zero {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) (hH0 : lieRank H = 0) {S : Subgroup G} (hS : IsTorus S)
    (hS1 : S ≠ ⊥) {x : M} (hx : x ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀)
    (hSx : S ≤ stabilizer G x) : fixedPoints S M = {x} := by
  refine (fixedPoints_eq_singleton_or_exists_map_conj_le hG hM (n := n) hacyc hC hH hS hx
    hSx).resolve_right fun ⟨g, hg⟩ => hS1 ?_
  have := hG.isTopologicalGroup
  have h1 := coveringDim_le_lieRank hG (hS.map _ (continuous_conj_toMonoidHom g)) hg
  rw [coveringDim_map_conj hG, hH0] at h1
  refine (eq_of_le_of_coveringDim_eq_of_isTorus hG isTorus_bot hS bot_le
    (le_antisymm (coveringDim_le_of_le hG bot_le) (h1.trans ?_))).symm
  have h2 := exists_isTorus_coveringDim_eq_lieRank hG (⊥ : Subgroup G)
  obtain ⟨S₀, -, hS₀, hdim⟩ := h2
  rw [le_bot_iff.1 hS₀, lieRank_bot hG] at hdim
  exact hdim.ge

/-- **Points fixed by a large circle in a group covered by `S³`.** Let `ψ : S³ → G` be a continuous
homomorphism with kernel in `{±1}` whose image is normal in `G`, let `x` be a point of a compact
component of the union of the nonprincipal orbits with `ψ(S¹) ⊆ G_x`, and let the principal isotropy
group `H` have rank zero and be the kernel of a homomorphism `φ : G_x → S³`. Then `x` is a
stationary point. Indeed `ψ(j)` normalizes `ψ(S¹)` and so lies in `G_x`; since `j` inverts the
elements of `S¹`, `φ(ψ(j))² ≠ 1`, and `c = ψ(-1)` is not in `H`. The group `{1, c}` is normal in
`G`, hence it is not conjugate into `H`, and `x` is its only fixed point. -/
theorem forall_smul_eq_of_unitQuaternion_hom {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    (hH0 : lieRank H = 0) {x : M}
    (hx : x ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀)
    {φ : stabilizer G x →* unitary ℍ[ℝ]} (hφ : φ.ker = H.subgroupOf (stabilizer G x))
    {ψ : unitary ℍ[ℝ] →* G} (hψ : Continuous ψ)
    (hψk : ∀ q : unitary ℍ[ℝ], ψ q = 1 → (q : ℍ[ℝ]) = 1 ∨ (q : ℍ[ℝ]) = -1)
    (hψn : ∀ (g : G) (q : unitary ℍ[ℝ]), ∃ q', ψ q' = g * ψ q * g⁻¹)
    (hψx : ∀ q ∈ circleSubgroup, ψ q ∈ stabilizer G x) (g : G) : g • x = x := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hnp : ¬IsPrincipalOrbit G x := connectedComponentIn_subset _ _ hx
  have hπ : (cisU Real.pi : ℍ[ℝ]) = -1 := by
    rw [coe_cisU]
    ext <;> simp
  have hi : (cisU (Real.pi / 2) : ℍ[ℝ]) ≠ 1 ∧ (cisU (Real.pi / 2) : ℍ[ℝ]) ≠ -1 := by
    rw [coe_cisU]
    constructor <;> intro h <;> simpa using congrArg QuaternionAlgebra.imI h
  -- the torus `S = ψ(S¹)`
  set S := circleSubgroup.map ψ with hSdef
  have hSx : S ≤ stabilizer G x := by
    rintro _ ⟨q, hq, rfl⟩
    exact hψx q hq
  have hS1 : S ≠ ⊥ := fun h => by
    have h1 : ψ (cisU (Real.pi / 2)) = 1 :=
      (Subgroup.eq_bot_iff_forall _).1 h _ ⟨_, cisU_mem_circleSubgroup _, rfl⟩
    exact (hψk _ h1).elim hi.1 hi.2
  have hStor : IsTorus S := isTorus_circleSubgroup.map ψ hψ
  have hSfix : fixedPoints S M = {x} := fixedPoints_eq_singleton_of_lieRank_eq_zero hG hM (n := n)
    hacyc hC hH hH0 hStor hS1 hx hSx
  have hjinv : ∀ t, jU * cisU t * jU⁻¹ = (cisU t)⁻¹ := fun t => by
    rw [jU_mul_cisU, mul_inv_cancel_right, eq_inv_iff_mul_eq_one, cisU_mul, neg_add_cancel]
    exact Subtype.ext (by rw [coe_cisU]; ext <;> simp)
  have hj : ψ jU ∈ stabilizer G x := by
    refine smul_eq_of_fixedPoints_eq_singleton hSfix
      (mem_normalizer_of_isCompact hStor.isCompact ?_)
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨t, rfl⟩ := exists_cisU_eq hq
    rw [← map_mul, ← map_inv, ← map_mul, hjinv]
    exact ⟨_, inv_mem hq, rfl⟩
  have hφ' : ∀ k : stabilizer G x, φ k = 1 ↔ (k : G) ∈ H := fun k => by
    rw [← MonoidHom.mem_ker, hφ, Subgroup.mem_subgroupOf]
  -- the element `c = ψ(-1)` is not in `H`
  set c := ψ (cisU Real.pi) with hc
  have hcH : c ∉ H := by
    intro h
    have hb : φ ⟨ψ jU, hj⟩ * φ ⟨ψ jU, hj⟩ = 1 := by
      rw [← map_mul, hφ']
      change ψ jU * ψ jU ∈ H
      rwa [← map_mul, jU_mul_jU]
    have hSH : S ≤ H := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨t, rfl⟩ := exists_cisU_eq hq
      have hu := mul_self_eq_one_of_conj_eq_inv
        (u := φ ⟨_, hψx _ (cisU_mem_circleSubgroup (t / 2))⟩) hb (by
          rw [← map_inv, ← map_mul, ← map_mul, ← map_inv]
          congr 1
          refine Subtype.ext ?_
          change ψ jU * ψ (cisU (t / 2)) * (ψ jU)⁻¹ = (ψ (cisU (t / 2)))⁻¹
          rw [← map_mul, ← map_inv, ← map_mul, hjinv, map_inv])
      rw [← map_mul, hφ'] at hu
      change ψ (cisU (t / 2)) * ψ (cisU (t / 2)) ∈ H at hu
      rwa [← map_mul, cisU_mul, add_halves] at hu
    obtain ⟨y, hy⟩ := hH.1
    have h1 : y = x := hSfix.subset (mem_fixedPoints_subgroup_iff.2 (hy ▸ hSH))
    exact hnp (show IsPrincipalIsotropy G M _ from h1 ▸ hy.symm ▸ hH)
  have hc1 : c ≠ 1 := fun h => hcH (h ▸ one_mem H)
  have hcc : c * c = 1 := by
    rw [hc, ← map_mul, show cisU Real.pi * cisU Real.pi = 1 from
      Subtype.ext (by change (cisU Real.pi : ℍ[ℝ]) * cisU Real.pi = 1; rw [hπ]; simp), map_one]
  -- `c` is fixed by all conjugations
  have hcg : ∀ g : G, g * c * g⁻¹ = c := fun g => by
    obtain ⟨q, hq⟩ := hψn g (cisU Real.pi)
    rw [← hc] at hq
    have h1 : ψ (q * q) = 1 := by
      rw [map_mul, hq, show g * c * g⁻¹ * (g * c * g⁻¹) = g * (c * c) * g⁻¹ by group, hcc]
      group
    have h2 : (q : ℍ[ℝ]) * q = 1 := by
      rcases hψk _ h1 with h2 | h2
      · exact h2
      · refine absurd ?_ hc1
        rwa [show q * q = cisU Real.pi from Subtype.ext (h2.trans hπ.symm)] at h1
    rw [← hq]
    rcases mul_self_eq_one_iff.1 h2 with h3 | h3
    · rw [show q = 1 from Subtype.ext h3, map_one] at hq
      exact absurd (conj_eq_one_iff.1 hq.symm) hc1
    · rw [show q = cisU Real.pi from Subtype.ext (h3.trans hπ.symm)]
  -- the group `{1, c}`
  have hcx : c ∈ stabilizer G x := hψx _ (cisU_mem_circleSubgroup _)
  have hL : IsTorusByPGroup 2 (Subgroup.zpowers c) (⊥ : Subgroup G) := by
    refine ⟨isTorus_bot, bot_le, fun g _ => Subgroup.mem_normalizer_iff.2 fun a => by simp, ?_⟩
    rw [Subgroup.relIndex_bot_left, Nat.card_zpowers]
    exact ⟨1, by rw [pow_one]; exact orderOf_eq_prime (by rw [sq]; exact hcc) hc1⟩
  have hLfix := hL.fixedPoints_eq_singleton_of_mem hG hM (n := n) hacyc hC hH Nat.prime_two
    (fun g h => hcH (hcg g ▸ h ⟨c, Subgroup.mem_zpowers c, rfl⟩)) hx
    (Subgroup.zpowers_le.2 hcx)
  have hLc : IsCompact (Subgroup.zpowers c : Set G) := by
    have : IsOfFinOrder c := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [sq]; exact hcc⟩
    exact Set.Finite.isCompact this.finite_zpowers
  refine smul_eq_of_fixedPoints_eq_singleton hLfix (mem_normalizer_of_isCompact hLc ?_)
  rintro _ ⟨k, rfl⟩
  change g * c ^ k * g⁻¹ ∈ _
  rw [← conj_zpow, hcg]
  exact ⟨k, rfl⟩

variable [FaithfulSMul G M]

/-- **Singular orbits in compact components are stationary points** (Bredon, *Introduction to
Compact Transformation Groups*, Theorem IV.7.3 (p. 202)). Let `G` act effectively, let the principal
orbits have dimension `d < n - 1`, and let `x` be a point on a singular orbit in a compact component
of the union of the nonprincipal orbits. Then `x` is a stationary point. -/
theorem forall_smul_eq_of_isSingularOrbit {H₀ : Subgroup G} (hH₀ : IsPrincipalIsotropy G M H₀)
    {d : ℕ} (hd : coveringDim (G ⧸ H₀) = d) (hdn : d + 1 < n) {x : M}
    (hx : x ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀)
    (hs : IsSingularOrbit G x) (g : G) : g • x = x := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  -- a principal isotropy group which is the kernel of a homomorphism to `S³`
  have hdata : ∀ y ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀,
      IsSingularOrbit G y → ∃ H : Subgroup G, IsPrincipalIsotropy G M H ∧ lieRank H = 0 ∧
        lieRank (⊤ : Subgroup G) ≤ 1 ∧
        ∃ φ : stabilizer G y →* unitary ℍ[ℝ], φ.ker = H.subgroupOf (stabilizer G y) ∧
          ¬φ.ker.FiniteIndex := by
    intro y hy hys
    obtain ⟨H, hH, hHy, hinf, hN, hlist⟩ := exists_normal_of_isSingularOrbit hG hM (n := n) hacyc hC
      hH₀ hd hdn hy hys
    obtain ⟨h0, h1⟩ := lieRank_eq_zero_of_normal hG hM (n := n) hacyc hC hH hy hHy hN hinf
    refine ⟨H, hH, h0, h1, ?_⟩
    suffices h : ∃ φ : stabilizer G y ⧸ H.subgroupOf (stabilizer G y) →* unitary ℍ[ℝ],
        Function.Injective φ by
      obtain ⟨φ, hφ⟩ := h
      have hker : (φ.comp (QuotientGroup.mk' (H.subgroupOf (stabilizer G y)))).ker =
          H.subgroupOf (stabilizer G y) := Subgroup.ext fun k => by
        change φ (k : stabilizer G y ⧸ H.subgroupOf (stabilizer G y)) = 1 ↔ _
        rw [map_eq_one_iff φ hφ, QuotientGroup.eq_one_iff]
      exact ⟨_, hker, by rw [hker]; exact hinf⟩
    rcases hlist with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact ⟨circleSubgroup.subtype.comp e.toMulEquiv.toMonoidHom,
        circleSubgroup.subtype_injective.comp e.injective⟩
    · exact ⟨normalizerCircle.subtype.comp e.toMulEquiv.toMonoidHom,
        normalizerCircle.subtype_injective.comp e.injective⟩
    · exact ⟨e.toMulEquiv.toMonoidHom, e.injective⟩
  obtain ⟨H, hH, hH0, hrk, φ, hφ, hinf⟩ := hdata x hx hs
  -- a maximal torus `T'` of `G`
  obtain ⟨T', hT', hT'x⟩ := exists_isMaximalTorus_le_stabilizer hG hM (n := n) hacyc hC hx
  have hKc : IsClosed (stabilizer G x : Set G) := isClosed_stabilizer_of_continuousSMul x
  have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.1 hKc.isCompact
  have hT'1 : T' ≠ ⊥ := fun h => hinf (finiteIndex_of_isMaximalTorus_le
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hKc)
    (isMaximalTorusOf_of_isMaximalTorus hG hKc hT' hT'x).1.2 fun t ht => by
      have h1 : (t : G) ∈ T' := ht
      rw [h, Subgroup.mem_bot] at h1
      rw [show t = 1 from Subtype.ext h1]
      exact one_mem _)
  have hfix : fixedPoints T' M = {x} := fixedPoints_eq_singleton_of_lieRank_eq_zero hG hM (n := n)
    hacyc hC hH hH0 hT'.isTorus hT'1 hx hT'x
  -- the identity component
  set G₀ := Subgroup.connectedComponentOfOne G with hG₀
  have hG₀c : IsClosed (G₀ : Set G) := isClosed_connectedComponent
  have : CompactSpace G₀ := isCompact_iff_compactSpace.1 hG₀c.isCompact
  have : ConnectedSpace G₀ := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hG₀L := isFiniteDimRealLieGroup_subgroup_of_isClosed hG G₀ hG₀c
  have hG₀n : G₀.Normal := inferInstance
  have hT'G₀ : T' ≤ G₀ := fun t ht =>
    hT'.isTorus.isConnected.isPreconnected.subset_connectedComponent (one_mem T') ht
  have hr₀ : lieRank (⊤ : Subgroup G₀) ≤ 1 := by
    obtain ⟨S, hS, -, hdim⟩ := exists_isTorus_coveringDim_eq_lieRank hG₀L ⊤
    have h1 := coveringDim_le_lieRank hG (hS.map _ continuous_subtype_val)
      (le_top : S.map G₀.subtype ≤ ⊤)
    rw [coveringDim_map_subtype, hdim] at h1
    exact (show _ ≤ _ by exact_mod_cast h1).trans hrk
  rcases classification_of_lieRank_le_one hG₀L hr₀ with h | ⟨⟨e⟩⟩ | ⟨ψ, hψ, hψs, hψk⟩
  · refine absurd ((Subgroup.eq_bot_iff_forall _).2 fun t ht => ?_) hT'1
    exact congrArg Subtype.val (h.elim (⟨t, hT'G₀ ht⟩ : G₀) 1)
  · -- `G₀` is a circle, and `T' = G₀`
    have hG₀T : IsTorus G₀ := ⟨hG₀c.isCompact, isConnected_connectedComponent, ⟨⟨fun a b =>
      e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩⟩
    have h1 := hT'.eq_of_le hG₀T hT'G₀
    refine smul_eq_of_fixedPoints_eq_singleton hfix ?_
    rw [h1, Subgroup.normalizer_eq_top_iff.2 hG₀n]
    exact Subgroup.mem_top g
  · -- `G₀` is covered by `S³`
    set ψ' : unitary ℍ[ℝ] →* G := G₀.subtype.comp ψ
    have hψ' : Continuous ψ' := continuous_subtype_val.comp hψ
    obtain ⟨k, -, hk⟩ := (isMaximalTorusOf_top_iff.2 hT').exists_mem_map_conj_le hG
      (Subgroup.coe_top (G := G) ▸ isClosed_univ) (isTorus_circleSubgroup.map ψ' hψ') le_top
    obtain ⟨c, hc, hcT⟩ := exists_mem_connectedComponent_map_conj_eq hG hT' k⁻¹
    have hcx : c • x ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀ := by
      rw [connectedComponentIn_nonprincipal_eq hG hM (n := n) hacyc hC hx]
      exact ⟨c, hc, rfl⟩
    have hcirc : ∀ q ∈ circleSubgroup, ψ' q ∈ stabilizer G (c • x) := by
      have h1 : circleSubgroup.map ψ' ≤ stabilizer G (c • x) := by
        rw [stabilizer_smul_eq_stabilizer_map_conj]
        refine le_trans ?_ (Subgroup.map_mono hT'x)
        rw [hcT]
        have h2 := Subgroup.map_mono (f := (MulAut.conj k⁻¹).toMonoidHom) hk
        rwa [map_conj_map_conj, inv_mul_cancel, map_conj_one] at h2
      exact fun q hq => h1 ⟨q, hq, rfl⟩
    obtain ⟨H', hH', hH'0, -, φ', hφ', -⟩ := hdata _ hcx (isSingularOrbit_smul hs c)
    have hstat := forall_smul_eq_of_unitQuaternion_hom hG hM (n := n) hacyc hC hH' hH'0 hcx hφ' hψ'
      (fun q hq => hψk q (Subtype.ext hq)) (fun g q => by
        obtain ⟨q', hq'⟩ := hψs ⟨g * ψ q * g⁻¹, hG₀n.conj_mem _ (ψ q).2 g⟩
        exact ⟨q', congrArg Subtype.val hq'⟩) hcirc
    have hxc : c • x = x := by
      have h1 := hstat c⁻¹
      rw [inv_smul_smul] at h1
      exact h1.symm
    rw [hxc] at hstat
    exact hstat g

/-- **Singular orbits in compact components** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem IV.7.3 (p. 202)). Let a compact Lie group `G` act effectively and locally smoothly
on an `n`-manifold `M` that is mod `p` acyclic for every prime `p`, let the principal orbits have
dimension `d < n - 1`, and let `C` be a compact component of the union of the nonprincipal orbits
which contains a point `x` on a singular orbit. Then `x` is a stationary point, `x` is the only
point on a nonprincipal orbit, `G` acts freely outside `x`, and `G` is isomorphic to `S¹`, to the
normalizer of `S¹` in `S³` or to `S³`. -/
theorem free_of_isSingularOrbit {H₀ : Subgroup G} (hH₀ : IsPrincipalIsotropy G M H₀)
    {d : ℕ} (hd : coveringDim (G ⧸ H₀) = d) (hdn : d + 1 < n) {x : M}
    (hx : x ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀)
    (hs : IsSingularOrbit G x) :
    (∀ g : G, g • x = x) ∧ {y : M | ¬IsPrincipalOrbit G y} = {x} ∧
      (∀ (g : G) (y : M), y ≠ x → g • y = y → g = 1) ∧
      (Nonempty (G ≃ₜ* circleSubgroup) ∨ Nonempty (G ≃ₜ* normalizerCircle) ∨
        Nonempty (G ≃ₜ* unitary ℍ[ℝ])) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hstat := forall_smul_eq_of_isSingularOrbit hG hM (n := n) hacyc hC hH₀ hd hdn hx hs
  -- the component is `{x}`, and the union of the nonprincipal orbits is connected
  have hCx : connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀ ⊆ {x} := by
    refine (connectedComponentIn_nonprincipal_subset_orbit hG hM (n := n) hacyc hC hx).1.trans ?_
    rintro _ ⟨g, rfl⟩
    exact hstat g
  have hnp : ¬IsPrincipalOrbit G x := connectedComponentIn_subset _ _ hx
  have hNP : {y : M | ¬IsPrincipalOrbit G y} = {x} := by
    refine Subset.antisymm (Subset.trans ?_ hCx) (singleton_subset_iff.2 hnp)
    rw [connectedComponentIn_eq hx]
    exact (isPreconnected_nonprincipal_of_stationary hG hM (n := n) hacyc
      hstat).subset_connectedComponentIn hnp subset_rfl
  -- the principal isotropy group is normal in `G`, hence trivial
  obtain ⟨H, hH, hHx, -, hN, hlist⟩ := exists_normal_of_isSingularOrbit hG hM (n := n) hacyc hC
    hH₀ hd hdn hx hs
  have hconj : ∀ (k : G), ∀ h ∈ H, k * h * k⁻¹ ∈ H := fun k h hh =>
    hN.conj_mem ⟨h, hHx hh⟩ hh ⟨k, hstat k⟩
  have hH1 : H = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun h hh =>
    eq_of_smul_eq_smul (α := M) fun z => by
      obtain ⟨g, hg⟩ := hH.2 z
      have h1 := hg ⟨g⁻¹ * h * g, by simpa using hconj g⁻¹ h hh, rfl⟩
      rw [one_smul]
      have h2 : (g * (g⁻¹ * h * g) * g⁻¹) • z = z := h1
      rwa [show g * (g⁻¹ * h * g) * g⁻¹ = h by group] at h2
  subst hH1
  refine ⟨hstat, hNP, fun g y hy hgy => ?_, ?_⟩
  · have hyp : IsPrincipalOrbit G y := by
      by_contra h
      exact hy (hNP.subset h)
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (hyp.mk_eq hH)
    have h1 : a * g * a⁻¹ ∈ (⊥ : Subgroup G) := ha.le ⟨g, hgy, rfl⟩
    exact conj_eq_one_iff.1 (Subgroup.mem_bot.1 h1)
  · -- `G ≅ G_x / 1`
    have hKc : IsClosed (stabilizer G x : Set G) := isClosed_stabilizer_of_continuousSMul x
    have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.1 hKc.isCompact
    have hbc : IsClosed (((⊥ : Subgroup G).subgroupOf (stabilizer G x) :
        Subgroup (stabilizer G x)) : Set (stabilizer G x)) :=
      hH.isClosed.preimage continuous_subtype_val
    obtain ⟨e⟩ := nonempty_continuousMulEquiv_of_ker_eq (ψ := (stabilizer G x).subtype)
      continuous_subtype_val (fun g => ⟨⟨g, hstat g⟩, rfl⟩)
      (φ := QuotientGroup.mk' ((⊥ : Subgroup G).subgroupOf (stabilizer G x)))
      continuous_quotient_mk' (QuotientGroup.mk'_surjective _) (by
        rw [QuotientGroup.ker_mk', Subgroup.ker_subtype, Subgroup.bot_subgroupOf])
    exact hlist.imp (fun ⟨f⟩ => ⟨e.trans f⟩)
      (Or.imp (fun ⟨f⟩ => ⟨e.trans f⟩) fun ⟨f⟩ => ⟨e.trans f⟩)

end TopComb

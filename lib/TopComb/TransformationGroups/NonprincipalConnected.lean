module

public import TopComb.TransformationGroups.PGroupNormalizer
public import TopComb.TransformationGroups.FixedPrincipalOrbits
public import TopComb.TransformationGroups.ReductionPrincipal
public import TopComb.TransformationGroups.ToralOrbitTypes
public import TopComb.TransformationGroups.LieRank
public import TopComb.Cech.Acyclic
public import TauCeti.Geometry.Lie.Subgroup.Weyl.Finite
public import TauCeti.Geometry.Lie.Subgroup.Torus.Conjugacy

/-!
# The nonprincipal orbits of an action on an acyclic manifold

Bredon, *Introduction to Compact Transformation Groups*, Theorem IV.7.2 (p. 201), in Čech
cohomology. Let a compact Lie group `G` act locally smoothly on a manifold `M` that is acyclic
(over the integers, in Čech cohomology). If `G` has a stationary point on `M`, or if the principal
isotropy groups have rank less than the rank of `G`, then the union `B ∪ E` of the nonprincipal
orbits is connected.

* `exists_relIndex_eq_pow_not_dvd`: for `T ≤ H < L` with `L` normalizing `T` and `[L : T]`
  finite, some `T ≤ Q ≤ L` has `[Q : T] = pᵏ` with `pᵏ ∤ [H : T]` (Sylow's theorem in `L/T`).
* `IsTorusByPGroup p Q T`: `Q` contains the torus `T` as a normal subgroup and `Q/T` is a finite
  `p`-group. The book's `p`-groups are the case `T = 1`.
* `le_of_isTorus_of_le_normalizer`, `IsMaximalTorusOf.relIndex_inf_normalizer_ne_zero`,
  `exists_mem_connectedComponent_map_conj_eq`: a torus normalizing a maximal torus `T` lies in
  `T`; `[K ∩ N(T) : T]` is finite for a maximal torus `T` of a closed subgroup `K`; maximal tori
  are conjugate by elements of the identity component.
* `isModCohomologyDisk_fixedPoints_isTorus`, `IsTorusByPGroup.isModCohomologyDisk`: the fixed
  sets of a torus and of an extension `Q` of a `p`-group by a torus on a mod `p` acyclic manifold
  are mod `p` acyclic (Corollary IV.1.5 for `T`, then Theorem III.7.11 for `Q/T` acting on `M^T`).
* `fixedPoints_subset_nonprincipal`, `exists_isTorusByPGroup_le_stabilizer`: every nonprincipal
  isotropy group `G_y` contains such a group `Q` that is not conjugate into a principal isotropy
  group `H`, so that `M^Q` consists of nonprincipal points. If `rank G_y > rank H`, `Q` is a
  maximal torus of `G_y`. Otherwise a maximal torus `T` of `H` is one of `G_y`, Theorem IV.5.2
  gives `N(T) ∩ H ≠ N(T) ∩ G_y`, and `Q/T` is a subgroup of `(N(T) ∩ G_y)/T` of order `pᵏ` with
  `pᵏ ∤ [N(T) ∩ H : T]`. This takes the place of the book's reduction (by Theorem IV.5.2) to
  finite principal isotropy groups, where `Q` is a Sylow subgroup of `G_y`.
* `isPreconnected_nonprincipal_of_core`: the set of nonprincipal points is connected once a
  connected set `C` of nonprincipal points meets every such fixed set `M^Q`.
* `isPreconnected_nonprincipal_of_stationary`, `isPreconnected_nonprincipal_of_lieRank_lt`:
  **Theorem IV.7.2** for manifolds that are mod `p` acyclic for every prime `p`, with `C = {x₀}`
  for a stationary point `x₀`, and `C = G₀ M^{T'}` for a maximal torus `T'` of `G` (Lemma IV.7.1
  moves `Q` into `N(T')`, and `M^{Q T'} ≠ ∅`).
* `isSingularOrbit_or_isExceptionalOrbit_iff`, `isPreconnected_singular_union_exceptional`: the
  nonprincipal orbits are the singular and the exceptional ones, and **Theorem IV.7.2** for
  `B ∪ E`.
-/

@[expose] public section

noncomputable section

open Set MulAction TauCeti.Lie

open scoped Manifold ContDiff

universe u

namespace TopComb

section Group

variable {G : Type*} [Group G]

/-- **The relative index of a torus in a group containing it as a normal subgroup.** Let
`T ≤ H ≤ L` with `L` normalizing `T`, `[L : T]` finite and `H ≠ L`. Then some `Q` with
`T ≤ Q ≤ L` has `[Q : T] = pᵏ` for a prime `p` with `pᵏ ∤ [H : T]`. -/
theorem exists_relIndex_eq_pow_not_dvd {T H L : Subgroup G} (hTH : T ≤ H) (hHL : H ≤ L)
    (hLN : L ≤ Subgroup.normalizer (T : Set G)) (hfin : T.relIndex L ≠ 0) (hne : ¬L ≤ H) :
    ∃ p k : ℕ, p.Prime ∧ ∃ Q : Subgroup G, T ≤ Q ∧ Q ≤ L ∧ T.relIndex Q = p ^ k ∧
      ¬p ^ k ∣ T.relIndex H := by
  have hmul := Subgroup.relIndex_mul_relIndex T H L hTH hHL
  have hb : T.relIndex H ≠ 0 := fun h => hfin (by rw [← hmul, h, zero_mul])
  have hc : H.relIndex L ≠ 1 := fun h => hne (Subgroup.relIndex_eq_one.1 h)
  obtain ⟨p, hp, hpc⟩ := Nat.exists_prime_and_dvd hc
  have := Fact.mk hp
  set k := (T.relIndex H).factorization p + 1
  have hdvd : p ^ k ∣ T.relIndex L := by
    rw [← hmul, pow_succ]
    exact mul_dvd_mul (Nat.ordProj_dvd _ p) hpc
  have hTL : T ≤ L := hTH.trans hHL
  have hN : (T.subgroupOf L).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hTL).2 hLN
  have hcard : Nat.card (L ⧸ T.subgroupOf L) = T.relIndex L := rfl
  have : Finite (L ⧸ T.subgroupOf L) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hfin)
  obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime p (hcard ▸ hdvd)
  set f := QuotientGroup.mk' (T.subgroupOf L)
  set Q' : Subgroup L := P.comap f
  have hTQ' : T.subgroupOf L ≤ Q' := by
    intro t ht
    change f t ∈ P
    rw [show f t = 1 from (QuotientGroup.eq_one_iff t).2 ht]
    exact P.one_mem
  refine ⟨p, k, hp, Q'.map L.subtype, fun t ht => ⟨⟨t, hTL ht⟩, hTQ' ht, rfl⟩,
    Subgroup.map_subtype_le Q', ?_, Nat.pow_succ_factorization_not_dvd hb hp⟩
  have h1 : (Q'.map L.subtype).subgroupOf L = Q' := subgroupOf_map_subtype_self L Q'
  rw [← Subgroup.relIndex_subgroupOf (Subgroup.map_subtype_le Q'), h1, ← hP]
  have hker : f.ker = T.subgroupOf L := QuotientGroup.ker_mk' _
  calc (T.subgroupOf L).relIndex Q' = f.ker.relIndex Q' := by rw [hker]
    _ = Nat.card P := by
      rw [Subgroup.relIndex_ker,
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _)]

end Group

section Def

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **Extensions of `p`-groups by tori.** The subgroup `Q` contains the torus `T` as a normal
subgroup, and `Q/T` is a finite `p`-group: `[Q : T] = pᵏ`. -/
def IsTorusByPGroup (p : ℕ) (Q T : Subgroup G) : Prop :=
  IsTorus T ∧ T ≤ Q ∧ Q ≤ Subgroup.normalizer (T : Set G) ∧ ∃ k : ℕ, T.relIndex Q = p ^ k

variable {p : ℕ} {Q T : Subgroup G}

/-- `T` is normal in `Q`. -/
theorem IsTorusByPGroup.normal (h : IsTorusByPGroup p Q T) : (T.subgroupOf Q).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer h.2.1).2 h.2.2.1

/-- `Q/T` is finite. -/
theorem IsTorusByPGroup.finite (hp : p.Prime) (h : IsTorusByPGroup p Q T) :
    Finite (Q ⧸ T.subgroupOf Q) := by
  obtain ⟨k, hk⟩ := h.2.2.2
  refine Nat.finite_of_card_ne_zero ?_
  change T.relIndex Q ≠ 0
  rw [hk]
  exact pow_ne_zero k hp.ne_zero

/-- `Q/T` is a `p`-group. -/
theorem IsTorusByPGroup.isPGroup (h : IsTorusByPGroup p Q T) [(T.subgroupOf Q).Normal] :
    IsPGroup p (Q ⧸ T.subgroupOf Q) := by
  obtain ⟨k, hk⟩ := h.2.2.2
  exact IsPGroup.of_card (n := k) hk

/-- A torus is an extension of the trivial `p`-group by itself. -/
theorem isTorusByPGroup_self (hT : IsTorus T) : IsTorusByPGroup p T T :=
  ⟨hT, le_rfl, Subgroup.le_normalizer, 0, by rw [Subgroup.relIndex_self, pow_zero]⟩

/-- Conjugates of extensions of `p`-groups by tori are extensions of `p`-groups by tori. -/
theorem IsTorusByPGroup.map_conj [IsTopologicalGroup G] (h : IsTorusByPGroup p Q T) (g : G) :
    IsTorusByPGroup p (Q.map (MulAut.conj g).toMonoidHom) (T.map (MulAut.conj g).toMonoidHom) := by
  obtain ⟨hT, hTQ, hQN, k, hk⟩ := h
  refine ⟨hT.map _ (continuous_conj_toMonoidHom g), Subgroup.map_mono hTQ,
    (Subgroup.map_mono hQN).trans (Subgroup.le_normalizer_map _), k, ?_⟩
  rw [Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective, hk]

end Def

section Lie

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
include hG

/-- **Tori normalizing a maximal torus lie in it**: a torus `S ⊆ N(T)` of a compact Lie group,
`T` a maximal torus, is contained in `T` (`T` is open in `N(T)`). -/
theorem le_of_isTorus_of_le_normalizer {S T : Subgroup G} (hT : IsMaximalTorus T)
    (hS : IsTorus S)
    (hSN : S ≤ Subgroup.normalizer (T : Set G)) : S ≤ T := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨_, d, _, hL⟩ := hG
  have : LieGroup (𝓡 d) ∞ G := hL
  set N := Subgroup.normalizer (T : Set G)
  have hU := hT.isOpen_subgroupOf_normalizer (I := 𝓡 d)
  have hUc : IsClosed (T.subgroupOf N : Set N) := Subgroup.isClosed_of_isOpen _ hU
  have himg : Subtype.val '' (S.subgroupOf N : Set N) = (S : Set G) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hSN hx⟩, hx, rfl⟩
  have hS' : IsPreconnected (S.subgroupOf N : Set N) :=
    Topology.IsInducing.subtypeVal.isPreconnected_image.1 (himg ▸ hS.isConnected.isPreconnected)
  have hsub := hS'.subset_isClopen ⟨hUc, hU⟩ ⟨1, (S.subgroupOf N).one_mem, (T.subgroupOf N).one_mem⟩
  intro s hs
  exact hsub (show (⟨s, hSN hs⟩ : N) ∈ S.subgroupOf N from hs)

/-- **Finite Weyl groups of closed subgroups**: if `T` is a maximal torus of the closed subgroup
`K` of a compact Lie group, then `[K ∩ N(T) : T]` is finite. -/
theorem IsMaximalTorusOf.relIndex_inf_normalizer_ne_zero {K T : Subgroup G}
    (hK : IsClosed (K : Set G)) (hT : IsMaximalTorusOf K T) :
    T.relIndex (K ⊓ Subgroup.normalizer (T : Set G)) ≠ 0 := by
  have := hG.t2Space
  obtain ⟨_, d, _, hL⟩ := isFiniteDimRealLieGroup_subgroup_of_isClosed hG K hK
  have : LieGroup (𝓡 d) ∞ K := hL
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have hW := hT.2.finite_normalizerQuotient (I := 𝓡 d)
  have hcard : Nat.card (T.subgroupOf K).normalizerQuotient ≠ 0 := Nat.card_pos.ne'
  change (T.subgroupOf K).relIndex (Subgroup.normalizer ((T.subgroupOf K : Set K))) ≠ 0 at hcard
  have e : (Subgroup.normalizer (T : Set G)).subgroupOf K =
      (K ⊓ Subgroup.normalizer (T : Set G)).subgroupOf K := by
    rw [inf_comm, Subgroup.inf_subgroupOf_right]
  rwa [← Subgroup.subgroupOf_normalizer_eq hT.le, e,
    Subgroup.relIndex_subgroupOf inf_le_left] at hcard

/-- **Maximal tori are conjugate by the identity component**: for a maximal torus `T` of a
compact Lie group `G` and `g ∈ G`, `g T g⁻¹ = c T c⁻¹` for some `c` in the identity component. -/
theorem exists_mem_connectedComponent_map_conj_eq {T : Subgroup G}
    (hT : IsMaximalTorus T) (g : G) :
    ∃ c ∈ connectedComponent (1 : G),
      T.map (MulAut.conj c).toMonoidHom = T.map (MulAut.conj g).toMonoidHom := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hTg := hT.map_conj g
  obtain ⟨_, d, _, hL⟩ := hG
  have : LieGroup (𝓡 d) ∞ G := hL
  obtain ⟨c, hc, h⟩ := hT.exists_mem_connectedComponentIn_map_conj_eq_of_le (𝓡 d) isClosed_univ
    hTg le_top le_top
  rw [Subgroup.coe_top, connectedComponentIn_univ] at hc
  exact ⟨c, hc, h⟩

end Lie

section Principal

variable {G : Type*} [Group G] {M : Type*} [MulAction G M]

/-- **Fixed sets of groups not conjugate into a principal isotropy group consist of nonprincipal
points**: if no conjugate of `Q` lies in the principal isotropy group `H`, every point of `M^Q`
lies on a nonprincipal orbit. -/
theorem fixedPoints_subset_nonprincipal {H Q : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    (hQ : ∀ g : G, ¬Q.map (MulAut.conj g).toMonoidHom ≤ H) :
    fixedPoints Q M ⊆ {z : M | ¬IsPrincipalOrbit G z} := by
  intro z hz hzp
  obtain ⟨x, hx⟩ := hH.1
  obtain ⟨g, hg⟩ := hzp.2 x
  rw [hx] at hg
  exact hQ g ((Subgroup.map_mono (mem_fixedPoints_subgroup_iff.1 hz)).trans hg)

end Principal

section Strata

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [T1Space M] [MulAction G M] [ContinuousSMul G M]

/-- **`B ∪ E` is the set of nonprincipal orbits** (Bredon, *Introduction to Compact
Transformation Groups*, p. 181): when a principal isotropy group exists, a point lies on a
singular or an exceptional orbit exactly when its orbit is not principal. -/
theorem isSingularOrbit_or_isExceptionalOrbit_iff {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) {x : M} :
    IsSingularOrbit G x ∨ IsExceptionalOrbit G x ↔ ¬IsPrincipalOrbit G x := by
  constructor
  · rintro (⟨K, hK, hKx, hfin⟩ | h)
    · intro hx
      obtain ⟨z, hz⟩ := hK.1
      obtain ⟨a, ha⟩ := hx.2 z
      rw [hz] at ha
      have hc : IsClosed (stabilizer G x : Set G) := isClosed_stabilizer_of_continuousSMul x
      have heq := eq_of_le_of_map_conj_eq (isClosed_map_conj hc a) (ha.trans hKx) rfl
      have hKeq : K = stabilizer G x := le_antisymm hKx (heq.le.trans ha)
      rw [hKeq, Subgroup.subgroupOf_self] at hfin
      exact hfin inferInstance
    · exact h.1
  · intro hx
    obtain ⟨g, hg⟩ := hH.2 x
    by_cases hf : ((H.map (MulAut.conj g).toMonoidHom).subgroupOf (stabilizer G x)).FiniteIndex
    · exact Or.inr ⟨hx, _, hH.map_conj g, hg, hf⟩
    · exact Or.inl ⟨_, hH.map_conj g, hg, hf⟩

end Strata

section Manifold

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {M : Type u} [TopologicalSpace M] [T2Space M]
  [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M) {n : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ParacompactSpace M]
include hG hM n

/-- **Fixed sets of tori on mod `p` acyclic manifolds** (Bredon, *Introduction to Compact
Transformation Groups*, Corollary IV.1.5, p. 174, applied to a torus `T` of `G`): if `M` is mod
`p` acyclic, so is `M^T`. -/
theorem isModCohomologyDisk_fixedPoints_isTorus {p : ℕ} [Fact p.Prime]
    (h : Cech.IsModCohomologyDisk p M ∅ 0) {T : Subgroup G} (hT : IsTorus T) :
    Cech.IsModCohomologyDisk p (fixedPoints T M) ∅ 0 := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hTc := hT.isClosed
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isConnected
  have : IsMulCommutative T := hT.isMulCommutative
  let _ : CommGroup T := { (inferInstance : Group T) with mul_comm := fun a b => mul_comm' a b }
  exact isModCohomologyDisk_fixedPoints_of_connectedSpace
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hTc) (hM.subgroup hG T hTc) (n := n) h

/-- **Fixed sets of extensions of `p`-groups by tori on mod `p` acyclic manifolds** (Bredon,
*Introduction to Compact Transformation Groups*, Corollary IV.1.5 (p. 174) for `T`, then
Theorem III.7.11 (p. 145) for `Q/T` acting on `M^T`): if `M` is mod `p` acyclic, so is `M^Q`. -/
theorem IsTorusByPGroup.isModCohomologyDisk {p : ℕ} [hp : Fact p.Prime]
    (h : Cech.IsModCohomologyDisk p M ∅ 0) {Q T : Subgroup G} (hQ : IsTorusByPGroup p Q T) :
    Cech.IsModCohomologyDisk p (fixedPoints Q M) ∅ 0 := by
  have := hG.isTopologicalGroup
  have := hQ.normal
  have := hQ.finite hp.out
  have hT := isModCohomologyDisk_fixedPoints_isTorus hG hM (n := n) h hQ.1
  have hX := finitistic_of_isModCohomologyDisk (n := n) hp.out h
  have hYeq : fixedPoints (T.subgroupOf Q) M = fixedPoints T M := by
    ext x
    exact ⟨fun hx t => hx ⟨⟨t, hQ.2.1 t.2⟩, t.2⟩, fun hx t => hx ⟨t.1, t.2⟩⟩
  have hYc : IsClosed (fixedPoints (T.subgroupOf Q) M) :=
    hYeq ▸ isClosed_fixedPoints_subgroup T
  exact Cech.fixed_isModCohomologyDisk_extension (T.subgroupOf Q) hQ.isPGroup
    (hX.subtype_of_isClosed hYc) (hT.of_homeomorph (Homeomorph.setCongr hYeq).symm (by simp))

variable [PreconnectedSpace (orbitRel.Quotient G M)]

/-- **Nonprincipal isotropy groups containing a principal one** (Bredon, *Introduction to
Compact Transformation Groups*, proof of Theorem IV.7.2, p. 202). Let `M` be mod `p` acyclic for
every prime `p`, `H` a principal isotropy group, and `y` a point on a nonprincipal orbit with
`H ⊆ G_y`. Then `G_y` contains an extension `Q` of a `p`-group by a torus, for some prime `p`,
no conjugate of which lies in `H`. -/
theorem exists_isTorusByPGroup_of_le_stabilizer
    (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) {y : M} (hy : ¬IsPrincipalOrbit G y)
    (hHy : H ≤ stabilizer G y) :
    ∃ p, p.Prime ∧ ∃ Q T : Subgroup G, IsTorusByPGroup p Q T ∧ Q ≤ stabilizer G y ∧
      ∀ g : G, ¬Q.map (MulAut.conj g).toMonoidHom ≤ H := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  set K := stabilizer G y
  have hKc : IsClosed (K : Set G) := isClosed_stabilizer_of_continuousSMul y
  have hHc : IsClosed (H : Set G) := hH.isClosed
  by_cases hr : lieRank H < lieRank K
  · -- a maximal torus of `G_y` is not conjugate into `H`
    obtain ⟨S, hS, hSK, hdim⟩ := exists_isTorus_coveringDim_eq_lieRank hG K
    refine ⟨2, Nat.prime_two, S, S, isTorusByPGroup_self hS, hSK, fun g hg => ?_⟩
    have h1 := coveringDim_le_lieRank hG (hS.map _ (continuous_conj_toMonoidHom g)) hg
    rw [coveringDim_map_conj hG, hdim] at h1
    have : lieRank K ≤ lieRank H := by exact_mod_cast h1
    omega
  -- a maximal torus `T` of `H` is one of `G_y`
  have hrK : lieRank K = lieRank H := le_antisymm (not_lt.1 hr) (lieRank_mono hG hHy)
  obtain ⟨T, hT, hTH, hdim⟩ := exists_isTorus_coveringDim_eq_lieRank hG H
  have hTHm : IsMaximalTorusOf H T :=
    (isMaximalTorusOf_iff_coveringDim_eq hG hHc).2 ⟨hT, hTH, hdim⟩
  have hTKm : IsMaximalTorusOf K T :=
    (isMaximalTorusOf_iff_coveringDim_eq hG hKc).2 ⟨hT, hTH.trans hHy, hdim.trans (by rw [hrK])⟩
  set N := Subgroup.normalizer (T : Set G)
  have hfin := hTKm.relIndex_inf_normalizer_ne_zero hG hKc
  -- Theorem IV.5.2: `N(T) ∩ G_y ≠ N(T) ∩ H`
  have hne : ¬K ⊓ N ≤ H ⊓ N := by
    intro hle
    obtain ⟨x₀, hx₀⟩ := hH.1
    have hTx₀ : x₀ ∈ fixedSubMulAction T M := fun t ht => by
      have : t ∈ stabilizer G x₀ := hx₀ ▸ hTH ht
      exact this
    have hx₀H : x₀ ∈ pointsOfType G H := by
      change OrbitType.mk _ = _
      rw [hx₀]
    have hx₀X := mem_principalFixedComponents_of_mem hTx₀ hx₀H
    have hyT : y ∈ fixedSubMulAction T M := fun t ht => (hTH.trans hHy) ht
    have hpre : IsPreconnected (fixedSubMulAction T M : Set M) := by
      have hfix : (fixedSubMulAction T M : Set M) = fixedPoints T M := by
        ext z
        exact ⟨fun hz t => hz t t.2, fun hz t ht => hz ⟨t, ht⟩⟩
      have := Fact.mk Nat.prime_two
      rw [hfix]
      exact isPreconnected_of_isModCohomologyDisk Nat.prime_two
        (isModCohomologyDisk_fixedPoints_isTorus hG hM (n := n) (hacyc 2 Nat.prime_two) hT)
    have hyX : y ∈ principalFixedComponents G H T M :=
      mem_principalFixedComponents_of_mem_connectedComponentIn hx₀X
        (hpre.subset_connectedComponentIn hTx₀ subset_rfl hyT)
    let y' : principalFixedComponents G H T M := ⟨y, hyX⟩
    have hstab : stabilizer N y' = H.subgroupOf N := by
      rw [SubMulAction.stabilizer_of_subMul, stabilizer_subgroup_eq_subgroupOf]
      ext m
      simp only [Subgroup.mem_subgroupOf]
      exact ⟨fun h => (hle ⟨h, m.2⟩).1, fun h => hHy h⟩
    have hyN : IsPrincipalOrbit N y' := by
      unfold IsPrincipalOrbit
      rw [hstab]
      exact isPrincipalIsotropy_principalFixedComponents hG hM hH hTHm
    exact hy ((isPrincipalOrbit_normalizer_iff hG hM hH hTHm y').1 hyN)
  -- a subgroup `Q/T` of `(N(T) ∩ G_y)/T` of order `pᵏ`, `pᵏ ∤ [N(T) ∩ H : T]`
  obtain ⟨p, k, hp, Q, hTQ, hQL, hk, hndvd⟩ := exists_relIndex_eq_pow_not_dvd
    (le_inf hTH Subgroup.le_normalizer) (inf_le_inf_right N hHy) inf_le_right hfin hne
  refine ⟨p, hp, Q, T, ⟨hT, hTQ, hQL.trans inf_le_right, k, hk⟩, hQL.trans inf_le_left,
    fun g hg => ?_⟩
  -- move `g T g⁻¹ ⊆ H` back to `T` inside `H`
  have hT1 : T.map (MulAut.conj g).toMonoidHom ≤ H := (Subgroup.map_mono hTQ).trans hg
  obtain ⟨h, hh, hhT⟩ := hTHm.exists_mem_map_conj_le hG hHc
    (hT.map _ (continuous_conj_toMonoidHom g)) hT1
  rw [map_conj_map_conj] at hhT
  have heq : T = T.map (MulAut.conj (h * g)).toMonoidHom :=
    eq_of_le_of_map_conj_eq (isClosed_map_conj hT.isClosed _) hhT rfl
  have hc : h * g ∈ N := mem_normalizer_of_map_conj_eq heq.symm
  have hQ2H : Q.map (MulAut.conj (h * g)).toMonoidHom ≤ H := by
    rw [← map_conj_map_conj]
    calc _ ≤ H.map (MulAut.conj h).toMonoidHom := Subgroup.map_mono hg
      _ = H := map_conj_eq_self_of_mem hh
  have hQ2N : Q.map (MulAut.conj (h * g)).toMonoidHom ≤ N := by
    rintro _ ⟨q, hq, rfl⟩
    show h * g * q * (h * g)⁻¹ ∈ N
    exact N.mul_mem (N.mul_mem hc (hQL hq).2) (N.inv_mem hc)
  have hTQ2 : T ≤ Q.map (MulAut.conj (h * g)).toMonoidHom := heq.le.trans (Subgroup.map_mono hTQ)
  have hrel : T.relIndex (Q.map (MulAut.conj (h * g)).toMonoidHom) = p ^ k := by
    conv_lhs => rw [heq]
    rw [Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj (h * g)).injective, hk]
  have hdvd : T.relIndex (Q.map (MulAut.conj (h * g)).toMonoidHom) ∣ T.relIndex (H ⊓ N) :=
    Dvd.intro _ (Subgroup.relIndex_mul_relIndex T _ _ hTQ2 (le_inf hQ2H hQ2N))
  exact hndvd (hrel ▸ hdvd)

/-- **Nonprincipal isotropy groups** (Bredon, *Introduction to Compact Transformation Groups*,
proof of Theorem IV.7.2, p. 202). Let `M` be mod `p` acyclic for every prime `p`, `H` a principal
isotropy group, and `y` a point on a nonprincipal orbit. Then `G_y` contains an extension `Q` of
a `p`-group by a torus, for some prime `p`, no conjugate of which lies in `H`; hence every point
of `M^Q` lies on a nonprincipal orbit (`fixedPoints_subset_nonprincipal`). -/
theorem exists_isTorusByPGroup_le_stabilizer
    (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) {y : M} (hy : ¬IsPrincipalOrbit G y) :
    ∃ p, p.Prime ∧ ∃ Q T : Subgroup G, IsTorusByPGroup p Q T ∧ Q ≤ stabilizer G y ∧
      ∀ g : G, ¬Q.map (MulAut.conj g).toMonoidHom ≤ H := by
  have := hG.isTopologicalGroup
  obtain ⟨g, hg⟩ := hH.2 y
  obtain ⟨p, hp, Q, T, hQ, hQy, hQH⟩ :=
    exists_isTorusByPGroup_of_le_stabilizer hG hM (n := n) hacyc (hH.map_conj g) hy hg
  refine ⟨p, hp, Q, T, hQ, hQy, fun g' hg' => hQH (g * g') ?_⟩
  rw [← map_conj_map_conj]
  exact Subgroup.map_mono hg'

/-- **Connecting the nonprincipal orbits through a core** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem IV.7.2, p. 202). Let `M` be mod `p` acyclic for every
prime `p` and let `C` be a connected set of points on nonprincipal orbits that meets `M^Q` for
every extension `Q` of a `p`-group by a torus. Then the set of points on nonprincipal orbits is
connected. -/
theorem isPreconnected_nonprincipal_of_core
    (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) {C : Set M} (hC : IsPreconnected C)
    (hCS : C ⊆ {x : M | ¬IsPrincipalOrbit G x})
    (hmeet : ∀ p, p.Prime → ∀ Q T : Subgroup G, IsTorusByPGroup p Q T →
      (fixedPoints Q M ∩ C).Nonempty) :
    IsPreconnected {x : M | ¬IsPrincipalOrbit G x} := by
  rcases eq_empty_or_nonempty {x : M | ¬IsPrincipalOrbit G x} with hS | ⟨y₀, hy₀⟩
  · rw [hS]
    exact isPreconnected_empty
  have hA : ∀ y : M, ¬IsPrincipalOrbit G y → ∃ A ⊆ {x : M | ¬IsPrincipalOrbit G x},
      y ∈ A ∧ IsPreconnected A ∧ (A ∩ C).Nonempty := fun y hy => by
    obtain ⟨p, hp, Q, T, hQ, hQy, hQH⟩ :=
      exists_isTorusByPGroup_le_stabilizer hG hM (n := n) hacyc hH hy
    have := Fact.mk hp
    exact ⟨fixedPoints Q M, fixedPoints_subset_nonprincipal hH hQH,
      mem_fixedPoints_subgroup_iff.2 hQy, isPreconnected_of_isModCohomologyDisk hp
        (hQ.isModCohomologyDisk hG hM (n := n) (hacyc p hp)), hmeet p hp Q T hQ⟩
  obtain ⟨-, -, -, -, c, -, hc⟩ := hA y₀ hy₀
  refine isPreconnected_of_forall c fun y hy => ?_
  obtain ⟨A, hAS, hyA, hApre, z, hzA, hzC⟩ := hA y hy
  exact ⟨A ∪ C, union_subset hAS hCS, Or.inr hc, Or.inl hyA, hApre.union z hzA hzC hC⟩

end Manifold

section Theorem

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {M : Type u} [TopologicalSpace M] [T2Space M]
  [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M) {n : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ParacompactSpace M]
include hG hM n

/-- **Theorem IV.7.2, stationary case** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.7.2, p. 201). Let a compact Lie group `G` act locally smoothly on a paracompact
manifold `M` modelled on `ℝⁿ` that is mod `p` acyclic for every prime `p`. If `G` has a
stationary point on `M`, then the set `B ∪ E` of points on nonprincipal orbits is connected. -/
theorem isPreconnected_nonprincipal_of_stationary
    (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) {x₀ : M}
    (hx₀ : ∀ g : G, g • x₀ = x₀) : IsPreconnected {x : M | ¬IsPrincipalOrbit G x} := by
  have := Fact.mk Nat.prime_two
  have : ConnectedSpace M := Cech.IsModCohomologyDisk.connectedSpace 2 (hacyc 2 Nat.prime_two)
  have : PreconnectedSpace (orbitRel.Quotient G M) :=
    inferInstanceAs (PreconnectedSpace (Quotient (orbitRel G M)))
  by_cases hx : IsPrincipalOrbit G x₀
  · -- all isotropy groups are `G`, and all orbits are principal
    have htop : stabilizer G x₀ = ⊤ := eq_top_iff.2 fun g _ => hx₀ g
    have hS : {x : M | ¬IsPrincipalOrbit G x} = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
      rw [mem_ofPred_eq] at hy
      apply hy
      obtain ⟨g, hg⟩ := hx.2 y
      rw [htop, Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective] at hg
      have : stabilizer G y = stabilizer G x₀ := by
        rw [htop]
        exact eq_top_iff.2 hg
      unfold IsPrincipalOrbit
      rw [this]
      exact hx
    rw [hS]
    exact isPreconnected_empty
  obtain ⟨H, hH, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hM
  exact isPreconnected_nonprincipal_of_core hG hM (n := n) hacyc hH isPreconnected_singleton
    (singleton_subset_iff.2 hx) fun p hp Q T hQ => ⟨x₀, fun q => hx₀ q, rfl⟩

/-- **Theorem IV.7.2, rank case** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.7.2, p. 201). Let a compact Lie group `G` act locally smoothly on a paracompact
manifold `M` modelled on `ℝⁿ` that is mod `p` acyclic for every prime `p`. If a principal
isotropy group `G_x` has rank less than the rank of `G`, then the set `B ∪ E` of points on
nonprincipal orbits is connected. -/
theorem isPreconnected_nonprincipal_of_lieRank_lt
    (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) {x : M}
    (hx : IsPrincipalOrbit G x) (hrk : lieRank (stabilizer G x) < lieRank (⊤ : Subgroup G)) :
    IsPreconnected {x : M | ¬IsPrincipalOrbit G x} := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := Fact.mk Nat.prime_two
  have : ConnectedSpace M := Cech.IsModCohomologyDisk.connectedSpace 2 (hacyc 2 Nat.prime_two)
  have : PreconnectedSpace (orbitRel.Quotient G M) :=
    inferInstanceAs (PreconnectedSpace (Quotient (orbitRel G M)))
  set H := stabilizer G x
  -- a maximal torus `T'` of `G`
  obtain ⟨T', hT'0, -, hdim⟩ := exists_isTorus_coveringDim_eq_lieRank hG ⊤
  have hT' : IsMaximalTorus T' := isMaximalTorusOf_top_iff.1
    ((isMaximalTorusOf_iff_coveringDim_eq hG (Subgroup.coe_top (G := G) ▸ isClosed_univ)).2
      ⟨hT'0, le_top, hdim⟩)
  -- the core `C = G₀ M^{T'}`
  set C := (fun q : G × M => q.1 • q.2) '' (connectedComponent (1 : G) ×ˢ fixedPoints T' M)
  have hF : IsPreconnected (fixedPoints T' M) := isPreconnected_of_isModCohomologyDisk
    Nat.prime_two (isModCohomologyDisk_fixedPoints_isTorus hG hM (n := n)
      (hacyc 2 Nat.prime_two) hT'0)
  have hC : IsPreconnected C :=
    (isPreconnected_connectedComponent.prod hF).image _ continuous_smul.continuousOn
  have hnp : ∀ w ∈ fixedPoints T' M, ¬IsPrincipalOrbit G w := by
    intro w hw hwp
    obtain ⟨g, hg⟩ := hwp.2 x
    have h1 := coveringDim_le_lieRank hG (hT'0.map _ (continuous_conj_toMonoidHom g))
      ((Subgroup.map_mono (mem_fixedPoints_subgroup_iff.1 hw)).trans hg)
    rw [coveringDim_map_conj hG, hdim] at h1
    have : lieRank (⊤ : Subgroup G) ≤ lieRank H := by exact_mod_cast h1
    omega
  have hCS : C ⊆ {x : M | ¬IsPrincipalOrbit G x} := by
    rintro _ ⟨⟨c, w⟩, ⟨-, hw⟩, rfl⟩ h
    exact hnp w hw ((isPrincipalOrbit_smul_iff c).1 h)
  refine isPreconnected_nonprincipal_of_core hG hM (n := n) hacyc hx hC hCS ?_
  intro p hp Q T hQ
  have := Fact.mk hp
  have := hQ.normal
  have := hQ.finite hp
  -- Lemma IV.7.1: `g Q g⁻¹ ⊆ N(T')`
  obtain ⟨g, hg⟩ := exists_map_conj_le_normalizer hG hT' hQ.1 hQ.2.1 hQ.isPGroup
  set N := Subgroup.normalizer (T' : Set G)
  set Q₁ := Q.map (MulAut.conj g).toMonoidHom
  have hQ₁ := hQ.map_conj g
  have hT₁ : T.map (MulAut.conj g).toMonoidHom ≤ T' :=
    le_of_isTorus_of_le_normalizer hG hT' hQ₁.1 (hQ₁.2.1.trans hg)
  -- `Q₁ T'` is an extension of a `p`-group by `T'`
  have hTN : T' ≤ N := Subgroup.le_normalizer
  have hR : IsTorusByPGroup p (Q₁ ⊔ T') T' := by
    refine ⟨hT'.isTorus, le_sup_right, sup_le hg hTN, ?_⟩
    have : (T'.subgroupOf N).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hTN).2 le_rfl
    have h1 : T'.relIndex (Q₁ ⊔ T') = T'.relIndex Q₁ := by
      rw [← Subgroup.relIndex_subgroupOf (sup_le hg hTN), Subgroup.subgroupOf_sup hg hTN,
        Subgroup.relIndex_sup_right, Subgroup.relIndex_subgroupOf hg]
    obtain ⟨k, hk⟩ := hQ₁.2.2.2
    have h2 : T'.relIndex Q₁ ∣ p ^ k := by
      rw [← Subgroup.inf_relIndex_right, ← hk]
      exact Subgroup.relIndex_dvd_of_le_left (L := Q₁) (le_inf hT₁ hQ₁.2.1)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 h2
    exact ⟨j, h1.trans hj⟩
  -- a point `w` of `M^{Q₁ T'}`; then `g⁻¹ w ∈ M^Q ∩ C`
  obtain ⟨⟨w, hw⟩⟩ := Cech.nonempty_of_isModCohomologyDisk
    (hR.isModCohomologyDisk hG hM (n := n) (hacyc p hp))
  have hwQ₁ : Q₁ ≤ stabilizer G w := le_sup_left.trans (mem_fixedPoints_subgroup_iff.1 hw)
  have hwT' : T' ≤ stabilizer G w := le_sup_right.trans (mem_fixedPoints_subgroup_iff.1 hw)
  have hz : Q ≤ stabilizer G (g⁻¹ • w) := by
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    have := Subgroup.map_mono (f := (MulAut.conj g⁻¹).toMonoidHom) hwQ₁
    rwa [map_conj_map_conj, inv_mul_cancel, map_conj_one] at this
  obtain ⟨c, hc, hcT⟩ := exists_mem_connectedComponent_map_conj_eq hG hT' g⁻¹
  have hF' : c⁻¹ • g⁻¹ • w ∈ fixedPoints T' M := by
    refine mem_fixedPoints_subgroup_iff.2 ?_
    rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj]
    have := Subgroup.map_mono (f := (MulAut.conj c⁻¹).toMonoidHom)
      (Subgroup.map_mono (f := (MulAut.conj g⁻¹).toMonoidHom) hwT')
    rwa [← hcT, map_conj_map_conj, inv_mul_cancel, map_conj_one] at this
  refine ⟨g⁻¹ • w, mem_fixedPoints_subgroup_iff.2 hz, ⟨c, c⁻¹ • g⁻¹ • w⟩, ⟨hc, hF'⟩, ?_⟩
  exact smul_inv_smul c (g⁻¹ • w)

/-- **Theorem IV.7.2** (Bredon, *Introduction to Compact Transformation Groups*, Theorem IV.7.2,
p. 201). Let a compact Lie group `G` act locally smoothly on a paracompact manifold `M` modelled
on `ℝⁿ` that is mod `p` acyclic for every prime `p`. Assume either that `G` has a stationary
point on `M` or that a principal isotropy group has rank less than the rank of `G`. Then the
union `B ∪ E` of the singular and the exceptional orbits is connected. -/
theorem isPreconnected_singular_union_exceptional
    (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0)
    (h : (∃ x₀ : M, ∀ g : G, g • x₀ = x₀) ∨
      ∃ x : M, IsPrincipalOrbit G x ∧ lieRank (stabilizer G x) < lieRank (⊤ : Subgroup G)) :
    IsPreconnected {x : M | IsSingularOrbit G x ∨ IsExceptionalOrbit G x} := by
  have := hG.isTopologicalGroup
  have := Fact.mk Nat.prime_two
  have : ConnectedSpace M := Cech.IsModCohomologyDisk.connectedSpace 2 (hacyc 2 Nat.prime_two)
  have : PreconnectedSpace (orbitRel.Quotient G M) :=
    inferInstanceAs (PreconnectedSpace (Quotient (orbitRel G M)))
  obtain ⟨H, hH, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hM
  have hS : {x : M | IsSingularOrbit G x ∨ IsExceptionalOrbit G x} =
      {x : M | ¬IsPrincipalOrbit G x} :=
    Set.ext fun x => isSingularOrbit_or_isExceptionalOrbit_iff hH
  rw [hS]
  rcases h with ⟨x₀, hx₀⟩ | ⟨x, hx, hrk⟩
  · exact isPreconnected_nonprincipal_of_stationary hG hM (n := n) hacyc hx₀
  · exact isPreconnected_nonprincipal_of_lieRank_lt hG hM (n := n) hacyc hx hrk

end Theorem

end TopComb

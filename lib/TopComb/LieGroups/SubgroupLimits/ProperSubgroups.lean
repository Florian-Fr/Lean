module

public import TauCeti.Geometry.Lie.Subgroup.Torus
public import TopComb.LieGroups.SubgroupLimits.Approximation
public import TopComb.LieGroups.SubgroupLimits.Semisimple
import TopComb.LieGroups.BoundedWeylGroups.FiniteSubgroups
import TopComb.LieGroups.BoundedWeylGroups.MaximalRank
import TopComb.LieGroups.Finiteness.ConjugacyClasses
import TopComb.LieGroups.Finiteness.ConnectedSolvable
import TopComb.LieGroups.Finiteness.DerivedLength
import TopComb.LieGroups.Finiteness.QuotientLieGroup
import TopComb.LieGroups.Finiteness.WeylCentralizer
import TopComb.TransformationGroups.ClosedSubgroupInduction
import TopComb.TransformationGroups.Homogeneous
import TopComb.TransformationGroups.MaximalRankOrbits
import TopComb.TransformationGroups.PrincipalOrbit
import TopComb.TransformationGroups.ToralSubgroups

/-!
# Compact Lie groups that are not limits of proper subgroups

Let `G` be a compact Lie group with identity component `G₀`. If `G₀` is semisimple, then there is a
neighbourhood `U` of `1` such that `G` is the only closed subgroup `H` of `G` with `U H = G`
(`exists_mem_nhds_forall_eq_top_of_mul_eq_univ`): `G` is not a limit of proper closed subgroups.
This is one half of T. tom Dieck, *Transformation Groups*, Proposition IV.(3.7) (p. 250).

The proof is not the one of the book and does not pass to subsequences. Let `H` be a closed subgroup
with `U H = G` and identity component `C`.

* Only finitely many normalizers of closed connected subgroups occur up to conjugation. So the
  normalizer of `C`, which contains `H`, is `G` if `U` is small, and `C` is normal in `G`.
* If `G₀` is semisimple, then `G` has only finitely many closed connected normal subgroups
  (`finite_setOf_normal_isConnected`): `C` is determined by its centralizer.
* By Jordan's theorem, applied to `H/C` in `G/C`, there is a number `m`, which depends only on `G`,
  such that `x ^ m` and `y ^ m` commute modulo `C` for all `x, y ∈ H`. If `U` is small, then this
  holds for all `x, y ∈ G`. Every element of `G₀` is an `m`-th power, so `C` contains the
  commutator subgroup of `G₀`, hence `G₀`. Therefore `G₀ ≤ H`, and `H = G` for `U ⊆ G₀`.

For the other half, `exists_normal_isTorus_quotient_of_not_isSemisimple` says that `G` has a closed
normal subgroup `L` such that `G/L` is a finite extension of a torus of positive dimension, if `G₀`
is not semisimple. Proper closed subgroups of `G/L` close to `G/L` give such subgroups of `G`, by
`exists_proper_isClosed_mul_eq_univ_of_quotient`.
-/

@[expose] public section

open Set Topology Filter Pointwise TauCeti.Lie
open scoped ContDiff Manifold commutatorElement IsMulCommutative

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]

/-! ### Connected normal subgroups -/

/-- The identity component of a compact Lie group is contained in `ZC · C` for every closed normal
subgroup `C`, where `ZC` is the centralizer of `C`. -/
theorem connectedComponentOfOne_le_centralizer_sup
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {C : Subgroup G} (hCn : C.Normal)
    (hC : IsClosed (C : Set G)) :
    Subgroup.connectedComponentOfOne G ≤ Subgroup.centralizer (C : Set G) ⊔ C := by
  have := hG.t2Space
  have h1 := centralizer_sup_relIndex_normalizer_ne_zero hG hC
  rw [Subgroup.normalizer_eq_top] at h1
  exact inf_eq_right.1 (le_of_isConnected_of_relIndex_ne_zero
    (K := Subgroup.connectedComponentOfOne G) isConnected_connectedComponent le_top
    (isClosed_centralizer_sup hC) h1)

/-- **Finitely many connected normal subgroups.** A compact Lie group with semisimple identity
component has only finitely many closed connected normal subgroups. -/
theorem finite_setOf_normal_isConnected (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hs : IsSemisimpleLieGroup (Subgroup.connectedComponentOfOne G)) :
    {C : Subgroup G | C.Normal ∧ IsClosed (C : Set G) ∧ IsConnected (C : Set G)}.Finite := by
  have := hG.t2Space
  set G₀ := Subgroup.connectedComponentOfOne G with hG₀
  have hcl : IsClosed (G₀ : Set G) := isClosed_connectedComponent
  have hG₀L := isFiniteDimRealLieGroup_subgroup_of_isClosed hG G₀ hcl
  have : CompactSpace G₀ := isCompact_iff_compactSpace.1 hcl.isCompact
  have : ConnectedSpace G₀ := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hZ : Finite (Subgroup.center G₀) := (isSemisimpleLieGroup_iff_finite_center hG₀L).1 hs
  let F : Subgroup G := (Subgroup.center G₀).map G₀.subtype
  have hF : Finite F := ((Set.toFinite (Subgroup.center G₀ : Set G₀)).image _).to_subtype
  -- the centralizers of the subgroups form a finite set
  refine Set.Finite.of_finite_image (f := fun C : Subgroup G => Subgroup.centralizer (C : Set G))
    (Set.Finite.of_finite_image (f := OrbitType.mk)
      ((finite_orbitType_centralizers hG).subset ?_) ?_) ?_
  · rintro _ ⟨_, ⟨C, -, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · rintro _ ⟨C, ⟨hCn, -, -⟩, rfl⟩ _ ⟨C', -, rfl⟩ h
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 h
    have hn : (Subgroup.centralizer (C : Set G)).Normal := inferInstance
    refine (map_conj_eq_of_mem_normalizer ?_).symm.trans hg
    rw [Subgroup.normalizer_eq_top]
    exact Subgroup.mem_top g
  -- a subgroup is determined by its centralizer
  have key : ∀ C : Subgroup G, C.Normal → IsClosed (C : Set G) → IsConnected (C : Set G) →
      C ≤ Subgroup.centralizer (Subgroup.centralizer (C : Set G) : Set G) ⊓ G₀ ∧
      C.relIndex (Subgroup.centralizer (Subgroup.centralizer (C : Set G) : Set G) ⊓ G₀) ≠ 0 := by
    intro C hCn hC hCc
    have hCG : C ≤ G₀ := hCc.isPreconnected.subset_connectedComponent C.one_mem
    have hCD : C ≤ Subgroup.centralizer (Subgroup.centralizer (C : Set G) : Set G) :=
      Subgroup.le_centralizer_iff.1 le_rfl
    refine ⟨le_inf hCD hCG, ?_⟩
    have hle : Subgroup.centralizer (Subgroup.centralizer (C : Set G) : Set G) ⊓ G₀ ≤ F ⊔ C := by
      rintro d ⟨hd, hdG⟩
      obtain ⟨z, hz, c, hc, rfl⟩ := Subgroup.mem_sup_of_normal_right.1
        (connectedComponentOfOne_le_centralizer_sup hG hCn hC hdG)
      have hzG : z ∈ G₀ := (Subgroup.mul_mem_cancel_right _ (hCG hc)).1 hdG
      have hzD : z ∈ Subgroup.centralizer (Subgroup.centralizer (C : Set G) : Set G) :=
        (Subgroup.mul_mem_cancel_right _ (hCD hc)).1 hd
      have hle' : Subgroup.centralizer (C : Set G) ⊔ C ≤ Subgroup.centralizer {z} := by
        refine sup_le (fun x hx => ?_) fun x hx => ?_
        · exact Subgroup.mem_centralizer_singleton_iff.2
            (Subgroup.mem_centralizer_iff.1 hzD x hx)
        · exact Subgroup.mem_centralizer_singleton_iff.2
            (Subgroup.mem_centralizer_iff.1 hz x hx)
      refine Subgroup.mul_mem_sup ⟨⟨z, hzG⟩, Subgroup.mem_center_iff.2 fun x => ?_, rfl⟩ hc
      exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1
        (hle' (connectedComponentOfOne_le_centralizer_sup hG hCn hC x.2)))
    refine fun h => ?_
    have h1 := Subgroup.relIndex_eq_zero_of_le_right hle h
    rw [Subgroup.relIndex_sup_right] at h1
    exact Subgroup.index_ne_zero_of_finite (H := C.subgroupOf F) h1
  rintro C ⟨hCn, hC, hCc⟩ C' ⟨hCn', hC', hCc'⟩ h
  have h1 := key C hCn hC hCc
  have h2 := key C' hCn' hC' hCc'
  simp only at h
  rw [← h] at h2
  exact eq_of_isConnected_of_relIndex_ne_zero hC hCc h1.1 h1.2 hC' hCc' h2.1 h2.2

/-! ### Power maps and commutators -/

/-- Every element of the identity component of a compact Lie group has an `m`-th root in the
identity component, `m > 0`. -/
theorem exists_pow_eq_of_mem_connectedComponentOfOne
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {m : ℕ} (hm : 0 < m) {x : G}
    (hx : x ∈ Subgroup.connectedComponentOfOne G) : ∃ y : G, y ^ m = x := by
  have := hG.t2Space
  obtain ⟨T, hT, hxT⟩ : ∃ T : Subgroup G, IsTorus T ∧ x ∈ T := by
    obtain ⟨-, d, cs, hd⟩ := hG
    let _ := cs
    have : LieGroup (𝓡 d) ∞ G := hd
    obtain ⟨T, hT, hxT⟩ := exists_isMaximalTorus_mem_of_mem_connectedComponentOfOne (𝓡 d) hx
    exact ⟨T, hT.isTorus, hxT⟩
  have := hT.isMulCommutative
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.1 hT.isConnected
  obtain ⟨y, hy⟩ := (torus_pow_surjective_and_dense
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hT.isClosed)).1 m hm ⟨x, hxT⟩
  exact ⟨y, congrArg Subtype.val hy⟩

/-- Let `C` be a closed subgroup of a compact Lie group `G` and `m > 0`. For all sufficiently small
neighbourhoods `U` of `1` the following holds: if some subgroup `H` with `U H = G` satisfies
`[x ^ m, y ^ m] ∈ C` for all `x, y ∈ H`, then `C` contains the commutator subgroup of the identity
component of `G`. -/
theorem eventually_forall_commutator_le_of_mul_eq_univ
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {C : Subgroup G} (hC : IsClosed (C : Set G))
    {m : ℕ} (hm : 0 < m) :
    ∀ᶠ U in (𝓝 (1 : G)).smallSets, ∀ H : Subgroup G, U * (H : Set G) = univ →
      (∀ x ∈ H, ∀ y ∈ H, ⁅x ^ m, y ^ m⁆ ∈ C) →
        ⁅Subgroup.connectedComponentOfOne G, Subgroup.connectedComponentOfOne G⁆ ≤ C := by
  have hf : Continuous fun z : G × G => ⁅z.1 ^ m, z.2 ^ m⁆ := by
    simp only [commutatorElement_def]
    fun_prop
  filter_upwards [eventually_forall_mem_of_forall_mem_of_mul_eq_univ hf hC] with U hU H hH hHC
  refine Subgroup.commutator_le.2 fun x hx y hy => ?_
  obtain ⟨a, rfl⟩ := exists_pow_eq_of_mem_connectedComponentOfOne hG hm hx
  obtain ⟨b, rfl⟩ := exists_pow_eq_of_mem_connectedComponentOfOne hG hm hy
  exact hU H hH hHC a b

/-- A closed subgroup of a compact Lie group that contains the commutator subgroup of the identity
component contains the identity component, if the latter is semisimple. -/
theorem connectedComponentOfOne_le_of_commutator_le
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hs : IsSemisimpleLieGroup (Subgroup.connectedComponentOfOne G)) {C : Subgroup G}
    (hC : IsClosed (C : Set G))
    (h : ⁅Subgroup.connectedComponentOfOne G, Subgroup.connectedComponentOfOne G⁆ ≤ C) :
    Subgroup.connectedComponentOfOne G ≤ C := by
  have hcl : IsClosed (Subgroup.connectedComponentOfOne G : Set G) := isClosed_connectedComponent
  have hG₀L := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hcl
  have : CompactSpace (Subgroup.connectedComponentOfOne G) :=
    isCompact_iff_compactSpace.1 hcl.isCompact
  have : ConnectedSpace (Subgroup.connectedComponentOfOne G) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have h1 := (isSemisimpleLieGroup_iff_topologicalClosure_commutator hG₀L).1 hs
  have h2 : (commutator (Subgroup.connectedComponentOfOne G)).topologicalClosure ≤
      C.subgroupOf (Subgroup.connectedComponentOfOne G) := by
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun a _ b _ => ?_)
      (hC.preimage continuous_subtype_val)
    exact h (Subgroup.commutator_mem_commutator a.2 b.2)
  exact fun x hx => h2 (h1 ▸ Subgroup.mem_top (⟨x, hx⟩ : Subgroup.connectedComponentOfOne G))

/-! ### Closed subgroups close to the group -/

/-- Let `G` be a compact Lie group whose identity component is semisimple. For all sufficiently
small neighbourhoods `U` of `1`, the only closed subgroup `H` of `G` with `U H = G` is `G`. -/
theorem eventually_forall_eq_top_of_mul_eq_univ (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hs : IsSemisimpleLieGroup (Subgroup.connectedComponentOfOne G)) :
    ∀ᶠ U in (𝓝 (1 : G)).smallSets, ∀ H : Subgroup G, IsClosed (H : Set G) →
      U * (H : Set G) = univ → H = ⊤ := by
  have := hG.t2Space
  have hopen : (Subgroup.connectedComponentOfOne G : Set G) ∈ 𝓝 (1 : G) := by
    have := locallyConnectedSpace_of_isFiniteDimRealLieGroup hG
    exact isOpen_connectedComponent.mem_nhds mem_connectedComponent
  have hN : (OrbitType.mk '' {N : Subgroup G | ∃ K : Subgroup G, IsClosed (K : Set G) ∧
      IsConnected (K : Set G) ∧ N = Subgroup.normalizer (K : Set G)}).Finite := by
    obtain ⟨-, d, cs, hd⟩ := hG
    let _ := cs
    have : LieGroup (𝓡 d) ∞ G := hd
    exact finite_orbitType_normalizers (𝓡 d)
  obtain ⟨b, hb⟩ := exists_forall_abelian_modulo_normal hG
  filter_upwards [eventually_smallSets.2 ⟨_, hopen, fun _ h => h⟩,
    eventually_forall_eq_top_of_finite_orbitType (by
      rintro _ ⟨K, hK, -, rfl⟩
      exact isClosed_normalizer hK) hN,
    (eventually_all_finite (finite_setOf_normal_isConnected hG hs)).2 fun C hC =>
      eventually_forall_commutator_le_of_mul_eq_univ hG hC.2.1 b.factorial_pos]
    with U hU₀ hUN hUC H hH hUH
  obtain ⟨C, hCH, hC, hCc, hHC, hi⟩ := exists_identity_component hG hH
  -- the identity component of `H` is normal in `G`
  have h1 : Subgroup.normalizer (C : Set G) = ⊤ := by
    refine hUN _ ⟨C, hC, hCc, rfl⟩ (univ_subset_iff.1 ?_)
    rw [← hUH]
    exact mul_subset_mul_left hHC
  have hCn : C.Normal := Subgroup.normalizer_eq_top_iff.1 h1
  -- Jordan's theorem modulo `C`
  obtain ⟨A, hAH, hAn, hA0, hAb, hAC⟩ := hb C hCn hC H hCH hi
  have hpow : ∀ x ∈ H, x ^ b.factorial ∈ A := fun x hx => by
    have h2 : (⟨x, hx⟩ : H) ^ (A.subgroupOf H).index ∈ A.subgroupOf H :=
      Subgroup.pow_index_mem _ _
    obtain ⟨k, hk⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hA0) hAb.le
    have h3 : x ^ A.relIndex H ∈ A := h2
    rw [hk, pow_mul]
    exact A.pow_mem h3 k
  have h2 := hUC C ⟨hCn, hC, hCc⟩ H hUH fun x hx y hy =>
    hAC (Subgroup.commutator_mem_commutator (hpow x hx) (hpow y hy))
  exact eq_top_of_mul_eq_univ_of_subset hU₀
    ((connectedComponentOfOne_le_of_commutator_le hG hs hC h2).trans hCH) hUH

/-- **Groups that are not limits of proper subgroups** (T. tom Dieck, *Transformation Groups*,
IV.(3.7), p. 250, one half). Let `G` be a compact Lie group whose identity component is semisimple.
There is a neighbourhood `U` of `1` such that `G` is the only closed subgroup `H` of `G` with
`U H = G`. -/
theorem exists_mem_nhds_forall_eq_top_of_mul_eq_univ
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hs : IsSemisimpleLieGroup (Subgroup.connectedComponentOfOne G)) :
    ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, IsClosed (H : Set G) → U * (H : Set G) = univ → H = ⊤ := by
  obtain ⟨U, hU, h⟩ := eventually_smallSets.1 (eventually_forall_eq_top_of_mul_eq_univ hG hs)
  exact ⟨U, hU, h U subset_rfl⟩

/-! ### Groups whose identity component is not semisimple -/

/-- **Torus quotients.** Let `G` be a compact Lie group whose identity component is not semisimple.
Then `G` has a closed normal subgroup `L`, contained in the identity component, such that `G/L` has
an infinite normal torus of finite index. -/
theorem exists_normal_isTorus_quotient_of_not_isSemisimple
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hs : ¬ IsSemisimpleLieGroup (Subgroup.connectedComponentOfOne G)) :
    ∃ (L : Subgroup G) (_ : L.Normal), IsClosed (L : Set G) ∧
      L ≤ Subgroup.connectedComponentOfOne G ∧
      ∃ T : Subgroup (G ⧸ L), T.Normal ∧ T.FiniteIndex ∧ IsTorus T ∧ Infinite T := by
  have := hG.t2Space
  set G₀ := Subgroup.connectedComponentOfOne G with hG₀
  have hcl : IsClosed (G₀ : Set G) := isClosed_connectedComponent
  have hG₀L := isFiniteDimRealLieGroup_subgroup_of_isClosed hG G₀ hcl
  have : CompactSpace G₀ := isCompact_iff_compactSpace.1 hcl.isCompact
  have : ConnectedSpace G₀ := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hG₀n : G₀.Normal := inferInstance
  let L : Subgroup G := ⁅G₀, G₀⁆.topologicalClosure
  have hLc : IsClosed (L : Set G) := Subgroup.isClosed_topologicalClosure _
  have hLn : L.Normal := Subgroup.is_normal_topologicalClosure _
  have hLG : L ≤ G₀ := Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le_left _ _) hcl
  have hne : ¬ G₀ ≤ L := fun h => hs <| by
    rw [isSemisimpleLieGroup_iff_topologicalClosure_commutator hG₀L, Subgroup.eq_top_iff']
    intro x
    have h1 : (x : G) ∈ closure ((⁅G₀, G₀⁆ : Subgroup G) : Set G) := h x.2
    have h2 : ((⁅G₀, G₀⁆ : Subgroup G) : Set G) =
        Subtype.val '' ((commutator G₀ : Subgroup G₀) : Set G₀) := by
      rw [commutator_def, ← G₀.coe_subtype, ← Subgroup.coe_map, Subgroup.map_commutator,
        ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    rw [h2] at h1
    exact (IsEmbedding.subtypeVal.closure_eq_preimage_closure_image _).ge h1
  have hf : Function.Surjective (QuotientGroup.mk' L) := QuotientGroup.mk'_surjective L
  have hfc : Continuous (QuotientGroup.mk' L) := QuotientGroup.continuous_mk
  have hTc : IsConnected ((G₀.map (QuotientGroup.mk' L) : Subgroup (G ⧸ L)) : Set (G ⧸ L)) :=
    isConnected_connectedComponent.image _ hfc.continuousOn
  have hQ := isFiniteDimRealLieGroup_quotient hG hLc
  have := hQ.t2Space
  refine ⟨L, hLn, hLc, hLG, G₀.map (QuotientGroup.mk' L), hG₀n.map _ hf, ⟨?_⟩, ⟨?_, hTc, ?_⟩, ?_⟩
  · have := locallyConnectedSpace_of_isFiniteDimRealLieGroup hG
    have h1 := ((finiteIndex_iff_connectedComponentOfOne_le (L := G) hcl).2 le_rfl).index_ne_zero
    exact ne_zero_of_dvd_ne_zero h1 (Subgroup.index_map_dvd _ hf)
  · exact hcl.isCompact.image hfc
  · refine ⟨⟨?_⟩⟩
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    refine Subtype.ext (commutatorElement_eq_one_iff_mul_comm.1 ?_)
    exact (QuotientGroup.eq_one_iff ⁅a, b⁆).2 (Subgroup.le_topologicalClosure _
      (Subgroup.commutator_mem_commutator ha hb))
  · by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have h4 := le_of_isConnected_of_relIndex_ne_zero (L := ⊥) hTc le_rfl
      (by simp) (by rw [Subgroup.relIndex_bot_left]; exact Nat.card_pos.ne')
    rw [bot_inf_eq, eq_comm, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h4
    exact hne h4

end TopComb

module

public import TopComb.TransformationGroups.SubgroupSpaceLimits.IdentityComponents
public import TopComb.BurnsideRing.Congruences
import TopComb.LieGroups.BoundedWeylGroups.MaximalRank

/-!
# The preimage of the identity component of `NH/H`

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercise IV.(3.8) 6 (p. 251). Let `G` be a
compact Lie group and `S(G)` the space of closed subgroups (`SubgroupSpace G`). For a closed
subgroup `H` let `SubgroupSpace.weylComponent H` be the preimage in `NH` of the identity component
of `NH/H`. If this component is a torus, it is the only maximal torus of `NH/H`.

* `SubgroupSpace.continuous_weylComponent`: the map `H ↦ weylComponent H` of `S(G)` is continuous;
* `SubgroupSpace.finite_normalizerQuotient_weylComponent`,
  `SubgroupSpace.weylComponent_eq_self_iff`: `NP/P` is finite for `P = weylComponent H`, and
  `weylComponent H = H` if and only if `NH/H` is finite. Hence `weylComponent` is a retraction of
  `S(G)` onto the subspace `T(G)` of the closed subgroups `H` with finite `NH/H`;
* `SubgroupClassSpace.weylComponent`: the induced retraction of `ψ(G)` onto `φ(G)`
  (`finiteWeylClasses G`), and its continuity.

Continuity is proved as follows. Let `H i → H` and let `P` be a limit of the preimages `P i` for
`H i`. Then `P` is a connected extension of `H`, so `P` is contained in the preimage for `H`.
Conversely this preimage is `(ZH)₀ H`, where `ZH` is the centralizer. If `H i ⊆ H`, then `(ZH)₀`
centralizes `H i`, so `(ZH)₀ ⊆ P i`, and in general there are `g i → 1` with `g i H i (g i)⁻¹ ⊆ H`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Pointwise MulAction

namespace TopComb

namespace SubgroupSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### Preimages of connected subgroups of `NH/H` -/

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- `x` lies in the preimage in `NH` of a subgroup `S` of `NH/H` if and only if `x ∈ NH` and
`x H ∈ S`. -/
theorem mem_weylPreimage_iff {H : Subgroup G} {S : Subgroup (NormalizerQuotient H)} {x : G} :
    x ∈ weylPreimage H S ↔ ∃ hx : x ∈ Subgroup.normalizer (H : Set G),
      ((⟨x, hx⟩ : Subgroup.normalizer (H : Set G)) : NormalizerQuotient H) ∈ S := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n.2, hn⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, h, rfl⟩

/-- The preimage in `NH` of a closed subgroup of `NH/H` is closed. -/
theorem isClosed_weylPreimage_of_isClosed {H : Subgroup G} (hH : IsClosed (H : Set G))
    {S : Subgroup (NormalizerQuotient H)} (hS : IsClosed (S : Set (NormalizerQuotient H))) :
    IsClosed (weylPreimage H S : Set G) :=
  (Subgroup.isClosed_normalizer hH).isClosedEmbedding_subtypeVal.isClosedMap _
    (hS.preimage QuotientGroup.continuous_mk)

variable [CompactSpace G]

/-- For a closed connected subgroup `S` of `NH/H`, the preimage of `S` in `NH` is a connected
extension of `H`. -/
theorem isConnectedExtension_of_weylPreimage (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H P : SubgroupSpace G} {S : Subgroup (NormalizerQuotient H.toSubgroup)}
    (hSc : IsConnected (S : Set (NormalizerQuotient H.toSubgroup)))
    (hP : P.toSubgroup = weylPreimage H.toSubgroup S) : IsConnectedExtension H P := by
  have := hG.t2Space
  set N := Subgroup.normalizer (H.toSubgroup : Set G) with hN
  have hPN : P.toSubgroup ≤ N := fun x hx => (mem_weylPreimage_iff.1 (hP ▸ hx)).1
  refine ⟨toSubgroup_le_toSubgroup.1 (hP ▸ le_weylPreimage _ _), hPN, fun x hx => ?_⟩
  let q : N →* NormalizerQuotient H.toSubgroup := QuotientGroup.mk' (H.toSubgroup.subgroupOf N)
  have hPS : (P.toSubgroup.subgroupOf N).map q = S := by
    ext s
    obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective _ s
    constructor
    · rintro ⟨m, hm, hmn⟩
      rw [← hmn]
      exact (mem_weylPreimage_iff.1 (hP ▸ (hm : (m : G) ∈ P.toSubgroup))).2
    · exact fun h => ⟨n, (hP.symm ▸ mem_weylPreimage_iff.2 ⟨n.2, h⟩ : (n : G) ∈ P.toSubgroup), rfl⟩
  set P₀ := identityComponentOf P.toSubgroup with hP₀
  have hle : P₀ ≤ P.toSubgroup := identityComponentOf_le _
  let D := (P₀.subgroupOf N).map q
  have : CompactSpace N :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_normalizer H.isClosed).isCompact
  have hHc : IsClosed (H.toSubgroup.subgroupOf N : Set N) :=
    H.isClosed.preimage continuous_subtype_val
  have hDc : IsClosed (D : Set (NormalizerQuotient H.toSubgroup)) :=
    (((isClosed_identityComponentOf P.isClosed).preimage continuous_subtype_val).isCompact.image
      QuotientGroup.continuous_mk).isClosed
  have hDS : D.relIndex S ≠ 0 := by
    have h1 := relIndex_identityComponentOf_ne_zero hG (K := P.toSubgroup) P.isClosed
    rw [← Subgroup.relIndex_subgroupOf hPN] at h1
    rw [← hPS, ← Subgroup.relIndex_comap]
    exact fun h0 => h1 (Nat.eq_zero_of_zero_dvd
      (h0 ▸ Subgroup.relIndex_dvd_of_le_left _ (Subgroup.le_comap_map _ _)))
  have hSD : S ≤ D := inf_eq_right.1 (le_of_isConnected_of_relIndex_ne_zero hSc le_rfl hDc hDS)
  have hx' : x ∈ P.toSubgroup := hx
  rw [hP] at hx'
  obtain ⟨hxN, hxS⟩ := mem_weylPreimage_iff.1 hx'
  obtain ⟨c, hc, hcx⟩ := hSD hxS
  exact ⟨c, hc, (c : G)⁻¹ * x, Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 hcx),
    mul_inv_cancel_left _ _⟩

/-! ### The preimage of the identity component -/

omit [CompactSpace G] in
/-- **The preimage `τ(H)` in `NH` of the identity component of `NH/H`** (tom Dieck, *Transformation
Groups*, Exercise IV.(3.8) 6 (p. 251)). -/
def weylComponent (H : SubgroupSpace G) : SubgroupSpace G :=
  mk (weylPreimage H.toSubgroup
      (Subgroup.connectedComponentOfOne (NormalizerQuotient H.toSubgroup)))
    (isClosed_weylPreimage_of_isClosed H.isClosed isClosed_connectedComponent)

omit [CompactSpace G] in
/-- `x` lies in `τ(H)` if and only if `x ∈ NH` and `x H` lies in the identity component of
`NH/H`. -/
theorem mem_weylComponent_iff {H : SubgroupSpace G} {x : G} :
    x ∈ H.weylComponent ↔ ∃ hx : x ∈ Subgroup.normalizer (H.toSubgroup : Set G),
      ((⟨x, hx⟩ : Subgroup.normalizer (H.toSubgroup : Set G)) : NormalizerQuotient H.toSubgroup) ∈
        Subgroup.connectedComponentOfOne (NormalizerQuotient H.toSubgroup) :=
  mem_weylPreimage_iff

omit [CompactSpace G] in
/-- `H ⊆ τ(H)`. -/
theorem le_weylComponent (H : SubgroupSpace G) : H ≤ H.weylComponent :=
  toSubgroup_le_toSubgroup.1 (le_weylPreimage _ _)

omit [CompactSpace G] in
/-- `τ(H)` contains every connected extension of `H`. -/
theorem IsConnectedExtension.le_weylComponent {H P : SubgroupSpace G}
    (h : IsConnectedExtension H P) : P ≤ H.weylComponent := fun _ hx =>
  mem_weylComponent_iff.2 ⟨h.le_normalizer hx,
    h.isConnected_map.isPreconnected.subset_connectedComponent (one_mem _)
      ⟨⟨_, h.le_normalizer hx⟩, hx, rfl⟩⟩

omit [CompactSpace G] in
/-- `(NH)₀ ⊆ τ(H)`. -/
theorem identityComponentOf_normalizer_le_weylComponent (H : SubgroupSpace G) :
    identityComponentOf (Subgroup.normalizer (H.toSubgroup : Set G)) ≤
      H.weylComponent.toSubgroup := by
  have hle := identityComponentOf_le (Subgroup.normalizer (H.toSubgroup : Set G))
  have hc := isConnected_identityComponentOf (Subgroup.normalizer (H.toSubgroup : Set G))
  have : ConnectedSpace (identityComponentOf (Subgroup.normalizer (H.toSubgroup : Set G))) :=
    isConnected_iff_connectedSpace.1 hc
  intro x hx
  have h1 : IsPreconnected (range fun y : identityComponentOf (Subgroup.normalizer
      (H.toSubgroup : Set G)) => ((⟨y, hle y.2⟩ : Subgroup.normalizer (H.toSubgroup : Set G)) :
        NormalizerQuotient H.toSubgroup)) :=
    isPreconnected_range (QuotientGroup.continuous_mk.comp (continuous_subtype_val.subtype_mk _))
  exact mem_weylComponent_iff.2 ⟨hle hx, h1.subset_connectedComponent ⟨1, rfl⟩ ⟨⟨x, hx⟩, rfl⟩⟩

/-- `τ(H)` is a connected extension of `H`. -/
theorem isConnectedExtension_weylComponent (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : SubgroupSpace G) : IsConnectedExtension H H.weylComponent :=
  isConnectedExtension_of_weylPreimage hG isConnected_connectedComponent rfl

/-- `τ(H) ⊆ (ZH)₀ H` for the centralizer `ZH` of `H`. -/
theorem weylComponent_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (H : SubgroupSpace G) :
    H.weylComponent.toSubgroup ≤
      identityComponentOf (Subgroup.centralizer (H.toSubgroup : Set G)) ⊔ H.toSubgroup := by
  have h := isConnectedExtension_weylComponent hG H
  intro x hx
  obtain ⟨c, hc, y, hy, rfl⟩ := h.subset_mul hx
  exact mul_mem (identityComponentOf_normalizer_le hG H.isClosed
    (identityComponentOf_mono h.le_normalizer hc)) (Subgroup.mem_sup_right hy)

/-- `τ(g H g⁻¹) = g τ(H) g⁻¹`. -/
theorem weylComponent_smul (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (g : G)
    (H : SubgroupSpace G) : (g • H).weylComponent = g • H.weylComponent := by
  refine le_antisymm ?_ ((isConnectedExtension_weylComponent hG H).smul g).le_weylComponent
  have h := ((isConnectedExtension_weylComponent hG (g • H)).smul g⁻¹)
  rw [inv_smul_smul] at h
  simpa using smul_mono g h.le_weylComponent

omit [CompactSpace G] in
/-- `(ZH)₀ ⊆ τ(H)` for the centralizer `ZH` of `H`. -/
theorem identityComponentOf_centralizer_le_weylComponent (H : SubgroupSpace G) :
    identityComponentOf (Subgroup.centralizer (H.toSubgroup : Set G)) ≤
      H.weylComponent.toSubgroup :=
  (identityComponentOf_mono (Subgroup.centralizer_le_normalizer _)).trans
    H.identityComponentOf_normalizer_le_weylComponent

/-- **`τ` is continuous** (tom Dieck, *Transformation Groups*, Exercise IV.(3.8) 6 (p. 251)): for a
compact Lie group `G`, the map of `S(G)` that sends `H` to the preimage in `NH` of the identity
component of `NH/H` is continuous. -/
theorem continuous_weylComponent (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    Continuous (weylComponent (G := G)) := by
  have := hG.t2Space
  have := secondCountableTopology_of_isFiniteDimRealLieGroup hG
  refine continuous_iff_continuousAt.2 fun H => (tendsto_iff_ultrafilter _ _ _).2 fun F hF => ?_
  have hK : Tendsto (weylComponent (G := G)) F (𝓝 (F.map weylComponent).lim) :=
    (F.map weylComponent).le_nhds_lim
  set K := (F.map (weylComponent (G := G))).lim
  have hF' : Tendsto (fun L : SubgroupSpace G => L) F (𝓝 H) := hF
  suffices h : K = H.weylComponent by rwa [h] at hK
  refine le_antisymm (IsConnectedExtension.of_tendsto hG hF' hK (Eventually.of_forall fun L =>
    isConnectedExtension_weylComponent hG L)).le_weylComponent ?_
  refine toSubgroup_le_toSubgroup.1 ((weylComponent_le hG H).trans (sup_le ?_ ?_))
  · obtain ⟨g, hg, hg1⟩ := exists_tendsto_one_smul_le (H.subconjugateNear hG) hF'
    have h1 : Tendsto (fun L => g L • L.weylComponent) F (𝓝 K) := by simpa using hg1.smul hK
    intro x hx
    refine isClosed_setOf_mem.mem_of_tendsto (tendsto_const_nhds (x := x) |>.prodMk_nhds h1) ?_
    filter_upwards [hg] with L hL
    rw [← weylComponent_smul hG]
    exact identityComponentOf_centralizer_le_weylComponent _
      (identityComponentOf_mono (Subgroup.centralizer_le hL) hx)
  · exact toSubgroup_le_toSubgroup.2 (le_of_tendsto_of_tendsto' hF' hK le_weylComponent)

/-- **`NP/P` is finite for `P = τ(H)`.** -/
theorem finite_normalizerQuotient_weylComponent (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : SubgroupSpace G) : Finite (NormalizerQuotient H.weylComponent.toSubgroup) := by
  refine (finite_normalizerQuotient_iff hG H.weylComponent.isClosed).2 ?_
  refine (identityComponentOf_normalizer_le hG H.weylComponent.isClosed).trans (sup_le ?_ le_rfl)
  exact (identityComponentOf_mono (Subgroup.centralizer_le H.le_weylComponent)).trans
    H.identityComponentOf_centralizer_le_weylComponent

/-- `τ(H) = H` if and only if `NH/H` is finite. -/
theorem weylComponent_eq_self_iff (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : SubgroupSpace G} : H.weylComponent = H ↔ Finite (NormalizerQuotient H.toSubgroup) := by
  constructor
  · intro h
    have := H.finite_normalizerQuotient_weylComponent hG
    rwa [h] at this
  · intro h
    refine le_antisymm (fun x hx => ?_) H.le_weylComponent
    have hle := isConnectedExtension_weylComponent hG H
    obtain ⟨c, hc, y, hy, rfl⟩ := hle.subset_mul hx
    exact mul_mem ((finite_normalizerQuotient_iff hG H.isClosed).1 h
      (identityComponentOf_mono hle.le_normalizer hc)) hy

end SubgroupSpace

/-! ### Conjugacy classes -/

namespace SubgroupClassSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **The map `(H) ↦ (τ(H))`** of the space `ψ(G)` of conjugacy classes of closed subgroups of a
compact Lie group, where `τ(H)` is the preimage in `NH` of the identity component of `NH/H` (tom
Dieck, *Transformation Groups*, Exercise IV.(3.8) 6 (p. 251)). -/
def weylComponent (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (c : SubgroupClassSpace G) :
    SubgroupClassSpace G :=
  Quotient.map' SubgroupSpace.weylComponent (fun H K h => by
    obtain ⟨g, rfl⟩ := orbitRel_apply.1 h
    exact orbitRel_apply.2 ⟨g, (SubgroupSpace.weylComponent_smul hG g K).symm⟩) c

/-- The class `(H)` goes to `(τ(H))`. -/
@[simp]
theorem weylComponent_mk (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (H : SubgroupSpace G) :
    weylComponent hG (mk H) = mk H.weylComponent := rfl

/-- `(H) ↦ (τ(H))` is continuous on `ψ(G)`. -/
theorem continuous_weylComponent (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    Continuous (weylComponent hG) :=
  isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
    (continuous_mk.comp (SubgroupSpace.continuous_weylComponent hG))

/-- `(τ(H))` lies in `φ(G)`. -/
theorem weylComponent_mem (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (c : SubgroupClassSpace G) : weylComponent hG c ∈ finiteWeylClasses G := by
  induction c using ind with | h H => ?_
  exact mk_mem_finiteWeylClasses_iff.2 (H.finite_normalizerQuotient_weylComponent hG)

/-- `(H) ↦ (τ(H))` is the identity on `φ(G)`. -/
theorem weylComponent_eq_self (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {c : SubgroupClassSpace G} (hc : c ∈ finiteWeylClasses G) : weylComponent hG c = c := by
  induction c using ind with | h H => ?_
  exact congrArg mk ((SubgroupSpace.weylComponent_eq_self_iff hG).2
    (mk_mem_finiteWeylClasses_iff.1 hc))

end SubgroupClassSpace

end TopComb

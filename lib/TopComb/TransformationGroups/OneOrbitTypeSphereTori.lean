module

public import TopComb.LieGroups.BoundedWeylGroups.FiniteSubgroups
public import TopComb.LieGroups.Finiteness.QuotientLieGroup
public import TopComb.TransformationGroups.FixedTorusSphere
public import TopComb.TransformationGroups.OneOrbitType
public import TopComb.TransformationGroups.OrbitFundamentalGroup

/-!
# The rank of `N(H)/H`

* `TopComb.lieRank_ker_add_coveringDim_le`: for a homomorphism `f` of a compact Lie group `L` onto
  a torus `S`, `rank (ker f) + dim S ≤ rank L`, since a maximal torus of `L` is mapped onto `S`.
* `TopComb.lieRank_add_lieRank_normalizerQuotient_le`: for a closed subgroup `H` of a compact Lie
  group `G`, `rank H + rank N(H)/H ≤ rank G`.
* `TopComb.lieRank_normalizerQuotient_le_one`: if `G` acts locally smoothly on a manifold which is a
  rational cohomology sphere and all isotropy groups are conjugate to `H`, then `rank N(H)/H ≤ 1`.
  By Borel's formula a maximal torus of `G` either has a fixed point, so `rank H = rank G`, or
  contains a subtorus of codimension one with a fixed point, so `rank H ≥ rank G - 1`.

The last statement is used in the proof of Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.6.1 (p. 196–198).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti.Lie

open scoped Manifold ContDiff

namespace TopComb

/-- **Rank of an extension by a torus.** Let `f` be a continuous homomorphism of a compact Lie group
`L` onto a compact connected commutative group `S`. Then `rank (ker f) + dim S ≤ rank L`. -/
theorem lieRank_ker_add_coveringDim_le {L S : Type*} [Group L] [TopologicalSpace L] [CompactSpace L]
    [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [T2Space S] [ConnectedSpace S]
    [IsMulCommutative S] (hL : TopologicalGroup.IsFiniteDimRealLieGroup L) {f : L →* S}
    (hf : Continuous f) (hs : Function.Surjective f) :
    (lieRank f.ker : WithBot ℕ∞) + coveringDim S ≤ lieRank (⊤ : Subgroup L) := by
  have := hL.isTopologicalGroup
  have := hL.t2Space
  have hker : IsClosed (f.ker : Set L) := isClosed_singleton.preimage hf
  -- a maximal torus of `L` containing a maximal torus of the kernel
  obtain ⟨T₀, hT₀, hT₀k, hdim₀⟩ := exists_isTorus_coveringDim_eq_lieRank hL f.ker
  obtain ⟨T, hT, hT₀T⟩ := exists_isMaximalTorusOf_le_of_isTorus hL (K := ⊤) isClosed_univ hT₀ le_top
  have hTc : IsClosed (T : Set L) := hT.isTorus.isClosed
  have : CompactSpace T := isCompact_iff_compactSpace.1 hTc.isCompact
  have hTL := isFiniteDimRealLieGroup_subgroup_of_isClosed hL T hTc
  -- the identity component of `L` is mapped onto `S`
  set L₀ := Subgroup.connectedComponentOfOne L with hL₀
  have hL₀c : IsClosed (L₀ : Set L) := isClosed_connectedComponent
  have := locallyPathConnectedSpace_of_isFiniteDimRealLieGroup hL
  have : Finite (L ⧸ L₀) := Subgroup.quotient_finite_of_isOpen L₀ isOpen_connectedComponent
  have hq : IsOpenQuotientMap f :=
    MonoidHom.isOpenQuotientMap_of_isQuotientMap (hf.isClosedMap.isQuotientMap hf hs)
  have hsurj : ∀ s : S, ∃ l ∈ L₀, f l = s := by
    have ho : IsOpen ((L₀.map f : Subgroup S) : Set S) :=
      hq.isOpenMap _ isOpen_connectedComponent
    have hc : IsClosed ((L₀.map f : Subgroup S) : Set S) := Subgroup.isClosed_of_isOpen _ ho
    have : ((L₀.map f : Subgroup S) : Set S) = univ :=
      IsClopen.eq_univ ⟨hc, ho⟩ ⟨1, one_mem _⟩
    intro s
    exact this.ge (mem_univ s)
  -- hence so is the torus `T`
  have hTs : Function.Surjective (f.comp T.subtype) := by
    intro s
    obtain ⟨l, hl, rfl⟩ := hsurj s
    obtain ⟨T', hT', hlT'⟩ : ∃ T' : Subgroup L, IsTorus T' ∧ l ∈ T' := by
      obtain ⟨-, d, cs, hd⟩ := hL
      let _ := cs
      have : LieGroup (𝓡 d) ∞ L := hd
      obtain ⟨T', hT', h⟩ := exists_isMaximalTorus_mem_of_mem_connectedComponentOfOne (𝓡 d) hl
      exact ⟨T', hT'.isTorus, h⟩
    obtain ⟨k, -, hk⟩ := hT.exists_mem_map_conj_le hL isClosed_univ hT' le_top
    refine ⟨⟨k * l * k⁻¹, hk ⟨l, hlT', rfl⟩⟩, ?_⟩
    change f (k * l * k⁻¹) = f l
    rw [map_mul, map_mul, map_inv, mul_comm' (f k), mul_inv_cancel_right]
  have hfT : Continuous (f.comp T.subtype) := hf.comp continuous_subtype_val
  have hbot : IsClosed ((⊥ : Subgroup T) : Set T) := by
    rw [Subgroup.coe_bot]
    exact isClosed_singleton
  have hker' : IsClosed ((f.comp T.subtype).ker : Set T) := isClosed_singleton.preimage hfT
  have h := coveringDim_quotient_eq_add hTL hbot hker' bot_le
  rw [coveringDim_quotient_bot, Subgroup.bot_subgroupOf, coveringDim_quotient_bot] at h
  let e : T ⧸ (f.comp T.subtype).ker ≃* S := QuotientGroup.quotientKerEquivOfSurjective _ hTs
  have hc : Continuous e := continuous_quot_lift _ hfT
  rw [(hc.homeoOfEquivCompactToT2 (f := e.toEquiv)).coveringDim_congr] at h
  have h1 : coveringDim T ≤ lieRank (⊤ : Subgroup L) := coveringDim_le_lieRank hL hT.isTorus le_top
  refine le_trans ?_ h1
  rw [h, add_comm (coveringDim S), ← hdim₀, ← coveringDim_map_subtype T (f.comp T.subtype).ker]
  gcongr
  exact coveringDim_le_of_le hL fun t ht => ⟨⟨t, hT₀T ht⟩, hT₀k ht, rfl⟩

section Normalizer

universe u

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **The Weyl group of a closed subgroup is a compact Lie group**: for a closed subgroup `H` of a
compact Lie group, `N(H)/H` is a compact Lie group. -/
theorem compactSpace_isFiniteDimRealLieGroup_normalizerQuotient
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    CompactSpace (NormalizerQuotient H) ∧
      TopologicalGroup.IsFiniteDimRealLieGroup (NormalizerQuotient H) := by
  have := hG.t2Space
  have := hG.isTopologicalGroup
  have hNc : IsClosed (Subgroup.normalizer (H : Set G) : Set G) := Subgroup.isClosed_normalizer hH
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.1 hNc.isCompact
  exact ⟨inferInstance, isFiniteDimRealLieGroup_quotient
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc) (hH.preimage continuous_subtype_val)⟩

/-- **Rank of `N(H)/H`.** For a closed subgroup `H` of a compact Lie group `G`,
`rank H + rank N(H)/H ≤ rank G`. -/
theorem lieRank_add_lieRank_normalizerQuotient_le
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    lieRank H + lieRank (⊤ : Subgroup (NormalizerQuotient H)) ≤ lieRank (⊤ : Subgroup G) := by
  have := hG.t2Space
  have := hG.isTopologicalGroup
  obtain ⟨hWc, hW⟩ := compactSpace_isFiniteDimRealLieGroup_normalizerQuotient hG hH
  have := hW.t2Space
  have := hW.isTopologicalGroup
  have hNc : IsClosed (Subgroup.normalizer (H : Set G) : Set G) := Subgroup.isClosed_normalizer hH
  set N := Subgroup.normalizer (H : Set G) with hN
  have : CompactSpace N := isCompact_iff_compactSpace.1 hNc.isCompact
  have hNL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG N hNc
  obtain ⟨S, hS, -, hdim⟩ :=
    exists_isTorus_coveringDim_eq_lieRank hW (⊤ : Subgroup (NormalizerQuotient H))
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hS.isConnected
  have : IsMulCommutative S := hS.isMulCommutative
  let π : N →* NormalizerQuotient H := QuotientGroup.mk' _
  have hπ : Continuous π := continuous_quotient_mk'
  let Q : Subgroup N := S.comap π
  have hQc : IsClosed (Q : Set N) := hS.isClosed.preimage hπ
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQc.isCompact
  have hQL := isFiniteDimRealLieGroup_subgroup_of_isClosed hNL Q hQc
  let f : Q →* S := (π.comp Q.subtype).codRestrict S fun q => q.2
  have hf : Continuous f := (hπ.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective f := by
    rintro ⟨s, hs⟩
    obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective _ s
    exact ⟨⟨n, hs⟩, rfl⟩
  have h := lieRank_ker_add_coveringDim_le hQL hf hs
  have hker : (f.ker.map Q.subtype).map N.subtype = H := by
    ext h
    constructor
    · rintro ⟨n, ⟨q, hq, rfl⟩, rfl⟩
      have hq : π q = 1 := congrArg Subtype.val hq
      exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff (q : N)).1 hq)
    · intro hh
      have h1 : π ⟨h, Subgroup.le_normalizer hh⟩ = 1 :=
        (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hh)
      refine ⟨⟨h, Subgroup.le_normalizer hh⟩, ⟨⟨⟨h, Subgroup.le_normalizer hh⟩, ?_⟩, ?_, rfl⟩, rfl⟩
      · change π _ ∈ S
        rw [h1]
        exact one_mem S
      · exact Subtype.ext h1
  have h1 : lieRank f.ker = lieRank H := by
    rw [← lieRank_map_subtype, ← lieRank_map_subtype, hker]
  have h2 : lieRank (⊤ : Subgroup Q) ≤ lieRank (⊤ : Subgroup G) := by
    rw [← lieRank_map_subtype, ← lieRank_map_subtype]
    exact lieRank_mono hG le_top
  rw [hdim, h1] at h
  have h : lieRank H + lieRank (⊤ : Subgroup (NormalizerQuotient H)) ≤
      lieRank (⊤ : Subgroup Q) := by
    exact_mod_cast h
  exact h.trans h2

/-- **The rank of `N(H)/H` on a sphere.** Let a compact Lie group `G` act locally smoothly on a
compact Hausdorff space `X`, locally Euclidean of dimension `n`, which is a rational cohomology
`n`-sphere. If all orbits have type `G/H`, then `rank N(H)/H ≤ 1`. -/
theorem lieRank_normalizerQuotient_le_one {X : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [T2Space X] [CompactSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) {n : ℕ}
    (hn : ∀ x : X, IsLocallyEuclideanAt x n) (hS : Cech.IsRatCohomologySphere X n)
    {H : Subgroup G} (hH : ∀ x : X, IsOrbitOfType (orbit G x) H) :
    lieRank (⊤ : Subgroup (NormalizerQuotient H)) ≤ 1 := by
  have := hG.t2Space
  have := hG.isTopologicalGroup
  obtain ⟨x₀⟩ := Cech.nonempty_of_isRatCohomologySphere hS
  have hHc : IsClosed (H : Set G) := isClosed_of_isOrbitOfType hH x₀
  have hrank : ∀ x : X, lieRank (stabilizer G x) = lieRank H := by
    intro x
    obtain ⟨c, hc⟩ := exists_mem_stabilizer_iff hH x
    rw [← lieRank_map_conj hG H c]
    congr 1
    ext g
    rw [hc, mem_map_conj_iff]
  have hadd := lieRank_add_lieRank_normalizerQuotient_le hG hHc
  obtain ⟨T, hT, -, hdim⟩ := exists_isTorus_coveringDim_eq_lieRank hG (⊤ : Subgroup G)
  rcases (fixedPoints T X).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · obtain ⟨x, hx⟩ := exists_coveringDim_le_lieRank_stabilizer_add_one hG hX hn hS hT h
    rw [hdim, hrank] at hx
    have hx : lieRank (⊤ : Subgroup G) ≤ lieRank H + 1 := by exact_mod_cast hx
    omega
  · have h1 := coveringDim_le_lieRank hG hT (K := stabilizer G x) fun t ht => hx ⟨t, ht⟩
    rw [hdim, hrank] at h1
    have h1 : lieRank (⊤ : Subgroup G) ≤ lieRank H := by exact_mod_cast h1
    omega

end Normalizer

end TopComb

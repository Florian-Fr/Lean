module

public import TopComb.TransformationGroups.SubgroupSpaceLimits.Relations
import TopComb.LieGroups.BoundedWeylGroups.MaximalRank
import TopComb.LieGroups.Finiteness.DerivedLength
import TopComb.LieGroups.Finiteness.WeylCentralizer

/-!
# Identity components of closed subgroups and connected extensions

Let `G` be a compact Lie group. For a subgroup `K` of `G`, `identityComponentOf K` is the identity
component `K₀` of `K`, as a subgroup of `G`.

* `identityComponentOf_normalizer_le`: `(NH)₀ ⊆ (ZH)₀ H` for a closed subgroup `H`, where `NH` is
  the normalizer and `ZH` the centralizer of `H`;
* `finite_normalizerQuotient_iff`: `NH/H` is finite if and only if `(NH)₀ ⊆ H`;
* `SubgroupSpace.IsConnectedExtension H P`: `H ⊆ P ⊆ NH` and `P = P₀ H`; this holds if `P/H` is
  connected;
* `SubgroupSpace.IsConnectedExtension.of_tendsto`: if `H i → H` and `P i → P` in the space of closed
  subgroups and `P i` is a connected extension of `H i`, then `P` is a connected extension of `H`.

They are used for T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercise IV.(3.8) 6
(p. 251).
-/

@[expose] public section

open Set Topology Filter Pointwise

namespace TopComb

section Topological

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The identity component `K₀`** of a subgroup `K` of `G`, as a subgroup of `G`. -/
def identityComponentOf (K : Subgroup G) : Subgroup G :=
  (Subgroup.connectedComponentOfOne K).map K.subtype

variable {H K L : Subgroup G}

/-- `K₀ ⊆ K`. -/
theorem identityComponentOf_le (K : Subgroup G) : identityComponentOf K ≤ K :=
  Subgroup.map_subtype_le _

/-- `K₀` is connected. -/
theorem isConnected_identityComponentOf (K : Subgroup G) :
    IsConnected (identityComponentOf K : Set G) :=
  isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

/-- A connected subgroup contained in `K` is contained in `K₀`. -/
theorem le_identityComponentOf (hH : IsConnected (H : Set G)) (h : H ≤ K) :
    H ≤ identityComponentOf K := by
  have : ConnectedSpace H := isConnected_iff_connectedSpace.1 hH
  have hc : IsPreconnected (range (Subgroup.inclusion h)) :=
    isPreconnected_range (continuous_subtype_val.subtype_mk _)
  exact fun x hx => ⟨⟨x, h hx⟩, hc.subset_connectedComponent ⟨1, map_one _⟩ ⟨⟨x, hx⟩, rfl⟩, rfl⟩

/-- `H ⊆ K` implies `H₀ ⊆ K₀`. -/
theorem identityComponentOf_mono (h : H ≤ K) : identityComponentOf H ≤ identityComponentOf K :=
  le_identityComponentOf (isConnected_identityComponentOf H) ((identityComponentOf_le H).trans h)

/-- `K₀` is closed if `K` is closed. -/
theorem isClosed_identityComponentOf (hK : IsClosed (K : Set G)) :
    IsClosed (identityComponentOf K : Set G) :=
  hK.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

variable [CompactSpace G]

/-- `K₀` has finite index in a closed subgroup `K` of a compact Lie group. -/
theorem relIndex_identityComponentOf_ne_zero (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hK : IsClosed (K : Set G)) : (identityComponentOf K).relIndex K ≠ 0 := by
  obtain ⟨C, hCK, -, hCc, -, hi⟩ := exists_identity_component hG hK
  exact fun h => hi (Nat.eq_zero_of_zero_dvd
    (h ▸ Subgroup.relIndex_dvd_of_le_left K (le_identityComponentOf hCc hCK)))

omit [CompactSpace G] in
/-- `K₀` is contained in every closed subgroup `L` such that `K ∩ L` has finite index in `K`. -/
theorem identityComponentOf_le_of_relIndex_ne_zero (hL : IsClosed (L : Set G))
    (h : L.relIndex K ≠ 0) : identityComponentOf K ≤ L :=
  inf_eq_right.1 (le_of_isConnected_of_relIndex_ne_zero (isConnected_identityComponentOf K)
    (identityComponentOf_le K) hL h)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- If `A` has finite index in `B` and `A` and `B` normalize `H`, then `A H` has finite index in
`B H`. -/
theorem relIndex_sup_ne_zero_of_le_normalizer {A B : Subgroup G}
    (hA : A ≤ Subgroup.normalizer (H : Set G)) (hB : B ≤ Subgroup.normalizer (H : Set G))
    (h : A.relIndex B ≠ 0) : (A ⊔ H).relIndex (B ⊔ H) ≠ 0 := by
  set N := Subgroup.normalizer (H : Set G)
  have hH : H ≤ N := Subgroup.le_normalizer
  rw [← Subgroup.relIndex_subgroupOf (sup_le hB hH), Subgroup.subgroupOf_sup hA hH,
    Subgroup.subgroupOf_sup hB hH]
  rw [← Subgroup.relIndex_subgroupOf hB] at h
  have h1 := Subgroup.relIndex_map_map (QuotientGroup.mk' (H.subgroupOf N)) (A.subgroupOf N)
    (B.subgroupOf N)
  rw [QuotientGroup.ker_mk'] at h1
  rw [← h1, ← Subgroup.relIndex_comap]
  exact fun h0 => h (Nat.eq_zero_of_zero_dvd
    (h0 ▸ Subgroup.relIndex_dvd_of_le_left _ (Subgroup.le_comap_map _ _)))

/-- **`(NH)₀ ⊆ (ZH)₀ H`** for a closed subgroup `H` of a compact Lie group, since `ZH · H` has
finite index in `NH`. -/
theorem identityComponentOf_normalizer_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) :
    identityComponentOf (Subgroup.normalizer (H : Set G)) ≤
      identityComponentOf (Subgroup.centralizer (H : Set G)) ⊔ H := by
  have := hG.t2Space
  have hZ : IsClosed (Subgroup.centralizer (H : Set G) : Set G) := Set.isClosed_centralizer _
  have hZN : Subgroup.centralizer (H : Set G) ≤ Subgroup.normalizer (H : Set G) :=
    Subgroup.centralizer_le_normalizer _
  have hZ₀ := (identityComponentOf_le (Subgroup.centralizer (H : Set G))).trans hZN
  refine identityComponentOf_le_of_relIndex_ne_zero ?_ (Subgroup.relIndex_ne_zero_trans
    (relIndex_sup_ne_zero_of_le_normalizer hZ₀ hZN (relIndex_identityComponentOf_ne_zero hG hZ))
    (centralizer_sup_relIndex_normalizer_ne_zero hG hH))
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hZ₀]
  exact ((isClosed_identityComponentOf hZ).isCompact.mul hH.isCompact).isClosed

/-- For a closed subgroup `H` of a compact Lie group, `NH/H` is finite if and only if the identity
component of `NH` is contained in `H`. -/
theorem finite_normalizerQuotient_iff (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) : Finite (NormalizerQuotient H) ↔
      identityComponentOf (Subgroup.normalizer (H : Set G)) ≤ H := by
  have := hG.t2Space
  constructor
  · intro h
    exact identityComponentOf_le_of_relIndex_ne_zero hH Subgroup.index_ne_zero_of_finite
  · intro h
    have h1 := relIndex_identityComponentOf_ne_zero hG (Subgroup.isClosed_normalizer hH)
    exact Nat.finite_of_card_ne_zero (fun h0 => h1 (Nat.eq_zero_of_zero_dvd
      ((show H.relIndex _ = 0 from h0) ▸ Subgroup.relIndex_dvd_of_le_left _ h)))

end Topological

/-! ### Connected extensions -/

namespace SubgroupSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Connected extensions.** The closed subgroup `P` contains `H` as a normal subgroup, and
`P = P₀ H` for the identity component `P₀` of `P`. -/
structure IsConnectedExtension (H P : SubgroupSpace G) : Prop where
  /-- `H` is contained in `P`. -/
  le : H ≤ P
  /-- `P` normalizes `H`. -/
  le_normalizer : P.toSubgroup ≤ Subgroup.normalizer (H.toSubgroup : Set G)
  /-- `P = P₀ H`. -/
  subset_mul : (P : Set G) ⊆ (identityComponentOf P.toSubgroup : Set G) * (H : Set G)

/-- For a connected extension `P` of `H`, the quotient group `P/H` is connected. -/
theorem IsConnectedExtension.isConnected_map {H P : SubgroupSpace G}
    (h : IsConnectedExtension H P) :
    IsConnected ((P.toSubgroup.subgroupOf (Subgroup.normalizer (H.toSubgroup : Set G))).map
      (QuotientGroup.mk' (H.toSubgroup.subgroupOf (Subgroup.normalizer (H.toSubgroup : Set G)))) :
        Set (NormalizerQuotient H.toSubgroup)) := by
  have hle := (identityComponentOf_le P.toSubgroup).trans h.le_normalizer
  have : ConnectedSpace (identityComponentOf P.toSubgroup) :=
    isConnected_iff_connectedSpace.1 (isConnected_identityComponentOf _)
  let f : identityComponentOf P.toSubgroup → NormalizerQuotient H.toSubgroup :=
    fun x => ((⟨x, hle x.2⟩ : Subgroup.normalizer (H.toSubgroup : Set G)) :
      NormalizerQuotient H.toSubgroup)
  have hf : Continuous f :=
    QuotientGroup.continuous_mk.comp (continuous_subtype_val.subtype_mk _)
  convert isConnected_range hf
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc, y, hy, hcy⟩ := h.subset_mul hx
    refine ⟨⟨c, hc⟩, QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)⟩
    change c * y = (x : G) at hcy
    change c⁻¹ * (x : G) ∈ H
    rw [← hcy, inv_mul_cancel_left]
    exact hy
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x, hle x.2⟩, identityComponentOf_le P.toSubgroup x.2, rfl⟩

/-- Conjugates of connected extensions are connected extensions. -/
theorem IsConnectedExtension.smul {H P : SubgroupSpace G} (h : IsConnectedExtension H P) (g : G) :
    IsConnectedExtension (g • H) (g • P) := by
  refine ⟨smul_mono g h.le, le_normalizer_iff.2 fun x hx y hy => ?_, ?_⟩
  · rw [mem_smul_iff] at hx hy ⊢
    have := le_normalizer_iff.1 h.le_normalizer _ hx _ hy
    convert this using 1
    group
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc, y, hy, hcy⟩ := h.subset_mul hx
    refine ⟨g * c * g⁻¹, ?_, g * y * g⁻¹, ⟨y, hy, rfl⟩, ?_⟩
    · have h1 : (identityComponentOf P.toSubgroup).map (MulAut.conj g).toMonoidHom ≤
          identityComponentOf (g • P).toSubgroup :=
        le_identityComponentOf ((isConnected_identityComponentOf _).image _
            (IsTopologicalGroup.continuous_conj g).continuousOn)
          (Subgroup.map_mono (identityComponentOf_le _))
      exact h1 ⟨c, hc, rfl⟩
    · change g * c * g⁻¹ * (g * y * g⁻¹) = (MulAut.conj g) x
      rw [← hcy, MulAut.conj_apply]
      group

variable [CompactSpace G]

/-- **Limits of connected extensions**: let `H i → H` and `P i → P` in the space of closed subgroups
of a compact Lie group. If `P i` is a connected extension of `H i` for all large `i`, then `P` is a
connected extension of `H`. -/
theorem IsConnectedExtension.of_tendsto (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {ι : Type*} {l : Filter ι} [l.NeBot] {H' P' : ι → SubgroupSpace G} {H P : SubgroupSpace G}
    (hH : Tendsto H' l (𝓝 H)) (hP : Tendsto P' l (𝓝 P))
    (h : ∀ᶠ i in l, IsConnectedExtension (H' i) (P' i)) : IsConnectedExtension H P := by
  have := hG.t2Space
  have := secondCountableTopology_of_isFiniteDimRealLieGroup hG
  refine ⟨le_of_tendsto_of_tendsto hH hP (h.mono fun _ h => h.le),
    isClosed_setOf_le_normalizer.mem_of_tendsto (hH.prodMk_nhds hP)
      (h.mono fun _ h => h.le_normalizer), ?_⟩
  -- conjugate `P i` into `P`, by elements converging to `1`
  obtain ⟨v, hv, hv1⟩ := exists_tendsto_one_smul_le (P.subconjugateNear hG) hP
  have h1 : Tendsto (fun i => v i • H' i) l (𝓝 H) := by simpa using hv1.smul hH
  have h2 : Tendsto (fun i => v i • P' i) l (𝓝 P) := by simpa using hv1.smul hP
  refine (isClosed_setOf_subset_mul (isClosed_identityComponentOf P.isClosed).isCompact
    ).mem_of_tendsto (h1.prodMk_nhds h2) ?_
  filter_upwards [h, hv] with i hi hvi
  exact (hi.smul (v i)).subset_mul.trans (mul_subset_mul_right (identityComponentOf_mono hvi))

end SubgroupSpace

end TopComb

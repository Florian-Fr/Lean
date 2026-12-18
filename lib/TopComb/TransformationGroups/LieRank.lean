module

public import TopComb.TransformationGroups.MaximalRankOrbits
public import TopComb.TransformationGroups.StrataHomogeneous

/-!
# The rank of a subgroup of a compact Lie group

The rank of a subgroup `K` of a compact Lie group `G` (G. E. Bredon, *Introduction to Compact
Transformation Groups*, Academic Press, 1972, Section IV.5) is the dimension of a maximal torus of
`K`. Dimensions are covering dimensions (`coveringDim`); tori are TauCeti's `TauCeti.Lie.IsTorus`.

* `lieRank K`: the largest covering dimension of a torus of `G` contained in `K`;
* `coveringDim_le_lieRank`: every torus `S ≤ K` has `dim S ≤ rank K`;
* `IsMaximalTorusOf.coveringDim_eq_lieRank`: for a closed subgroup `K`, every maximal torus of
  `K` has dimension `rank K`, and `isMaximalTorusOf_iff_coveringDim_eq` characterizes the maximal
  tori of `K` as the tori `T ≤ K` with `dim T = rank K`;
* `lieRank_mono`, `lieRank_map_conj`, `lieRank_map_subtype`: the rank is monotone, invariant
  under conjugation, and does not depend on the ambient group;
* `coveringDim_le_lieRank_of_isMulCommutative`: a closed commutative subgroup `A ≤ K` has
  `dim A ≤ rank K` (its identity component is a torus of the same dimension).
-/

@[expose] public section

open Set MulAction TauCeti.Lie Topology TopologicalSpace

open scoped Manifold ContDiff

namespace TopComb

section Basic

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **Rank of a subgroup.** The rank of a subgroup `K` of `G` is the largest covering dimension
of a torus of `G` contained in `K` (`0` if these dimensions are unbounded, which does not happen
for compact Lie groups). For a closed subgroup of a compact Lie group it is the dimension of any
maximal torus of `K` (`IsMaximalTorusOf.coveringDim_eq_lieRank`). -/
noncomputable def lieRank (K : Subgroup G) : ℕ :=
  sSup {j : ℕ | ∃ S : Subgroup G, IsTorus S ∧ S ≤ K ∧ coveringDim S = j}

/-- A subgroup `L` of a subgroup `K` and its image in `G` are homeomorphic. -/
theorem coveringDim_map_subtype (K : Subgroup G) (L : Subgroup K) :
    coveringDim (L.map K.subtype) = coveringDim L := by
  have h := (subgroupOfHomeomorph (Subgroup.map_subtype_le L)).coveringDim_congr
  rw [subgroupOf_map_subtype_self] at h
  exact h.symm

/-- **The rank does not depend on the ambient group.** For a subgroup `L` of a subgroup `K` of
`G`, the rank of `L` in `K` is the rank of its image in `G`. -/
theorem lieRank_map_subtype (K : Subgroup G) (L : Subgroup K) :
    lieRank (L.map K.subtype) = lieRank L := by
  unfold lieRank
  congr 1
  ext j
  constructor
  · rintro ⟨S, hS, hSL, hj⟩
    have hSK : S ≤ K := hSL.trans (Subgroup.map_subtype_le L)
    refine ⟨S.subgroupOf K, hS.subgroupOf hSK, fun s hs => ?_,
      (subgroupOfHomeomorph hSK).coveringDim_congr.trans hj⟩
    obtain ⟨l, hl, hls⟩ := hSL hs
    rwa [← Subtype.ext hls]
  · rintro ⟨S, hS, hSL, hj⟩
    exact ⟨S.map K.subtype, hS.map _ continuous_subtype_val, Subgroup.map_mono hSL,
      (coveringDim_map_subtype K S).trans hj⟩

end Basic

section Lie

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- A compact Lie group is metrizable. -/
theorem metrizableSpace_of_isFiniteDimRealLieGroup
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) : MetrizableSpace G := by
  have := hG.t2Space
  obtain ⟨a, b, -, -, hg⟩ := exists_isLocallyEuclideanAt_subgroup_quotient hG
    (K := ⊥) isClosed_singleton
  exact (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt fun g => ⟨_, hg g⟩).1

/-- For subgroups `S ≤ K` of a compact Lie group, `dim S ≤ dim K`. -/
theorem coveringDim_le_of_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {S K : Subgroup G}
    (h : S ≤ K) : coveringDim S ≤ coveringDim K := by
  have := metrizableSpace_of_isFiniteDimRealLieGroup hG
  let _ := metrizableSpaceMetric G
  exact (IsEmbedding.inclusion (show (S : Set G) ⊆ K from h)).coveringDim_le

/-- If `g S g⁻¹ ⊆ T`, then `dim S ≤ dim T`. -/
theorem coveringDim_le_of_map_conj_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {S T : Subgroup G} (g : G) (h : S.map (MulAut.conj g).toMonoidHom ≤ T) :
    coveringDim S ≤ coveringDim T := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_of_isFiniteDimRealLieGroup hG
  let _ := metrizableSpaceMetric G
  let c : G ≃ₜ G := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
  let f : S → T := fun s => ⟨g * s * g⁻¹, h ⟨s, s.2, rfl⟩⟩
  have hf : IsEmbedding f :=
    (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 (c.isEmbedding.comp IsEmbedding.subtypeVal)
  exact hf.coveringDim_le

/-- Conjugate subgroups have the same dimension. -/
theorem coveringDim_map_conj (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (S : Subgroup G)
    (g : G) : coveringDim (S.map (MulAut.conj g).toMonoidHom) = coveringDim S := by
  refine le_antisymm (coveringDim_le_of_map_conj_le hG g⁻¹ ?_)
    (coveringDim_le_of_map_conj_le hG g le_rfl)
  rw [map_conj_map_conj, inv_mul_cancel, map_conj_one]

/-- The dimension of a closed subgroup is a natural number at most the dimension of `G`. -/
theorem exists_coveringDim_eq_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ N : ℕ, ∀ S : Subgroup G, IsClosed (S : Set G) → ∃ j ≤ N, coveringDim S = j := by
  obtain ⟨N, hN, -⟩ := exists_coveringDim_subgroup_eq hG (K := ⊤) isClosed_univ
  refine ⟨N, fun S hS => ?_⟩
  obtain ⟨j, hj, -⟩ := exists_coveringDim_subgroup_eq hG hS
  refine ⟨j, ?_, hj⟩
  have := coveringDim_le_of_le hG (le_top : S ≤ ⊤)
  rw [hj, hN] at this
  exact_mod_cast this

theorem bddAbove_lieRank (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (K : Subgroup G) :
    BddAbove {j : ℕ | ∃ S : Subgroup G, IsTorus S ∧ S ≤ K ∧ coveringDim S = j} := by
  have := hG.t2Space
  obtain ⟨N, hN⟩ := exists_coveringDim_eq_le hG
  refine ⟨N, ?_⟩
  rintro j ⟨S, hS, -, hj⟩
  obtain ⟨j', hj'N, hj'⟩ := hN S hS.isClosed
  rw [hj] at hj'
  exact (show j = j' by exact_mod_cast hj') ▸ hj'N

/-- **Tori and rank.** A torus `S ≤ K` has `dim S ≤ rank K`. -/
theorem coveringDim_le_lieRank (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {S K : Subgroup G} (hS : IsTorus S) (hSK : S ≤ K) : coveringDim S ≤ lieRank K := by
  have := hG.t2Space
  obtain ⟨N, hN⟩ := exists_coveringDim_eq_le hG
  obtain ⟨j, -, hj⟩ := hN S hS.isClosed
  rw [hj]
  exact_mod_cast le_csSup (bddAbove_lieRank hG K) ⟨S, hS, hSK, hj⟩

/-- **The rank is attained.** Some torus `S ≤ K` has `dim S = rank K`. -/
theorem exists_isTorus_coveringDim_eq_lieRank (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : Subgroup G) : ∃ S : Subgroup G, IsTorus S ∧ S ≤ K ∧ coveringDim S = lieRank K := by
  have hne : {j : ℕ | ∃ S : Subgroup G, IsTorus S ∧ S ≤ K ∧ coveringDim S = j}.Nonempty := by
    have := hG.t2Space
    obtain ⟨N, hN⟩ := exists_coveringDim_eq_le hG
    obtain ⟨j, -, hj⟩ := hN ⊥ isTorus_bot.isClosed
    exact ⟨j, ⊥, isTorus_bot, bot_le, hj⟩
  exact Nat.sSup_mem hne (bddAbove_lieRank hG K)

/-- **The rank is monotone.** -/
theorem lieRank_mono (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {K L : Subgroup G}
    (h : K ≤ L) : lieRank K ≤ lieRank L := by
  obtain ⟨S, hS, hSK, hdim⟩ := exists_isTorus_coveringDim_eq_lieRank hG K
  have := coveringDim_le_lieRank hG hS (hSK.trans h)
  rw [hdim] at this
  exact_mod_cast this

/-- **The rank is invariant under conjugation.** -/
theorem lieRank_map_conj (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (K : Subgroup G)
    (g : G) : lieRank (K.map (MulAut.conj g).toMonoidHom) = lieRank K := by
  have := hG.isTopologicalGroup
  have key : ∀ (K : Subgroup G) (g : G), lieRank K ≤ lieRank (K.map (MulAut.conj g).toMonoidHom) :=
    fun K g => by
      obtain ⟨S, hS, hSK, hdim⟩ := exists_isTorus_coveringDim_eq_lieRank hG K
      have := coveringDim_le_lieRank hG (hS.map _ (continuous_conj_toMonoidHom g))
        (Subgroup.map_mono (f := (MulAut.conj g).toMonoidHom) hSK)
      rw [coveringDim_map_conj hG, hdim] at this
      exact_mod_cast this
  refine le_antisymm ?_ (key K g)
  have := key (K.map (MulAut.conj g).toMonoidHom) g⁻¹
  rwa [map_conj_map_conj, inv_mul_cancel, map_conj_one] at this

/-- Every torus of a closed subgroup `K` lies in a maximal torus of `K`. -/
theorem exists_isMaximalTorusOf_le_of_isTorus (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K S : Subgroup G} (hK : IsClosed (K : Set G)) (hS : IsTorus S) (hSK : S ≤ K) :
    ∃ T : Subgroup G, IsMaximalTorusOf K T ∧ S ≤ T := by
  obtain ⟨_, d, _, hL⟩ := isFiniteDimRealLieGroup_subgroup_of_isClosed hG K hK
  have : LieGroup (𝓡 d) ∞ K := hL
  obtain ⟨M, hM, hSM⟩ := (hS.subgroupOf hSK).exists_isMaximalTorus_le (𝓡 d)
  refine ⟨M.map K.subtype, ⟨Subgroup.map_subtype_le M, ?_⟩, fun s hs => ⟨⟨s, hSK hs⟩, hSM hs, rfl⟩⟩
  rwa [subgroupOf_map_subtype_self]

/-- **Nested tori of the same dimension are equal.** -/
theorem eq_of_le_of_coveringDim_eq_of_isTorus (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {S T : Subgroup G} (hS : IsTorus S) (hT : IsTorus T) (hST : S ≤ T)
    (hdim : coveringDim S = coveringDim T) : S = T := by
  have := hG.t2Space
  have := hG.isTopologicalGroup
  have hTL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hT.isClosed
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.1 hT.isConnected
  have hS' : IsClosed (S.subgroupOf T : Set T) := hS.isClosed.preimage continuous_subtype_val
  obtain ⟨a, b, ha, hb, hab⟩ := exists_isLocallyEuclideanAt_subgroup_quotient hTL hS'
  obtain ⟨a', ha', ha'L⟩ := exists_coveringDim_subgroup_eq hTL hS'
  obtain ⟨c, hc, hcL⟩ := exists_coveringDim_subgroup_eq hG hT.isClosed
  have e1 : a' = a := (ha'L 1).eq (ha 1)
  have e2 : c = a + b := (hcL 1).eq (hab 1)
  have hSdim : coveringDim S = a := by
    rw [← (subgroupOfHomeomorph hST).coveringDim_congr, ha', e1]
  rw [hSdim, hc, e2] at hdim
  have hb0 : b = 0 := by
    have : (a : ℕ) = a + b := by exact_mod_cast hdim
    omega
  subst hb0
  have := finite_of_forall_isLocallyEuclideanAt_zero hb
  have hfi : (S.subgroupOf T).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have ho := Subgroup.isOpen_of_isClosed_of_finiteIndex _ hS'
  have htop : S.subgroupOf T = ⊤ := by
    have := (IsClopen.eq_univ ⟨hS', ho⟩ ⟨1, (S.subgroupOf T).one_mem⟩)
    exact SetLike.coe_injective (this.trans Subgroup.coe_top.symm)
  refine le_antisymm hST fun t ht => ?_
  have : (⟨t, ht⟩ : T) ∈ S.subgroupOf T := htop ▸ Subgroup.mem_top _
  exact this

/-- **Maximal tori have dimension the rank.** For a closed subgroup `K` of a compact Lie group,
every maximal torus `T` of `K` has `dim T = rank K`. -/
theorem IsMaximalTorusOf.coveringDim_eq_lieRank (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K T : Subgroup G} (hK : IsClosed (K : Set G)) (h : IsMaximalTorusOf K T) :
    coveringDim T = lieRank K := by
  refine le_antisymm (coveringDim_le_lieRank hG h.isTorus h.le) ?_
  obtain ⟨S, hS, hSK, hdim⟩ := exists_isTorus_coveringDim_eq_lieRank hG K
  obtain ⟨k, -, hk⟩ := h.exists_mem_map_conj_le hG hK hS hSK
  rw [← hdim]
  exact coveringDim_le_of_map_conj_le hG k hk

/-- **Maximal tori and rank.** For a closed subgroup `K` of a compact Lie group, `T` is a maximal
torus of `K` iff it is a torus contained in `K` of dimension `rank K`. -/
theorem isMaximalTorusOf_iff_coveringDim_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K T : Subgroup G} (hK : IsClosed (K : Set G)) :
    IsMaximalTorusOf K T ↔ IsTorus T ∧ T ≤ K ∧ coveringDim T = lieRank K := by
  refine ⟨fun h => ⟨h.isTorus, h.le, h.coveringDim_eq_lieRank hG hK⟩, fun ⟨hT, hTK, hdim⟩ => ?_⟩
  obtain ⟨T₁, hT₁, hle⟩ := exists_isMaximalTorusOf_le_of_isTorus hG hK hT hTK
  have := eq_of_le_of_coveringDim_eq_of_isTorus hG hT hT₁.isTorus hle
    (hdim.trans (hT₁.coveringDim_eq_lieRank hG hK).symm)
  rwa [this]

omit [CompactSpace G] in
/-- A maximal torus of `G` is a maximal torus of `⊤`. -/
theorem isMaximalTorusOf_top_iff {T : Subgroup G} :
    IsMaximalTorusOf ⊤ T ↔ IsMaximalTorus T := by
  rw [isMaximalTorusOf_iff]
  constructor
  · rintro ⟨hT, -, h⟩
    exact isMaximalTorus_iff.2 ⟨hT, fun S hS hTS => (h S hS hTS le_top).le⟩
  · intro h
    exact ⟨h.isTorus, le_top, fun S hS hTS _ => (h.eq_of_le hS hTS).symm⟩

/-- **The rank of a compact Lie group** is the dimension of any of its maximal tori. -/
theorem coveringDim_eq_lieRank_of_isMaximalTorus (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {T : Subgroup G} (h : IsMaximalTorus T) : coveringDim T = lieRank (⊤ : Subgroup G) :=
  (isMaximalTorusOf_top_iff.2 h).coveringDim_eq_lieRank hG isClosed_univ

/-- A maximal torus of `G` contained in a closed subgroup `K` is a maximal torus of `K`, and then
`rank K = rank G`. -/
theorem isMaximalTorusOf_of_isMaximalTorus (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K T : Subgroup G} (hK : IsClosed (K : Set G)) (h : IsMaximalTorus T) (hTK : T ≤ K) :
    IsMaximalTorusOf K T ∧ lieRank K = lieRank (⊤ : Subgroup G) := by
  have hT : IsMaximalTorusOf K T :=
    isMaximalTorusOf_of_forall h.isTorus hTK fun S hS hTS _ => (h.eq_of_le hS hTS).symm
  refine ⟨hT, ?_⟩
  have h1 := hT.coveringDim_eq_lieRank hG hK
  rw [coveringDim_eq_lieRank_of_isMaximalTorus hG h] at h1
  exact_mod_cast h1.symm

/-- **Closed commutative subgroups and rank.** A closed commutative subgroup `A ≤ K` of a compact
Lie group has `dim A ≤ rank K`: the identity component of `A` is a torus of the same
dimension. -/
theorem coveringDim_le_lieRank_of_isMulCommutative
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {A K : Subgroup G}
    (hA : IsClosed (A : Set G)) (hcomm : IsMulCommutative A) (hAK : A ≤ K) :
    coveringDim A ≤ lieRank K := by
  have := hG.t2Space
  have := hG.isTopologicalGroup
  have hAL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG A hA
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  set C := Subgroup.connectedComponentOfOne A
  have hCo : IsOpen (C : Set A) := hAL.isOpen_connectedComponent 1
  have hCc : IsClosed (C : Set A) := isClosed_connectedComponent
  have hCt : IsTorus (C.map A.subtype) := by
    refine IsTorus.map ⟨hCc.isCompact, isConnected_connectedComponent, ?_⟩ _ continuous_subtype_val
    exact ⟨⟨fun x y => Subtype.ext (Subtype.ext (congrArg Subtype.val
      (hcomm.is_comm.comm ⟨_, x.1.2⟩ ⟨_, y.1.2⟩)))⟩⟩
  have hle := coveringDim_le_lieRank hG hCt ((Subgroup.map_subtype_le C).trans hAK)
  refine le_trans (le_of_eq ?_) hle
  rw [coveringDim_map_subtype]
  obtain ⟨a, ha, haL⟩ := exists_coveringDim_subgroup_eq hG hA
  have := (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
    (X := A) fun k => ⟨a, haL k⟩).1
  have : Nonempty C := ⟨1⟩
  have : MetrizableSpace C := inferInstanceAs (MetrizableSpace (C : Set A))
  rw [ha, coveringDim_eq_of_forall_isLocallyEuclideanAt (X := C) (m := a)
    fun c => (haL c).of_map hCo.isOpenEmbedding_subtypeVal]

end Lie

end TopComb

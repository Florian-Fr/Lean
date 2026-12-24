module

public import TopComb.EquivariantHomotopy.FamilyHomology.UnionModels

/-!
# Restriction of a family to a subgroup

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section I.6, (6.18), Exercise 6, p. 50.
For a set `𝔉` of subgroups of `G` and a subgroup `L` of `G` let `𝔉 ∩ L = {L ∩ H | H ∈ 𝔉}`, a set of
subgroups of `L` (`TopComb.subgroupTraceFamily 𝔉 L`).

* `subgroupTraceFamily_conj`, `subgroupTraceFamily_of_le`, `subgroupTraceFamily_inf`: if `𝔉` is
  closed under conjugation, under the passage to closed subgroups, or under intersections of two
  members, so is `𝔉 ∩ L`;
* `IsFamilyNumerable.restrictTrace`: let `L` be a closed subgroup of the compact Lie group `G` and
  let `𝔉` consist of closed subgroups and be closed under conjugation. An `𝔉`-numerable `G`-space
  is an `(𝔉 ∩ L)`-numerable `L`-space;
* `restrictClassifyingEquiv`: under the same hypotheses the `L`-space `E(𝔉)` is `L`-homotopy
  equivalent to `E(𝔉 ∩ L)`.

If `𝔉` contains all closed subgroups which contain a member of `𝔉`, the family `𝔉 ∩ L` need not have
this property for the subgroups of `L`. In the symmetric group `S₄` take the subgroups of order
divisible by `3` and for `L` the normal subgroup `V` of order `4`. A subgroup `H` of order
divisible by `3` with `H ∩ V ≠ 1` contains `V`, so that `𝔉 ∩ V` consists of `1` and `V`
(`SymmetricFour.inf_eq_of_three_dvd_card`,
`SymmetricFour.exists_mem_subgroupTraceFamily_le_notMem`).
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction

namespace TopComb

universe u v

section Trace

variable {G : Type v} [Group G]

/-- The set `𝔉 ∩ L = {L ∩ H | H ∈ 𝔉}` of subgroups of `L`, for a set `𝔉` of subgroups of `G` and a
subgroup `L` of `G` (tom Dieck, *Transformation Groups*, (6.18), Exercise 6). -/
def subgroupTraceFamily (𝔉 : Set (Subgroup G)) (L : Subgroup G) : Set (Subgroup L) :=
  (fun H : Subgroup G => H.subgroupOf L) '' 𝔉

theorem subgroupOf_mem_subgroupTraceFamily {𝔉 : Set (Subgroup G)} {H : Subgroup G} (hH : H ∈ 𝔉)
    (L : Subgroup G) : H.subgroupOf L ∈ subgroupTraceFamily 𝔉 L :=
  ⟨H, hH, rfl⟩

/-- If `𝔉` is closed under conjugation, so is `𝔉 ∩ L`. -/
theorem subgroupTraceFamily_conj {𝔉 : Set (Subgroup G)} {L : Subgroup G}
    (hconj : ∀ H ∈ 𝔉, ∀ (K : Subgroup G) (g : G), (∀ k, k ∈ K ↔ g * k * g⁻¹ ∈ H) → K ∈ 𝔉) :
    ∀ H ∈ subgroupTraceFamily 𝔉 L, ∀ (K : Subgroup L) (g : L), (∀ k, k ∈ K ↔ g * k * g⁻¹ ∈ H) →
      K ∈ subgroupTraceFamily 𝔉 L := by
  rintro _ ⟨H, hH, rfl⟩ K g hK
  refine ⟨H.comap (MulAut.conj (g : G)).toMonoidHom,
    hconj H hH _ (g : G) fun k => Iff.rfl, ?_⟩
  ext k
  exact (hK k).symm

/-- If `𝔉` contains the closed subgroups of its members, so does `𝔉 ∩ L`, for a closed
subgroup `L`. -/
theorem subgroupTraceFamily_of_le [TopologicalSpace G] {𝔉 : Set (Subgroup G)} {L : Subgroup G}
    (hL : IsClosed (L : Set G))
    (hle : ∀ H ∈ 𝔉, ∀ K : Subgroup G, K ≤ H → IsClosed (K : Set G) → K ∈ 𝔉) :
    ∀ H ∈ subgroupTraceFamily 𝔉 L, ∀ K : Subgroup L, K ≤ H → IsClosed (K : Set L) →
      K ∈ subgroupTraceFamily 𝔉 L := by
  rintro _ ⟨H, hH, rfl⟩ K hK hKc
  refine ⟨K.map L.subtype, hle H hH _ ?_ ?_, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact hK hk
  · rw [Subgroup.coe_map]
    exact hL.isClosedEmbedding_subtypeVal.isClosedMap _ hKc
  · exact Subgroup.comap_map_eq_self_of_injective L.subtype_injective K

/-- If `𝔉` contains the intersections of two of its members, so does `𝔉 ∩ L`. -/
theorem subgroupTraceFamily_inf {𝔉 : Set (Subgroup G)} {L : Subgroup G}
    (hinter : ∀ H ∈ 𝔉, ∀ K ∈ 𝔉, H ⊓ K ∈ 𝔉) :
    ∀ H ∈ subgroupTraceFamily 𝔉 L, ∀ K ∈ subgroupTraceFamily 𝔉 L,
      H ⊓ K ∈ subgroupTraceFamily 𝔉 L := by
  rintro _ ⟨H, hH, rfl⟩ _ ⟨K, hK, rfl⟩
  exact ⟨H ⊓ K, hinter H hH K hK, Subgroup.comap_inf H K L.subtype⟩

theorem isClosed_of_mem_subgroupTraceFamily [TopologicalSpace G] {𝔉 : Set (Subgroup G)}
    {L : Subgroup G} (h𝔉 : ∀ H ∈ 𝔉, IsClosed (H : Set G)) :
    ∀ H ∈ subgroupTraceFamily 𝔉 L, IsClosed (H : Set L) := by
  rintro _ ⟨H, hH, rfl⟩
  exact (h𝔉 H hH).preimage continuous_subtype_val

end Trace

/-! ### Numerable spaces and classifying spaces -/

section Restrict

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For a closed subgroup `L` of the compact Lie group `G` and `H ∈ 𝔉`, the homogeneous space `G/H`
is an `(𝔉 ∩ L)`-numerable `L`-space. -/
theorem isFamilyNumerable_quotient_subgroupTraceFamily [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {𝔉 : Set (Subgroup G)}
    (hconj : ∀ H ∈ 𝔉, ∀ (K : Subgroup G) (g : G), (∀ k, k ∈ K ↔ g * k * g⁻¹ ∈ H) → K ∈ 𝔉)
    {L : Subgroup G} (hL : IsClosed (L : Set G)) {H : Subgroup G} (hH : H ∈ 𝔉)
    (hHc : IsClosed (H : Set G)) :
    IsFamilyNumerable (G := L) (subgroupTraceFamily 𝔉 L) (G ⧸ H) := by
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL.isCompact
  refine isFamilyNumerable_of_paracompactSpace
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG L hL) fun q => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨H.comap (MulAut.conj g⁻¹).toMonoidHom, hconj H hH _ g⁻¹ fun k => Iff.rfl, ?_⟩
  ext a
  change g⁻¹ * (a : G) * g⁻¹⁻¹ ∈ H ↔ (((a : G) * g : G) : G ⧸ H) = (g : G ⧸ H)
  rw [eq_comm (a := (((a : G) * g : G) : G ⧸ H)), QuotientGroup.eq, inv_inv, mul_assoc]

/-- **Restriction to a subgroup** (tom Dieck, *Transformation Groups*, (6.18), Exercise 6). Let `L`
be a closed subgroup of the compact Lie group `G` and `𝔉` a set of closed subgroups of `G` which is
closed under conjugation. An `𝔉`-numerable `G`-space is an `(𝔉 ∩ L)`-numerable `L`-space. -/
theorem IsFamilyNumerable.restrictTrace [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {𝔉 : Set (Subgroup G)}
    (h𝔉 : ∀ H ∈ 𝔉, IsClosed (H : Set G))
    (hconj : ∀ H ∈ 𝔉, ∀ (K : Subgroup G) (g : G), (∀ k, k ∈ K ↔ g * k * g⁻¹ ∈ H) → K ∈ 𝔉)
    {L : Subgroup G} (hL : IsClosed (L : Set G)) {X : Type u} [TopologicalSpace X] [MulAction G X]
    (hX : IsFamilyNumerable 𝔉 X) : IsFamilyNumerable (G := L) (subgroupTraceFamily 𝔉 L) X := by
  obtain ⟨J, U, H, f, t, -, hH, hfc, hfe, htU, hti⟩ := hX
  refine IsFamilyNumerable.of_posSet (G := L) (fun j => t j) (fun j x => t.nonneg j x)
    (fun x => hasSum_partitionOfUnity t x) (fun j a x => hti j a x) fun j => ?_
  have hU (x : X) (hx : 0 < t j x) : x ∈ U j := htU j hx.ne'
  exact (isFamilyNumerable_quotient_subgroupTraceFamily hG hconj hL (hH j) (h𝔉 _ (hH j))).comap
    ⟨⟨fun x => f j ⟨x.1, hU x.1 x.2⟩, (hfc j).comp (continuous_subtype_val.subtype_mk _)⟩,
      fun a x => hfe j a ⟨x.1, hU x.1 x.2⟩⟩

/-- The `L`-map `L/(L ∩ H) → G/H`, `l (L ∩ H) ↦ l H`. -/
def subgroupOfQuotientMap (H L : Subgroup G) :
    EquivariantMap L (L ⧸ H.subgroupOf L) (G ⧸ H) where
  toFun := Quotient.lift (fun l : L => ((l : G) : G ⧸ H)) fun a b h => by
    have h' := QuotientGroup.leftRel_apply.mp h
    exact QuotientGroup.eq.mpr h'
  continuous_toFun :=
    (QuotientGroup.continuous_mk.comp continuous_subtype_val).quotient_lift _
  map_smul' l q := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    rfl

/-- **The restriction of `E(𝔉)` to a subgroup** (tom Dieck, *Transformation Groups*, (6.18),
Exercise 6). Let `L` be a closed subgroup of the compact Lie group `G` and `𝔉` a set of closed
subgroups of `G` which is closed under conjugation. The `L`-space `E(𝔉)` is `L`-homotopy equivalent
to `E(𝔉 ∩ L)`. -/
def restrictClassifyingEquiv [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {𝔉 : Set (Subgroup G)}
    (h𝔉 : ∀ H ∈ 𝔉, IsClosed (H : Set G))
    (hconj : ∀ H ∈ 𝔉, ∀ (K : Subgroup G) (g : G), (∀ k, k ∈ K ↔ g * k * g⁻¹ ∈ H) → K ∈ 𝔉)
    {L : Subgroup G} (hL : IsClosed (L : Set G)) :
    EquivariantHomotopyEquiv L (FamilyClassifyingSpace 𝔉)
      (FamilyClassifyingSpace (subgroupTraceFamily 𝔉 L)) :=
  familyClassifyingEquiv
    ((isFamilyNumerable_familyClassifyingSpace 𝔉).restrictTrace hG h𝔉 hconj hL)
    ((isFamilyNumerable_familyClassifyingSpace (subgroupTraceFamily 𝔉 L)).nonempty_map_milnorJoin
      fun K hK => by
        obtain ⟨H, hH, rfl⟩ := hK
        let j : EquivariantMap G (G ⧸ H) (Σ H : 𝔉, G ⧸ H.1) :=
          sigmaInclusion (Y := fun H : 𝔉 => G ⧸ H.1) ⟨H, hH⟩
        exact ⟨(j.restrictSubgroup L).comp (subgroupOfQuotientMap H L)⟩).some
    fun f g => equivariantHomotopic_of_milnorJoin (G := L) f g

end Restrict

/-! ### Subgroups of the symmetric group `S₄` -/

namespace SymmetricFour

open Equiv

/-- The normal subgroup `V` of order `4` of the symmetric group `S₄`: the even permutations `g` with
`g² = 1`. -/
def klein : Subgroup (Perm (Fin 4)) where
  carrier := {g | g * g = 1 ∧ Perm.sign g = 1}
  one_mem' := ⟨one_mul 1, map_one _⟩
  mul_mem' {a b} ha hb := by
    revert a b
    decide +kernel
  inv_mem' {a} ha := by
    revert a
    decide +kernel

theorem mem_klein {g : Perm (Fin 4)} : g ∈ klein ↔ g * g = 1 ∧ Perm.sign g = 1 := Iff.rfl

/-- The nontrivial elements of `V`. -/
def involutions : Finset (Perm (Fin 4)) := {v | v * v = 1 ∧ Perm.sign v = 1 ∧ v ≠ 1}

/-- The elements of order `3` of `S₄`. -/
def threeCycles : Finset (Perm (Fin 4)) := {c | c ^ 3 = 1 ∧ c ≠ 1}

/-- An element of order `3` permutes the three nontrivial elements of `V` cyclically. -/
theorem eq_of_mem_involutions : ∀ v ∈ involutions, ∀ w ∈ involutions, ∀ c ∈ threeCycles,
    w = v ∨ w = c * v * c⁻¹ ∨ w = c⁻¹ * v * c := by
  decide +kernel

/-- A subgroup `H` of `S₄` of order divisible by `3` contains `V` or meets `V` in `1`. -/
theorem inf_eq_of_three_dvd_card {H : Subgroup (Perm (Fin 4))} (hH : 3 ∣ Nat.card H) :
    H ⊓ klein = ⊥ ∨ klein ≤ H := by
  by_cases h : ∃ v ∈ H ⊓ klein, v ≠ 1
  · obtain ⟨v, ⟨hvH, hv⟩, hv1⟩ := h
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' 3 hH
    have hc3 : (c : Perm (Fin 4)) ^ 3 = 1 := by
      rw [← Subgroup.coe_pow, ← hc, pow_orderOf_eq_one, Subgroup.coe_one]
    have hc1 : (c : Perm (Fin 4)) ≠ 1 := fun h => by
      have h1 : c = 1 := Subtype.ext h
      rw [h1, orderOf_one] at hc
      norm_num at hc
    refine .inr fun w hw => ?_
    by_cases hw1 : w = 1
    · exact hw1 ▸ H.one_mem
    rcases eq_of_mem_involutions v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1, hv.2, hv1⟩)
      w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1, hw.2, hw1⟩) c
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc3, hc1⟩) with rfl | rfl | rfl
    · exact hvH
    · exact H.mul_mem (H.mul_mem c.2 hvH) (H.inv_mem c.2)
    · exact H.mul_mem (H.mul_mem (H.inv_mem c.2) hvH) c.2
  · push Not at h
    exact .inl ((Subgroup.eq_bot_iff_forall _).mpr h)

/-- There is a subgroup strictly between `1` and `V`. -/
theorem exists_between : ∃ K : Subgroup klein, K ≠ ⊥ ∧ K ≠ ⊤ := by
  let a : klein := ⟨swap 0 1 * swap 2 3, by rw [mem_klein]; decide +kernel⟩
  let b : klein := ⟨swap 0 2 * swap 1 3, by rw [mem_klein]; decide +kernel⟩
  have ha : a ≠ 1 := fun h => absurd (congrArg Subtype.val h)
    (by change swap 0 1 * swap 2 3 ≠ (1 : Perm (Fin 4)); decide +kernel)
  have hb : b ≠ 1 := fun h => absurd (congrArg Subtype.val h)
    (by change swap 0 2 * swap 1 3 ≠ (1 : Perm (Fin 4)); decide +kernel)
  have hab : b ≠ a := fun h => absurd (congrArg Subtype.val h)
    (by change swap 0 2 * swap 1 3 ≠ (swap 0 1 * swap 2 3 : Perm (Fin 4)); decide +kernel)
  have ha2 : a * a = 1 := Subtype.ext a.2.1
  refine ⟨Subgroup.zpowers a, fun h => ha (Subgroup.zpowers_eq_bot.mp h), fun h => ?_⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (h ▸ Subgroup.mem_top b)
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [zpow_mul, zpow_two, ha2, one_zpow] at hn
    exact hb hn.symm
  · rw [zpow_add, zpow_mul, zpow_two, ha2, one_zpow, one_mul, zpow_one] at hn
    exact hab hn.symm

/-- The subgroups of `S₄` of order divisible by `3` form a family `𝔉` which contains every subgroup
containing a member of `𝔉`; the family `𝔉 ∩ V` does not have this property (compare tom Dieck,
*Transformation Groups*, (6.18), Exercise 6). -/
theorem exists_mem_subgroupTraceFamily_le_notMem :
    ∃ H ∈ subgroupTraceFamily {H : Subgroup (Perm (Fin 4)) | 3 ∣ Nat.card H} klein,
      ∃ K : Subgroup klein, H ≤ K ∧
        K ∉ subgroupTraceFamily {H : Subgroup (Perm (Fin 4)) | 3 ∣ Nat.card H} klein := by
  obtain ⟨K, hK0, hK1⟩ := exists_between
  -- the subgroup generated by a permutation of order `3`
  let c : Perm (Fin 4) := swap 0 1 * swap 1 2
  have hc : orderOf c = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)
  have hcard : Nat.card (Subgroup.zpowers c) = 3 := (Nat.card_zpowers c).trans hc
  have hbot : (Subgroup.zpowers c).subgroupOf klein = ⊥ := by
    rcases inf_eq_of_three_dvd_card (H := Subgroup.zpowers c) (by rw [hcard]) with h | h
    · rwa [Subgroup.subgroupOf_eq_bot, disjoint_iff]
    · -- otherwise an element of order `2` lies in a group of order `3`
      exfalso
      have ha : (swap 0 1 * swap 2 3 : Perm (Fin 4)) ∈ Subgroup.zpowers c :=
        h (mem_klein.mpr (by decide +kernel))
      have h2 : orderOf (swap 0 1 * swap 2 3 : Perm (Fin 4)) = 2 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)
      have h3 := Subgroup.orderOf_dvd_natCard _ ha
      rw [h2, hcard] at h3
      norm_num at h3
  refine ⟨_, ⟨Subgroup.zpowers c, dvd_of_eq hcard.symm, rfl⟩, K, hbot.le.trans bot_le, ?_⟩
  rintro ⟨H, hH, rfl⟩
  rcases inf_eq_of_three_dvd_card hH with h | h
  · exact hK0 (Subgroup.subgroupOf_eq_bot.mpr (disjoint_iff.mpr h))
  · exact hK1 (Subgroup.subgroupOf_eq_top.mpr h)

end SymmetricFour

end TopComb

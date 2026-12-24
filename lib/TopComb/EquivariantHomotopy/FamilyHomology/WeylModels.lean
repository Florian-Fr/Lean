module

public import TopComb.EquivariantHomotopy.FamilyHomology.JoinModels
public import TopComb.EquivariantHomotopy.FamilyHomology.FixedPointBijection
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TopComb.TransformationGroups.OneOrbitType
public import TopComb.GCW.Weyl

/-!
# The fixed points of a classifying space of a family

Let `G` be a compact Lie group, `𝔉` a family of closed subgroups, and `H ∈ 𝔉` a subgroup such that
no conjugate of a member of `𝔉` contains `H` properly. Let `N` be the normalizer of `H` and
`W = N/H`. Then the space `E(𝔉)^H` with its action of `W` is a universal free numerable `W`-space:
it is `W`-homotopy equivalent to Milnor's space `EW = W * W * ⋯`
(`nonempty_fixedPoints_equiv_milnorJoin`). Compare T. tom Dieck, *Transformation Groups*
(de Gruyter, 1987), (II.7.2).

The proof uses the charts of `E(𝔉)`: on the points of `G/L`, `L ∈ 𝔉`, fixed by `H` the group `W`
acts freely.
-/

@[expose] public section

noncomputable section

open Set Function unitInterval Topology MulAction

namespace TopComb

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G}

local notation "𝒩" => Subgroup.normalizer (H : Set G)

omit [TopologicalSpace G] in
/-- If `H` is not properly contained in a conjugate of `L`, then the isotropy group in `N` of a
point of `G/L` fixed by `H` is `H`. -/
theorem stabilizer_fixedPoints_quotient {L : Subgroup G}
    (hL : ∀ g : G, H ≤ conjPreimage g L → conjPreimage g L = H)
    (z : fixedSubMulAction H (G ⧸ L)) : stabilizer 𝒩 z = H.subgroupOf 𝒩 := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  have key (m : G) : m • ((g : G) : G ⧸ L) = ((g : G) : G ⧸ L) ↔ m ∈ conjPreimage g⁻¹ L := by
    rw [mem_conjPreimage, inv_inv, eq_comm]
    refine Iff.trans QuotientGroup.eq ?_
    change g⁻¹ * (m * g) ∈ L ↔ _
    rw [mul_assoc]
  have h1 : conjPreimage g⁻¹ L = H := hL g⁻¹ fun h hh => (key h).1 (hz h hh)
  have h2 (m : G) : m ∈ H ↔ m • ((g : G) : G ⧸ L) = ((g : G) : G ⧸ L) := by rw [key, h1]
  ext n
  rw [mem_stabilizer_iff, Subgroup.mem_subgroupOf, h2, Subtype.ext_iff]
  rfl

variable [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
/-- A free numerable `W`-space from a numerable `N`-space, `W = N/H`, with isotropy group `H`. -/
theorem isFamilyNumerable_weyl_of_normalizer {X : Type u} [TopologicalSpace X] [MulAction G X]
    (h : IsFamilyNumerable (G := 𝒩) {H.subgroupOf 𝒩} (fixedSubMulAction H X)) :
    IsFamilyNumerable (G := NormalizerQuotient H) {⊥} (MulAction.fixedPoints H X) := by
  obtain ⟨J, U, L, f, t, -, hL, hfc, hfe, htU, hti⟩ := h
  let e : C(MulAction.fixedPoints H X, fixedSubMulAction H X) :=
    ⟨fun x => ⟨x.1, fun h hh => x.2 ⟨h, hh⟩⟩, by fun_prop⟩
  have hW : IsFamilyNumerable (G := NormalizerQuotient H) {⊥} (NormalizerQuotient H) :=
    (isFamilyNumerable_quotient rfl).comap (toQuotientBot _)
  refine IsFamilyNumerable.of_posSet (fun j => (t j).comp e) (fun j x => t.nonneg j _)
    (fun x => hasSum_partitionOfUnity t _) (fun j w x => ?_) fun j => ?_
  · induction w using QuotientGroup.induction_on with
    | H n => exact hti j n (e x)
  · have hU (x : fixedSubMulAction H X) (hx : 0 < t j x) : x ∈ U j := htU j hx.ne'
    have hLj : L j ≤ H.subgroupOf 𝒩 := le_of_eq (hL j)
    let k : 𝒩 ⧸ L j → NormalizerQuotient H := Subgroup.quotientMapOfLE hLj
    have hk : Continuous k :=
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 QuotientGroup.continuous_mk
    refine hW.comap ⟨⟨fun x => k (f j ⟨e x.1, hU _ x.2⟩), hk.comp ((hfc j).comp
      ((e.continuous.comp continuous_subtype_val).subtype_mk _))⟩, fun w x => ?_⟩
    induction w using QuotientGroup.induction_on with
    | H n =>
      have h1 := hfe j n ⟨e x.1, hU _ x.2⟩
      have h2 (y : 𝒩 ⧸ L j) : k (n • y) = (n : NormalizerQuotient H) • k y := by
        induction y using QuotientGroup.induction_on with
        | H n' => rfl
      exact (congrArg k h1).trans (h2 _)

variable [CompactSpace G]

/-- Let `H` be a closed subgroup of the compact Lie group `G` and `X` an `𝔉`-numerable `G`-space,
where no conjugate of a member of `𝔉` contains `H` properly. Then `X^H` is a numerable free
`W`-space. -/
theorem IsFamilyNumerable.fixedPoints_weyl (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) {𝔉 : Set (Subgroup G)} (h𝔉 : ∀ L ∈ 𝔉, IsClosed (L : Set G))
    (hmax : ∀ L ∈ 𝔉, ∀ g : G, H ≤ conjPreimage g L → conjPreimage g L = H) {X : Type u}
    [TopologicalSpace X] [MulAction G X] (hX : IsFamilyNumerable 𝔉 X) :
    IsFamilyNumerable (G := NormalizerQuotient H) {⊥} (MulAction.fixedPoints H X) := by
  have hN : IsClosed (𝒩 : Set G) := isClosed_normalizer hH
  have : CompactSpace 𝒩 := isCompact_iff_compactSpace.1 hN.isCompact
  have hNL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG 𝒩 hN
  obtain ⟨J, U, L, f, t, -, hL, hfc, hfe, htU, hti⟩ := hX
  refine IsFamilyNumerable.of_posSet
    (fun j => (t j).comp ⟨Subtype.val, continuous_subtype_val⟩) (fun j x => t.nonneg j _)
    (fun x => hasSum_partitionOfUnity t _) (fun j w x => ?_) fun j => ?_
  · induction w using QuotientGroup.induction_on with
    | H n => exact hti j n x
  · have hLc : IsClosed (L j : Set G) := h𝔉 _ (hL j)
    have hcl : IsClosed (MulAction.fixedPoints H (G ⧸ L j)) :=
      isClosed_fixedPoints_of_subgroup H
    have hcl' : IsClosed (fixedSubMulAction H (G ⧸ L j) : Set (G ⧸ L j)) := by
      convert hcl using 1
      exact Set.ext fun x => ⟨fun h a => h a a.2, fun h a ha => h ⟨a, ha⟩⟩
    have : CompactSpace (fixedSubMulAction H (G ⧸ L j)) :=
      isCompact_iff_compactSpace.1 hcl'.isCompact
    have hq : IsFamilyNumerable (G := 𝒩) {H.subgroupOf 𝒩} (fixedSubMulAction H (G ⧸ L j)) :=
      isFamilyNumerable_of_paracompactSpace hNL fun z =>
        stabilizer_fixedPoints_quotient (hmax _ (hL j)) z
    have hU (x : X) (hx : 0 < t j x) : x ∈ U j := htU j hx.ne'
    refine (isFamilyNumerable_weyl_of_normalizer hq).comap ⟨⟨fun x =>
      ⟨f j ⟨x.1.1, hU _ x.2⟩, fun h => ?_⟩, ((hfc j).comp ((continuous_subtype_val.comp
        continuous_subtype_val).subtype_mk _)).subtype_mk _⟩, fun w x => ?_⟩
    · refine (hfe j h ⟨x.1.1, hU _ x.2⟩).symm.trans (congrArg (f j) (Subtype.ext ?_))
      exact x.1.2 h
    · induction w using QuotientGroup.induction_on with
      | H n => exact Subtype.ext (hfe j n ⟨x.1.1, hU _ x.2⟩)

/-- **The fixed points of `E(𝔉)`.** Let `H ∈ 𝔉` be a closed subgroup of the compact Lie group `G`
such that no conjugate of a member of `𝔉` contains `H` properly, and let `W = NH/H`. For a
classifying space `E` for `𝔉` the `W`-space `E^H` is `W`-homotopy equivalent to
`EW = W * W * ⋯`. -/
theorem nonempty_fixedPoints_equiv_milnorJoin (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {𝔉 : Set (Subgroup G)} (h𝔉 : ∀ L ∈ 𝔉, IsClosed (L : Set G)) (hH : H ∈ 𝔉)
    (hmax : ∀ L ∈ 𝔉, ∀ g : G, H ≤ conjPreimage g L → conjPreimage g L = H) {E : Type u}
    [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] (hE : IsFamilyClassifying 𝔉 E) :
    Nonempty (EquivariantHomotopyEquiv (NormalizerQuotient H) (MulAction.fixedPoints H E)
      (MilnorJoin (NormalizerQuotient H))) := by
  have hnum := hE.isFamilyNumerable.fixedPoints_weyl hG (h𝔉 H hH) h𝔉 hmax
  have : ContinuousSMul (NormalizerQuotient H) (MulAction.fixedPoints H E) :=
    ⟨((QuotientGroup.isOpenQuotientMap_mk (N := H.subgroupOf 𝒩)).prodMap
      (IsOpenQuotientMap.id (X := MulAction.fixedPoints H E))).isQuotientMap.continuous_iff.2
        (Continuous.subtype_mk (by fun_prop) _)⟩
  have h1 : IsFamilyClassifying (G := NormalizerQuotient H) {⊥} (MulAction.fixedPoints H E) := by
    refine (isFamilyClassifying_iff_contractible hnum).2 fun K hK => ?_
    obtain rfl : K = ⊥ := hK
    obtain ⟨y₀, k, hk, hk0, hk1⟩ := hE.subgroupContractible hH
    refine ⟨⟨y₀, fun h => SubgroupContractible.smul_eq hk hk1 h.2⟩,
      ⟨fun q => ⟨k (q.1, q.2.1), fun h => ?_⟩, by fun_prop⟩, fun t a ha y => ?_,
      fun y => Subtype.ext (hk0 _), fun y => Subtype.ext (hk1 _)⟩
    · refine (hk q.1 h h.2 q.2.1).symm.trans ?_
      exact congrArg (fun y => k (q.1, y)) (q.2.2 h)
    · obtain rfl : a = 1 := ha
      rw [one_smul, one_smul]
  exact ⟨h1.some.trans freeFamilyEquiv.symm⟩

end TopComb

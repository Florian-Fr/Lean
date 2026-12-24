module

public import TopComb.EquivariantHomotopy.FamilyHomology.WeylModels
public import TopComb.EquivariantHomotopy.FamilyHomology.FamilyPair
public import TopComb.BurnsideRingLie.FiniteGroups

/-!
# Fixed points of classifying spaces of families

Let `𝔉` be a set of subgroups of the finite group `G` which is closed under conjugation and under
the passage to subgroups (`TopComb.IsSubgroupFamily`), and let `E` be a classifying space for `𝔉`.
For a subgroup `H` with `W = NH/H` let `EW` be a classifying space for the trivial family of `W`.

* `TopComb.IsSubgroupFamily.isEmpty_fixedPoints`: `E^H` is empty for `H ∉ 𝔉`;
* `TopComb.isFamilyClassifying_prod_fixedPoints`: `EW × E^H` is a classifying space for the trivial
  family of `W` if `H ∈ 𝔉`;
* `TopComb.isFamilyClassifying_fixedPoints`: `E^H` itself is one if `H` is a maximal element of `𝔉`;
* `TopComb.IsFamilyClassifying.exists_inverse`: `G`-maps between classifying spaces for the same
  family are `G`-homotopy equivalences.

These facts are used for the splitting theorem of T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, Section II.7.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

universe u

/-- The set `𝔉` of subgroups of `G` is closed under conjugation and passage to subgroups. -/
structure IsSubgroupFamily {G : Type*} [Group G] (𝔉 : Set (Subgroup G)) : Prop where
  of_conj : ∀ (L : Subgroup G) (g : G), L.map (MulAut.conj g).toMonoidHom ∈ 𝔉 → L ∈ 𝔉
  of_le : ∀ L ∈ 𝔉, ∀ L' ≤ L, L' ∈ 𝔉

namespace IsSubgroupFamily

variable {G : Type*} [Group G] {𝔉 : Set (Subgroup G)}

theorem conj_mem (h : IsSubgroupFamily 𝔉) {L : Subgroup G} (hL : L ∈ 𝔉) (g : G) :
    L.map (MulAut.conj g).toMonoidHom ∈ 𝔉 := by
  refine h.of_conj _ g⁻¹ ?_
  rw [Subgroup.map_map]
  convert hL
  refine (congrArg (fun f ↦ L.map f) ?_).trans (Subgroup.map_id L)
  ext x
  simp [mul_assoc]

/-- A subgroup which fixes a point of an `𝔉`-numerable space belongs to `𝔉`. -/
theorem mem_of_fixed [TopologicalSpace G] (h : IsSubgroupFamily 𝔉) {E : Type*}
    [TopologicalSpace E] [MulAction G E] (hE : IsFamilyNumerable 𝔉 E) {J : Subgroup G} {e : E}
    (he : ∀ k ∈ J, k • e = e) : J ∈ 𝔉 := by
  obtain ⟨L, hL, g, hg⟩ := hE.exists_stabilizer_le e
  refine h.of_conj J g⁻¹ (h.of_le L hL _ ?_)
  rintro _ ⟨k, hk, rfl⟩
  simpa using hg k (he k hk)

theorem isEmpty_fixedPoints [TopologicalSpace G] (h : IsSubgroupFamily 𝔉) {E : Type*}
    [TopologicalSpace E] [MulAction G E] (hE : IsFamilyNumerable 𝔉 E) {H : Subgroup G}
    (hH : H ∉ 𝔉) : IsEmpty (MulAction.fixedPoints H E) :=
  ⟨fun e ↦ hH (h.mem_of_fixed hE fun k hk ↦ e.2 ⟨k, hk⟩)⟩

end IsSubgroupFamily

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A `G`-map between classifying spaces for the same family is a `G`-homotopy equivalence. -/
theorem IsFamilyClassifying.exists_inverse {𝔉 : Set (Subgroup G)} {E E' : Type u}
    [TopologicalSpace E] [MulAction G E] [TopologicalSpace E'] [MulAction G E']
    (hE : IsFamilyClassifying 𝔉 E) (hE' : IsFamilyClassifying 𝔉 E') (φ : EquivariantMap G E E') :
    ∃ ψ : EquivariantMap G E' E, EquivariantHomotopic (ψ.comp φ) (.id G E) ∧
      EquivariantHomotopic (φ.comp ψ) (.id G E') :=
  let ⟨ψ⟩ := hE.nonempty_map hE'.isFamilyNumerable
  ⟨ψ, hE.equivariantHomotopic _ _, hE'.equivariantHomotopic _ _⟩

variable [IsTopologicalGroup G]

/-- The action of `W = NH/H` on `E^H` is continuous. -/
theorem continuousSMul_weyl_fixedPoints (H : Subgroup G) (E : Type*) [TopologicalSpace E]
    [MulAction G E] [ContinuousSMul G E] :
    ContinuousSMul (NormalizerQuotient H) (MulAction.fixedPoints H E) :=
  ⟨((QuotientGroup.isOpenQuotientMap_mk
    (N := H.subgroupOf (Subgroup.normalizer (H : Set G)))).prodMap
      (IsOpenQuotientMap.id (X := MulAction.fixedPoints H E))).isQuotientMap.continuous_iff.2
        (Continuous.subtype_mk (by fun_prop) _)⟩

/-- For `H ∈ 𝔉` and classifying spaces `E` for `𝔉` and `EW` for the trivial family of `W = NH/H`,
the `W`-space `EW × E^H` is a classifying space for the trivial family of `W`. -/
theorem isFamilyClassifying_prod_fixedPoints {𝔉 : Set (Subgroup G)} {E : Type u}
    [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] (hE : IsFamilyClassifying 𝔉 E)
    {H : Subgroup G} (hH : H ∈ 𝔉) {EW : Type u} [TopologicalSpace EW]
    [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW]
    (hEW : IsFamilyClassifying (G := NormalizerQuotient H) {⊥} EW) :
    IsFamilyClassifying (G := NormalizerQuotient H) {⊥} (EW × MulAction.fixedPoints H E) := by
  have := continuousSMul_weyl_fixedPoints H E
  refine (isFamilyClassifying_iff_contractible (hEW.isFamilyNumerable.comap
    ⟨⟨Prod.fst, continuous_fst⟩, fun _ _ ↦ rfl⟩)).2 fun K hK ↦ ?_
  obtain ⟨w₀, l, -, hl0, hl1⟩ := hEW.subgroupContractible hK
  obtain rfl : K = ⊥ := hK
  obtain ⟨y₀, k, hk, hk0, hk1⟩ := hE.subgroupContractible hH
  refine ⟨(w₀, ⟨y₀, fun h ↦ SubgroupContractible.smul_eq hk hk1 h.2⟩),
    ⟨fun q ↦ (l (q.1, q.2.1), ⟨k (q.1, q.2.2.1), fun h ↦ ?_⟩), by fun_prop⟩, fun t a ha y ↦ ?_,
    fun y ↦ Prod.ext (hl0 _) (Subtype.ext (hk0 _)),
    fun y ↦ Prod.ext (hl1 _) (Subtype.ext (hk1 _))⟩
  · refine (hk q.1 h h.2 q.2.2.1).symm.trans ?_
    exact congrArg (fun y ↦ k (q.1, y)) (q.2.2.2 h)
  · obtain rfl : a = 1 := ha
    rw [one_smul, one_smul]

/-- For a maximal element `H` of `𝔉` and a classifying space `E` for `𝔉` the `W`-space `E^H` is a
classifying space for the trivial family of `W = NH/H`. -/
theorem isFamilyClassifying_fixedPoints [Finite G] [DiscreteTopology G] {𝔉 : Set (Subgroup G)}
    (h𝔉 : IsSubgroupFamily 𝔉) {E : Type u} [TopologicalSpace E] [MulAction G E]
    [ContinuousSMul G E] (hE : IsFamilyClassifying 𝔉 E) {H : Subgroup G} (hH : H ∈ 𝔉)
    (hmax : ∀ L ∈ 𝔉, H ≤ L → L = H) :
    IsFamilyClassifying (G := NormalizerQuotient H) {⊥} (MulAction.fixedPoints H E) :=
  ⟨(nonempty_fixedPoints_equiv_milnorJoin isFiniteDimRealLieGroup_of_finite
    (fun _ _ ↦ isClosed_discrete _) hH (fun L hL g h ↦ hmax _ (h𝔉.of_conj _ g
      (h𝔉.of_le L hL _ (Subgroup.map_comap_le _ _))) h) hE).some.trans freeFamilyEquiv⟩

end TopComb

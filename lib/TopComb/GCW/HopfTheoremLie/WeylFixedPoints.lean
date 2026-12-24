module

public import TopComb.GCW.HopfTheoremLie.WeylPair
public import TopComb.GCW.HopfTheorem.GSuspension
public import TopComb.GCW.HopfTheorem.DegreeImage
public import TopComb.TransformationGroups.SubgroupSpaceLimits.WeylComponents

/-!
# Fixed point sets for subgroups of the group `NH/H`

Let `H` be a subgroup of `G`, `W = NH/H`, and `L ⊆ NH` the preimage of a subgroup `S` of `W`. For a
`G`-space `X` the fixed set of `S` in the `W`-space `X^H` is `X^L`. We use this for the suspension
`X = ΣA` of a pointed `G`-space `A`, where `X^H` is the suspension of the pointed `W`-space `A^H`.

* `TopComb.IsWeylModel`: an embedding `j : Z → X` of a `W`-space `Z` with image `X^H` which is
  compatible with the actions.
* `TopComb.IsWeylModel.fixedHomeomorph`: the homeomorphism `Z^S ≅ X^L`.
* `TopComb.IsWeylModel.weylPreimage_stabilizer`: the preimage of the isotropy group of `z` is
  `NH ∩ G_{j(z)}`.
* `TopComb.GSuspension.fixedIncl`, `TopComb.GSuspension.isWeylModel_fixedIncl`: the embedding
  `Σ(A^H) → ΣA`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

open SubgroupSpace (mem_weylPreimage_iff)

section Models

variable {G : Type} [Group G] {H : Subgroup G} {X Z : Type} [MulAction G X] [TopologicalSpace X]
  [MulAction (NormalizerQuotient H) Z] [TopologicalSpace Z]

/-- An embedding `j : Z → X` of an `NH/H`-space `Z` in the `G`-space `X` with image `X^H`, which is
compatible with the actions of `NH/H` and `NH`. -/
structure IsWeylModel (j : C(Z, X)) : Prop where
  isEmbedding : IsEmbedding j
  range_eq : range j = MulAction.fixedPoints H X
  map_smul : ∀ (n : Subgroup.normalizer (H : Set G)) z,
    j ((n : NormalizerQuotient H) • z) = (n : G) • j z

variable (H X) in
/-- The `NH/H`-space `X^H` with the inclusion in `X`. -/
theorem isWeylModel_subtype : IsWeylModel (H := H)
    (⟨Subtype.val, continuous_subtype_val⟩ : C(MulAction.fixedPoints H X, X)) :=
  ⟨.subtypeVal, Subtype.range_coe, fun _ _ ↦ rfl⟩

namespace IsWeylModel

variable {j : C(Z, X)} (h : IsWeylModel (H := H) j) (S : Subgroup (NormalizerQuotient H))

include h

theorem mem_fixedPoints_iff {z : Z} :
    j z ∈ MulAction.fixedPoints (weylPreimage H S) X ↔ z ∈ MulAction.fixedPoints S Z := by
  constructor
  · rintro hz ⟨s, hs⟩
    induction s using QuotientGroup.induction_on with | H n =>
    refine h.isEmbedding.injective ((h.map_smul n z).trans ?_)
    exact hz ⟨n, mem_weylPreimage_iff.2 ⟨n.2, hs⟩⟩
  · rintro hz ⟨g, hg⟩
    obtain ⟨hn, hs⟩ := mem_weylPreimage_iff.1 hg
    exact (h.map_smul ⟨g, hn⟩ z).symm.trans (congrArg j (hz ⟨_, hs⟩))

omit h [TopologicalSpace X] in
theorem fixedPoints_weylPreimage_subset :
    MulAction.fixedPoints (weylPreimage H S) X ⊆ MulAction.fixedPoints H X :=
  fun _ hx l ↦ hx ⟨l, le_weylPreimage H S l.2⟩

/-- `j` maps the fixed set of `S` onto `X^L`, for the preimage `L` of `S`. -/
theorem image_fixedPoints :
    j '' MulAction.fixedPoints S Z = MulAction.fixedPoints (weylPreimage H S) X := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (h.mem_fixedPoints_iff S).2 hz
  · intro hx
    obtain ⟨z, rfl⟩ := h.range_eq.ge (fixedPoints_weylPreimage_subset S hx)
    exact ⟨z, (h.mem_fixedPoints_iff S).1 hx, rfl⟩

/-- **The homeomorphism `Z^S ≅ X^L`** for the preimage `L` of `S`. -/
def fixedHomeomorph :
    MulAction.fixedPoints S Z ≃ₜ MulAction.fixedPoints (weylPreimage H S) X :=
  (h.isEmbedding.homeomorphImage _).trans (.setCongr (h.image_fixedPoints S))

@[simp] theorem coe_fixedHomeomorph (z : MulAction.fixedPoints S Z) :
    (h.fixedHomeomorph S z : X) = j z := rfl

/-- The preimage of the isotropy group of `z ∈ Z` is `NH ∩ G_{j(z)}`. -/
theorem weylPreimage_stabilizer (z : Z) :
    weylPreimage H (MulAction.stabilizer (NormalizerQuotient H) z) =
      Subgroup.normalizer (H : Set G) ⊓ MulAction.stabilizer G (j z) := by
  ext g
  rw [mem_weylPreimage_iff, Subgroup.mem_inf]
  constructor
  · rintro ⟨hg, hz⟩
    exact ⟨hg, (h.map_smul ⟨g, hg⟩ z).symm.trans (congrArg j hz)⟩
  · rintro ⟨hg, hz⟩
    exact ⟨hg, h.isEmbedding.injective ((h.map_smul ⟨g, hg⟩ z).trans hz)⟩

end IsWeylModel

end Models

/-- The translations of `Z^S` by elements of the group `WS` for `S ⊆ W` are translations of `X^L`
by elements of `NL/L`. The element of `NL/L` does not depend on the space. -/
theorem exists_weylPreimage_translation {G : Type} [Group G] {H : Subgroup G}
    {S : Subgroup (NormalizerQuotient H)} (w : NormalizerQuotient S) :
    ∃ v : NormalizerQuotient (weylPreimage H S), ∀ {X Z : Type} [MulAction G X]
      [TopologicalSpace X] [MulAction (NormalizerQuotient H) Z] [TopologicalSpace Z] {j : C(Z, X)}
      (h : IsWeylModel (H := H) j) (z : MulAction.fixedPoints S Z),
        h.fixedHomeomorph S (w • z) = v • h.fixedHomeomorph S z := by
  induction w using QuotientGroup.induction_on with | H u =>
  obtain ⟨u, hu⟩ := u
  induction u using QuotientGroup.induction_on with | H n =>
  have hn : (n : G) ∈ Subgroup.normalizer (weylPreimage H S : Set G) := by
    refine Subgroup.mem_normalizer_iff.2 fun g ↦ ?_
    have hgn : g ∈ Subgroup.normalizer (H : Set G) ↔
        (n : G) * g * (n : G)⁻¹ ∈ Subgroup.normalizer (H : Set G) := by
      rw [Subgroup.mul_mem_cancel_right _ (inv_mem n.2), Subgroup.mul_mem_cancel_left _ n.2]
    rw [mem_weylPreimage_iff, mem_weylPreimage_iff]
    constructor
    · rintro ⟨hg, hs⟩
      exact ⟨hgn.1 hg, (Subgroup.mem_normalizer_iff.1 hu _).1 hs⟩
    · rintro ⟨hg, hs⟩
      exact ⟨hgn.2 hg, (Subgroup.mem_normalizer_iff.1 hu _).2 hs⟩
  exact ⟨QuotientGroup.mk ⟨n, hn⟩, fun h z ↦ Subtype.ext (h.map_smul n z)⟩

theorem weylPreimage_injective {G : Type} [Group G] (H : Subgroup G) :
    Function.Injective (weylPreimage H) := fun S T h ↦ by
  ext s
  induction s using QuotientGroup.induction_on with | H n =>
  have h1 := SetLike.ext_iff.1 h (n : G)
  rw [mem_weylPreimage_iff, mem_weylPreimage_iff] at h1
  exact ⟨fun hs ↦ (h1.1 ⟨n.2, hs⟩).2, fun hs ↦ (h1.2 ⟨n.2, hs⟩).2⟩

/-- The preimage of the trivial group is `H`. -/
theorem weylPreimage_trivial {G : Type} [Group G] (H : Subgroup G) : weylPreimage H ⊥ = H := by
  refine le_antisymm (fun g hg ↦ ?_) (le_weylPreimage H ⊥)
  obtain ⟨hn, h⟩ := mem_weylPreimage_iff.1 hg
  exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 (Subgroup.mem_bot.1 h))

/-- The preimage of the whole group is `NH`. -/
theorem weylPreimage_univ {G : Type} [Group G] (H : Subgroup G) :
    weylPreimage H ⊤ = Subgroup.normalizer (H : Set G) := by
  ext g
  rw [mem_weylPreimage_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Subgroup.mem_top _⟩⟩

/-! ### Suspensions -/

namespace GSuspension

variable {G : Type} [Group G] {A : Type} [MulAction G A] [TopologicalSpace A] {a₀ : A}
  (ha : ∀ g : G, g • a₀ = a₀) (H : Subgroup G)

/-- The base point of `A^H`. -/
def fixedBase : MulAction.fixedPoints H A := ⟨a₀, fun h ↦ ha h⟩

omit [TopologicalSpace A] in
theorem smul_fixedBase (w : NormalizerQuotient H) : w • fixedBase ha H = fixedBase ha H := by
  induction w using QuotientGroup.induction_on with | H n =>
  exact Subtype.ext (ha n)

/-- The map `Σ(A^H) → ΣA` given by the inclusion of `A^H` in `A`. -/
def fixedIncl : C(GSuspension (smul_fixedBase ha H), GSuspension ha) :=
  lift (smul_fixedBase ha H) ⟨fun p ↦ q ha p.1 (p.2 : A), by fun_prop⟩ (pt ha)
    fun _ _ h ↦ (q_eq_pt_iff ha).2 (h.imp id (congrArg Subtype.val))

theorem fixedIncl_q (t : I) (a : MulAction.fixedPoints H A) :
    fixedIncl ha H (q (smul_fixedBase ha H) t a) = q ha t (a : A) := rfl

theorem fixedIncl_pt : fixedIncl ha H (pt (smul_fixedBase ha H)) = pt ha := rfl

/-- The map `Σ(A^H) → ΣA` is a closed embedding. -/
theorem isClosedEmbedding_fixedIncl [T1Space A]
    (hc : IsClosed (MulAction.fixedPoints H A)) : IsClosedEmbedding (fixedIncl ha H) := by
  let _ : MulAction (⊥ : Subgroup G) (MulAction.fixedPoints H A) :=
    { smul := fun _ x ↦ x
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  let i : GMap (⊥ : Subgroup G) (MulAction.fixedPoints H A) A :=
    ⟨⟨Subtype.val, continuous_subtype_val⟩, fun g x ↦ by
      obtain ⟨g, hg⟩ := g
      obtain rfl := Subgroup.mem_bot.1 hg
      exact (one_smul G (x : A)).symm⟩
  exact isClosedEmbedding_map (G := (⊥ : Subgroup G)) (fun g ↦ ha g) (b₀ := fixedBase ha H)
    (fun _ ↦ rfl) i rfl hc.isClosedEmbedding_subtypeVal isClosed_singleton

/-- **The suspension of `A^H` is the fixed set `(ΣA)^H`.** -/
theorem isWeylModel_fixedIncl [T1Space A]
    (hc : IsClosed (MulAction.fixedPoints H A)) : IsWeylModel (H := H) (fixedIncl ha H) where
  isEmbedding := (isClosedEmbedding_fixedIncl ha H hc).isEmbedding
  range_eq := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩ l
      obtain ⟨t, a, rfl⟩ := exists_q _ z
      exact congrArg (q ha t) (a.2 l)
    · intro hx
      by_cases hp : x = pt ha
      · exact ⟨pt _, hp.symm⟩
      obtain ⟨t, a, rfl⟩ := exists_q ha x
      refine ⟨q _ t ⟨a, fun l ↦ ?_⟩, rfl⟩
      have h1 : q ha t ((l : G) • a) = q ha t a := hx l
      have h2 := (Collapse.mk_eq_mk_iff fun h' ↦ hp (h1.symm.trans (Collapse.mk_of_mem h'))).1 h1
      exact congrArg Prod.snd h2
  map_smul n z := by
    obtain ⟨t, a, rfl⟩ := exists_q _ z
    rfl

end GSuspension

end TopComb

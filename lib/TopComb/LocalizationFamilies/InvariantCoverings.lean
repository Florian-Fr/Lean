module

public import TopComb.Cech.FinitisticOrbit
public import TopComb.Cohomology.BorelFinitistic

/-!
# Finite-dimensional refinements by invariant open sets

A `G`-space `X` is `G`-finitistic if every covering of `X` by open invariant sets has a
finite-dimensional refinement by open invariant sets (T. tom Dieck, *Transformation Groups*,
III.(3.15), Exercise 1, p. 196).

* `IsEquivariantlyFinitistic G X`: the definition, for an arbitrary group `G`.
* `isEquivariantlyFinitistic_iff`: it says that the orbit space `X/G` is finitistic.
* `isEquivariantlyFinitistic_of_compactSpace`, `isEquivariantlyFinitistic_of_coveringDimLE`:
  compact spaces, and paracompact Hausdorff spaces of finite covering dimension with an action of
  a finite group.
* `IsEquivariantlyFinitistic.subMulAction`: closed invariant subspaces inherit the property.
-/

@[expose] public section

noncomputable section

open Set MulAction

namespace TopComb

universe u

variable {G : Type*} {X : Type u} [Group G] [TopologicalSpace X] [MulAction G X]

omit [TopologicalSpace X] in
/-- The preimage in `X` of a set of orbits is invariant. -/
theorem smul_mem_preimage_orbitMk (W : Set (orbitRel.Quotient G X)) (g : G) {x : X}
    (hx : Quotient.mk (orbitRel G X) x ∈ W) : Quotient.mk (orbitRel G X) (g • x) ∈ W := by
  rwa [show Quotient.mk (orbitRel G X) (g • x) = Quotient.mk (orbitRel G X) x from
    Quotient.sound (mem_orbit x g)]

omit [TopologicalSpace X] in
/-- An invariant set contains every point whose orbit meets it. -/
theorem mem_of_orbitMk_mem_image {U : Set X} (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) {x : X}
    (hx : Quotient.mk (orbitRel G X) x ∈ Quotient.mk (orbitRel G X) '' U) : x ∈ U := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨g, rfl⟩ := Quotient.exact hyx.symm
  exact hU g y hy

variable (G X) in
/-- **`G`-finitistic spaces.** Every covering of `X` by open invariant sets has a refinement by
open invariant sets such that, for some `n`, every point lies in at most `n + 1` of its members. -/
def IsEquivariantlyFinitistic : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U ∧ ∀ (g : G), ∀ x ∈ U, g • x ∈ U) → ⋃₀ 𝒰 = univ →
    ∃ 𝒱 : Set (Set X), (∀ V ∈ 𝒱, IsOpen V ∧ ∀ (g : G), ∀ x ∈ V, g • x ∈ V) ∧ ⋃₀ 𝒱 = univ ∧
      (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧ ∃ n : ℕ, ∀ x, {V ∈ 𝒱 | x ∈ V}.encard ≤ n + 1

/-- The nerve of a covering has dimension at most `n` exactly when every point lies in at most
`n + 1` members. -/
theorem Cech.GCovering.dimLE_iff_encard {Y : Type u} [TopologicalSpace Y] (𝒱 : Cech.Covering Y)
    (n : ℕ) : 𝒱.DimLE n ↔ ∀ y, {V ∈ 𝒱.sets | y ∈ V}.encard ≤ n + 1 := by
  classical
  constructor
  · intro h y
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨t, ht, hcard⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have hfin : t.Finite := finite_of_encard_eq_coe (k := n + 1 + 1) (by exact_mod_cast hcard)
    lift t to Finset (Set Y) using hfin
    let e : {V // V ∈ t} → 𝒱.Vertex := fun V => ⟨V.1, (ht V.2).1, y, (ht V.2).2⟩
    have he : Function.Injective e := fun V W hVW =>
      Subtype.ext (congrArg Cech.GCovering.Vertex.val hVW)
    have hc : t.card = n + 1 + 1 := by
      rw [encard_coe_eq_coe_finsetCard] at hcard
      exact_mod_cast hcard
    obtain ⟨V₀, hV₀⟩ : t.Nonempty := Finset.card_pos.1 (by omega)
    have hs := h (Finset.univ.image e)
      ⟨⟨e ⟨V₀, hV₀⟩, Finset.mem_image_of_mem e (Finset.mem_univ _)⟩, y,
        mem_iInter₂.2 fun V hV => by
          obtain ⟨W, -, rfl⟩ := Finset.mem_image.1 hV
          exact (ht W.2).2⟩
    rw [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_coe, hc] at hs
    omega
  · rintro h s ⟨-, y, hy⟩
    have hsub : ((s.image Cech.GCovering.Vertex.val : Finset (Set Y)) : Set (Set Y)) ⊆
        {V ∈ 𝒱.sets | y ∈ V} := by
      intro V hV
      obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hV)
      exact ⟨W.mem, mem_iInter₂.1 hy W hW⟩
    have h' := (encard_le_encard hsub).trans (h y)
    rw [encard_coe_eq_coe_finsetCard,
      Finset.card_image_of_injective _ Cech.GCovering.Vertex.val_injective] at h'
    exact_mod_cast h'

section Orbits

variable [ContinuousConstSMul G X]

/-- **A `G`-space is `G`-finitistic if and only if its orbit space is finitistic**: the coverings
of `X` by open invariant sets are the preimages of the open coverings of `X/G`. -/
theorem isEquivariantlyFinitistic_iff :
    IsEquivariantlyFinitistic G X ↔ Cech.Finitistic (orbitRel.Quotient G X) := by
  have hc : Continuous (Quotient.mk (orbitRel G X)) := continuous_quotient_mk'
  have hs : Function.Surjective (Quotient.mk (orbitRel G X)) := Quotient.mk_surjective
  constructor
  · intro h 𝒲
    obtain ⟨𝒱, h𝒱, hcov, href, n, hn⟩ := h ((Quotient.mk (orbitRel G X) ⁻¹' ·) '' 𝒲.sets) (by
        rintro _ ⟨W, hW, rfl⟩
        exact ⟨(𝒲.isOpen W hW).preimage hc, fun g x hx => smul_mem_preimage_orbitMk W g hx⟩) (by
        refine eq_univ_of_forall fun x => ?_
        obtain ⟨W, hW, hx⟩ := 𝒲.exists_mem (Quotient.mk (orbitRel G X) x)
        exact ⟨_, mem_image_of_mem _ hW, hx⟩)
    let 𝒵 : Cech.Covering (orbitRel.Quotient G X) :=
      Cech.GCovering.ofSets ((Quotient.mk (orbitRel G X) '' ·) '' 𝒱) (by
        rintro _ ⟨V, hV, rfl⟩
        exact isOpenMap_quotient_mk'_mul V (h𝒱 V hV).1) (by
        refine eq_univ_of_forall fun q => ?_
        obtain ⟨x, rfl⟩ := hs q
        obtain ⟨V, hV, hx⟩ := mem_sUnion.1 (hcov ▸ mem_univ x)
        exact ⟨_, mem_image_of_mem _ hV, mem_image_of_mem _ hx⟩)
    refine ⟨𝒵, ?_, n, (Cech.GCovering.dimLE_iff_encard 𝒵 n).2 fun q => ?_⟩
    · rintro _ ⟨V, hV, rfl⟩
      obtain ⟨_, ⟨W, hW, rfl⟩, hVW⟩ := href V hV
      exact ⟨W, hW, image_subset_iff.2 hVW⟩
    · obtain ⟨x, rfl⟩ := hs q
      refine (encard_le_encard ?_).trans ((encard_image_le
        (Quotient.mk (orbitRel G X) '' ·) {V ∈ 𝒱 | x ∈ V}).trans (hn x))
      rintro _ ⟨⟨V, hV, rfl⟩, hx⟩
      exact ⟨V, ⟨hV, mem_of_orbitMk_mem_image (h𝒱 V hV).2 hx⟩, rfl⟩
  · intro h 𝒰 h𝒰 hcov
    let 𝒵 : Cech.Covering (orbitRel.Quotient G X) :=
      Cech.GCovering.ofSets ((Quotient.mk (orbitRel G X) '' ·) '' 𝒰) (by
        rintro _ ⟨V, hV, rfl⟩
        exact isOpenMap_quotient_mk'_mul V (h𝒰 V hV).1) (by
        refine eq_univ_of_forall fun q => ?_
        obtain ⟨x, rfl⟩ := hs q
        obtain ⟨V, hV, hx⟩ := mem_sUnion.1 (hcov ▸ mem_univ x)
        exact ⟨_, mem_image_of_mem _ hV, mem_image_of_mem _ hx⟩)
    obtain ⟨𝒲, href, n, hn⟩ := h 𝒵
    refine ⟨(Quotient.mk (orbitRel G X) ⁻¹' ·) '' 𝒲.sets, ?_, ?_, ?_, n, fun x => ?_⟩
    · rintro _ ⟨W, hW, rfl⟩
      exact ⟨(𝒲.isOpen W hW).preimage hc, fun g x hx => smul_mem_preimage_orbitMk W g hx⟩
    · refine eq_univ_of_forall fun x => ?_
      obtain ⟨W, hW, hx⟩ := 𝒲.exists_mem (Quotient.mk (orbitRel G X) x)
      exact ⟨_, mem_image_of_mem _ hW, hx⟩
    · rintro _ ⟨W, hW, rfl⟩
      obtain ⟨_, ⟨U, hU, rfl⟩, hWU⟩ := href W hW
      exact ⟨U, hU, fun x hx => mem_of_orbitMk_mem_image (h𝒰 U hU).2 (hWU hx)⟩
    · refine (encard_le_encard ?_).trans ((encard_image_le
        (Quotient.mk (orbitRel G X) ⁻¹' ·)
          {W ∈ 𝒲.sets | Quotient.mk (orbitRel G X) x ∈ W}).trans
            ((Cech.GCovering.dimLE_iff_encard 𝒲 n).1 hn _))
      rintro _ ⟨⟨W, hW, rfl⟩, hx⟩
      exact ⟨W, ⟨hW, hx⟩, rfl⟩

/-- Compact `G`-spaces are `G`-finitistic, for every group `G`. -/
theorem isEquivariantlyFinitistic_of_compactSpace [CompactSpace X] :
    IsEquivariantlyFinitistic G X := by
  have : CompactSpace (orbitRel.Quotient G X) := Quotient.compactSpace
  exact isEquivariantlyFinitistic_iff.2 Cech.finitistic_of_compactSpace

/-- For a finite group, a paracompact Hausdorff `G`-space of finite covering dimension is
`G`-finitistic. -/
theorem isEquivariantlyFinitistic_of_coveringDimLE [Finite G] [ParacompactSpace X] [T2Space X]
    {n : ℕ} (hdim : CoveringDimLE X n) : IsEquivariantlyFinitistic G X :=
  isEquivariantlyFinitistic_iff.2
    (Cech.finitistic_orbitRel_quotient (Cech.finitistic_of_coveringDimLE hdim))

/-- A closed invariant subspace of a `G`-finitistic space is `G`-finitistic. -/
theorem IsEquivariantlyFinitistic.subMulAction (hX : IsEquivariantlyFinitistic G X)
    {B : SubMulAction G X} (hB : IsClosed (B : Set X)) : IsEquivariantlyFinitistic G B := by
  intro 𝒰 h𝒰 hcov
  -- the invariant open sets of `X` whose trace on `B` lies in a member of `𝒰`
  obtain ⟨𝒱, h𝒱, hcov𝒱, href, n, hn⟩ := hX
    {W | (IsOpen W ∧ ∀ (g : G), ∀ x ∈ W, g • x ∈ W) ∧
      (W ∩ B = ∅ ∨ ∃ U ∈ 𝒰, ∀ b : B, (b : X) ∈ W → b ∈ U)} (fun W hW => hW.1) (by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ B
    · obtain ⟨U, hU, hxU⟩ := mem_sUnion.1 (hcov ▸ mem_univ (⟨x, hx⟩ : B))
      obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 (h𝒰 U hU).1
      refine ⟨⋃ g : G, (g • ·) ⁻¹' O, ⟨⟨isOpen_iUnion fun g =>
        hO.preimage (continuous_const_smul g), fun g y hy => ?_⟩, Or.inr ⟨_, hU, fun b hb => ?_⟩⟩,
        mem_iUnion.2 ⟨1, by simpa using hxU⟩⟩
      · obtain ⟨g', hg'⟩ := mem_iUnion.1 hy
        exact mem_iUnion.2 ⟨g' * g⁻¹, by simpa [mul_smul] using hg'⟩
      · obtain ⟨g, hg⟩ := mem_iUnion.1 hb
        have h := (h𝒰 _ hU).2 g⁻¹ (g • b) hg
        rwa [inv_smul_smul] at h
    · refine ⟨(B : Set X)ᶜ, ⟨⟨hB.isOpen_compl, fun g y hy hgy => hy ?_⟩,
        Or.inl (compl_inter_self _)⟩, hx⟩
      simpa using B.smul_mem g⁻¹ hgy)
  refine ⟨((↑) ⁻¹' · : Set X → Set B) '' {V ∈ 𝒱 | (V ∩ B).Nonempty}, ?_, ?_, ?_, n, fun b => ?_⟩
  · rintro _ ⟨V, ⟨hV, -⟩, rfl⟩
    exact ⟨(h𝒱 V hV).1.preimage continuous_subtype_val, fun g b hb => (h𝒱 V hV).2 g b hb⟩
  · refine eq_univ_of_forall fun b => ?_
    obtain ⟨V, hV, hb⟩ := mem_sUnion.1 (hcov𝒱 ▸ mem_univ (b : X))
    exact ⟨_, mem_image_of_mem _ ⟨hV, b, hb, b.2⟩, hb⟩
  · rintro _ ⟨V, ⟨hV, hne⟩, rfl⟩
    obtain ⟨W, ⟨-, hW | ⟨U, hU, hWU⟩⟩, hVW⟩ := href V hV
    · exact absurd (hne.mono (inter_subset_inter_left _ hVW)) (not_nonempty_iff_eq_empty.2 hW)
    · exact ⟨U, hU, fun b hb => hWU b (hVW hb)⟩
  · refine (encard_le_encard ?_).trans ((encard_image_le
      ((↑) ⁻¹' · : Set X → Set B) {V ∈ 𝒱 | (b : X) ∈ V}).trans (hn b))
    rintro _ ⟨⟨V, ⟨hV, -⟩, rfl⟩, hb⟩
    exact ⟨V, ⟨hV, hb⟩, rfl⟩

end Orbits

/-- **Localization on `G`-finitistic spaces.** For a finite group and a closed taut invariant
subspace `A` of a `G`-finitistic paracompact Hausdorff space `X`, with the isotropy groups of
`X ∖ A` in `𝔉(S)`, the inclusion `A → X` is an isomorphism in Borel cohomology after localization
at `S`. -/
theorem borelLocalization_of_isEquivariantlyFinitistic {G X : Type} [Group G] [Finite G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [T2Space X]
    [ParacompactSpace X] {k : Type} [CommRing k] {S : Set (BorelClass G k)}
    (hX : IsEquivariantlyFinitistic G X) (hS : IsMultiplicative S) (M : ModuleCat.{0} k)
    {A : SubMulAction G X} (hA : IsClosed (A : Set X)) (htaut : IsBorelTaut M A)
    (hout : ∀ x : X, x ∉ A → stabilizer G x ∈ borelFamily k S) :
    IsBorelLocalIso M S (Volovikov.subMulActionIncl A) := by
  apply borelLocalization_of_openCover M htaut
  intro V hAV hV
  obtain ⟨U, B, ho, hc, hUB, hcov, hBA⟩ := OrbitCover.separate hA hV hAV
  have : ParacompactSpace B := hc.isClosedEmbedding_subtypeVal.paracompactSpace
  have hf : IsFiniteSType k S B := by
    apply OrbitCover.finiteType_of_orbits
      (isEquivariantlyFinitistic_iff.1 (hX.subMulAction hc))
    intro x
    rw [SubMulAction.stabilizer_of_subMul]
    exact hout x (hBA x.property)
  obtain ⟨s, hs, hz⟩ := exists_mem_vanishesOn hS hf
  exact ⟨U, ho, hcov, s, hs, hz.of_equivariantMap (subMulActionInclOfLE hUB)⟩

end TopComb

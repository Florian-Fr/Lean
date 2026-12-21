module

public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Maps.Proper.UniversallyClosed
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.LocalAtTarget
public import TopComb.TransformationGroups.OrbitSpace
public import TopComb.TransformationGroups.Homogeneous
public import TopComb.TransformationGroups.Extension
public import TopComb.TransformationGroups.FixedPointSets
public import TopComb.TransformationGroups.ProperActions
public import TopComb.TransformationGroups.MappingSpaces
public import TopComb.TransformationGroups.InvariantPartitions

/-!
# Chapter I, Section 3: elementary properties

Statements of Section 3 of Chapter I of T. tom Dieck, *Transformation Groups* (pp. 22–29): the
point-set topology of `G`-spaces, proper maps and proper actions. A `G`-space is a topological
space `X` with a continuous action of a topological group `G`
(`[IsTopologicalGroup G] [ContinuousSMul G X]`); compactness does not include the Hausdorff
property (p. 22), and Hausdorff hypotheses are stated where the book states them. For `A ⊆ G` and
`B ⊆ X`, `A B` is the pointwise product `A • B`. The orbit space `X/G` is
`MulAction.orbitRel.Quotient G X` with the quotient topology and the orbit map
`p : X → X/G` is `Quotient.mk (MulAction.orbitRel G X)`. The fixed set `X^H` of a subgroup `H` is
`MulAction.fixedPoints H X`.

A proper action (p. 27) is one for which `θ : G × X → X × X`, `(g, x) ↦ (x, g x)`, is proper;
Mathlib's class `ProperSMul G X` asks this of `(g, x) ↦ (g x, x)`, and
`properSMul_iff_isProperMap_theta` shows that the two agree. Statements about proper actions use
`ProperSMul`.
-/

@[expose] public section

open Set Topology Pointwise MulAction

universe u v

namespace TomDieck

section Actions

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

/-- **Proposition I.(3.1)** (p. 22). For a `G`-space `X`: (i) `A B` is open for `A ⊆ G` and open
`B ⊆ X`; (ii) `A B` is compact for compact `A` and `B`; (iii) `A B` is closed for compact `A` and
closed `B`; (iv) the orbit map `X → X/G` is open; (v) for compact `G` and Hausdorff `X`, `X/G` is
Hausdorff. -/
theorem proposition_I_3_1 [IsTopologicalGroup G] [ContinuousSMul G X] :
    (∀ (A : Set G) (B : Set X), IsOpen B → IsOpen (A • B)) ∧
    (∀ (A : Set G) (B : Set X), IsCompact A → IsCompact B → IsCompact (A • B)) ∧
    (∀ (A : Set G) (B : Set X), IsCompact A → IsClosed B → IsClosed (A • B)) ∧
    IsOpenMap (Quotient.mk (orbitRel G X)) ∧
    (CompactSpace G → T2Space X → T2Space (orbitRel.Quotient G X)) :=
  ⟨fun _ _ hB => hB.smul_left, fun _ _ hA hB => hA.smul_set hB,
    fun _ _ hA hB => hB.smul_left_of_isCompact hA, isOpenQuotientMap_quotientMk.isOpenMap,
    fun _ _ => TopComb.t2Space_orbitRel_quotient⟩

/-- **Proposition I.(3.4)** (p. 23). For a normal subgroup `H` of `G`, the action
`(g H)(H x) = H (g x)` of `G ⧸ H` on the orbit space `H \ X` is continuous. -/
theorem proposition_I_3_4 [IsTopologicalGroup G] [ContinuousSMul G X] (H : Subgroup G)
    [H.Normal] :
    letI := TopComb.normalQuotientMulAction X H
    ContinuousSMul (G ⧸ H) (orbitRel.Quotient H X) ∧
      ∀ (g : G) (x : X), (g : G ⧸ H) • Quotient.mk (orbitRel H X) x =
        Quotient.mk (orbitRel H X) (g • x) :=
  ⟨TopComb.continuousSMul_normalQuotient X H, fun g x => TopComb.normalQuotient_smul_mk X H g x⟩

/-- **Proposition I.(3.5)** (p. 23). The isotropy groups of a Hausdorff `G`-space are closed. -/
theorem proposition_I_3_5 [ContinuousSMul G X] [T2Space X] (x : X) :
    IsClosed (stabilizer G x : Set G) := by
  have : (stabilizer G x : Set G) = (fun g : G => g • x) ⁻¹' {x} := rfl
  rw [this]
  exact isClosed_singleton.preimage (continuous_id.smul continuous_const)

/-- **Proposition I.(3.6)** (p. 24). For a compact group `G` and a `G`-space `X` with `G`, `X`
Hausdorff: (i) the orbit map `p : X → X/G` is closed; (ii) `p` is proper; (iii) `X` is compact if
and only if `X/G` is compact; (iv) `X` is locally compact if and only if `X/G` is. -/
theorem proposition_I_3_6 [IsTopologicalGroup G] [ContinuousSMul G X] [CompactSpace G]
    [T2Space G] [T2Space X] :
    IsClosedMap (Quotient.mk (orbitRel G X)) ∧ IsProperMap (Quotient.mk (orbitRel G X)) ∧
      (CompactSpace X ↔ CompactSpace (orbitRel.Quotient G X)) ∧
      (LocallyCompactSpace X ↔ LocallyCompactSpace (orbitRel.Quotient G X)) :=
  ⟨TopComb.isClosedMap_orbitRel_mk, TopComb.isProperMap_orbitRel_mk,
    TopComb.compactSpace_iff_orbitRel_quotient, TopComb.locallyCompactSpace_iff_orbitRel_quotient⟩

/-- **Proposition I.(3.9)** (p. 25). The fixed set `X^H` of a Hausdorff `G`-space is closed. -/
theorem proposition_I_3_9 [ContinuousSMul G X] [T2Space X] (H : Subgroup G) :
    IsClosed (fixedPoints H X) := by
  have : fixedPoints H X = ⋂ h : H, {x : X | (h : G) • x = x} := by
    ext x
    simp [mem_fixedPoints, Subgroup.smul_def]
  rw [this]
  exact isClosed_iInter fun h => isClosed_eq (continuous_const_smul (h : G)) continuous_id

/-- **Proposition I.(3.10)** (p. 25). For a Hausdorff `G`-space, `X^H ∩ X^K = X^{⟨H, K⟩}`, where
`⟨H, K⟩` is the closed subgroup generated by `H` and `K`. -/
theorem proposition_I_3_10 [IsTopologicalGroup G] [ContinuousSMul G X] [T2Space X]
    (H K : Subgroup G) :
    fixedPoints H X ∩ fixedPoints K X = fixedPoints (H ⊔ K).topologicalClosure X :=
  TopComb.fixedPoints_inter_fixedPoints H K

/-- **Proposition I.(3.11)** (p. 26). Let a compact Hausdorff group `G` act on a normal space
`X`, let `A ⊆ X` be closed and invariant, and let `f : A → V` be a `G`-map into a representation
space `V`. Then `f` has an equivariant extension `F : X → V`. The representation is given in a
basis, as a continuous homomorphism `ρ : G → GL(n, ℝ)` acting on `ℝⁿ`. -/
theorem proposition_I_3_11 [IsTopologicalGroup G] [ContinuousSMul G X] [CompactSpace G]
    [T2Space G] [NormalSpace X] {n : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℝ)
    (hρ : Continuous ρ) (A : Set X) (hA : IsClosed A) (hAG : ∀ g : G, ∀ a ∈ A, g • a ∈ A)
    (f : C(A, Fin n → ℝ))
    (hf : ∀ (g : G) (a : A),
      f ⟨g • (a : X), hAG g a a.2⟩ = (ρ g : Matrix (Fin n) (Fin n) ℝ).mulVec (f a)) :
    ∃ F : C(X, Fin n → ℝ),
      (∀ (g : G) (x : X), F (g • x) = (ρ g : Matrix (Fin n) (Fin n) ℝ).mulVec (F x)) ∧
        ∀ a : A, F a = f a :=
  TopComb.exists_equivariant_extension_of_compactSpace ρ hρ hA hAG f hf

/-- **Proposition I.(3.8)** (p. 25). For a subgroup `H` of `G` there is a canonical
homeomorphism `X^H ≅ C_G(G/H, X)` onto the space of `G`-maps `G/H → X` with the compact-open
topology: `f ↦ f(eH)`, with inverse `x ↦ (g H ↦ g x)`. (The book assumes `G` compact and `H`
closed.) -/
theorem proposition_I_3_8 [IsTopologicalGroup G] [ContinuousSMul G X] (H : Subgroup G) :
    ∃ e : EquivariantMap G (G ⧸ H) X ≃ₜ {x : X // ∀ h ∈ H, h • x = x},
      (∀ f, (e f : X) = f ((1 : G) : G ⧸ H)) ∧
        ∀ (x : {x : X // ∀ h ∈ H, h • x = x}) (g : G), e.symm x (g : G ⧸ H) = g • (x : X) :=
  ⟨TopComb.fixedPointHomeomorph H, fun _ => rfl, fun _ _ => rfl⟩

/-- **Proposition I.(3.12)** (p. 26). Let a compact group `G` act on a paracompact Hausdorff
space `X`. Every open cover of `X` by invariant sets has a numeration by invariant functions: a
locally finite partition of unity subordinate to it whose members are `G`-invariant. -/
theorem proposition_I_3_12 [IsTopologicalGroup G] [ContinuousSMul G X] [CompactSpace G]
    [T2Space X] [ParacompactSpace X] {ι : Type*} (U : ι → Set X) (hUo : ∀ i, IsOpen (U i))
    (hUi : ∀ i (g : G) x, x ∈ U i → g • x ∈ U i) (hU : ⋃ i, U i = univ) :
    ∃ ψ : PartitionOfUnity ι X, ψ.IsSubordinate U ∧ ∀ i (g : G) x, ψ i (g • x) = ψ i x :=
  TopComb.exists_invariant_partitionOfUnity_isSubordinate U hUo hUi hU

end Actions

/-- **Lemma I.(3.2)** (p. 23). For a continuous open surjection `f : X → Y`, the space `Y` is
Hausdorff if and only if `{(x₁, x₂) | f x₁ = f x₂}` is closed in `X × X`. -/
theorem lemma_I_3_2 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) (hs : Function.Surjective f) (ho : IsOpenMap f) :
    T2Space Y ↔ IsClosed {p : X × X | f p.1 = f p.2} :=
  t2Space_iff_of_isOpenQuotientMap ⟨hs, hf, ho⟩

/-- **Proposition I.(3.3)** (p. 23). The homogeneous space `G ⧸ H` is Hausdorff if and only if
`H` is closed. -/
theorem proposition_I_3_3 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) : T2Space (G ⧸ H) ↔ IsClosed (H : Set G) := by
  refine ⟨fun _ => QuotientGroup.t1Space_iff.1 inferInstance, fun h => ?_⟩
  have : IsClosed (H : Set G) := h
  infer_instance

/-- **Proposition I.(3.7)** (p. 24). Let `G` be compact Hausdorff and `H` a closed subgroup. Then
`g H g⁻¹ = H` if and only if `g H g⁻¹ ⊆ H`; hence every `G`-map `G/H → G/H` is a homeomorphism. -/
theorem proposition_I_3_7 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    (∀ g : G, (∀ h, h ∈ H ↔ g * h * g⁻¹ ∈ H) ↔ ∀ h ∈ H, g * h * g⁻¹ ∈ H) ∧
      ∀ f : EquivariantMap G (G ⧸ H) (G ⧸ H), IsHomeomorph f := by
  refine ⟨fun g => ?_, fun f => ?_⟩
  · rw [← Subgroup.mem_normalizer_iff, TopComb.mem_normalizer_iff_forall_conj_mem hH]
  · obtain ⟨-, -, -, e, he⟩ := TopComb.exists_mem_normalizer_of_equivariantMap hH f
    rw [← he]
    exact e.toHomeomorph.isHomeomorph

/-! ### Proper maps -/

section ProperMaps

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **Display I.(3.13)** (p. 27). A continuous map `f` is proper if and only if
`f × id_Z : X × Z → Y × Z` is closed for every space `Z`. -/
theorem display_I_3_13 {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} : IsProperMap f ↔ Continuous f ∧ ∀ (Z : Type u) [TopologicalSpace Z],
      IsClosedMap (Prod.map f id : X × Z → Y × Z) :=
  isProperMap_iff_universally_closed

/-- **Display I.(3.14)** (p. 27). A map is proper if and only if it is continuous and closed with
compact fibres. For Hausdorff `X`, `Y` with `Y` locally compact, `f` is proper if and only if it
is continuous and preimages of compact sets are compact, and then `X` is locally compact. -/
theorem display_I_3_14 {f : X → Y} :
    (IsProperMap f ↔ Continuous f ∧ IsClosedMap f ∧ ∀ y, IsCompact (f ⁻¹' {y})) ∧
      (T2Space X → T2Space Y → LocallyCompactSpace Y →
        ((IsProperMap f ↔ Continuous f ∧ ∀ ⦃K⦄, IsCompact K → IsCompact (f ⁻¹' K)) ∧
          (IsProperMap f → LocallyCompactSpace X))) := by
  refine ⟨isProperMap_iff_isClosedMap_and_compact_fibers, fun _ _ _ =>
    ⟨isProperMap_iff_isCompact_preimage, fun hf => ?_⟩⟩
  have : WeaklyLocallyCompactSpace X := ⟨fun x => by
    obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds (f x)
    exact ⟨f ⁻¹' K, hf.isCompact_preimage hK, hf.continuous.continuousAt hKx⟩⟩
  infer_instance

/-- **Display I.(3.15)** (p. 27). For a continuous injective map `f`: `f` is proper if and only if
it is closed, if and only if it is a homeomorphism onto a closed subspace. -/
theorem display_I_3_15 {f : X → Y} (hf : Continuous f) (hinj : Function.Injective f) :
    (IsProperMap f ↔ IsClosedMap f) ∧ (IsClosedMap f ↔ IsClosedEmbedding f) :=
  ⟨isProperMap_iff_isClosedMap_of_inj hf hinj,
    ⟨fun h => .of_continuous_injective_isClosedMap hf hinj h, fun h => h.isClosedMap⟩⟩

/-- **Display I.(3.16)** (p. 27). For continuous `f : X → Y` and `g : Y → Z`: (i) if `f` and `g`
are proper, so is `g ∘ f`; (ii) if `g ∘ f` is proper and `f` surjective, then `g` is proper;
(iii) if `g ∘ f` is proper and `g` injective, then `f` is proper. -/
theorem display_I_3_16 {f : X → Y} {g : Y → Z} (hf : Continuous f) (hg : Continuous g) :
    (IsProperMap f → IsProperMap g → IsProperMap (g ∘ f)) ∧
      (IsProperMap (g ∘ f) → Function.Surjective f → IsProperMap g) ∧
      (IsProperMap (g ∘ f) → Function.Injective g → IsProperMap f) :=
  ⟨fun hf' hg' => hg'.comp hf', fun h hs => isProperMap_of_comp_of_surj hf hg h hs,
    fun h hi => isProperMap_of_comp_of_inj hf hg h hi⟩

/-- **Display I.(3.17)** (p. 27). For a proper map `f : X → Y` and `B ⊆ Y`, the induced map
`f⁻¹(B) → B` is proper. -/
theorem display_I_3_17 {f : X → Y} (hf : IsProperMap f) (B : Set Y) :
    IsProperMap (B.restrictPreimage f) :=
  hf.restrictPreimage B

end ProperMaps

/-! ### Proper actions -/

section ProperActions

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

/-- The definition of a proper action (p. 27): `G` acts properly when
`θ : G × X → X × X`, `(g, x) ↦ (x, g x)`, is proper. This is Mathlib's `ProperSMul G X`. -/
theorem properSMul_iff_isProperMap_theta :
    ProperSMul G X ↔ IsProperMap fun p : G × X => (p.2, p.1 • p.2) :=
  TopComb.properSMul_iff_isProperMap_actionGraphMap

/-- **Proposition I.(3.18)** (p. 27). For a proper action: (i) `X/G` is Hausdorff; (ii) if `G` is
Hausdorff, then `X` is Hausdorff. -/
theorem proposition_I_3_18 [ProperSMul G X] :
    T2Space (orbitRel.Quotient G X) ∧ (T2Space G → T2Space X) :=
  ⟨t2Space_quotient_mulAction_of_properSMul, fun _ => t2Space_of_properSMul_of_t1Group (G := G)⟩

/-- **Proposition I.(3.19)** (p. 28). Let `G` act properly on `X` and `x ∈ X`. (i) The map
`ω : G → X`, `g ↦ g x`, is proper. (ii) The isotropy group `G_x` is compact. (iii) The map
`G/G_x → X` induced by `ω` is a homeomorphism onto the orbit `G x` (a closed embedding with image
`G x`). (iv) The orbit `G x` is closed. -/
theorem proposition_I_3_19 [ProperSMul G X] (x : X) :
    IsProperMap (fun g : G => g • x) ∧ IsCompact (stabilizer G x : Set G) ∧
      (IsClosedEmbedding (ofQuotientStabilizer G x) ∧
        range (ofQuotientStabilizer G x) = orbit G x) ∧
      IsClosed (orbit G x) :=
  ⟨TopComb.ProperSMul.isProperMap_smul_const x, TopComb.ProperSMul.isCompact_stabilizer x,
    ⟨TopComb.ProperSMul.isClosedEmbedding_ofQuotientStabilizer x,
      TopComb.range_ofQuotientStabilizer x⟩,
    TopComb.ProperSMul.isClosed_orbit x⟩

/-- **Proposition I.(3.20)** (p. 28). Let `G` act freely on `X`. Then `G` acts properly if and
only if the image `C` of `θ`, `(g, x) ↦ (x, g x)`, is closed in `X × X` and the map
`φ : C → G`, `(x, g x) ↦ g`, is continuous. -/
theorem proposition_I_3_20 [IsTopologicalGroup G] [ContinuousSMul G X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    ProperSMul G X ↔ IsClosed (range (TopComb.actionGraphMap G X)) ∧
      Continuous fun c : range (TopComb.actionGraphMap G X) =>
        ((Equiv.ofInjective _ (TopComb.actionGraphMap_injective hfree)).symm c).1 :=
  TopComb.properSMul_iff_isClosed_range_and_continuous hfree

/-- **Proposition I.(3.21)** (p. 28). Let a locally compact Hausdorff group `G` act on a Hausdorff
space `X`. Then `G` acts properly if and only if every pair of points `x, y` has neighbourhoods
`V_x`, `V_y` such that `{g | g V_x ∩ V_y ≠ ∅}` is relatively compact in `G`. -/
theorem proposition_I_3_21 [IsTopologicalGroup G] [ContinuousSMul G X] [LocallyCompactSpace G]
    [T2Space G] [T2Space X] :
    ProperSMul G X ↔ ∀ x y : X, ∃ V ∈ 𝓝 x, ∃ W ∈ 𝓝 y,
      IsCompact (closure {g : G | (g • V ∩ W).Nonempty}) :=
  TopComb.properSMul_iff_forall_nhds_isCompact_closure

/-- **Corollary I.(3.22)** (p. 29). A discrete group `G` acts properly on the Hausdorff space `X`
if and only if every pair of points `x, y` has neighbourhoods `V_x`, `V_y` such that
`{g | g V_x ∩ V_y ≠ ∅}` is finite. -/
theorem corollary_I_3_22 [DiscreteTopology G] [ContinuousSMul G X] [T2Space X] :
    ProperSMul G X ↔ ∀ x y : X, ∃ V ∈ 𝓝 x, ∃ W ∈ 𝓝 y,
      {g : G | (g • V ∩ W).Nonempty}.Finite :=
  TopComb.properSMul_iff_forall_nhds_finite

/-- **Proposition I.(3.23)** (p. 29). Let the discrete group `G` act properly on the Hausdorff
space `X`. Then the isotropy group `G_x` is finite, and (i) there is an open neighbourhood `U` of
`x` which is a `G_x`-subspace with `U ∩ g U = ∅` for `g ∉ G_x`; (ii) such a `U` can be chosen so
that the canonical map `U/G_x → X/G` is a homeomorphism onto an open set. -/
theorem proposition_I_3_23 [DiscreteTopology G] [ProperSMul G X] [T2Space X] (x : X) :
    (stabilizer G x : Set G).Finite ∧
      ∃ U : SubMulAction (stabilizer G x) X, IsOpen (U : Set X) ∧ x ∈ U ∧
        (∀ g ∉ stabilizer G x, Disjoint (U : Set X) (g • (U : Set X))) ∧
        IsOpenEmbedding (TopComb.subOrbitMap U) :=
  ⟨TopComb.ProperSMul.finite_stabilizer x,
    TopComb.ProperSMul.exists_isOpenEmbedding_subOrbitMap x⟩

/-- **Corollary I.(3.24)** (p. 29). Let the discrete group `G` act freely and properly on the
Hausdorff space `X`. Then the orbit map `X → X/G` is a covering, a locally trivial map with typical
fibre `G`. -/
theorem corollary_I_3_24 [DiscreteTopology G] [ProperSMul G X] [T2Space X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    IsCoveringMap (Quotient.mk (orbitRel G X)) ∧
      IsQuotientCoveringMap (Quotient.mk (orbitRel G X)) G :=
  ⟨TopComb.ProperSMul.isCoveringMap_quotientMk hfree,
    TopComb.ProperSMul.isQuotientCoveringMap_quotientMk hfree⟩

end ProperActions

end TomDieck

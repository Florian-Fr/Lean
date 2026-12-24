module

public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.IsotropyLifting
public import TopComb.Dimension.OrbitSpace
public import TopComb.TransformationGroups.FixedStratumCohomology
public import TopComb.TransformationGroups.LashofComplex
import TopComb.EquivariantRetracts.StrataExtension.ClosedFamilies

/-!
# Homotopy extension and lifting relative to families of orbit types

Let `G` and `Γ` be compact Lie groups and let `G` act through a homomorphism `φ : G → Γ` on a
finite dimensional `Γ`-complex `X`. Let `D` be the set of points of `X` with orbit type in a set `Φ`
which contains with the type of `H` the types of all larger groups. For the pair `(X, D)` of
`G`-spaces the homotopy extension and lifting property (T. tom Dieck, *Transformation Groups*,
II (2.5)) is reduced to disk lifting in the dimensions of the strata
(`TopComb.GCWComplex.hasExtensionLifting_types`).

The dimension of the orbit space of a stratum is estimated by the dimension of the fixed set
(`TopComb.hasCoveringDimLE_image_pointsOfType`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace

local notation "I" => unitInterval

namespace TopComb

universe u v

/-! ### Dimension of orbit spaces of strata -/

section Dimension

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hG

/-- If all points of a compact metrizable `G`-space `P` in a set `T` have a normal isotropy group
`K`, the dimension of `T/G` is at most the dimension of `P`. -/
theorem hasCoveringDimLE_image_of_normal {P : Type*} [TopologicalSpace P] [MetrizableSpace P]
    [MulAction G P] [ContinuousSMul G P] {T : Set P} {K : Subgroup G} (hK : K.Normal)
    (hT : ∀ x ∈ T, stabilizer G x = K) {a : ℕ} (ha : HasCoveringDimLE P a) :
    HasCoveringDimLE (Quotient.mk (orbitRel G P) '' T : Set (orbitRel.Quotient G P)) a := by
  have := hG.isTopologicalGroup
  let S : SubMulAction G P := ⟨{x | stabilizer G x = K}, fun g x (hx : _ = K) => by
    change stabilizer G (g • x) = K
    rw [stabilizer_smul_eq_stabilizer_map_conj, hx]
    exact map_conj_eq_of_mem_normalizer (by rw [Subgroup.normalizer_eq_top]; trivial)⟩
  have : MetrizableSpace S := IsEmbedding.subtypeVal.metrizableSpace
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := S)
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := P)
  have h1 := hasCoveringDimLE_orbitRel_quotient_of_forall_orbitTypeOf_eq hG (X := S) (H := K)
    (fun x => congrArg OrbitType.mk ((SubMulAction.stabilizer_of_subMul x).trans x.2))
    (IsEmbedding.subtypeVal.hasCoveringDimLE ha)
  have h2 : (Quotient.mk (orbitRel G P) '' T : Set (orbitRel.Quotient G P)) ⊆
      range (orbitSpaceMap ((↑) : S → P) fun g s => SubMulAction.val_smul g s) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Quotient.mk _ ⟨x, hT x hx⟩, rfl⟩
  exact (IsEmbedding.inclusion h2).hasCoveringDimLE
    ((isEmbedding_orbitSpaceMap_subtype S).toHomeomorph.symm.isEmbedding.hasCoveringDimLE h1)

/-- **Orbits of type `G/K` and orbits of `NK`.** Let `K` be a closed subgroup and `P` a compact
metrizable `G`-space. The set of orbits of type `G/K` in `P/G` has at most the dimension of the set
of the `NK`-orbits of the points with isotropy group `K`. -/
theorem hasCoveringDimLE_image_of_fixedSubMulAction {P : Type*} [TopologicalSpace P]
    [CompactSpace P] [MetrizableSpace P] [MulAction G P] [ContinuousSMul G P] {K : Subgroup G}
    (hK : IsClosed (K : Set G)) {T : Set P} (hT : T ⊆ TopComb.pointsOfType G K) {a : ℕ}
    (h1 : HasCoveringDimLE (Quotient.mk (orbitRel (Subgroup.normalizer (K : Set G))
      (fixedSubMulAction K P)) '' {y | stabilizer G (y : P) = K} : Set (orbitRel.Quotient
        (Subgroup.normalizer (K : Set G)) (fixedSubMulAction K P))) a) :
    HasCoveringDimLE (Quotient.mk (orbitRel G P) '' T : Set (orbitRel.Quotient G P)) a := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := P)
  let N := Subgroup.normalizer (K : Set G)
  have hN : IsClosed (N : Set G) := Subgroup.isClosed_normalizer hK
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  have hNL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG N hN
  let F := fixedSubMulAction K P
  have hFe : (F : Set P) = fixedPoints K P := by
    ext x
    exact ⟨fun h k => h k k.2, fun h k hk => h ⟨k, hk⟩⟩
  have hFc : IsClosed (F : Set P) := hFe ▸ isClosed_fixedPoints_of_subgroup K
  have : CompactSpace F := isCompact_iff_compactSpace.mp hFc.isCompact
  have : MetrizableSpace F := IsEmbedding.subtypeVal.metrizableSpace
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := N) (X := F)
  let T' : Set F := {y | stabilizer G (y : P) = K}
  let j : orbitRel.Quotient N F → orbitRel.Quotient G P :=
    Quotient.lift (fun y => Quotient.mk _ (y : P)) (by
      rintro _ y ⟨n, rfl⟩
      exact Quotient.sound ⟨n, rfl⟩)
  have hj : Continuous j := (continuous_quotient_mk'.comp continuous_subtype_val).quotient_lift _
  have hT' : Quotient.mk (orbitRel N F) '' T' = j ⁻¹' (Quotient.mk _ '' pointsOfType G K) := by
    ext z
    induction z using Quotient.inductionOn with | h y =>
    constructor
    · rintro ⟨y', hy', h⟩
      rw [← h]
      exact ⟨y', congrArg OrbitType.mk hy', rfl⟩
    · rintro ⟨x, hx, h⟩
      refine ⟨y, stabilizer_eq_of_mem_fixedPoints hK (hFe.le y.2) ?_, rfl⟩
      obtain ⟨g, hg⟩ : ∃ g : G, g • (y : P) = x := Quotient.exact h
      rw [← hg] at hx
      simpa using smul_mem_pointsOfType g⁻¹ hx
  let j' := (Quotient.mk (orbitRel G P) '' pointsOfType G K).restrictPreimage j
  have hj' : IsClosedMap j' := hj.isClosedMap.restrictPreimage _
  have hinj : Function.Injective j' := by
    rintro ⟨z, hz⟩ ⟨z', hz'⟩ h
    rw [← hT'] at hz hz'
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨y', hy', rfl⟩ := hz'
    obtain ⟨g, hg⟩ : ∃ g : G, g • (y' : P) = y := Quotient.exact (congrArg Subtype.val h)
    refine Subtype.ext (Quotient.sound ⟨⟨g, mem_normalizer_of_smul_eq hK hy' hy hg⟩, ?_⟩)
    exact Subtype.ext hg
  have hsurj : Function.Surjective j' := by
    rintro ⟨_, x, hx, rfl⟩
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp hx
    have hgx : stabilizer G (g • x) = K := (stabilizer_smul_eq_stabilizer_map_conj g x).trans hg
    let y : F := ⟨g • x, fun k hk => by rwa [← hgx] at hk⟩
    have hz : Quotient.mk _ y ∈ j ⁻¹' (Quotient.mk (orbitRel G P) '' pointsOfType G K) :=
      hT' ▸ ⟨y, hgx, rfl⟩
    exact ⟨⟨_, hz⟩, Subtype.ext (Quotient.sound ⟨g, rfl⟩)⟩
  have he : IsHomeomorph j' := isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨hj.restrictPreimage, hj', hinj, hsurj⟩
  change HasCoveringDimLE (Quotient.mk (orbitRel N F) '' T' : Set (orbitRel.Quotient N F)) a at h1
  rw [hT'] at h1
  exact (IsEmbedding.inclusion (image_mono hT)).hasCoveringDimLE
    (he.homeomorph.symm.isEmbedding.hasCoveringDimLE h1)

omit hG [CompactSpace G] [TopologicalSpace G] in
/-- The isotropy group in `NK` of a point of `P^K` with the isotropy group `K`. -/
theorem stabilizer_fixedSubMulAction {P : Type*} [MulAction G P] {K : Subgroup G}
    (y : fixedSubMulAction K P) (hy : stabilizer G (y : P) = K) :
    stabilizer (Subgroup.normalizer (K : Set G)) y =
      K.subgroupOf (Subgroup.normalizer (K : Set G)) := by
  ext n
  exact Subtype.ext_iff.trans (iff_of_eq (congrArg ((n : G) ∈ ·) hy))

/-- **The dimension of the orbit space of a stratum.** Let `K` be a closed subgroup and `P` a
compact metrizable `G`-space. The set of orbits of type `G/K` in `P/G` has at most the dimension of
`P^K`. -/
theorem hasCoveringDimLE_image_pointsOfType {P : Type*} [TopologicalSpace P] [CompactSpace P]
    [MetrizableSpace P] [MulAction G P] [ContinuousSMul G P] {K : Subgroup G}
    (hK : IsClosed (K : Set G)) {T : Set P} (hT : T ⊆ TopComb.pointsOfType G K) {a : ℕ}
    (ha : HasCoveringDimLE (fixedPoints K P) a) :
    HasCoveringDimLE (Quotient.mk (orbitRel G P) '' T : Set (orbitRel.Quotient G P)) a := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hN : IsClosed (Subgroup.normalizer (K : Set G) : Set G) := Subgroup.isClosed_normalizer hK
  have : CompactSpace (Subgroup.normalizer (K : Set G)) :=
    isCompact_iff_compactSpace.mp hN.isCompact
  have : MetrizableSpace (fixedSubMulAction K P) := IsEmbedding.subtypeVal.metrizableSpace
  have hFe : (fixedSubMulAction K P : Set P) = fixedPoints K P := by
    ext x
    exact ⟨fun h k => h k k.2, fun h k hk => h ⟨k, hk⟩⟩
  exact hasCoveringDimLE_image_of_fixedSubMulAction hG hK hT (hasCoveringDimLE_image_of_normal
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hN) inferInstance
    stabilizer_fixedSubMulAction ((Homeomorph.setCongr hFe).isEmbedding.hasCoveringDimLE ha))

end Dimension

/-! ### Orbit types and fixed sets -/

section Types

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type*} [MulAction G X]

/-- For a point `x` of `X^K` the isotropy group is larger than `K` if and only if the type of `x` is
larger than the type of `K`. -/
theorem mk_lt_orbitTypeOf_iff {K : Subgroup G} (hK : IsClosed (K : Set G)) {x : X}
    (hx : K ≤ stabilizer G x) : OrbitType.mk K < orbitTypeOf G x ↔ stabilizer G x ≠ K := by
  have hle : OrbitType.mk K ≤ orbitTypeOf G x := orbitType_mk_le_mk_iff.mpr ⟨1, by
    rintro _ ⟨k, hk, rfl⟩
    simpa using hx hk⟩
  constructor
  · rintro h rfl
    exact lt_irrefl _ h
  · intro h
    refine lt_of_le_not_ge hle fun he => h ?_
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (orbitType_mk_eq_of_le_of_le hK hle he).symm
    exact eq_of_le_of_map_conj_eq hK hx ha

/-- The points of a Hausdorff `G`-space with orbit type in a set `Φ`, which contains with the type
of `H` the types of all larger groups, form a closed set if there are finitely many orbit types. -/
theorem isClosed_setOf_orbitTypeOf_mem [TopologicalSpace X] [T2Space X] [ContinuousSMul G X]
    (hX : (range (orbitTypeOf G : X → OrbitType G)).Finite) {Φ : Set (OrbitType G)}
    (hΦ : IsUpperSet Φ) : IsClosed {x : X | orbitTypeOf G x ∈ Φ} := by
  have h : {x : X | orbitTypeOf G x ∈ Φ} =
      ⋃ τ ∈ Φ ∩ range (orbitTypeOf G : X → OrbitType G), {x | τ ≤ orbitTypeOf G x} := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun hx => ⟨_, ⟨hx, x, rfl⟩, le_refl (orbitTypeOf G x)⟩,
      fun ⟨τ, hτ, hx⟩ => hΦ hx hτ.1⟩
  rw [h]
  refine (hX.subset inter_subset_right).isClosed_biUnion ?_
  rintro _ ⟨-, y, rfl⟩
  exact isClosed_pointsOfTypeLE (G := G) (H := stabilizer G y)

end Types

/-! ### The orbits -/

section Orbits

variable {G Γ : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group Γ]
  [TopologicalSpace Γ] [CompactSpace Γ] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) {φ : G →* Γ} (hφ : Continuous φ)
  {Λ : Subgroup Γ}

omit [TopologicalSpace G] [CompactSpace G] [TopologicalSpace Γ] [CompactSpace Γ] in
/-- The isotropy groups of `G` on the orbit `Γ/Λ`. -/
theorem OrbitRes.stabilizer_eq (m : OrbitRes φ Λ) :
    stabilizer G m = (stabilizer Γ (show Γ ⧸ Λ from m)).comap φ := rfl

include hΓ hφ in
omit [CompactSpace G] in
/-- The orbit `Γ/Λ` is a `G`-ENR. -/
theorem OrbitRes.isGENR (hΛ : IsClosed (Λ : Set Γ)) : IsGENR G (OrbitRes φ Λ) := by
  have := hΓ.isTopologicalGroup
  have := hΓ.t2Space
  have : IsClosed (Λ : Set Γ) := hΛ
  let : MulAction G (Γ ⧸ Λ) := inferInstanceAs (MulAction G (OrbitRes φ Λ))
  exact IsGENR.of_monoidHom (X := Γ ⧸ Λ) φ hφ (fun _ _ => rfl) (isGENR_of_isPretransitive hΓ)

omit [CompactSpace G] in
/-- The empty subspace is a `G`-ENR. -/
theorem isGENR_bot {X : Type*} [TopologicalSpace X] [MulAction G X] :
    IsGENR G (⊥ : SubMulAction G X) := .inl ⟨fun x => x.2⟩

include hG in
/-- The points of a `G`-ENR with orbit type in an upper set form a `G`-ENR. -/
theorem IsGENR.exists_typesIn {X : Type*} [TopologicalSpace X] [MulAction G X]
    (hX : IsGENR G X) {Φ : Set (OrbitType G)} (hΦ : IsUpperSet Φ) :
    ∃ A : SubMulAction G X, (∀ x, x ∈ A ↔ orbitTypeOf G x ∈ Φ) ∧ IsClosed (A : Set X) ∧
      IsGENR G A := by
  obtain ⟨h1, h2⟩ := hX.withTypesIn hG (A := ⊥) isClosed_empty isGENR_bot hΦ
  exact ⟨_, fun x => or_iff_right (id : x ∈ (⊥ : SubMulAction G X) → False), h1, h2⟩

omit [CompactSpace Γ] in
/-- The subspaces of `Γ/Λ` defined by isotropy groups are `G`-ENRs if they are defined by the
same points as a `G`-ENR. -/
theorem IsGENR.orbitSub {L : Type} [Group L] [TopologicalSpace L] {ψ : L →* Γ}
    {𝒞 : Set (Subgroup Γ)} (h𝒞 : ∀ l : L, ∀ S ∈ 𝒞, S.map (MulAut.conj (ψ l)).toMonoidHom ∈ 𝒞)
    {E : Type*} [TopologicalSpace E] [MulAction L E] (hE : IsGENR L E) {i : E → OrbitRes ψ Λ}
    (hi : IsEmbedding i) (hiL : ∀ (l : L) e, i (l • e) = l • i e)
    (hr : ∀ m, m ∈ range i ↔ stabilizer Γ (show Γ ⧸ Λ from m) ∈ 𝒞) :
    IsGENR L (orbitSub ψ 𝒞 h𝒞 Λ) := by
  let e := hi.toHomeomorph.trans (Homeomorph.setCongr (t := (TopComb.orbitSub ψ 𝒞 h𝒞 Λ : Set _))
    (by ext m; exact hr m))
  exact hE.of_homeomorph e fun l x => Subtype.ext (hiL l x)

end Orbits

/-! ### The pair given by a family of orbit types -/

section Families

variable {G Γ X : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group Γ]
  [TopologicalSpace Γ] [CompactSpace Γ] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) {φ : G →* Γ} (hφ : Continuous φ)
  [TopologicalSpace X] [MulAction Γ X] [ContinuousSMul Γ X] [MulAction G X]
  (hφX : ∀ (g : G) (x : X), g • x = φ g • x)
  (K : GCWComplex.{0, 0} Γ (univ : Set X)) {N : ℕ} (hN : K.skeletonLT N = univ)
  {Y Z : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [TopologicalSpace Z]
  [MulAction G Z] [ContinuousSMul G Z]

include hφ hφX in
omit [CompactSpace G] [CompactSpace Γ] in
/-- An action through a continuous homomorphism is continuous. -/
theorem continuousSMul_of_hom : ContinuousSMul G X :=
  ⟨by
    refine Continuous.congr (f := fun p : G × X => φ p.1 • p.2) ?_ fun p => (hφX _ _).symm
    exact (hφ.comp continuous_fst).smul continuous_snd⟩

include hφX in
omit [TopologicalSpace G] [CompactSpace G] [TopologicalSpace Γ] [CompactSpace Γ]
  [TopologicalSpace X] [ContinuousSMul Γ X] in
/-- The isotropy groups for an action through a homomorphism. -/
theorem stabilizer_eq_comap (x : X) : stabilizer G x = (stabilizer Γ x).comap φ := by
  ext g
  change g • x = x ↔ φ g • x = x
  rw [hφX]

omit [TopologicalSpace G] [CompactSpace G] [TopologicalSpace Γ] [CompactSpace Γ] in
/-- Preimages of conjugate subgroups are conjugate. -/
theorem comap_map_conj (g : G) (S : Subgroup Γ) :
    (S.map (MulAut.conj (φ g)).toMonoidHom).comap φ =
      (S.comap φ).map (MulAut.conj g).toMonoidHom := by
  ext h
  rw [Subgroup.mem_comap, Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, Subgroup.mem_comap]
  simp

include hG hΓ hφ hφX hN in
/-- **Homotopy extension and lifting relative to a family of orbit types**, in terms of orbit
spaces. Let `G` act through `φ` on the finite dimensional `Γ`-complex `X` with finitely many
`G`-orbit types, and let `D` be the set of points with orbit type in the upper set `Φ`. For the
isotropy groups `H` of the points of the orbits `M = Γ/Λ` with type not in `Φ`, and for the cells
`Γ/Λ × Dⁿ`, let `dim M_(H)/G ≤ a`, such that `f^H` has the disk lifting property in dimensions at
most `a + n`. Then `(X, D)` has the homotopy extension and lifting property for `f`. -/
theorem GCWComplex.hasExtensionLifting_types_of_orbits
    (hX : (range (orbitTypeOf G : X → OrbitType G)).Finite) {Φ : Set (OrbitType G)}
    (hΦ : IsUpperSet Φ) (f : C(Y, Z)) (hfG : ∀ (g : G) y, f (g • y) = g • f y)
    (hf : ∀ n (j : K.cell n) (m : OrbitRes φ (K.isotropy n j)), orbitTypeOf G m ∉ Φ →
      ∃ a, HasCoveringDimLE (Quotient.mk (orbitRel G (OrbitRes φ (K.isotropy n j))) ''
        TopComb.pointsOfType G (stabilizer G m) : Set (orbitRel.Quotient G _)) a ∧
        ∀ q ≤ a + n, HasDiskLifting (fixedSetMap f hfG (stabilizer G m)) q) :
    HasExtensionLifting G (univ : Set X) {x : X | orbitTypeOf G x ∈ Φ} f := by
  have := hG.isTopologicalGroup
  have := hΓ.isTopologicalGroup
  have := hΓ.t2Space
  have := continuousSMul_of_hom hφ hφX
  have := Lashof.t2_of_complex K
  have hty (x : X) : orbitTypeOf G x = OrbitType.mk ((stabilizer Γ x).comap φ) :=
    congrArg OrbitType.mk (stabilizer_eq_comap hφX x)
  have hDeq : {x : X | orbitTypeOf G x ∈ Φ} =
      {x : X | stabilizer Γ x ∈ {S : Subgroup Γ | OrbitType.mk (S.comap φ) ∈ Φ}} := by
    ext x
    exact iff_of_eq (congrArg (· ∈ Φ) (hty x))
  have hconj (g : G) (S : Subgroup Γ) :
      OrbitType.mk ((S.map (MulAut.conj (φ g)).toMonoidHom).comap φ) =
        OrbitType.mk (S.comap φ) := by
    rw [comap_map_conj]
    exact (orbitType_mk_eq_mk_iff.mpr ⟨g, rfl⟩).symm
  have key := K.hasExtensionLifting_of_isotropy (φ := φ) hG hφX (𝒞 := univ)
    (𝒟 := {S | OrbitType.mk (S.comap φ) ∈ Φ}) (subset_univ _) (fun _ _ _ => mem_univ _)
    (fun g S hS => by rwa [mem_ofPred_eq, hconj]) isClosed_univ
    (hDeq ▸ isClosed_setOf_orbitTypeOf_mem hX hΦ) (N := N)
    (by rw [hN]; exact subset_univ _) f hfG fun n j => ?_
  · rw [hDeq]
    exact key
  have hΛ := (K.cells n).isClosed_isotropy j
  have : CompactSpace (OrbitRes φ (K.isotropy n j)) := inferInstance
  have hM := OrbitRes.isGENR (φ := φ) hΓ hφ hΛ
  have := hM.isENR.metrizableSpace
  have := hM.continuousSMul
  obtain ⟨A, hA, hAc, hAG⟩ := hM.exists_typesIn hG hΦ
  have hP := hM.orbitSub (𝒞 := univ) (i := id) (fun _ _ _ => mem_univ _) .id (fun _ _ => rfl)
    fun m => ⟨fun _ => mem_univ _, fun _ => ⟨m, rfl⟩⟩
  refine ⟨hP, hAG.orbitSub (i := Subtype.val) _ .subtypeVal (fun _ _ => rfl) fun m => ?_,
    fun y hy => ?_⟩
  · rw [Subtype.range_coe]
    exact hA m
  · have hyΦ : orbitTypeOf G y.1 ∉ Φ := hy
    obtain ⟨a, h1, h2⟩ := hf n j y.1 hyΦ
    have hst : stabilizer G y = stabilizer G y.1 := SubMulAction.stabilizer_of_subMul y
    rw [hst]
    refine ⟨a, ?_, h2⟩
    let P := orbitSub φ univ (fun _ _ _ => mem_univ _) (K.isotropy n j)
    let i := orbitSpaceMap ((↑) : P → OrbitRes φ (K.isotropy n j)) fun g s =>
      SubMulAction.val_smul g s
    have hi : IsEmbedding i := isEmbedding_orbitSpaceMap_subtype P
    have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G)
      (X := OrbitRes φ (K.isotropy n j))
    refine ((hi.comp IsEmbedding.subtypeVal).codRestrict (Quotient.mk (orbitRel G _) ''
      TopComb.pointsOfType G (stabilizer G y.1)) ?_).hasCoveringDimLE h1
    rintro ⟨_, p, hp, rfl⟩
    have h3 : orbitTypeOf G p = OrbitType.mk (stabilizer G y.1) := hp.1
    exact ⟨p, (congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul p).symm).trans h3, rfl⟩

include hG hΓ hφ hφX hN in
/-- **Homotopy extension and lifting relative to a family of orbit types.** Let `G` act through `φ`
on the finite dimensional `Γ`-complex `X` with finitely many `G`-orbit types, and let `D` be the
set of points with orbit type in the upper set `Φ`. For the isotropy groups `H` of the points of
the orbits `Γ/Λ` with type not in `Φ`, and for the cells `Γ/Λ × Dⁿ`, let `dim (Γ/Λ)^H ≤ a`, such
that `f^H` has the disk lifting property in dimensions at most `a + n`. Then `(X, D)` has the
homotopy extension and lifting property for `f`. -/
theorem GCWComplex.hasExtensionLifting_types
    (hX : (range (orbitTypeOf G : X → OrbitType G)).Finite) {Φ : Set (OrbitType G)}
    (hΦ : IsUpperSet Φ) (f : C(Y, Z)) (hfG : ∀ (g : G) y, f (g • y) = g • f y)
    (hf : ∀ n (j : K.cell n) (m : OrbitRes φ (K.isotropy n j)), orbitTypeOf G m ∉ Φ →
      ∃ a, HasCoveringDimLE (fixedPoints (stabilizer G m) (OrbitRes φ (K.isotropy n j))) a ∧
        ∀ q ≤ a + n, HasDiskLifting (fixedSetMap f hfG (stabilizer G m)) q) :
    HasExtensionLifting G (univ : Set X) {x : X | orbitTypeOf G x ∈ Φ} f := by
  have := hG.isTopologicalGroup
  have := hΓ.isTopologicalGroup
  refine K.hasExtensionLifting_types_of_orbits hG hΓ hφ hφX hN hX hΦ f hfG fun n j m hm => ?_
  obtain ⟨a, h1, h2⟩ := hf n j m hm
  have hΛ := (K.cells n).isClosed_isotropy j
  have hM := OrbitRes.isGENR (φ := φ) hΓ hφ hΛ
  have := hM.isENR.metrizableSpace
  have := hM.continuousSMul
  exact ⟨a, hasCoveringDimLE_image_pointsOfType hG (isClosed_stabilizer_of_continuousSMul _)
    subset_rfl h1, h2⟩

end Families

end TopComb

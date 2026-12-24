module

public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.FixedSetLifting
public import TopComb.EquivariantHomotopy.HomotopyRepLie.FixedSetDimensions
public import TopComb.EquivariantHomotopy.SuspensionLie.PointedClasses
public import TopComb.GCW.HopfTheorem.WeylPair

/-!
# Homotopy extension and lifting for fixed sets

Let `G` and `Γ` be compact Lie groups, let `G` act through a homomorphism `φ : G → Γ` on a finite
dimensional `Γ`-complex `X`, and let `H` be a closed subgroup of `G`. The following pairs of spaces
with an action of the normalizer `NH` are considered.

* `TopComb.GCWComplex.hasExtensionLifting_fixedAbove`: the pair `(X^H, X^{>H})` has the homotopy
  extension property;
* `TopComb.GCWComplex.hasExtensionLifting_singular`: let `WH` be finite and let `D` be the set of
  points of `X^H` which are fixed by an element of `NH` outside `H`. The pair `(X^{>H}, D)` has the
  homotopy extension and lifting property (T. tom Dieck, *Transformation Groups*, II (2.5)) for the
  maps with disk lifting in the dimensions of the fixed sets `(Γ/Λ)^L × Dⁿ`, `L > H`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace

namespace TopComb

/-! ### Fixed sets with the action of the normalizer -/

section Normalizer

variable {G Γ X : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group Γ]
  [TopologicalSpace Γ] [CompactSpace Γ] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) {φ : G →* Γ} (hφ : Continuous φ)
  [TopologicalSpace X] [MulAction Γ X] [ContinuousSMul Γ X] [MulAction G X]
  (hφX : ∀ (g : G) (x : X), g • x = φ g • x)
  (K : GCWComplex.{0, 0} Γ (univ : Set X)) {N : ℕ} (hN : K.skeletonLT N = univ)
  {H : Subgroup G} (hH : IsClosed (H : Set G))
  {Y Z : Type} [TopologicalSpace Y] [MulAction (Subgroup.normalizer (H : Set G)) Y]
  [ContinuousSMul (Subgroup.normalizer (H : Set G)) Y] [TopologicalSpace Z]
  [MulAction (Subgroup.normalizer (H : Set G)) Z]
  [ContinuousSMul (Subgroup.normalizer (H : Set G)) Z]

variable (H X) in
/-- The points of `X^H` which are fixed by an element of `NH` outside `H`. -/
def singularFixed : Set X :=
  {x | x ∈ fixedPoints H X ∧ ¬ stabilizer G x ⊓ Subgroup.normalizer (H : Set G) ≤ H}

omit [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X] in
/-- The singular part of `X^H` is contained in `X^{>H}`. -/
theorem singularFixed_subset : singularFixed X H ⊆ fixedAbove H X :=
  fun _ hx => ⟨hx.1, fun h => hx.2 (h.le.trans' inf_le_left)⟩

/-- The set of subgroups of `Γ` which defines `X^H`. -/
def fixingSubgroups (φ : G →* Γ) (H : Subgroup G) : Set (Subgroup Γ) := {S | H ≤ S.comap φ}

/-- The set of subgroups of `Γ` which defines `X^{>H}`. -/
def aboveClass (φ : G →* Γ) (H : Subgroup G) : Set (Subgroup Γ) :=
  {S | H ≤ S.comap φ ∧ S.comap φ ≠ H}

/-- The set of subgroups of `Γ` which defines the singular part of `X^H`. -/
def singularClass (φ : G →* Γ) (H : Subgroup G) : Set (Subgroup Γ) :=
  {S | H ≤ S.comap φ ∧ ¬ S.comap φ ⊓ Subgroup.normalizer (H : Set G) ≤ H}

section Conjugation

omit [TopologicalSpace G] [CompactSpace G] [TopologicalSpace Γ] [CompactSpace Γ]
  [TopologicalSpace X] [ContinuousSMul Γ X]

/-- The class of `X^H` is invariant under conjugation with elements of `NH`. -/
theorem fixingSubgroups_conj (n : Subgroup.normalizer (H : Set G)) :
    ∀ S ∈ fixingSubgroups φ H, S.map (MulAut.conj
      (φ.comp (Subgroup.subtype _) n)).toMonoidHom ∈ fixingSubgroups φ H := by
  intro S hS
  change H ≤ (S.map (MulAut.conj (φ n)).toMonoidHom).comap φ
  rw [comap_map_conj]
  exact (map_conj_eq_of_mem_normalizer n.2).ge.trans (Subgroup.map_mono hS)

/-- The class of `X^{>H}` is invariant under conjugation with elements of `NH`. -/
theorem aboveClass_conj (n : Subgroup.normalizer (H : Set G)) :
    ∀ S ∈ aboveClass φ H, S.map (MulAut.conj
      (φ.comp (Subgroup.subtype _) n)).toMonoidHom ∈ aboveClass φ H := by
  intro S hS
  refine ⟨fixingSubgroups_conj n S hS.1, fun h => hS.2 ?_⟩
  change (S.map (MulAut.conj (φ n)).toMonoidHom).comap φ = H at h
  rw [comap_map_conj] at h
  exact Subgroup.map_injective (MulAut.conj (n : G)).injective
    (h.trans (map_conj_eq_of_mem_normalizer n.2).symm)

/-- The class of the singular part is invariant under conjugation with elements of `NH`. -/
theorem singularClass_conj (n : Subgroup.normalizer (H : Set G)) :
    ∀ S ∈ singularClass φ H, S.map (MulAut.conj
      (φ.comp (Subgroup.subtype _) n)).toMonoidHom ∈ singularClass φ H := by
  intro S hS
  refine ⟨fixingSubgroups_conj n S hS.1, fun h => hS.2 ?_⟩
  change (S.map (MulAut.conj (φ n)).toMonoidHom).comap φ ⊓ _ ≤ H at h
  rw [comap_map_conj] at h
  refine (Subgroup.map_le_map_iff_of_injective
    (f := (MulAut.conj (n : G)).toMonoidHom) (MulAut.conj (n : G)).injective).mp ?_
  rw [map_conj_eq_of_mem_normalizer n.2]
  refine le_trans (le_inf (Subgroup.map_mono inf_le_left) ?_) h
  exact (Subgroup.map_mono inf_le_right).trans_eq (map_conj_eq_of_mem_normalizer
    (Subgroup.le_normalizer n.2))

include hφX in
/-- The class `fixingSubgroups` defines the set `X^H`. -/
theorem mem_fixedPoints_iff_class (x : X) :
    x ∈ fixedPoints H X ↔ stabilizer Γ x ∈ fixingSubgroups φ H := by
  change _ ↔ H ≤ _
  rw [← stabilizer_eq_comap hφX]
  exact ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k.2⟩

include hφX in
/-- The class `aboveClass` defines the set `X^{>H}`. -/
theorem mem_fixedAbove_iff_class (x : X) :
    x ∈ fixedAbove H X ↔ stabilizer Γ x ∈ aboveClass φ H := by
  change x ∈ fixedPoints H X ∧ stabilizer G x ≠ H ↔ _
  rw [mem_fixedPoints_iff_class hφX, stabilizer_eq_comap hφX]
  rfl

include hφX in
/-- The class `singularClass` defines the singular part of `X^H`. -/
theorem mem_singularFixed_iff_class (x : X) :
    x ∈ singularFixed X H ↔ stabilizer Γ x ∈ singularClass φ H := by
  change x ∈ fixedPoints H X ∧ ¬ stabilizer G x ⊓ _ ≤ H ↔ _
  rw [mem_fixedPoints_iff_class hφX, stabilizer_eq_comap hφX]
  rfl

end Conjugation

section Closed

variable [IsTopologicalGroup G]

omit [TopologicalSpace X] in
include hH in
/-- The set `X^{>H}` consists of the points of `X^H` with orbit type larger than the type of
`H`. -/
theorem mem_fixedAbove_iff_lt {x : X} (hx : x ∈ fixedPoints H X) :
    x ∈ fixedAbove H X ↔ OrbitType.mk H < orbitTypeOf G x :=
  (and_iff_right hx).trans (mk_lt_orbitTypeOf_iff hH fun k hk => hx ⟨k, hk⟩).symm

omit [TopologicalSpace X] in
include hH in
/-- The singular part of `X^H` consists of the points with `NH`-orbit type larger than the type
of `H`. -/
theorem mem_singularFixed_iff_lt {x : X} (hx : x ∈ fixedPoints H X) :
    x ∈ singularFixed X H ↔ OrbitType.mk (H.subgroupOf (Subgroup.normalizer (H : Set G))) <
      orbitTypeOf (Subgroup.normalizer (H : Set G)) x := by
  have hN := Subgroup.isClosed_normalizer hH
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.mp hN.isCompact
  have hle : H.subgroupOf (Subgroup.normalizer (H : Set G)) ≤
      stabilizer (Subgroup.normalizer (H : Set G)) x := fun n hn => hx ⟨n, hn⟩
  rw [mk_lt_orbitTypeOf_iff (hH.preimage continuous_subtype_val) hle]
  refine (and_iff_right hx).trans (not_congr ⟨fun h => le_antisymm (fun n hn => h ⟨hn, n.2⟩) hle,
    fun h g hg => ?_⟩)
  have : (⟨g, hg.2⟩ : Subgroup.normalizer (H : Set G)) ∈ stabilizer _ x := hg.1
  rw [h] at this
  exact this

end Closed

section Orbit

variable {Λ : Subgroup Γ}

include hΓ hφ in
omit [CompactSpace G] in
/-- The fixed set `(Γ/Λ)^H` is an `NH`-ENR. -/
theorem isGENR_fixingSubgroups (hΛ : IsClosed (Λ : Set Γ)) :
    IsGENR (Subgroup.normalizer (H : Set G)) (orbitSub (φ.comp (Subgroup.subtype _))
      (fixingSubgroups φ H) fixingSubgroups_conj Λ) := by
  refine ((OrbitRes.isGENR hΓ hφ hΛ).fixedPoints H).orbitSub
    (i := fun x => (x.1 : OrbitRes φ Λ)) _ .subtypeVal (fun _ _ => rfl) fun m => ?_
  constructor
  · rintro ⟨x, rfl⟩
    exact fun h hh => x.2 h hh
  · exact fun hm => ⟨⟨m, fun h hh => hm hh⟩, rfl⟩

include hG hΓ hφ hH

/-- The set `(Γ/Λ)^{>H}` is an `NH`-ENR. -/
theorem isGENR_aboveClass (hΛ : IsClosed (Λ : Set Γ)) :
    IsGENR (Subgroup.normalizer (H : Set G)) (orbitSub (φ.comp (Subgroup.subtype _))
      (aboveClass φ H) aboveClass_conj Λ) := by
  have := hG.isTopologicalGroup
  have := hΓ.isTopologicalGroup
  obtain ⟨A, hA, -, hAG⟩ := (OrbitRes.isGENR hΓ hφ hΛ).exists_typesIn hG
    (Φ := {τ | OrbitType.mk H < τ}) fun _ _ h h' => lt_of_lt_of_le h' h
  have hm (m : OrbitRes φ Λ) (hm : H ≤ stabilizer G m) :
      m ∈ A ↔ stabilizer G m ≠ H := (hA m).trans (mk_lt_orbitTypeOf_iff hH hm)
  have hi : IsEmbedding fun x : fixedSubMulAction H A => x.1.1 :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  refine (hAG.fixedPoints H).orbitSub (i := fun x => (x.1.1 : OrbitRes φ Λ)) _ hi
    (fun _ _ => rfl) fun m => ?_
  constructor
  · rintro ⟨x, rfl⟩
    have h : H ≤ stabilizer G x.1.1 := fun h hh => congrArg Subtype.val (x.2 h hh)
    exact ⟨h, (hm _ h).mp x.1.2⟩
  · exact fun h => ⟨⟨⟨m, (hm _ h.1).mpr h.2⟩, fun h' hh => Subtype.ext (h.1 hh)⟩, rfl⟩

/-- The singular part of `(Γ/Λ)^H` is an `NH`-ENR. -/
theorem isGENR_singularClass (hΛ : IsClosed (Λ : Set Γ)) :
    IsGENR (Subgroup.normalizer (H : Set G)) (orbitSub (φ.comp (Subgroup.subtype _))
      (singularClass φ H) singularClass_conj Λ) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hNc := Subgroup.isClosed_normalizer hH
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.mp hNc.isCompact
  have hNL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc
  have hM := OrbitRes.isGENR hΓ hφ hΛ
  have := hM.isENR.metrizableSpace
  have := hM.continuousSMul
  have hFc : IsClosed (fixedSubMulAction H (OrbitRes φ Λ) : Set (OrbitRes φ Λ)) := by
    convert isClosed_fixedPoints_of_subgroup (X := OrbitRes φ Λ) H using 1
    ext x
    exact ⟨fun h k => h k k.2, fun h k hk => h ⟨k, hk⟩⟩
  have : CompactSpace (fixedSubMulAction H (OrbitRes φ Λ)) :=
    isCompact_iff_compactSpace.mp hFc.isCompact
  obtain ⟨A, hA, -, hAG⟩ := (hM.fixedPoints H).exists_typesIn hNL
    (Φ := {τ | OrbitType.mk (H.subgroupOf (Subgroup.normalizer (H : Set G))) < τ})
    fun _ _ h h' => lt_of_lt_of_le h' h
  have hm (m : fixedSubMulAction H (OrbitRes φ Λ)) :
      m ∈ A ↔ m.1 ∈ singularFixed (OrbitRes φ Λ) H := by
    rw [hA, mem_singularFixed_iff_lt hH fun k => m.2 k k.2, mem_ofPred_eq, orbitTypeOf,
      SubMulAction.stabilizer_of_subMul]
    rfl
  have hi : IsEmbedding fun x : A => x.1.1 :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  refine hAG.orbitSub (i := fun x => (x.1.1 : OrbitRes φ Λ)) _ hi (fun _ _ => rfl) fun m => ?_
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun h hh => x.1.2 h hh, ((hm x.1).mp x.2).2⟩
  · exact fun h => ⟨⟨⟨m, fun h' hh => h.1 hh⟩, (hm _).mpr ⟨fun k => h.1 k.2, h.2⟩⟩, rfl⟩

end Orbit

section Pairs

include hG hΓ hφ hφX hN hH

include K in
omit hN in
/-- The set `X^{>H}` is closed. -/
theorem isClosed_fixedAbove_of_hom : IsClosed (fixedAbove H X) := by
  have := hG.isTopologicalGroup
  have := hΓ.isTopologicalGroup
  have := continuousSMul_of_hom hφ hφX
  have := Lashof.t2_of_complex K
  have := Lashof.paracompact_of_complex K
  convert (isClosed_fixedPoints_of_subgroup (X := X) H).inter
    (isClosed_pointsOfTypeLT (X := X) (H := H) hG) using 1
  ext x
  exact ⟨fun h => ⟨h.1, (mem_fixedAbove_iff_lt hH h.1).mp h⟩,
    fun h => (mem_fixedAbove_iff_lt hH h.1).mpr h.2⟩

include K in
omit hN in
/-- The singular part of `X^H` is closed. -/
theorem isClosed_singularFixed_of_hom : IsClosed (singularFixed X H) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := hΓ.isTopologicalGroup
  have := continuousSMul_of_hom hφ hφX
  have := Lashof.t2_of_complex K
  have := Lashof.paracompact_of_complex K
  have hNc := Subgroup.isClosed_normalizer hH
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.mp hNc.isCompact
  convert (isClosed_fixedPoints_of_subgroup (X := X) H).inter
    (isClosed_pointsOfTypeLT (X := X) (H := H.subgroupOf (Subgroup.normalizer (H : Set G)))
      (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc)) using 1
  ext x
  exact ⟨fun h => ⟨h.1, (mem_singularFixed_iff_lt hH h.1).mp h⟩,
    fun h => (mem_singularFixed_iff_lt hH h.1).mpr h.2⟩

/-- **Homotopy extension for `(X^H, X^{>H})`** as a pair of `NH`-spaces. -/
theorem GCWComplex.hasExtensionLifting_fixedAbove :
    HasExtensionLifting (Subgroup.normalizer (H : Set G)) (fixedPoints H X) (fixedAbove H X)
      (ContinuousMap.id Y) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := hΓ.isTopologicalGroup
  have := hΓ.t2Space
  have := continuousSMul_of_hom hφ hφX
  have := Lashof.t2_of_complex K
  have hNc := Subgroup.isClosed_normalizer hH
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.mp hNc.isCompact
  have hNL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc
  have h1 : fixedPoints H X = {x | stabilizer Γ x ∈ fixingSubgroups φ H} :=
    ext fun x => mem_fixedPoints_iff_class hφX x
  have h2 : fixedAbove H X = {x | stabilizer Γ x ∈ aboveClass φ H} :=
    ext fun x => mem_fixedAbove_iff_class hφX x
  have hc1 := isClosed_fixedPoints_of_subgroup (X := X) H
  have hc2 := isClosed_fixedAbove_of_hom hG hΓ hφ hφX K hH
  rw [h1] at hc1 ⊢
  rw [h2] at hc2 ⊢
  refine K.hasExtensionLifting_of_isotropy (φ := φ.comp (Subgroup.subtype _)) hNL
    (fun n x => hφX n x) (fun _ (hS : _ ∈ aboveClass φ H) => hS.1) fixingSubgroups_conj
    aboveClass_conj hc1 hc2 (N := N)
    (by rw [hN]; exact subset_univ _) _ (fun _ _ => rfl) fun n j => ?_
  have hΛ := (K.cells n).isClosed_isotropy j
  have hP := isGENR_fixingSubgroups (H := H) hΓ hφ hΛ
  refine ⟨hP, isGENR_aboveClass hG hΓ hφ hH hΛ, fun y _ => ?_⟩
  have := hP.isENR.metrizableSpace
  have := hP.continuousSMul
  have := (OrbitRes.isGENR hΓ hφ hΛ).continuousSMul
  have := (OrbitRes.isGENR hΓ hφ hΛ).isENR.metrizableSpace
  have : CompactSpace (orbitSub (φ.comp (Subgroup.subtype (Subgroup.normalizer (H : Set G))))
      (fixingSubgroups φ H) fixingSubgroups_conj (K.isotropy n j)) := by
    have he : {x : OrbitRes φ (K.isotropy n j) | H ≤ stabilizer G x} =
        fixedPoints H (OrbitRes φ (K.isotropy n j)) :=
      ext fun x => ⟨fun h k => h k.2, fun h k hk => h ⟨k, hk⟩⟩
    have hcl : IsClosed {x : OrbitRes φ (K.isotropy n j) | H ≤ stabilizer G x} :=
      he ▸ isClosed_fixedPoints_of_subgroup H
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  obtain ⟨a, ha⟩ := hP.isENR.exists_hasCoveringDimLE
  exact ⟨a, hasCoveringDimLE_image_pointsOfType hNL (isClosed_stabilizer_of_continuousSMul _)
    sdiff_subset (IsEmbedding.subtypeVal.hasCoveringDimLE ha), fun q _ =>
      hasDiskLifting_fixedSetMap_id _ q⟩

/-- **Homotopy extension and lifting for `(X^{>H}, D)`** as a pair of `NH`-spaces, where `D` is the
singular part of `X^H`. The group `WH` is finite. For the cells `Γ/Λ × Dⁿ` and the groups `L > H`
with `(Γ/Λ)^L ≠ ∅` let `dim (Γ/Λ)^L ≤ a`, such that `f^H` has the disk lifting property in
dimensions at most `a + n`. -/
theorem GCWComplex.hasExtensionLifting_singular (hW : Finite (NormalizerQuotient H)) (f : C(Y, Z))
    (hfG : ∀ (g : Subgroup.normalizer (H : Set G)) y, f (g • y) = g • f y)
    (hf : ∀ n (j : K.cell n) (L : Subgroup G), IsClosed (L : Set G) → H < L →
      (fixedPoints L (OrbitRes φ (K.isotropy n j))).Nonempty →
      ∃ a, HasCoveringDimLE (fixedPoints L (OrbitRes φ (K.isotropy n j))) a ∧
        ∀ q ≤ a + n, HasDiskLifting (fixedSetMap f hfG (H.subgroupOf _)) q) :
    HasExtensionLifting (Subgroup.normalizer (H : Set G)) (fixedAbove H X) (singularFixed X H)
      f := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := hΓ.isTopologicalGroup
  have := hΓ.t2Space
  have := continuousSMul_of_hom hφ hφX
  have := Lashof.t2_of_complex K
  have hNc := Subgroup.isClosed_normalizer hH
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.mp hNc.isCompact
  have hNL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc
  have h1 : fixedAbove H X = {x | stabilizer Γ x ∈ aboveClass φ H} :=
    ext fun x => mem_fixedAbove_iff_class hφX x
  have h2 : singularFixed X H = {x | stabilizer Γ x ∈ singularClass φ H} :=
    ext fun x => mem_singularFixed_iff_class hφX x
  have hc1 := isClosed_fixedAbove_of_hom hG hΓ hφ hφX K hH
  have hc2 := isClosed_singularFixed_of_hom hG hΓ hφ hφX K hH
  have h12 : singularClass φ H ⊆ aboveClass φ H :=
    fun S hS => ⟨hS.1, fun h => hS.2 (inf_le_left.trans h.le)⟩
  rw [h1] at hc1 ⊢
  rw [h2] at hc2 ⊢
  refine K.hasExtensionLifting_of_isotropy (φ := φ.comp (Subgroup.subtype _)) hNL
    (fun n x => hφX n x) h12 aboveClass_conj singularClass_conj hc1 hc2 (N := N)
    (by rw [hN]; exact subset_univ _) _ hfG fun n j => ?_
  have hΛ := (K.cells n).isClosed_isotropy j
  have hM := OrbitRes.isGENR hΓ hφ hΛ
  have hP := isGENR_aboveClass hG hΓ hφ hH hΛ
  refine ⟨hP, isGENR_singularClass hG hΓ hφ hH hΛ, fun y hy => ?_⟩
  have := hP.isENR.metrizableSpace
  have := hP.continuousSMul
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  let M := OrbitRes φ (K.isotropy n j)
  -- the isotropy groups outside the singular part
  have hst (z : orbitSub (φ.comp (Subgroup.subtype (Subgroup.normalizer (H : Set G))))
      (aboveClass φ H) aboveClass_conj (K.isotropy n j)) (hz : z.1 ∉ orbitSub (φ.comp
        (Subgroup.subtype (Subgroup.normalizer (H : Set G)))) (singularClass φ H)
          singularClass_conj (K.isotropy n j)) :
      stabilizer (Subgroup.normalizer (H : Set G)) z = H.subgroupOf _ := by
    ext g
    have h3 : stabilizer G (show M from z.1) ⊓ Subgroup.normalizer (H : Set G) ≤ H :=
      not_not.mp fun h => hz ⟨z.2.1, h⟩
    constructor
    · exact fun hg => h3 ⟨congrArg Subtype.val hg, g.2⟩
    · exact fun hg => Subtype.ext (z.2.1 hg)
  -- the finitely many isotropy groups above `H`
  have hfin := finite_stabilizers_ge (Y := M) hG (hM.finite_range_orbitTypeOf hG) hH hW
  let S : Set (Subgroup G) := {L | H ≤ L ∧ ∃ m : M, stabilizer G m = L} \ {H}
  have hS : S.Finite := hfin.subset sdiff_subset
  have hS' (L : S) := hf n j L.1 (by
    obtain ⟨m, hm⟩ := L.2.1.2
    exact hm ▸ isClosed_stabilizer_of_continuousSMul m)
    (lt_of_le_of_ne L.2.1.1 fun h => L.2.2 h.symm) (by
      obtain ⟨m, hm⟩ := L.2.1.2
      exact ⟨m, fun l => hm.ge l.2⟩)
  choose a ha1 ha2 using hS'
  have : Finite S := hS
  have hyS (z : orbitSub (φ.comp (Subgroup.subtype (Subgroup.normalizer (H : Set G))))
      (aboveClass φ H) aboveClass_conj (K.isotropy n j)) :
      stabilizer G (show M from z.1) ∈ S := ⟨⟨z.2.1, z.1, rfl⟩, z.2.2⟩
  have hfix (z : orbitSub (φ.comp (Subgroup.subtype (Subgroup.normalizer (H : Set G))))
      (aboveClass φ H) aboveClass_conj (K.isotropy n j)) :
      (show M from z.1) ∈ fixedPoints (stabilizer G (show M from z.1)) M := fun g => g.2
  have : Nonempty S := ⟨⟨_, hyS y⟩⟩
  obtain ⟨L₀, hL₀⟩ := Finite.exists_max a
  rw [hst y hy]
  refine ⟨a L₀, hasCoveringDimLE_image_of_normal hNL (K := H.subgroupOf _) inferInstance
    (fun z hz => hst z (mem_sdiff _ |>.mp hz).2) ?_, ha2 L₀⟩
  refine hasCoveringDimLE_of_countable_isClosed_cover
    (F := fun L : S => {z | (show M from z.1) ∈ fixedPoints L.1 M})
    (fun L => (isClosed_fixedPoints_of_subgroup (X := M) L.1).preimage continuous_subtype_val)
    (eq_univ_of_forall fun z => mem_iUnion.mpr ⟨⟨_, hyS z⟩, hfix z⟩) fun L => ?_
  have h3 : HasCoveringDimLE (fixedPoints L.1 M) (a L₀) := (ha1 L).mono (by have := hL₀ L; omega)
  let i : {z : orbitSub (φ.comp (Subgroup.subtype (Subgroup.normalizer (H : Set G))))
      (aboveClass φ H) aboveClass_conj (K.isotropy n j) | (show M from z.1) ∈ fixedPoints L.1 M} →
      fixedPoints L.1 M := fun z => ⟨z.1.1, z.2⟩
  have hi : IsEmbedding i := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal :
      IsEmbedding fun z : {z : orbitSub (φ.comp (Subgroup.subtype
        (Subgroup.normalizer (H : Set G)))) (aboveClass φ H) aboveClass_conj (K.isotropy n j) |
          (show M from z.1) ∈ fixedPoints L.1 M} => z.1.1)
  exact hi.hasCoveringDimLE h3

end Pairs

end Normalizer

end TopComb

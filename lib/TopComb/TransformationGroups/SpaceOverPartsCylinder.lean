module

public import TopComb.TransformationGroups.SpaceOverParts

/-!
# The parts of `W(ρ, σ, ψ)` and maps between such spaces

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.5
(pp. 246–248). For maps `i : A → E` and `ψ : A → Y`:

* `TopComb.CylinderAttach.isClosedEmbedding_inlMap`: `E` is a closed subspace of `E ∪_A M_ψ`;
  `TopComb.CylinderAttach.isClosedEmbedding_cylMap`: for a closed embedding `i`, so is `M_ψ`;
* `TopComb.MappingCylinder.map`, `TopComb.CylinderAttach.map`: the maps of mapping cylinders and
  of the spaces `E ∪_A M_ψ` induced by maps of the pieces commuting with `i` and `ψ`.

For the `G`-spaces `W(ρ, σ, ψ) = E ∪ M_ψ` over a space `X` with a collar (`TopComb.glueSpaceOver`):

* `TopComb.isClosed_topPart`, `TopComb.topBase`: `E(ρ|B₁)` is closed in `E`, and its points lie
  over `c(b, 1)` for the continuous `b = topBase a`;
* `TopComb.glueProj_cylMap`: the point `m` of `M_ψ` lies over `c(b, 1 - height m)`, `b` the image
  of the retraction of `m` to the base;
* `TopComb.mem_range_inlMap_iff`, `TopComb.mem_range_cylMap_iff`,
  `TopComb.mem_range_cylMap_mkBase_iff`: the parts of `W(ρ, σ, ψ)` over `X₁`, over the collar
  `c(B × [0, 1])` and over the boundary are `E`, `M_ψ` and the base `F` of `M_ψ`;
* `TopComb.glueSpaceOver_restrict_regular_equivalent`,
  `TopComb.glueSpaceOver_singularPart_equivalent`: `W(ρ, σ, ψ)` has regular bundle `ρ` and
  singular bundle `σ`;
* `TopComb.glueSpaceOver_equivalent_of_maps`: equivariant maps `μ : E → E'` over `X₁` and
  `θ : F → F'` over `B` with `ψ' ∘ μ| = θ ∘ ψ` give an equivalence `W(ρ, σ, ψ) ≅ W(ρ', σ', ψ')`
  over `X` (Bredon, p. 248).
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti TauCeti.MappingCylinder unitInterval

namespace TopComb

/-! ### Maps of mapping cylinders -/

namespace MappingCylinder

variable {A Y A' Y' : Type*} [TopologicalSpace A] [TopologicalSpace Y] [TopologicalSpace A']
  [TopologicalSpace Y'] {ψ : C(A, Y)} {ψ' : C(A', Y')}

/-- **The map of mapping cylinders** `M_ψ → M_ψ'`, `[t, a] ↦ [t, β a]`, `y ↦ γ y`, of maps
`β : A → A'` and `γ : Y → Y'` with `ψ' ∘ β = γ ∘ ψ`. -/
def map (β : C(A, A')) (γ : C(Y, Y')) (h : ∀ a, ψ' (β a) = γ (ψ a)) :
    C(TauCeti.MappingCylinder ψ, TauCeti.MappingCylinder ψ') :=
  lift ((mkCyl ψ').comp ((ContinuousMap.id I).prodMap β)) ((mkBase ψ').comp γ) fun a => by
    change mkCyl ψ' (1, β a) = mkBase ψ' (γ (ψ a))
    rw [mkCyl_one, h]

theorem map_mkCyl (β : C(A, A')) (γ : C(Y, Y')) (h : ∀ a, ψ' (β a) = γ (ψ a)) (t : I) (a : A) :
    map β γ h (mkCyl ψ (t, a)) = mkCyl ψ' (t, β a) :=
  lift_mkCyl _ _

theorem map_mkBase (β : C(A, A')) (γ : C(Y, Y')) (h : ∀ a, ψ' (β a) = γ (ψ a)) (y : Y) :
    map β γ h (mkBase ψ y) = mkBase ψ' (γ y) :=
  lift_mkBase _ _

theorem map_incl (β : C(A, A')) (γ : C(Y, Y')) (h : ∀ a, ψ' (β a) = γ (ψ a)) (a : A) :
    map β γ h (incl ψ a) = incl ψ' (β a) := by
  rw [incl_apply, map_mkCyl, incl_apply]

/-- A point of height `0` is a point of the face `{0} × A`. -/
theorem mem_range_incl_of_height_eq_zero {m : TauCeti.MappingCylinder ψ}
    (h : height ψ m = 0) : m ∈ range (incl ψ) := by
  by_contra hm
  have h' := CylinderAttach.notMem_range_incl_iff.1 hm
  rw [h] at h'
  exact lt_irrefl _ h'

/-- A point of height `1` is a point of the base. -/
theorem eq_mkBase_of_height_eq_one {m : TauCeti.MappingCylinder ψ} (h : height ψ m = 1) :
    m = mkBase ψ (proj ψ m) := by
  induction m using TauCeti.MappingCylinder.ind with
  | cyl q =>
    obtain ⟨t, a⟩ := q
    rw [height_mkCyl] at h
    subst h
    rw [mkCyl_one, proj_mkBase]
  | base y => rw [proj_mkBase]

end MappingCylinder

/-! ### Closed embeddings and maps of `E ∪_A M_ψ` -/

namespace CylinderAttach

variable {A E Y : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace Y]
  {i : C(A, E)} {ψ : C(A, Y)}

theorem isClosed_iff {S : Set (CylinderAttach i ψ)} :
    IsClosed S ↔ IsClosed (inlMap i ψ ⁻¹' S) ∧ IsClosed (cylMap i ψ ⁻¹' S) := by
  rw [← isOpen_compl_iff, isOpen_iff, preimage_compl, preimage_compl, isOpen_compl_iff,
    isOpen_compl_iff]

theorem preimage_cylMap_image_inlMap (Z : Set E) :
    cylMap i ψ ⁻¹' (inlMap i ψ '' Z) = incl ψ '' (i ⁻¹' Z) := by
  ext m
  constructor
  · rintro ⟨e, he, h⟩
    by_cases hm : m ∈ range (incl ψ)
    · obtain ⟨a, rfl⟩ := hm
      rw [cylMap_incl] at h
      refine ⟨a, ?_, rfl⟩
      rw [mem_preimage, ← injective_inlMap h]
      exact he
    · exact absurd h.symm (cylMap_ne_inlMap hm e)
  · rintro ⟨a, ha, rfl⟩
    exact ⟨i a, ha, (cylMap_incl a).symm⟩

/-- **`E` is a closed subspace of `E ∪_A M_ψ`.** -/
theorem isClosedEmbedding_inlMap : IsClosedEmbedding (inlMap i ψ) :=
  .of_continuous_injective_isClosedMap (inlMap i ψ).continuous injective_inlMap fun Z hZ =>
    isClosed_iff.2 ⟨by rw [injective_inlMap.preimage_image]; exact hZ, by
      rw [preimage_cylMap_image_inlMap]
      exact isClosedEmbedding_incl.isClosedMap _ (hZ.preimage i.continuous)⟩

theorem injective_cylMap (hi : Injective i) : Injective (cylMap i ψ) := fun m m' h => by
  by_cases hm : m ∈ range (incl ψ)
  · obtain ⟨a, rfl⟩ := hm
    by_cases hm' : m' ∈ range (incl ψ)
    · obtain ⟨a', rfl⟩ := hm'
      rw [cylMap_incl, cylMap_incl] at h
      rw [hi (injective_inlMap h)]
    · rw [cylMap_incl] at h
      exact absurd h.symm (cylMap_ne_inlMap hm' _)
  · by_cases hm' : m' ∈ range (incl ψ)
    · obtain ⟨a', rfl⟩ := hm'
      rw [cylMap_incl] at h
      exact absurd h (cylMap_ne_inlMap hm _)
    · exact cylMap_injOn hm hm' h

theorem preimage_inlMap_image_cylMap (Z : Set (TauCeti.MappingCylinder ψ)) :
    inlMap i ψ ⁻¹' (cylMap i ψ '' Z) = i '' (incl ψ ⁻¹' Z) := by
  ext e
  constructor
  · rintro ⟨m, hm, h⟩
    by_cases hmf : m ∈ range (incl ψ)
    · obtain ⟨a, rfl⟩ := hmf
      rw [cylMap_incl] at h
      exact ⟨a, hm, injective_inlMap h⟩
    · exact absurd h (cylMap_ne_inlMap hmf e)
  · rintro ⟨a, ha, rfl⟩
    exact ⟨incl ψ a, ha, cylMap_incl a⟩

/-- **`M_ψ` is a closed subspace of `E ∪_A M_ψ`** when `i` is a closed embedding. -/
theorem isClosedEmbedding_cylMap (hi : IsClosedEmbedding i) : IsClosedEmbedding (cylMap i ψ) :=
  .of_continuous_injective_isClosedMap (cylMap i ψ).continuous (injective_cylMap hi.injective)
    fun Z hZ => isClosed_iff.2 ⟨by
      rw [preimage_inlMap_image_cylMap]
      exact hi.isClosedMap _ (hZ.preimage (incl ψ).continuous), by
      rw [(injective_cylMap hi.injective).preimage_image]
      exact hZ⟩

variable {A' E' Y' : Type*} [TopologicalSpace A'] [TopologicalSpace E'] [TopologicalSpace Y']
  {i' : C(A', E')} {ψ' : C(A', Y')}

/-- **The map `E ∪_A M_ψ → E' ∪_{A'} M_ψ'`** of maps `α : E → E'`, `β : A → A'` and
`γ : Y → Y'` with `i' ∘ β = α ∘ i` and `ψ' ∘ β = γ ∘ ψ`: `α` on `E` and the map of mapping
cylinders on `M_ψ`. -/
def map (α : C(E, E')) (β : C(A, A')) (γ : C(Y, Y')) (h₁ : ∀ a, i' (β a) = α (i a))
    (h₂ : ∀ a, ψ' (β a) = γ (ψ a)) : C(CylinderAttach i ψ, CylinderAttach i' ψ') :=
  lift ((inlMap i' ψ').comp α) ((cylMap i' ψ').comp (MappingCylinder.map β γ h₂)) fun a => by
    change cylMap i' ψ' (MappingCylinder.map β γ h₂ (incl ψ a)) = inlMap i' ψ' (α (i a))
    rw [MappingCylinder.map_incl, cylMap_incl, h₁]

theorem map_inlMap (α : C(E, E')) (β : C(A, A')) (γ : C(Y, Y')) (h₁ : ∀ a, i' (β a) = α (i a))
    (h₂ : ∀ a, ψ' (β a) = γ (ψ a)) (e : E) :
    map α β γ h₁ h₂ (inlMap i ψ e) = inlMap i' ψ' (α e) :=
  rfl

theorem map_cylMap (α : C(E, E')) (β : C(A, A')) (γ : C(Y, Y')) (h₁ : ∀ a, i' (β a) = α (i a))
    (h₂ : ∀ a, ψ' (β a) = γ (ψ a)) (m : TauCeti.MappingCylinder ψ) :
    map α β γ h₁ h₂ (cylMap i ψ m) = cylMap i' ψ' (MappingCylinder.map β γ h₂ m) :=
  lift_cylMap _ m

end CylinderAttach

/-! ### The top of the collar -/

namespace BoundaryCollar

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)

/-- The top `b ↦ c(b, 1)` of the collar `c(B × [0, 1])`. -/
def topMap : C(B, X) :=
  c.onI.comp ⟨fun b => (b, 1), continuous_id.prodMk continuous_const⟩

theorem topMap_apply (b : B) : c.topMap b = c.onI (b, 1) :=
  rfl

theorem isClosedEmbedding_topMap : IsClosedEmbedding c.topMap :=
  c.isClosedEmbedding_onI.comp ⟨isEmbedding_prodMkLeft (1 : I), by
    convert (isClosed_univ (X := B)).prod (isClosed_singleton (x := (1 : I))) using 1
    ext ⟨b, t⟩
    simp [eq_comm]⟩

variable {c}

theorem onI_injective_snd {b b' : B} {t t' : I} (h : c.onI (b, t) = c.onI (b', t')) : t = t' :=
  congrArg Prod.snd (c.injective_onI h)

theorem onI_injective_fst {b b' : B} {t t' : I} (h : c.onI (b, t) = c.onI (b', t')) : b = b' :=
  congrArg Prod.fst (c.injective_onI h)

end BoundaryCollar

/-! ### The parts of `W(ρ, σ, ψ)` -/

section Glue

variable {G : Type*} [Group G]
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {c : BoundaryCollar B X}
  {τ : X → OrbitType G}
  {E F : Type*} [TopologicalSpace E] [MulAction G E] [TopologicalSpace F] [MulAction G F]
  {s₁ : SpaceOver (fun x : c.regular => τ x) E}

variable (c s₁) in
/-- **`E(ρ|B₁)` is closed in `E`.** -/
theorem isClosed_topPart : IsClosed (topPart c s₁ : Set E) :=
  c.isClosedEmbedding_topMap.isClosed_range.preimage
    (continuous_subtype_val.comp s₁.continuous_proj)

theorem isClosedEmbedding_topIncl : IsClosedEmbedding (topIncl c s₁) :=
  (isClosed_topPart c s₁).isClosedEmbedding_subtypeVal

variable (c s₁) in
/-- **The point `b` of `B` under a point `a` of `E(ρ|B₁)`**: `a` lies over `c(b, 1)`. -/
def topBase : C(topPart c s₁, B) :=
  ⟨fun a => c.isClosedEmbedding_topMap.isEmbedding.toHomeomorph.symm ⟨(s₁.proj a : X), a.2⟩,
    c.isClosedEmbedding_topMap.isEmbedding.toHomeomorph.symm.continuous.comp
      ((continuous_subtype_val.comp (s₁.continuous_proj.comp continuous_subtype_val)).subtype_mk
        _)⟩

theorem onI_topBase (a : topPart c s₁) : c.onI (topBase c s₁ a, 1) = s₁.proj a := by
  change ((c.isClosedEmbedding_topMap.isEmbedding.toHomeomorph
    (c.isClosedEmbedding_topMap.isEmbedding.toHomeomorph.symm ⟨(s₁.proj a : X), a.2⟩) :
      range c.topMap) : X) = _
  rw [Homeomorph.apply_symm_apply]

theorem topBase_eq {a : topPart c s₁} {b : B} (h : c.onI (b, 1) = s₁.proj a) :
    topBase c s₁ a = b :=
  BoundaryCollar.onI_injective_fst ((onI_topBase a).trans h.symm)

theorem topBase_smul (g : G) (a : topPart c s₁) : topBase c s₁ (g • a) = topBase c s₁ a :=
  topBase_eq ((onI_topBase a).trans (congrArg Subtype.val (s₁.proj_smul g (a : E)).symm))

variable {s₀ : SpaceOver (fun b => τ (c.onI (b, 0))) F} {φ : EquivariantMap G (topPart c s₁) F}
  (hφ : ∀ a, c.onI (s₀.proj (φ a), 1) = s₁.proj a)

include hφ in
theorem proj_apply_eq_topBase (a : topPart c s₁) : s₀.proj (φ a) = topBase c s₁ a :=
  (topBase_eq (hφ a)).symm

/-- **The point `m` of `M_ψ` lies over `c(b, 1 - height m)`**, `b` the image of the retraction
of `m` to the base `F`. -/
theorem glueProj_cylMap (m : TauCeti.MappingCylinder φ.toContinuousMap) :
    glueProj hφ (CylinderAttach.cylMap _ _ m) =
      c.onI (s₀.proj (proj φ.toContinuousMap m), σ (MappingCylinder.height _ m)) := by
  induction m using TauCeti.MappingCylinder.ind with
  | cyl q =>
    obtain ⟨t, a⟩ := q
    rw [glueProj_cylMap_mkCyl, proj_mkCyl, MappingCylinder.height_mkCyl]
    rfl
  | base y => rw [glueProj_cylMap_mkBase, proj_mkBase, MappingCylinder.height_mkBase, symm_one]

/-- **The part of `W(ρ, σ, ψ)` over `X₁` is `E`.** -/
theorem mem_range_inlMap_iff (w : GlueSpace c s₁ φ) :
    w ∈ range (CylinderAttach.inlMap (topIncl c s₁) φ.toContinuousMap) ↔
      glueProj hφ w ∈ c.regular := by
  constructor
  · rintro ⟨e, rfl⟩
    exact (s₁.proj e).2
  · intro hw
    induction w using CylinderAttach.ind with
    | inl e => exact ⟨e, rfl⟩
    | cyl m =>
      rw [glueProj_cylMap, c.onI_mem_regular_iff, symm_eq_one] at hw
      obtain ⟨a, rfl⟩ := MappingCylinder.mem_range_incl_of_height_eq_zero hw
      exact ⟨a, (CylinderAttach.cylMap_incl a).symm⟩

/-- **The part of `W(ρ, σ, ψ)` over the collar `c(B × [0, 1])` is `M_ψ`.** -/
theorem mem_range_cylMap_iff (w : GlueSpace c s₁ φ) :
    w ∈ range (CylinderAttach.cylMap (topIncl c s₁) φ.toContinuousMap) ↔
      glueProj hφ w ∈ range c.onI := by
  constructor
  · rintro ⟨m, rfl⟩
    rw [glueProj_cylMap]
    exact mem_range_self _
  · intro hw
    induction w using CylinderAttach.ind with
    | inl e =>
      obtain ⟨⟨b, t⟩, hbt⟩ := hw
      have hreg : c.onI (b, t) ∈ c.regular := by
        rw [glueProj_inlMap] at hbt
        rw [hbt]
        exact (s₁.proj e).2
      rw [c.onI_mem_regular_iff] at hreg
      subst hreg
      rw [glueProj_inlMap] at hbt
      exact ⟨incl _ ⟨e, b, hbt⟩, CylinderAttach.cylMap_incl _⟩
    | cyl m => exact mem_range_self m

/-- **The part of `W(ρ, σ, ψ)` over the boundary is the base `F` of `M_ψ`.** -/
theorem mem_range_cylMap_mkBase_iff (w : GlueSpace c s₁ φ) :
    w ∈ range (CylinderAttach.cylMap (topIncl c s₁) φ.toContinuousMap ∘
      mkBase φ.toContinuousMap) ↔ glueProj hφ w ∈ range c.bottom := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨s₀.proj y, (glueProj_cylMap_mkBase hφ y).symm⟩
  · rintro ⟨b, hb⟩
    induction w using CylinderAttach.ind with
    | inl e =>
      have hreg : c.onI (b, 0) ∈ c.regular := by
        rw [← c.bottom_apply, hb, glueProj_inlMap]
        exact (s₁.proj e).2
      rw [c.onI_mem_regular_iff] at hreg
      exact absurd hreg zero_ne_one
    | cyl m =>
      rw [c.bottom_apply, glueProj_cylMap] at hb
      have h := BoundaryCollar.onI_injective_snd hb
      rw [eq_comm, symm_eq_zero] at h
      exact ⟨_, (congrArg _ (MappingCylinder.eq_mkBase_of_height_eq_one h)).symm⟩

/-! ### Maps of `W(ρ, σ, ψ)` -/

variable {E' F' : Type*} [TopologicalSpace E'] [MulAction G E'] [TopologicalSpace F']
  [MulAction G F'] {s₁' : SpaceOver (fun x : c.regular => τ x) E'}
  {s₀' : SpaceOver (fun b => τ (c.onI (b, 0))) F'}

/-- **The restriction `E(ρ|B₁) → E(ρ'|B₁)`** of an equivariant map `α : E → E'` over `X₁`. -/
def topPartMap (α : EquivariantMap G E E') (hα : ∀ e, s₁'.proj (α e) = s₁.proj e) :
    EquivariantMap G (topPart c s₁) (topPart c s₁') where
  toFun a := ⟨α a, let ⟨b, hb⟩ := a.2; ⟨b, hb.trans (congrArg Subtype.val (hα a)).symm⟩⟩
  continuous_toFun := (α.continuous.comp continuous_subtype_val).subtype_mk _
  map_smul' g a := Subtype.ext (α.map_smul g a)

theorem coe_topPartMap (α : EquivariantMap G E E') (hα : ∀ e, s₁'.proj (α e) = s₁.proj e)
    (a : topPart c s₁) : (topPartMap α hα a : E') = α a :=
  rfl

theorem topBase_topPartMap (α : EquivariantMap G E E') (hα : ∀ e, s₁'.proj (α e) = s₁.proj e)
    (a : topPart c s₁) : topBase c s₁' (topPartMap α hα a) = topBase c s₁ a :=
  topBase_eq ((onI_topBase a).trans (congrArg Subtype.val (hα a).symm))

variable {φ' : EquivariantMap G (topPart c s₁') F'}

/-- The map `W(ρ, σ, ψ) → W(ρ', σ', ψ')` of `α` and `γ` with `ψ' ∘ α| = γ ∘ ψ`, as a map. -/
def glueMapCont (α : EquivariantMap G E E') (hα : ∀ e, s₁'.proj (α e) = s₁.proj e)
    (γ : EquivariantMap G F F') (h : ∀ a, φ' (topPartMap α hα a) = γ (φ a)) :
    C(GlueSpace c s₁ φ, GlueSpace c s₁' φ') :=
  CylinderAttach.map α.toContinuousMap (topPartMap α hα).toContinuousMap γ.toContinuousMap
    (fun _ => rfl) h

theorem glueMapCont_inlMap (α : EquivariantMap G E E') (hα : ∀ e, s₁'.proj (α e) = s₁.proj e)
    (γ : EquivariantMap G F F') (h : ∀ a, φ' (topPartMap α hα a) = γ (φ a)) (e : E) :
    glueMapCont α hα γ h (CylinderAttach.inlMap _ _ e) = CylinderAttach.inlMap _ _ (α e) :=
  rfl

theorem glueMapCont_cylMap (α : EquivariantMap G E E') (hα : ∀ e, s₁'.proj (α e) = s₁.proj e)
    (γ : EquivariantMap G F F') (h : ∀ a, φ' (topPartMap α hα a) = γ (φ a))
    (m : TauCeti.MappingCylinder φ.toContinuousMap) :
    glueMapCont α hα γ h (CylinderAttach.cylMap _ _ m) = CylinderAttach.cylMap _ _
      (MappingCylinder.map (topPartMap α hα).toContinuousMap γ.toContinuousMap h m) :=
  CylinderAttach.map_cylMap (i := topIncl c s₁) (i' := topIncl c s₁') α.toContinuousMap _ _
    (fun _ => rfl) h m

variable [ContinuousConstSMul G E] [ContinuousConstSMul G F] [ContinuousConstSMul G E']
  [ContinuousConstSMul G F'] (hφ' : ∀ a, c.onI (s₀'.proj (φ' a), 1) = s₁'.proj a)
  (hτ : ∀ b (t : I), 0 < t → τ (c.onI (b, t)) = τ (c.onI (b, 1)))

theorem mapCyl_smul (α : EquivariantMap G E E') (hα : ∀ e, s₁'.proj (α e) = s₁.proj e)
    (γ : EquivariantMap G F F') (h : ∀ a, φ' (topPartMap α hα a) = γ (φ a)) (g : G)
    (m : TauCeti.MappingCylinder φ.toContinuousMap) :
    MappingCylinder.map (topPartMap α hα).toContinuousMap γ.toContinuousMap h (g • m) =
      g • MappingCylinder.map (topPartMap α hα).toContinuousMap γ.toContinuousMap h m := by
  induction m using TauCeti.MappingCylinder.ind with
  | cyl q =>
    obtain ⟨t, a⟩ := q
    rw [MappingCylinder.smul_mkCyl, MappingCylinder.map_mkCyl, MappingCylinder.map_mkCyl,
      MappingCylinder.smul_mkCyl]
    exact congrArg (fun x => mkCyl φ'.toContinuousMap (t, x)) ((topPartMap α hα).map_smul g a)
  | base y =>
    rw [MappingCylinder.smul_mkBase, MappingCylinder.map_mkBase, MappingCylinder.map_mkBase,
      MappingCylinder.smul_mkBase]
    exact congrArg (mkBase φ'.toContinuousMap) (γ.map_smul g y)

/-- **The map `W(ρ, σ, ψ) → W(ρ', σ', ψ')`** of equivariant maps `α : E → E'` over `X₁` and
`γ : F → F'` with `ψ' ∘ α| = γ ∘ ψ`: `α` on `E`, `[t, a] ↦ [t, α a]` and `y ↦ γ y` on `M_ψ`. -/
def glueMap (α : EquivariantMap G E E') (hα : ∀ e, s₁'.proj (α e) = s₁.proj e)
    (γ : EquivariantMap G F F') (h : ∀ a, φ' (topPartMap α hα a) = γ (φ a)) :
    EquivariantMap G (GlueSpace c s₁ φ) (GlueSpace c s₁' φ') where
  toContinuousMap := glueMapCont α hα γ h
  map_smul' g w := by
    induction w using CylinderAttach.ind with
    | inl e =>
      rw [CylinderAttach.smul_inlMap, glueMapCont_inlMap, glueMapCont_inlMap, α.map_smul,
        CylinderAttach.smul_inlMap]
    | cyl m =>
      rw [CylinderAttach.smul_cylMap topIncl_smul, glueMapCont_cylMap, glueMapCont_cylMap,
        CylinderAttach.smul_cylMap topIncl_smul, mapCyl_smul]

theorem glueMap_inlMap (α : EquivariantMap G E E') (hα : ∀ e, s₁'.proj (α e) = s₁.proj e)
    (γ : EquivariantMap G F F') (h : ∀ a, φ' (topPartMap α hα a) = γ (φ a)) (e : E) :
    glueMap α hα γ h (CylinderAttach.inlMap _ _ e) = CylinderAttach.inlMap _ _ (α e) :=
  rfl

theorem glueMap_cylMap (α : EquivariantMap G E E') (hα : ∀ e, s₁'.proj (α e) = s₁.proj e)
    (γ : EquivariantMap G F F') (h : ∀ a, φ' (topPartMap α hα a) = γ (φ a))
    (m : TauCeti.MappingCylinder φ.toContinuousMap) :
    glueMap α hα γ h (CylinderAttach.cylMap _ _ m) = CylinderAttach.cylMap _ _
      (MappingCylinder.map (topPartMap α hα).toContinuousMap γ.toContinuousMap h m) :=
  glueMapCont_cylMap α hα γ h m

include hφ hφ' in
theorem glueProj_glueMap (α : EquivariantMap G E E') (hα : ∀ e, s₁'.proj (α e) = s₁.proj e)
    (γ : EquivariantMap G F F') (hγ : ∀ y, s₀'.proj (γ y) = s₀.proj y)
    (h : ∀ a, φ' (topPartMap α hα a) = γ (φ a)) (w : GlueSpace c s₁ φ) :
    glueProj hφ' (glueMap α hα γ h w) = glueProj hφ w := by
  induction w using CylinderAttach.ind with
  | inl e => rw [glueMap_inlMap, glueProj_inlMap, glueProj_inlMap, hα]
  | cyl m =>
    rw [glueMap_cylMap]
    induction m using TauCeti.MappingCylinder.ind with
    | cyl q =>
      obtain ⟨t, a⟩ := q
      rw [MappingCylinder.map_mkCyl, glueProj_cylMap_mkCyl, glueProj_cylMap_mkCyl,
        proj_apply_eq_topBase hφ', proj_apply_eq_topBase hφ]
      exact congrArg (fun b => c.onI (b, σ t)) (topBase_topPartMap α hα a)
    | base y =>
      rw [MappingCylinder.map_mkBase, glueProj_cylMap_mkBase, glueProj_cylMap_mkBase]
      exact congrArg (fun b => c.onI (b, 0)) (hγ y)

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G E]
  [ContinuousSMul G F] [ContinuousSMul G E'] [ContinuousSMul G F'] [T2Space E] [T2Space F]
  [T2Space E'] [T2Space F']

/-- The action on `W(ρ, σ, ψ)` is continuous for a locally compact group. -/
instance continuousSMul_glueSpace [LocallyCompactSpace G] :
    ContinuousSMul G (GlueSpace c s₁ φ) :=
  CylinderAttach.continuousSMul topIncl_smul

include hφ hφ' in
/-- **Equivalences of the pieces give equivalences of `W(ρ, σ, ψ)`** (Bredon, *Introduction to
Compact Transformation Groups*, p. 248). For a compact group `G`, equivariant maps `α : E → E'`
over `X₁` and `γ : F → F'` over `B` with `ψ' ∘ α| = γ ∘ ψ` on `E(ρ|B₁)` induce an equivalence
`W(ρ, σ, ψ) ≅ W(ρ', σ', ψ')` over `X`. -/
theorem glueSpaceOver_equivalent_of_maps (α : EquivariantMap G E E')
    (hα : ∀ e, s₁'.proj (α e) = s₁.proj e) (γ : EquivariantMap G F F')
    (hγ : ∀ y, s₀'.proj (γ y) = s₀.proj y) (h : ∀ a, φ' (topPartMap α hα a) = γ (φ a)) :
    (glueSpaceOver hφ hτ).Equivalent (glueSpaceOver hφ' hτ) :=
  SpaceOver.equivalent_of_map _ _ (glueMap α hα γ h) (glueProj_glueMap hφ hφ' α hα γ hγ h)

include hφ in
/-- **`W(ρ, σ, ψ)` has regular bundle `ρ`**: its part over `X₁` is equivalent to `E` over `X₁`. -/
theorem glueSpaceOver_restrict_regular_equivalent :
    ((glueSpaceOver hφ hτ).restrict c.regular).Equivalent s₁ :=
  SpaceOver.Equivalent.symm (SpaceOver.equivalent_of_map _ _
    ⟨⟨fun e => ⟨CylinderAttach.inlMap _ _ e, (s₁.proj e).2⟩,
      (CylinderAttach.inlMap _ _).continuous.subtype_mk _⟩, fun _ _ => rfl⟩ fun _ => rfl)

include hφ in
/-- **`W(ρ, σ, ψ)` has singular bundle `σ`**: its part over the boundary is equivalent to `F`
over `B`. -/
theorem glueSpaceOver_singularPart_equivalent :
    ((glueSpaceOver hφ hτ).singularPart c).Equivalent s₀ := by
  refine SpaceOver.Equivalent.symm (SpaceOver.equivalent_of_map _ _
    ⟨⟨fun y => ⟨CylinderAttach.cylMap _ _ (mkBase φ.toContinuousMap y),
      ⟨s₀.proj y, (glueProj_cylMap_mkBase hφ y).symm⟩⟩,
      ((CylinderAttach.cylMap _ _).continuous.comp (mkBase _).continuous).subtype_mk _⟩,
      fun g y => Subtype.ext ?_⟩ fun y => ?_)
  · change CylinderAttach.cylMap _ _ (mkBase _ (g • y)) =
      g • CylinderAttach.cylMap _ _ (mkBase φ.toContinuousMap y)
    rw [CylinderAttach.smul_cylMap topIncl_smul, MappingCylinder.smul_mkBase]
  · exact SpaceOver.singularPart_proj_eq _ c (glueProj_cylMap_mkBase hφ y).symm

end Glue

end TopComb

module

public import TopComb.TransformationGroups.SpaceOverGluing
public import TopComb.TransformationGroups.OrthogonalSpaceOver

/-!
# The `G`-spaces `W(ρ, σ, ψ)` over a space with a collar

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.5
(pp. 246–247). Let `X` be a space with a closed collar `c : B × [0, 2] → X` of its boundary
`B ≅ c(B × {0})` (`TopComb.BoundaryCollar B X`: a closed embedding whose restriction to
`B × [0, 2)` has open image). Put `X₁ = X - c(B × [0, 1))` (`BoundaryCollar.regular`) and
`B₁ = c(B × {1})`. Let `τ` be an orbit structure on `X` that is constant along the segments
`c({b} × (0, 1])`.

Given a `G`-space `E` over `X₁` (the regular bundle `ρ`), a `G`-space `F` over `B` with the orbit
structure `b ↦ τ(c(b, 0))` (the singular bundle `σ`), and an equivariant map
`ψ : E(ρ|B₁) → F` over `B`, the space `W(ρ, σ, ψ) = E ∪ M_ψ`
(`TopComb.CylinderAttach`, the mapping cylinder `M_ψ` attached along its top `E(ρ|B₁)`) is a
`G`-space over `X` (`TopComb.glueSpaceOver`): the point `[t, a]` of `M_ψ` lies over
`c(b, 1 - t)`, `b` the image of `a` in `B`, and the base `F` over `c(B × {0})`.

**Proof of `W/G ≅ X`.** The orbit map `W → X` is continuous. Its inverse is continuous on the
closed sets `X₁` (where it is `E/G ≅ X₁`) and `c(B × [0, 1]) ≅ B × [0, 1]`, where it is
`(b, s) ↦ G [1 - s, a]` for any `a` over `c(b, 1)`: the map `a ↦ b` is an open surjection
`E(ρ|B₁) → B`, so `E(ρ|B₁) × [0, 1] → B × [0, 1]` is a quotient map.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti TauCeti.MappingCylinder unitInterval

namespace TopComb

/-- **A collar of the boundary of `X`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 246): a closed embedding `c : B × [0, 2] → X` whose restriction to `B × [0, 2)` has
open image. The boundary is `c(B × {0})`. -/
structure BoundaryCollar (B X : Type*) [TopologicalSpace B] [TopologicalSpace X] where
  /-- The collar map. -/
  toFun : C(B × Icc (0 : ℝ) 2, X)
  isClosedEmbedding : IsClosedEmbedding toFun
  isOpen_image_lt : IsOpen (toFun '' {p | (p.2 : ℝ) < 2})

namespace BoundaryCollar

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)

theorem unit_subset_Icc : Icc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 2 :=
  Icc_subset_Icc le_rfl one_le_two

/-- The collar on `B × [0, 1]`. -/
def onI : C(B × I, X) :=
  c.toFun.comp ((ContinuousMap.id B).prodMap
    ⟨Set.inclusion unit_subset_Icc, continuous_inclusion unit_subset_Icc⟩)

theorem onI_apply (b : B) (t : I) :
    c.onI (b, t) = c.toFun (b, ⟨t, t.2.1, t.2.2.trans one_le_two⟩) :=
  rfl

theorem isEmbedding_onI : IsEmbedding c.onI :=
  c.isClosedEmbedding.isEmbedding.comp
    (IsEmbedding.id.prodMap (IsEmbedding.inclusion unit_subset_Icc))

theorem injective_onI : Injective c.onI :=
  c.isEmbedding_onI.injective

theorem image_onI_lt_one :
    c.onI '' {p | (p.2 : ℝ) < 1} = c.toFun '' {p | (p.2 : ℝ) < 1} := by
  ext x
  constructor
  · rintro ⟨⟨b, t⟩, ht, rfl⟩
    exact ⟨_, ht, rfl⟩
  · rintro ⟨⟨b, t⟩, ht, rfl⟩
    exact ⟨(b, ⟨t, t.2.1, le_of_lt ht⟩), ht, rfl⟩

theorem isOpen_image_lt_one : IsOpen (c.onI '' {p | (p.2 : ℝ) < 1}) := by
  rw [image_onI_lt_one]
  have hO : IsOpen {p : B × Icc (0 : ℝ) 2 | (p.2 : ℝ) < 1} :=
    isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  obtain ⟨V, hV, hVO⟩ := c.isClosedEmbedding.isInducing.isOpen_iff.1 hO
  convert c.isOpen_image_lt.inter hV using 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨p, show (p.2 : ℝ) < 2 from lt_trans hp (by norm_num), rfl⟩, ?_⟩
    rw [← hVO] at hp
    exact hp
  · rintro ⟨⟨p, -, rfl⟩, hpV⟩
    refine ⟨p, ?_, rfl⟩
    rw [← hVO]
    exact hpV

/-- **The part `X₁ = X - c(B × [0, 1))`**. -/
def regular : Set X := (c.onI '' {p | (p.2 : ℝ) < 1})ᶜ

theorem isClosed_regular : IsClosed c.regular :=
  c.isOpen_image_lt_one.isClosed_compl

theorem isClosed_range_onI : IsClosed (range c.onI) := by
  have : range c.onI = c.toFun '' {p | (p.2 : ℝ) ≤ 1} := by
    ext x
    constructor
    · rintro ⟨⟨b, t⟩, rfl⟩
      exact ⟨_, t.2.2, rfl⟩
    · rintro ⟨⟨b, t⟩, ht, rfl⟩
      exact ⟨(b, ⟨t, t.2.1, ht⟩), rfl⟩
  rw [this]
  exact c.isClosedEmbedding.isClosedMap _
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)

theorem onI_mem_regular_iff (b : B) (t : I) : c.onI (b, t) ∈ c.regular ↔ t = 1 := by
  constructor
  · intro h
    by_contra ht
    exact h ⟨(b, t), lt_of_le_of_ne t.2.2 fun h' => ht (Subtype.ext h'), rfl⟩
  · rintro rfl ⟨⟨b', t'⟩, ht', h⟩
    have := congrArg (fun p : B × I => (p.2 : ℝ)) (c.injective_onI h)
    have ht'' : (t' : ℝ) < 1 := ht'
    simp only at this
    rw [this] at ht''
    exact lt_irrefl _ ht''

theorem top_mem_regular (b : B) : c.onI (b, 1) ∈ c.regular :=
  (c.onI_mem_regular_iff b 1).2 rfl

/-- The map `B → X₁`, `b ↦ c(b, 1)`. -/
def top : C(B, c.regular) :=
  ⟨fun b => ⟨c.onI (b, 1), c.top_mem_regular b⟩,
    (c.onI.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

theorem mem_range_of_notMem_regular {x : X} (hx : x ∉ c.regular) : x ∈ range c.onI := by
  rw [regular, mem_compl_iff, not_not] at hx
  obtain ⟨p, -, rfl⟩ := hx
  exact ⟨p, rfl⟩

theorem regular_union_range : c.regular ∪ range c.onI = univ :=
  eq_univ_of_forall fun x => by
    by_cases hx : x ∈ c.regular
    · exact Or.inl hx
    · exact Or.inr (c.mem_range_of_notMem_regular hx)

end BoundaryCollar

/-! ### The space `W(ρ, σ, ψ)` -/

section Glue

variable {G : Type*} [Group G]
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {τ : X → OrbitType G}
  {E F : Type*} [TopologicalSpace E] [MulAction G E] [TopologicalSpace F] [MulAction G F]
  (s₁ : SpaceOver (fun x : c.regular => τ x) E)

/-- **The part `E(ρ|B₁)`** of `E` over the top `B₁ = c(B × {1})` of the collar. -/
def topPart : SubMulAction G E where
  carrier := {e | ∃ b, c.onI (b, 1) = (s₁.proj e : X)}
  smul_mem' g e := by
    rintro ⟨b, hb⟩
    exact ⟨b, by rw [hb, s₁.proj_smul]⟩

/-- The inclusion `E(ρ|B₁) → E`. -/
def topIncl : C(topPart c s₁, E) :=
  ⟨Subtype.val, continuous_subtype_val⟩

variable (s₀ : SpaceOver (fun b => τ (c.onI (b, 0))) F) (φ : EquivariantMap G (topPart c s₁) F)

/-- **The space `W(ρ, σ, ψ) = E(ρ) ∪ M_ψ`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 247). -/
abbrev GlueSpace : Type _ := CylinderAttach (topIncl c s₁) φ.toContinuousMap

variable {c s₁ s₀ φ} (hφ : ∀ a, c.onI (s₀.proj (φ a), 1) = s₁.proj a)

/-- The projection of `M_ψ` to `X`: `[t, a] ↦ c(b, 1 - t)` and `y ↦ c(b, 0)`. -/
def cylProj : C(MappingCylinder φ.toContinuousMap, X) :=
  lift ⟨fun q : I × topPart c s₁ => c.onI (s₀.proj (φ q.2), σ q.1),
      c.onI.continuous.comp (((s₀.continuous_proj.comp φ.continuous).comp continuous_snd).prodMk
        (continuous_symm.comp continuous_fst))⟩
    ⟨fun y => c.onI (s₀.proj y, 0),
      c.onI.continuous.comp (s₀.continuous_proj.prodMk continuous_const)⟩
    fun a => by
      simp only [ContinuousMap.coe_mk, symm_one]
      rfl

theorem cylProj_mkCyl (t : I) (a : topPart c s₁) :
    cylProj (s₀ := s₀) (φ := φ) (mkCyl φ.toContinuousMap (t, a)) =
      c.onI (s₀.proj (φ a), σ t) :=
  lift_mkCyl _ _

theorem cylProj_mkBase (y : F) :
    cylProj (s₀ := s₀) (φ := φ) (mkBase φ.toContinuousMap y) = c.onI (s₀.proj y, 0) :=
  lift_mkBase _ _

include hφ in
/-- **The projection `W(ρ, σ, ψ) → X`.** -/
def glueProj : C(GlueSpace c s₁ φ, X) :=
  CylinderAttach.lift ⟨fun e => (s₁.proj e : X), continuous_subtype_val.comp s₁.continuous_proj⟩
    (cylProj (s₀ := s₀) (φ := φ)) fun a => by
      rw [incl_apply, cylProj_mkCyl, symm_zero, hφ]
      rfl

theorem glueProj_inlMap (e : E) :
    glueProj hφ (CylinderAttach.inlMap _ _ e) = (s₁.proj e : X) :=
  rfl

theorem glueProj_cylMap_mkCyl (t : I) (a : topPart c s₁) :
    glueProj hφ (CylinderAttach.cylMap _ _ (mkCyl φ.toContinuousMap (t, a))) =
      c.onI (s₀.proj (φ a), σ t) := by
  rw [glueProj, CylinderAttach.lift_cylMap, cylProj_mkCyl]

theorem glueProj_cylMap_mkBase (y : F) :
    glueProj hφ (CylinderAttach.cylMap _ _ (mkBase φ.toContinuousMap y)) =
      c.onI (s₀.proj y, 0) := by
  rw [glueProj, CylinderAttach.lift_cylMap, cylProj_mkBase]

/-! #### The base point of a point of `E(ρ|B₁)` -/

include hφ in
theorem exists_topPart (b : B) : ∃ a : topPart c s₁, s₀.proj (φ a) = b := by
  set e := (s₁.homeo.symm (c.top b)).out
  have he : s₁.proj e = c.top b := by
    rw [SpaceOver.proj, Quotient.out_eq, Homeomorph.apply_symm_apply]
  refine ⟨⟨e, b, congrArg Subtype.val he.symm⟩, ?_⟩
  have h := (hφ ⟨e, b, congrArg Subtype.val he.symm⟩).trans (congrArg Subtype.val he)
  exact congrArg Prod.fst (c.injective_onI h)

include hφ in
theorem exists_smul_eq_of_proj_eq {a a' : topPart c s₁} (h : s₀.proj (φ a) = s₀.proj (φ a')) :
    ∃ g : G, g • a = a' := by
  have h' : s₁.proj (a : E) = s₁.proj (a' : E) :=
    Subtype.ext ((hφ a).symm.trans ((congrArg (fun b => c.onI (b, 1)) h).trans (hφ a')))
  obtain ⟨g, hg⟩ :=
    mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact (s₁.homeo.injective h').symm))
  exact ⟨g, Subtype.ext hg⟩

theorem topIncl_smul (g : G) (a : topPart c s₁) : topIncl c s₁ (g • a) = g • topIncl c s₁ a :=
  rfl

variable [ContinuousConstSMul G E] [ContinuousConstSMul G F]

theorem glueProj_smul (g : G) (w : GlueSpace c s₁ φ) : glueProj hφ (g • w) = glueProj hφ w := by
  induction w using CylinderAttach.ind with
  | inl e => rw [CylinderAttach.smul_inlMap, glueProj_inlMap, glueProj_inlMap, s₁.proj_smul]
  | cyl m =>
    rw [CylinderAttach.smul_cylMap topIncl_smul]
    induction m using TauCeti.MappingCylinder.ind with
    | cyl q =>
      rw [TopComb.MappingCylinder.smul_mkCyl, glueProj_cylMap_mkCyl, glueProj_cylMap_mkCyl,
        φ.map_smul, s₀.proj_smul]
    | base y =>
      rw [TopComb.MappingCylinder.smul_mkBase, glueProj_cylMap_mkBase, glueProj_cylMap_mkBase,
        s₀.proj_smul]

omit [ContinuousConstSMul G F] in
include hφ in
theorem isOpenMap_topBase : IsOpenMap fun a : topPart c s₁ => s₀.proj (φ a) := by
  intro U hU
  obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
  have hO : IsOpen (s₁.proj '' U') := by
    rw [show s₁.proj '' U' = s₁.homeo '' (Quotient.mk _ '' U') from
      (image_image s₁.homeo (Quotient.mk _) U').symm]
    exact s₁.homeo.isOpenMap _ (MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ hU')
  convert hO.preimage c.top.continuous using 1
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, Subtype.ext (hφ a).symm⟩
  · rintro ⟨e, he, hb⟩
    have hea : e ∈ topPart c s₁ := ⟨b, congrArg Subtype.val hb.symm⟩
    refine ⟨⟨e, hea⟩, he, ?_⟩
    have h := (hφ ⟨e, hea⟩).trans (congrArg Subtype.val hb)
    exact congrArg Prod.fst (c.injective_onI h)

omit [ContinuousConstSMul G F] in
include hφ in
theorem isQuotientMap_topBase : IsQuotientMap fun a : topPart c s₁ => s₀.proj (φ a) :=
  IsOpenQuotientMap.isQuotientMap ⟨fun b => exists_topPart hφ b,
    s₀.continuous_proj.comp φ.continuous, isOpenMap_topBase hφ⟩

/-! #### The orbit space -/

/-- The orbit map `W/G → X`. -/
def glueOrbitMap : orbitRel.Quotient G (GlueSpace c s₁ φ) → X :=
  Quotient.lift (glueProj hφ) fun w w' h => by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 h)
    exact glueProj_smul hφ g w'

theorem continuous_glueOrbitMap : Continuous (glueOrbitMap hφ) :=
  continuous_quot_lift _ (glueProj hφ).continuous

/-- The inverse over `c(B × [0, 1])`: `(b, s) ↦ G [1 - s, a]` for `a` over `c(b, 1)`. -/
def collarOrbit (p : B × I) : orbitRel.Quotient G (GlueSpace c s₁ φ) :=
  Quotient.mk _ (CylinderAttach.cylMap _ _
    (mkCyl φ.toContinuousMap (σ p.2, (exists_topPart hφ p.1).choose)))

theorem collarOrbit_spec (a : topPart c s₁) (t : I) :
    collarOrbit hφ (s₀.proj (φ a), t) = Quotient.mk (orbitRel G (GlueSpace c s₁ φ))
      (CylinderAttach.cylMap _ _ (mkCyl φ.toContinuousMap (σ t, a))) := by
  obtain ⟨g, hg⟩ := exists_smul_eq_of_proj_eq hφ (exists_topPart hφ (s₀.proj (φ a))).choose_spec
  have h := quotient_mk_orbitRel_smul g (CylinderAttach.cylMap (topIncl c s₁) φ.toContinuousMap
    (mkCyl φ.toContinuousMap (σ t, (exists_topPart hφ (s₀.proj (φ a))).choose)))
  rw [CylinderAttach.smul_cylMap topIncl_smul, TopComb.MappingCylinder.smul_mkCyl, hg] at h
  exact h.symm

theorem continuous_collarOrbit : Continuous (collarOrbit hφ) := by
  refine (isQuotientMap_topBase hφ).continuous_lift_prod_left ?_
  have h : (fun p : topPart c s₁ × I => collarOrbit hφ (s₀.proj (φ p.1), p.2)) =
      fun p => Quotient.mk (orbitRel G (GlueSpace c s₁ φ))
        (CylinderAttach.cylMap _ _ (mkCyl φ.toContinuousMap (σ p.2, p.1))) :=
    funext fun p => collarOrbit_spec hφ p.1 p.2
  rw [h]
  exact continuous_quotient_mk'.comp ((CylinderAttach.cylMap _ _).continuous.comp
    ((mkCyl _).continuous.comp ((continuous_symm.comp continuous_snd).prodMk continuous_fst)))

open Classical in
/-- The inverse `X → W/G` of the orbit map. -/
def glueInv (x : X) : orbitRel.Quotient G (GlueSpace c s₁ φ) :=
  if hx : x ∈ c.regular then
    orbitSpaceMap (CylinderAttach.inlMap (topIncl c s₁) φ.toContinuousMap)
      (fun g e => (CylinderAttach.smul_inlMap g e).symm) (s₁.homeo.symm ⟨x, hx⟩)
  else collarOrbit hφ (c.mem_range_of_notMem_regular hx).choose

theorem glueInv_of_mem {x : X} (hx : x ∈ c.regular) :
    glueInv hφ x = orbitSpaceMap (CylinderAttach.inlMap (topIncl c s₁) φ.toContinuousMap)
      (fun g e => (CylinderAttach.smul_inlMap g e).symm) (s₁.homeo.symm ⟨x, hx⟩) :=
  dite_eq_left hx

theorem glueInv_onI (p : B × I) : glueInv hφ (c.onI p) = collarOrbit hφ p := by
  by_cases hx : c.onI p ∈ c.regular
  · rw [glueInv_of_mem hφ hx]
    obtain ⟨b, t⟩ := p
    obtain rfl := (c.onI_mem_regular_iff b t).1 hx
    obtain ⟨a, rfl⟩ := exists_topPart hφ b
    have ha : (⟨c.onI (s₀.proj (φ a), 1), hx⟩ : c.regular) = s₁.proj (a : E) :=
      Subtype.ext (hφ a)
    rw [ha, SpaceOver.proj, Homeomorph.symm_apply_apply, orbitSpaceMap_mk, collarOrbit_spec,
      symm_one, ← incl_apply, CylinderAttach.cylMap_incl]
    rfl
  · rw [glueInv, dite_eq_right hx]
    exact congrArg (collarOrbit hφ)
      (c.injective_onI (c.mem_range_of_notMem_regular hx).choose_spec)

theorem continuous_glueInv : Continuous (glueInv hφ) := by
  rw [← continuousOn_univ, ← c.regular_union_range]
  refine ContinuousOn.union_of_isClosed ?_ ?_ c.isClosed_regular c.isClosed_range_onI
  · rw [continuousOn_iff_continuous_domRestrict]
    have : c.regular.domRestrict (glueInv hφ) = fun x : c.regular =>
        orbitSpaceMap (CylinderAttach.inlMap (topIncl c s₁) φ.toContinuousMap)
          (fun g e => (CylinderAttach.smul_inlMap g e).symm) (s₁.homeo.symm x) :=
      funext fun x => glueInv_of_mem hφ x.2
    rw [this]
    exact (continuous_orbitSpaceMap (CylinderAttach.inlMap _ _).continuous _).comp
      s₁.homeo.symm.continuous
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (range c.onI).domRestrict (glueInv hφ) =
        collarOrbit hφ ∘ c.isEmbedding_onI.toHomeomorph.symm := by
      funext x
      obtain ⟨p, hp⟩ := c.isEmbedding_onI.toHomeomorph.surjective x
      rw [← hp, comp_apply, Homeomorph.symm_apply_apply, domRestrict_apply,
        IsEmbedding.toHomeomorph_apply_coe, glueInv_onI]
    rw [this]
    exact (continuous_collarOrbit hφ).comp (Homeomorph.continuous _)

theorem glueOrbitMap_collarOrbit (p : B × I) : glueOrbitMap hφ (collarOrbit hφ p) = c.onI p := by
  obtain ⟨b, t⟩ := p
  obtain ⟨a, rfl⟩ := exists_topPart hφ b
  rw [collarOrbit_spec]
  change glueProj hφ _ = _
  rw [glueProj_cylMap_mkCyl, symm_symm]

/-- **The orbit space of `W(ρ, σ, ψ)` is `X`.** -/
def glueHomeo : orbitRel.Quotient G (GlueSpace c s₁ φ) ≃ₜ X where
  toFun := glueOrbitMap hφ
  invFun := glueInv hφ
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h w =>
      induction w using CylinderAttach.ind with
      | inl e =>
        change glueInv hφ (glueProj hφ _) = _
        rw [glueProj_inlMap, glueInv_of_mem hφ (s₁.proj e).2]
        change orbitSpaceMap _ _ (s₁.homeo.symm (s₁.homeo (Quotient.mk _ e))) = _
        rw [Homeomorph.symm_apply_apply]
        rfl
      | cyl m =>
        change glueInv hφ (glueProj hφ _) = _
        induction m using TauCeti.MappingCylinder.ind with
        | cyl q =>
          obtain ⟨t, a⟩ := q
          rw [glueProj_cylMap_mkCyl, glueInv_onI, collarOrbit_spec, symm_symm]
        | base y =>
          rw [glueProj_cylMap_mkBase, glueInv_onI]
          obtain ⟨a, ha⟩ := exists_topPart hφ (s₀.proj y)
          rw [← ha, collarOrbit_spec, symm_zero, mkCyl_one]
          obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1
            (Quotient.exact (s₀.homeo.injective ha)))
          have hg' : g • y = φ.toContinuousMap a := hg
          rw [← hg', ← TopComb.MappingCylinder.smul_mkBase,
            ← CylinderAttach.smul_cylMap topIncl_smul]
          exact quotient_mk_orbitRel_smul g _
  right_inv x := by
    by_cases hx : x ∈ c.regular
    · rw [glueInv_of_mem hφ hx]
      obtain ⟨e, he⟩ := Quotient.mk_surjective (s₁.homeo.symm ⟨x, hx⟩)
      rw [← he, orbitSpaceMap_mk]
      change (s₁.proj e : X) = x
      rw [SpaceOver.proj, he, Homeomorph.apply_symm_apply]
    · obtain ⟨p, rfl⟩ := c.mem_range_of_notMem_regular hx
      rw [glueInv_onI, glueOrbitMap_collarOrbit]
  continuous_toFun := continuous_glueOrbitMap hφ
  continuous_invFun := continuous_glueInv hφ

theorem orbitTypeOf_cylMap_mkCyl {t : I} (ht : (t : ℝ) < 1) (a : topPart c s₁) :
    orbitTypeOf G (CylinderAttach.cylMap (topIncl c s₁) φ.toContinuousMap
      (mkCyl φ.toContinuousMap (t, a))) = orbitTypeOf G (a : E) := by
  rw [orbitTypeOf, CylinderAttach.stabilizer_cylMap topIncl_smul Subtype.val_injective,
    CylinderAttach.stabilizer_mkCyl_of_lt ht, SubMulAction.stabilizer_of_subMul]
  rfl

variable (hτ : ∀ b (t : I), 0 < t → τ (c.onI (b, t)) = τ (c.onI (b, 1)))

include hτ in
theorem orbitTypeOf_glue (w : GlueSpace c s₁ φ) : orbitTypeOf G w = τ (glueProj hφ w) := by
  induction w using CylinderAttach.ind with
  | inl e =>
    rw [orbitTypeOf, CylinderAttach.stabilizer_inlMap, ← orbitTypeOf, s₁.orbitTypeOf_eq]
    rfl
  | cyl m =>
    induction m using TauCeti.MappingCylinder.ind with
    | cyl q =>
      obtain ⟨t, a⟩ := q
      by_cases ht : t = 1
      · subst ht
        rw [mkCyl_one, orbitTypeOf, CylinderAttach.stabilizer_cylMap topIncl_smul
          Subtype.val_injective, CylinderAttach.stabilizer_mkBase, ← orbitTypeOf,
          s₀.orbitTypeOf_eq, glueProj_cylMap_mkBase]
      · have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h)
        rw [orbitTypeOf_cylMap_mkCyl ht', s₁.orbitTypeOf_eq, glueProj_cylMap_mkCyl,
          hτ _ _ (by rw [← coe_pos, coe_symm_eq]; linarith), hφ]
    | base y =>
      rw [orbitTypeOf, CylinderAttach.stabilizer_cylMap topIncl_smul Subtype.val_injective,
        CylinderAttach.stabilizer_mkBase, ← orbitTypeOf, s₀.orbitTypeOf_eq,
        glueProj_cylMap_mkBase]

include hτ in
/-- **`W(ρ, σ, ψ)` is a `G`-space over `X`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 247). -/
def glueSpaceOver : SpaceOver τ (GlueSpace c s₁ φ) where
  homeo := glueHomeo hφ
  orbitStructure_homeo q := by
    induction q using Quotient.inductionOn with
    | h w => exact (orbitTypeOf_glue hφ hτ w).symm

theorem glueSpaceOver_proj (w : GlueSpace c s₁ φ) :
    (glueSpaceOver hφ hτ).proj w = glueProj hφ w :=
  rfl

end Glue

end TopComb

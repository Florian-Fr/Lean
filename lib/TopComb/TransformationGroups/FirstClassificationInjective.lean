module

public import TopComb.TransformationGroups.SpaceOverPartsCylinder

/-!
# The First Classification Theorem: equivalent spaces `W(ρ, σ, ψ)`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.5
(pp. 248–251). Let `G` be a compact Lie group, `X` a hereditarily paracompact space with a collar
`c : B × [0, 2] → X`, `E` a `G`-space over `X₁` (the regular bundle `ρ`) and `F` a `G`-space over
`B` (the singular bundle `σ`). For equivariant maps `ψ, ψ' : E(ρ|B₁) → F` over `B`, the `G`-spaces
`W(ρ, σ, ψ)` and `W(ρ, σ, ψ')` are equivalent over `X` exactly when there are self-equivalences
`μ` of `E` over `X₁` and `θ` of `F` over `B` such that `ψ' ∘ μ|` and `θ ∘ ψ` are equivariantly
homotopic over `B` (`TopComb.glueSpaceOver_equivalent_iff`): `ψ` and `ψ'` lie in one orbit of
the action `Θ₀` of the book on equivariant homotopy classes (`TopComb.AttachingOrbitRel`).

**Proof.** If `ψ' ∘ μ| ≃ θ ∘ ψ`, then `W(ψ) ≅ W(θ ∘ ψ)` (by `θ` on the base of the mapping
cylinder), `W(θ ∘ ψ) ≅ W(ψ' ∘ μ|)` (homotopy invariance) and `W(ψ' ∘ μ|) ≅ W(ψ')` (by `μ` on `E`).
Conversely, let `f : W(ψ) ≅ W(ψ')` be an equivalence over `X`. It carries `E` onto `E`, the
mapping cylinder `M_ψ` onto `M_ψ'` and the base `F` onto `F`, since these are the parts over
`X₁`, over the collar and over the boundary, all closed subspaces. Put `μ = f|E`, `ν = f|M_ψ`,
`θ = f|F` and let `r : M_ψ' → F` be the retraction to the base. Then `Γ(t, a) = r ν [t, a]` is an
equivariant homotopy over `B` from `ψ' ∘ μ|` (at `t = 0`) to `θ ∘ ψ` (at `t = 1`). This replaces
the route of the book through Theorem V.3.3 and Corollary V.4.1.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti TauCeti.MappingCylinder unitInterval

namespace TopComb

variable {G : Type*} [Group G]
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {c : BoundaryCollar B X}
  {τ : X → OrbitType G}
  {E F : Type*} [TopologicalSpace E] [MulAction G E] [TopologicalSpace F] [MulAction G F]

variable (c) in
/-- **The orbit relation of `Θ₀`** (Bredon, *Introduction to Compact Transformation Groups*,
pp. 248–249) on equivariant maps `ψ, ψ' : E(ρ|B₁) → F` over `B`: there are a self-equivalence
`μ` of `E` over `X₁`, a self-equivalence `θ` of `F` over `B` and an equivariant homotopy over `B`
from `ψ' ∘ μ|` to `θ ∘ ψ`. (The book writes `ψ' ∘ μ|` and `θ ∘ ψ` in left-to-right order as
`μ'ψ'` and `ψθ`.) -/
def AttachingOrbitRel (s₁ : SpaceOver (fun x : c.regular => τ x) E)
    (s₀ : SpaceOver (fun b => τ (c.onI (b, 0))) F) (ψ ψ' : EquivariantMap G (topPart c s₁) F) :
    Prop :=
  ∃ (μ : EquivariantHomeomorph G E E) (hμ : ∀ e, s₁.proj (μ e) = s₁.proj e)
    (θ : EquivariantHomeomorph G F F) (_ : ∀ y, s₀.proj (θ y) = s₀.proj y)
    (Γ : EquivariantHomotopy (ψ'.comp (topPartMap μ.toEquivariantMap hμ))
      (θ.toEquivariantMap.comp ψ)), ∀ t a, c.onI (s₀.proj (Γ (t, a)), 1) = s₁.proj a

variable {s₁ : SpaceOver (fun x : c.regular => τ x) E}
  {s₀ : SpaceOver (fun b => τ (c.onI (b, 0))) F}
  {ψ ψ' : EquivariantMap G (topPart c s₁) F}
  (hψ : ∀ a, c.onI (s₀.proj (ψ a), 1) = s₁.proj a)
  (hψ' : ∀ a, c.onI (s₀.proj (ψ' a), 1) = s₁.proj a)
  (hτ : ∀ b (t : I), 0 < t → τ (c.onI (b, t)) = τ (c.onI (b, 1)))

/-! ### From an equivalence to the orbit relation -/

section Restrictions

variable {f : GlueSpace c s₁ ψ → GlueSpace c s₁ ψ'}
  (hf : ∀ w, glueProj hψ' (f w) = glueProj hψ w)

include hf in
theorem mem_range_cylMap_of_over (m : TauCeti.MappingCylinder ψ.toContinuousMap) :
    f (CylinderAttach.cylMap _ _ m) ∈
      range (CylinderAttach.cylMap (topIncl c s₁) ψ'.toContinuousMap) := by
  rw [mem_range_cylMap_iff hψ', hf]
  exact (mem_range_cylMap_iff hψ _).1 ⟨m, rfl⟩

include hf in
theorem mem_range_inlMap_of_over (e : E) :
    f (CylinderAttach.inlMap _ _ e) ∈
      range (CylinderAttach.inlMap (topIncl c s₁) ψ'.toContinuousMap) := by
  rw [mem_range_inlMap_iff hψ', hf, glueProj_inlMap]
  exact (s₁.proj e).2

variable (hfc : Continuous f)

/-- The restriction `M_ψ → M_ψ'` of a map over `X`. -/
def cylRestrict : C(TauCeti.MappingCylinder ψ.toContinuousMap,
    TauCeti.MappingCylinder ψ'.toContinuousMap) :=
  ⟨fun m => (CylinderAttach.isClosedEmbedding_cylMap isClosedEmbedding_topIncl).isEmbedding
      |>.toHomeomorph.symm ⟨f (CylinderAttach.cylMap _ _ m), mem_range_cylMap_of_over hψ hψ' hf m⟩,
    (Homeomorph.continuous _).comp ((hfc.comp (CylinderAttach.cylMap _ _).continuous).subtype_mk
      _)⟩

theorem cylMap_cylRestrict (m : TauCeti.MappingCylinder ψ.toContinuousMap) :
    CylinderAttach.cylMap _ _ (cylRestrict hψ hψ' hf hfc m) = f (CylinderAttach.cylMap _ _ m) :=
  congrArg Subtype.val ((CylinderAttach.isClosedEmbedding_cylMap (i := topIncl c s₁)
    (ψ := ψ'.toContinuousMap) isClosedEmbedding_topIncl).isEmbedding.toHomeomorph.apply_symm_apply
    ⟨f (CylinderAttach.cylMap _ _ m), mem_range_cylMap_of_over hψ hψ' hf m⟩)

/-- The restriction `E → E` of a map over `X`. -/
def inlRestrict : C(E, E) :=
  ⟨fun e => (CylinderAttach.isClosedEmbedding_inlMap (i := topIncl c s₁)
      (ψ := ψ'.toContinuousMap)).isEmbedding.toHomeomorph.symm
      ⟨f (CylinderAttach.inlMap _ _ e), mem_range_inlMap_of_over hψ hψ' hf e⟩,
    (Homeomorph.continuous _).comp ((hfc.comp (CylinderAttach.inlMap _ _).continuous).subtype_mk
      _)⟩

theorem inlMap_inlRestrict (e : E) :
    CylinderAttach.inlMap _ _ (inlRestrict hψ hψ' hf hfc e) = f (CylinderAttach.inlMap _ _ e) :=
  congrArg Subtype.val ((CylinderAttach.isClosedEmbedding_inlMap (i := topIncl c s₁)
    (ψ := ψ'.toContinuousMap)).isEmbedding.toHomeomorph.apply_symm_apply
    ⟨f (CylinderAttach.inlMap _ _ e), mem_range_inlMap_of_over hψ hψ' hf e⟩)

theorem proj_inlRestrict (e : E) : s₁.proj (inlRestrict hψ hψ' hf hfc e) = s₁.proj e := by
  apply Subtype.ext
  rw [← glueProj_inlMap hψ', inlMap_inlRestrict, hf, glueProj_inlMap]

/-- The restriction `F → F` of a map over `X`: `y ↦ r ν y`. -/
def baseRestrict : C(F, F) :=
  (proj ψ'.toContinuousMap).comp ((cylRestrict hψ hψ' hf hfc).comp (mkBase ψ.toContinuousMap))

theorem proj_cylRestrict (m : TauCeti.MappingCylinder ψ.toContinuousMap) :
    s₀.proj (proj ψ'.toContinuousMap (cylRestrict hψ hψ' hf hfc m)) =
      s₀.proj (proj ψ.toContinuousMap m) := by
  have h := (glueProj_cylMap hψ' (cylRestrict hψ hψ' hf hfc m)).symm.trans
    (((congrArg (glueProj hψ') (cylMap_cylRestrict hψ hψ' hf hfc m)).trans
      (hf _)).trans (glueProj_cylMap hψ m))
  exact BoundaryCollar.onI_injective_fst h

theorem proj_baseRestrict (y : F) : s₀.proj (baseRestrict hψ hψ' hf hfc y) = s₀.proj y :=
  (proj_cylRestrict hψ hψ' hf hfc (mkBase _ y)).trans (by rw [proj_mkBase])

end Restrictions

variable [ContinuousConstSMul G E] [ContinuousConstSMul G F] [TopologicalSpace G]

/-- **An equivalence `W(ρ, σ, ψ) ≅ W(ρ, σ, ψ')` over `X` relates `ψ` and `ψ'`** (Bredon,
*Introduction to Compact Transformation Groups*, Theorem V.5.1, p. 249, injectivity). For a
compact group `G`, put `μ = f|E`, `θ = f|F` and `Γ(t, a) = r f [t, a]`, `r : M_ψ' → F` the
retraction to the base: `Γ` is an equivariant homotopy over `B` from `ψ' ∘ μ|` to `θ ∘ ψ`. -/
theorem attachingOrbitRel_of_equivalent [IsTopologicalGroup G] [CompactSpace G]
    [ContinuousSMul G E] [ContinuousSMul G F] [T2Space E] [T2Space F]
    (h : (glueSpaceOver hψ hτ).Equivalent (glueSpaceOver hψ' hτ)) :
    AttachingOrbitRel c s₁ s₀ ψ ψ' := by
  obtain ⟨f, hf⟩ := h
  have hf' : ∀ w, glueProj hψ' (f w) = glueProj hψ w := hf
  have hfc : Continuous f := f.continuous
  set ν := cylRestrict hψ hψ' hf' hfc
  have hν : ∀ m, CylinderAttach.cylMap _ _ (ν m) = f (CylinderAttach.cylMap _ _ m) :=
    cylMap_cylRestrict hψ hψ' hf' hfc
  have hinj := CylinderAttach.injective_cylMap (i := topIncl c s₁) (ψ := ψ'.toContinuousMap)
    Subtype.val_injective
  have hνs : ∀ (g : G) m, ν (g • m) = g • ν m := fun g m => hinj (by
    rw [hν, ← CylinderAttach.smul_cylMap topIncl_smul, ← CylinderAttach.smul_cylMap topIncl_smul,
      f.map_smul, hν])
  -- the self-equivalence `μ = f|E` of `E` over `X₁`
  set μ₀ := inlRestrict hψ hψ' hf' hfc
  have hμs : ∀ (g : G) e, μ₀ (g • e) = g • μ₀ e := fun g e =>
    CylinderAttach.injective_inlMap (i := topIncl c s₁) (ψ := ψ'.toContinuousMap) (by
      rw [inlMap_inlRestrict, ← CylinderAttach.smul_inlMap, ← CylinderAttach.smul_inlMap,
        f.map_smul, inlMap_inlRestrict])
  obtain ⟨μ, hμe⟩ := SpaceOver.exists_equivariantHomeomorph_of_map s₁ s₁ ⟨μ₀, hμs⟩
    (proj_inlRestrict hψ hψ' hf' hfc)
  have hμ : ∀ e, s₁.proj (μ e) = s₁.proj e := fun e => by
    rw [hμe]
    exact proj_inlRestrict hψ hψ' hf' hfc e
  -- the self-equivalence `θ = f|F` of `F` over `B`
  set θ₀ := baseRestrict hψ hψ' hf' hfc
  have hθs : ∀ (g : G) y, θ₀ (g • y) = g • θ₀ y := fun g y => by
    change proj _ (ν (mkBase _ (g • y))) = g • proj _ (ν (mkBase _ y))
    rw [MappingCylinder.mkBase_smul, hνs, MappingCylinder.proj_smul]
  obtain ⟨θ, hθe⟩ := SpaceOver.exists_equivariantHomeomorph_of_map s₀ s₀ ⟨θ₀, hθs⟩
    (proj_baseRestrict hψ hψ' hf' hfc)
  have hθ : ∀ y, s₀.proj (θ y) = s₀.proj y := fun y => by
    rw [hθe]
    exact proj_baseRestrict hψ hψ' hf' hfc y
  -- the homotopy `Γ(t, a) = r ν [t, a]`
  have hzero : ∀ a, ν (incl _ a) = incl _ (topPartMap μ.toEquivariantMap hμ a) := fun a => by
    apply hinj
    rw [hν, CylinderAttach.cylMap_incl, CylinderAttach.cylMap_incl,
      ← inlMap_inlRestrict hψ hψ' hf' hfc]
    change _ = CylinderAttach.inlMap _ _ (μ (a : E))
    rw [hμe]
    rfl
  let Γ : EquivariantHomotopy (ψ'.comp (topPartMap μ.toEquivariantMap hμ))
      (θ.toEquivariantMap.comp ψ) :=
    { toFun := fun p => proj ψ'.toContinuousMap (ν (mkCyl ψ.toContinuousMap p))
      continuous_toFun := (proj _).continuous.comp (ν.continuous.comp (mkCyl _).continuous)
      map_zero_left := fun a => by
        change proj _ (ν (mkCyl _ (0, a))) = _
        rw [← incl_apply, hzero, incl_apply, proj_mkCyl]
        rfl
      map_one_left := fun a => by
        change proj _ (ν (mkCyl _ (1, a))) = θ (ψ a)
        rw [mkCyl_one, hθe]
        rfl
      prop' := fun t g a => by
        change proj _ (ν (mkCyl _ (t, g • a))) = g • proj _ (ν (mkCyl _ (t, a)))
        rw [← MappingCylinder.smul_mkCyl, hνs, MappingCylinder.proj_smul] }
  refine ⟨μ, hμ, θ, hθ, Γ, fun t a => ?_⟩
  change c.onI (s₀.proj (proj _ (ν (mkCyl _ (t, a)))), 1) = s₁.proj a
  rw [proj_cylRestrict, proj_mkCyl]
  exact hψ a

/-! ### From the orbit relation to an equivalence -/

/-- **Spaces `W(ρ, σ, ψ)` for maps in one `Θ₀`-orbit are equivalent over `X`** (Bredon,
*Introduction to Compact Transformation Groups*, pp. 247–249). Let `G` be a compact Lie group and
`X` hereditarily paracompact. If `ψ' ∘ μ|` is equivariantly homotopic over `B` to `θ ∘ ψ` for
self-equivalences `μ` of `E` over `X₁` and `θ` of `F` over `B`, then `W(ρ, σ, ψ)` and
`W(ρ, σ, ψ')` are equivalent over `X`. -/
theorem equivalent_of_attachingOrbitRel [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : HereditarilyParacompact X)
    [ContinuousSMul G E] [ContinuousSMul G F] [T2Space E] [T2Space F]
    (h : AttachingOrbitRel c s₁ s₀ ψ ψ') :
    (glueSpaceOver hψ hτ).Equivalent (glueSpaceOver hψ' hτ) := by
  have := hG.isTopologicalGroup
  obtain ⟨μ, hμ, θ, hθ, Γ, hΓ⟩ := h
  have hθψ : ∀ a, c.onI (s₀.proj ((θ.toEquivariantMap.comp ψ) a), 1) = s₁.proj a := fun a => by
    change c.onI (s₀.proj (θ (ψ a)), 1) = _
    rw [hθ]
    exact hψ a
  have e₁ : (glueSpaceOver hψ hτ).Equivalent (glueSpaceOver hθψ hτ) :=
    glueSpaceOver_equivalent_of_maps hψ hθψ hτ (EquivariantMap.id G E) (fun _ => rfl)
      θ.toEquivariantMap hθ fun _ => rfl
  have e₂ := glueSpaceOver_equivalent_of_homotopy hG hX hΓ hτ
  have e₃ : (glueSpaceOver (homotopy_over_zero hΓ) hτ).Equivalent (glueSpaceOver hψ' hτ) :=
    glueSpaceOver_equivalent_of_maps (homotopy_over_zero hΓ) hψ' hτ μ.toEquivariantMap hμ
      (EquivariantMap.id G F) (fun _ => rfl) fun _ => rfl
  exact e₁.trans (e₂.symm.trans e₃)

/-- **Theorem V.5.1, injectivity** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.5.1, p. 249). Let `G` be a compact Lie group and `X` hereditarily paracompact with a
collar. The `G`-spaces `W(ρ, σ, ψ)` and `W(ρ, σ, ψ')` over `X` are equivalent over `X` exactly
when `ψ` and `ψ'` lie in one orbit of `Θ₀`: there are self-equivalences `μ` of `E` over `X₁` and
`θ` of `F` over `B` such that `ψ' ∘ μ|` and `θ ∘ ψ` are equivariantly homotopic over `B`. -/
theorem glueSpaceOver_equivalent_iff [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : HereditarilyParacompact X)
    [ContinuousSMul G E] [ContinuousSMul G F] [T2Space E] [T2Space F] :
    (glueSpaceOver hψ hτ).Equivalent (glueSpaceOver hψ' hτ) ↔ AttachingOrbitRel c s₁ s₀ ψ ψ' :=
  have := hG.isTopologicalGroup
  ⟨attachingOrbitRel_of_equivalent hψ hψ' hτ, equivalent_of_attachingOrbitRel hψ hψ' hτ hG hX⟩

end TopComb

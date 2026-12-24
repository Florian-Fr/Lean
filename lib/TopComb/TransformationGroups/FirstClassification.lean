module

public import TopComb.TransformationGroups.FirstClassificationInjective
public import TopComb.TransformationGroups.TubeTheoremAssembly

/-!
# The First Classification Theorem

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Theorem V.5.1
(p. 249). Let `G` be a compact Lie group and `X` a hereditarily paracompact space with a collar
`c : B × [0, 2] → X` of its boundary `B`, with an orbit structure of type `G/K` on `B` and `G/H`
on `X - B`. Every `G`-space `W` over `X` with regular bundle `ρ` (a `G`-space `E` over
`X₁ = X - c(B × [0, 1))`) and singular bundle `σ` (a `G`-space `F` over `B`) is equivalent over
`X` to some `W(ρ, σ, ψ)` (`TopComb.exists_glueSpaceOver_equivalent`), and
`TopComb.glueSpaceOver_equivalent_iff` decides when two of them are equivalent.

The base `B` is connected, or more generally the disjoint union of clopen connected pieces
`κ⁻¹(i)` of a map `κ : B → ι` to a discrete space, with orbit types `G/K_i`, `G/H_i` over the
pieces (`TopComb.exists_glueSpaceOver_equivalent_of_pieces`).

**Proof.** By the Tube Theorem V.4.2 the part of `W` over the collar `c(T × [0, 1])` of a piece
`T` is equivalent over `I × T` to a mapping cylinder `M_φ` of an equivariant map `φ : A → Y`.
Its top `A` is identified with the part of `E` over `c(T × {1})`, so the cylinder lines give an
equivariant homotopy `H : I × E(ρ|B₁) → W` with `H(0, a) = a` along the collar lines
(`TopComb.exists_collarHomotopy_of_cylinder`). These paste over the pieces, and with
`ψ = H(1, ·)` (followed by `W|B ≅ F`) the maps `E → W`, `[t, a] ↦ H(t, a)` and `F ≅ W|B ⊆ W`
define an equivariant map `W(ρ, σ, ψ) → W` over `X`, an equivalence since `G` is compact
(`TopComb.exists_glueSpaceOver_equivalent_of_collarHomotopy`).
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti TauCeti.MappingCylinder unitInterval

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G]
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {c : BoundaryCollar B X}
  {τ : X → OrbitType G}
  {E F : Type*} [TopologicalSpace E] [MulAction G E] [TopologicalSpace F] [MulAction G F]
  {s₁ : SpaceOver (fun x : c.regular => τ x) E} {s₀ : SpaceOver (fun b => τ (c.onI (b, 0))) F}

variable (c s₁) in
/-- **The part of `E(ρ|B₁)` over `c(T × {1})`** for a subset `T ⊆ B`. -/
def topPartOn (T : Set B) : SubMulAction G (topPart c s₁) where
  carrier := {a | topBase c s₁ a ∈ T}
  smul_mem' g a ha := by
    change topBase c s₁ (g • a) ∈ T
    rw [topBase_smul]
    exact ha

omit [TopologicalSpace G] in
theorem mem_topPartOn {T : Set B} {a : topPart c s₁} :
    a ∈ topPartOn c s₁ T ↔ topBase c s₁ a ∈ T :=
  Iff.rfl

omit [TopologicalSpace G] in
/-- Points `c(b, t)` with `t ≠ 0` lie off the boundary `B = c(B × 0)`. -/
theorem BoundaryCollar.orbitStructure_collar {H : Subgroup G}
    (hH : ∀ x ∉ range c.bottom, τ x = OrbitType.mk H) (b : B) (t : I) (ht : t ≠ 0) :
    τ (c.onI (b, t)) = OrbitType.mk H :=
  hH _ fun ⟨_, hb'⟩ => ht (congrArg Prod.snd (c.isEmbedding_onI.injective hb')).symm

omit [TopologicalSpace G] in
/-- The orbit structure is constant along the collar lines `c({b} × (0, 1])` when it has one type
`G/H` off the boundary. -/
theorem BoundaryCollar.orbitStructure_collar_eq {H : Subgroup G}
    (hH : ∀ x ∉ range c.bottom, τ x = OrbitType.mk H) :
    ∀ b (t : I), 0 < t → τ (c.onI (b, t)) = τ (c.onI (b, 1)) := fun b t ht =>
  (BoundaryCollar.orbitStructure_collar hH b t ht.ne').trans
    (BoundaryCollar.orbitStructure_collar hH b 1 one_ne_zero).symm

omit [TopologicalSpace G] in
/-- The orbit structure is constant along the collar lines `c({b} × (0, 1])` when it has one
type `G/H_i` off the boundary on each piece. -/
theorem collar_orbitStructure {ι : Type*} {κ : B → ι} {H : ι → Subgroup G}
    (hH : ∀ b (t : I), t ≠ 0 → τ (c.onI (b, t)) = OrbitType.mk (H (κ b))) :
    ∀ b (t : I), 0 < t → τ (c.onI (b, t)) = τ (c.onI (b, 1)) := fun b t ht =>
  (hH b t ht.ne').trans (hH b 1 one_ne_zero).symm

variable {W : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] {s : SpaceOver τ W}

theorem proj_regular_symm {εr : EquivariantHomeomorph G (s.part c.regular) E}
    (hεr : ∀ w, s₁.proj (εr w) = (s.restrict c.regular).proj w) (e : E) :
    s.proj (εr.symm e : W) = s₁.proj e := by
  have h := hεr (εr.symm e)
  rw [EquivariantHomeomorph.apply_symm_apply] at h
  exact (congrArg Subtype.val h).symm

theorem singularPart_proj_symm {ζ : EquivariantHomeomorph G (s.part (range c.bottom)) F}
    (hζ : ∀ w, s₀.proj (ζ w) = (s.singularPart c).proj w) (y : F) :
    (s.singularPart c).proj (ζ.symm y) = s₀.proj y := by
  rw [← hζ, EquivariantHomeomorph.apply_symm_apply]

/-! ### From a homotopy along the collar lines to an equivalence -/

section CollarHomotopy

variable [ContinuousSMul G E] [ContinuousSMul G F]
  (εr : EquivariantHomeomorph G (s.part c.regular) E)
  (hεr : ∀ w, s₁.proj (εr w) = (s.restrict c.regular).proj w)
  (ζ : EquivariantHomeomorph G (s.part (range c.bottom)) F)
  (hζ : ∀ w, s₀.proj (ζ w) = (s.singularPart c).proj w)
  (H : C(I × topPart c s₁, W)) (hH₀ : ∀ a, H (0, a) = (εr.symm a : W))
  (hHs : ∀ t (g : G) a, H (t, g • a) = g • H (t, a))
  (hHp : ∀ t a, s.proj (H (t, a)) = c.onI (topBase c s₁ a, σ t))

omit [TopologicalSpace G] [ContinuousSMul G W] [ContinuousSMul G E] in
include hHp in
theorem collarHomotopy_mem_part_bottom (a : topPart c s₁) : H (1, a) ∈ s.part (range c.bottom) :=
  ⟨topBase c s₁ a, by rw [c.bottom_apply, ← symm_one, ← hHp]⟩

/-- The attaching map `ψ = H(1, ·)`, followed by `W|B ≅ F`. -/
def collarAttaching : EquivariantMap G (topPart c s₁) F where
  toFun a := ζ ⟨H (1, a), collarHomotopy_mem_part_bottom H hHp a⟩
  continuous_toFun := ζ.continuous.comp
    ((H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _)
  map_smul' g a := by
    change ζ ⟨H (1, g • a), _⟩ = g • ζ ⟨H (1, a), _⟩
    rw [← ζ.map_smul]
    exact congrArg ζ (Subtype.ext (hHs 1 g a))

omit [ContinuousSMul G E] [ContinuousSMul G F] in
include hζ in
theorem collarAttaching_over (a : topPart c s₁) :
    c.onI (s₀.proj (collarAttaching ζ H hHs hHp a), 1) = s₁.proj a := by
  change c.onI (s₀.proj (ζ _), 1) = _
  rw [hζ, SpaceOver.singularPart_proj_eq s c (b := topBase c s₁ a)
    (by rw [hHp, symm_one]), onI_topBase]

variable (hτ : ∀ b (t : I), 0 < t → τ (c.onI (b, t)) = τ (c.onI (b, 1)))

/-- The map `W(ρ, σ, ψ) → W` of `E ≅ W|X₁`, `[t, a] ↦ H(t, a)` and `F ≅ W|B`. -/
def collarGlueMap : C(GlueSpace c s₁ (collarAttaching ζ H hHs hHp), W) :=
  CylinderAttach.lift ⟨fun e => (εr.symm e : W), continuous_subtype_val.comp εr.symm.continuous⟩
    (TauCeti.MappingCylinder.lift H
      ⟨fun y => (ζ.symm y : W), continuous_subtype_val.comp ζ.symm.continuous⟩ fun a => by
        change H (1, a) = ((ζ.symm (ζ ⟨H (1, a), _⟩) : s.part (range c.bottom)) : W)
        rw [EquivariantHomeomorph.symm_apply_apply]) fun a => by
    rw [incl_apply, TauCeti.MappingCylinder.lift_mkCyl, hH₀]
    rfl

omit [ContinuousSMul G W] in
include hH₀ hHs in
theorem collarGlueMap_smul (g : G) (w : GlueSpace c s₁ (collarAttaching ζ H hHs hHp)) :
    collarGlueMap εr ζ H hH₀ hHs hHp (g • w) = g • collarGlueMap εr ζ H hH₀ hHs hHp w := by
  induction w using CylinderAttach.ind with
  | inl e =>
    rw [CylinderAttach.smul_inlMap]
    change ((εr.symm (g • e) : s.part c.regular) : W) = g • ((εr.symm e : s.part c.regular) : W)
    rw [εr.symm.map_smul]
    rfl
  | cyl m =>
    rw [CylinderAttach.smul_cylMap topIncl_smul, collarGlueMap, CylinderAttach.lift_cylMap,
      CylinderAttach.lift_cylMap]
    induction m using TauCeti.MappingCylinder.ind with
    | cyl q =>
      obtain ⟨t, a⟩ := q
      rw [MappingCylinder.smul_mkCyl, TauCeti.MappingCylinder.lift_mkCyl,
        TauCeti.MappingCylinder.lift_mkCyl, hHs]
    | base y =>
      rw [MappingCylinder.smul_mkBase, TauCeti.MappingCylinder.lift_mkBase,
        TauCeti.MappingCylinder.lift_mkBase]
      change ((ζ.symm (g • y) : s.part (range c.bottom)) : W) =
        g • ((ζ.symm y : s.part (range c.bottom)) : W)
      rw [ζ.symm.map_smul]
      rfl

omit [ContinuousSMul G E] [ContinuousSMul G F] in
include hεr hζ in
theorem proj_collarGlueMap (w : GlueSpace c s₁ (collarAttaching ζ H hHs hHp)) :
    s.proj (collarGlueMap εr ζ H hH₀ hHs hHp w) =
      glueProj (collarAttaching_over ζ hζ H hHs hHp) w := by
  induction w using CylinderAttach.ind with
  | inl e =>
    rw [glueProj_inlMap]
    exact proj_regular_symm hεr e
  | cyl m =>
    rw [collarGlueMap, CylinderAttach.lift_cylMap]
    induction m using TauCeti.MappingCylinder.ind with
    | cyl q =>
      obtain ⟨t, a⟩ := q
      rw [TauCeti.MappingCylinder.lift_mkCyl, glueProj_cylMap_mkCyl, hHp,
        proj_apply_eq_topBase (collarAttaching_over ζ hζ H hHs hHp)]
    | base y =>
      rw [TauCeti.MappingCylinder.lift_mkBase, glueProj_cylMap_mkBase]
      change s.proj ((ζ.symm y : s.part (range c.bottom)) : W) = _
      rw [← SpaceOver.onI_singularPart_proj, singularPart_proj_symm hζ]

include hεr hζ hH₀ hHs hHp in
/-- **A homotopy along the collar lines gives an equivalence with some `W(ρ, σ, ψ)`.** Let `G`
be compact, `W` a Hausdorff `G`-space over `X` with equivalences `W|X₁ ≅ E` over `X₁` and
`W|B ≅ F` over `B`, and `H : I × E(ρ|B₁) → W` an equivariant homotopy starting at the inclusion
`E(ρ|B₁) ⊆ E ≅ W|X₁ ⊆ W` with `H(t, a)` over `c(b, 1 - t)` for `a` over `c(b, 1)`. Then
`W` is equivalent over `X` to `W(ρ, σ, ψ)` for `ψ = H(1, ·)`. -/
theorem exists_glueSpaceOver_equivalent_of_collarHomotopy [IsTopologicalGroup G]
    [CompactSpace G] [T2Space E] [T2Space F] [T2Space W] :
    ∃ (ψ : EquivariantMap G (topPart c s₁) F) (hψ : ∀ a, c.onI (s₀.proj (ψ a), 1) = s₁.proj a),
      (glueSpaceOver hψ hτ).Equivalent s :=
  ⟨collarAttaching ζ H hHs hHp, collarAttaching_over ζ hζ H hHs hHp,
    SpaceOver.equivalent_of_map _ s
      ⟨collarGlueMap εr ζ H hH₀ hHs hHp, collarGlueMap_smul εr ζ H hH₀ hHs hHp⟩
      (proj_collarGlueMap εr hεr ζ hζ H hH₀ hHs hHp)⟩

end CollarHomotopy

/-! ### A homotopy along the collar lines from a mapping cylinder -/

section Cylinder

/-- **The cylinder lines of a mapping cylinder over the collar.** Let the part of `W` over the
collar `c(T × [0, 1])` of `T ⊆ B` be equivalent over `I × T` to the mapping cylinder `M_φ` of an
equivariant map `φ : A → Y`: the point `m` lies over `(1 - height m, p(r m))`, `r` the retraction
to the base `Y`. Then there is an equivariant homotopy `H : I × E(ρ|c(T × {1})) → W`, starting
at the inclusion `E ≅ W|X₁ ⊆ W`, with `H(t, a)` over `c(b, 1 - t)` for `a` over `c(b, 1)`. -/
theorem exists_collarHomotopy_of_cylinder (εr : EquivariantHomeomorph G (s.part c.regular) E)
    (hεr : ∀ w, s₁.proj (εr w) = (s.restrict c.regular).proj w) (T : Set B)
    {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y] [MulAction G A] [MulAction G Y]
    [ContinuousConstSMul G A] [ContinuousConstSMul G Y] (φ : EquivariantMap G A Y)
    (Fm : TauCeti.MappingCylinder φ.toContinuousMap ≃ₜ s.part (range (c.collarMapOn T)))
    (hFs : ∀ (g : G) m, Fm (g • m) = g • Fm m) (pY : Y → T)
    (hFp : ∀ m, (s.collarPartOn c T).proj (Fm m) =
      (σ (MappingCylinder.height _ m), pY (proj _ m))) :
    ∃ H : C(I × topPartOn c s₁ T, W),
      (∀ a, H (0, a) = (εr.symm ((a : topPart c s₁) : E) : W)) ∧
      (∀ t (g : G) a, H (t, g • a) = g • H (t, a)) ∧
      ∀ t a, s.proj (H (t, a)) = c.onI (topBase c s₁ a, σ t) := by
  have hmem : ∀ a : topPartOn c s₁ T, ((εr.symm ((a : topPart c s₁) : E) : s.part c.regular) :
      W) ∈ s.part (range (c.collarMapOn T)) := fun a =>
    ⟨(1, ⟨topBase c s₁ a, mem_topPartOn.1 a.2⟩), by
      change c.onI (topBase c s₁ a, 1) = _
      rw [proj_regular_symm hεr]
      exact onI_topBase _⟩
  let w : C(topPartOn c s₁ T, s.part (range (c.collarMapOn T))) :=
    ⟨fun a => ⟨εr.symm ((a : topPart c s₁) : E), hmem a⟩,
      ((continuous_subtype_val.comp εr.symm.continuous).comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  have hw : ∀ (g : G) a, w (g • a) = g • w a := fun g a => by
    apply Subtype.ext
    change ((εr.symm (g • ((a : topPart c s₁) : E)) : s.part c.regular) : W) = _
    rw [εr.symm.map_smul]
    rfl
  have hFsymm : ∀ (g : G) x, Fm.symm (g • x) = g • Fm.symm x := fun g x => by
    rw [Homeomorph.symm_apply_eq, hFs, Homeomorph.apply_symm_apply]
  have hproj_w : ∀ a, (s.collarPartOn c T).proj (w a) =
      (1, ⟨topBase c s₁ a, mem_topPartOn.1 a.2⟩) := fun a =>
    SpaceOver.restrictAlong_proj_eq s _ (by
      change c.onI (topBase c s₁ a, 1) = _
      exact (onI_topBase _).trans (proj_regular_symm hεr _).symm)
  have hincl : ∀ a, Fm.symm (w a) ∈ range (incl φ.toContinuousMap) := fun a => by
    refine MappingCylinder.mem_range_incl_of_height_eq_zero ?_
    have h := (hFp (Fm.symm (w a))).symm.trans
      ((congrArg (s.collarPartOn c T).proj (Fm.apply_symm_apply (w a))).trans (hproj_w a))
    rw [← symm_eq_one]
    exact congrArg Prod.fst h
  let α : C(topPartOn c s₁ T, A) :=
    ⟨fun a => (inclHomeomorph φ.toContinuousMap).symm ⟨Fm.symm (w a), hincl a⟩,
      (inclHomeomorph _).symm.continuous.comp ((Fm.symm.continuous.comp w.continuous).subtype_mk
        _)⟩
  have hα : ∀ a, incl φ.toContinuousMap (α a) = Fm.symm (w a) := fun a =>
    (inclHomeomorph_apply_coe _).symm.trans
      (congrArg Subtype.val ((inclHomeomorph φ.toContinuousMap).apply_symm_apply ⟨_, hincl a⟩))
  have hαs : ∀ (g : G) a, α (g • a) = g • α a := fun g a => isClosedEmbedding_incl.injective (by
    rw [hα, MappingCylinder.incl_smul, hα, hw, hFsymm])
  let H : C(I × topPartOn c s₁ T, W) :=
    ⟨fun p => (Fm (mkCyl φ.toContinuousMap (p.1, α p.2)) : W),
      continuous_subtype_val.comp (Fm.continuous.comp ((mkCyl _).continuous.comp
        (continuous_fst.prodMk (α.continuous.comp continuous_snd))))⟩
  have hH₀ : ∀ a, H (0, a) = (εr.symm ((a : topPart c s₁) : E) : W) := fun a => by
    change (Fm (mkCyl _ (0, α a)) : W) = _
    rw [← incl_apply, hα, Homeomorph.apply_symm_apply]
    rfl
  have hHp : ∀ t a, s.proj (H (t, a)) = c.onI (((pY (φ (α a))) : B), σ t) := fun t a => by
    change s.proj (Fm (mkCyl _ (t, α a)) : W) = _
    rw [← SpaceOver.onI_collarPartOn_proj, hFp, MappingCylinder.height_mkCyl, proj_mkCyl]
    rfl
  have hbase : ∀ a, ((pY (φ (α a))) : B) = topBase c s₁ (a : topPart c s₁) := fun a => by
    have h := (hHp 0 a).symm.trans (by rw [hH₀, proj_regular_symm hεr, ← onI_topBase])
    rw [symm_zero] at h
    exact BoundaryCollar.onI_injective_fst h
  refine ⟨H, hH₀, fun t g a => ?_, fun t a => by rw [hHp, hbase]⟩
  change (Fm (mkCyl _ (t, α (g • a))) : W) = g • (Fm (mkCyl _ (t, α a)) : W)
  rw [hαs, ← MappingCylinder.smul_mkCyl, hFs]
  rfl

end Cylinder


/-! ### Pasting over the pieces of `B` -/

section Pieces

variable {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι] {κ : B → ι}

omit [TopologicalSpace G] [ContinuousSMul G W] in
/-- **Pasting homotopies along the collar lines** over the clopen pieces `κ⁻¹(i)` of `B`, for a
continuous map `κ : B → ι` to a discrete space. -/
theorem exists_collarHomotopy_of_pieces (hκ : Continuous κ)
    (εr : EquivariantHomeomorph G (s.part c.regular) E)
    (Hi : ∀ i, C(I × topPartOn c s₁ (κ ⁻¹' {i}), W))
    (h₀ : ∀ i a, Hi i (0, a) = (εr.symm ((a : topPart c s₁) : E) : W))
    (hs : ∀ i t (g : G) a, Hi i (t, g • a) = g • Hi i (t, a))
    (hp : ∀ i t a, s.proj (Hi i (t, a)) = c.onI (topBase c s₁ a, σ t)) :
    ∃ H : C(I × topPart c s₁, W), (∀ a, H (0, a) = (εr.symm (a : E) : W)) ∧
      (∀ t (g : G) a, H (t, g • a) = g • H (t, a)) ∧
      ∀ t a, s.proj (H (t, a)) = c.onI (topBase c s₁ a, σ t) := by
  have hcast : ∀ i j (_ : i = j) (t : I) (a : topPart c s₁) ha hb,
      Hi i (t, ⟨a, ha⟩) = Hi j (t, ⟨a, hb⟩) := by
    rintro i j rfl t a ha hb
    rfl
  let f : I × topPart c s₁ → W := fun p =>
    Hi (κ (topBase c s₁ p.2)) (p.1, ⟨p.2, mem_topPartOn.2 (Set.mem_singleton _)⟩)
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    let U : Set (I × topPart c s₁) := {p | κ (topBase c s₁ p.2) = κ (topBase c s₁ p₀.2)}
    have hU : IsOpen U := (isOpen_discrete {κ (topBase c s₁ p₀.2)}).preimage
      (hκ.comp ((topBase c s₁).continuous.comp continuous_snd))
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds rfl)
    rw [continuousOn_iff_continuous_domRestrict]
    have he : U.domRestrict f = fun q =>
        Hi (κ (topBase c s₁ p₀.2)) (q.1.1, ⟨q.1.2, mem_topPartOn.2 q.2⟩) :=
      funext fun q => hcast _ _ q.2 _ _ _ _
    rw [he]
    exact (Hi _).continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  refine ⟨⟨f, hf⟩, fun a => h₀ _ _, fun t g a => ?_, fun t a => hp _ _ _⟩
  change Hi _ (t, ⟨g • a, _⟩) = g • Hi _ (t, ⟨a, _⟩)
  rw [hcast _ (κ (topBase c s₁ a)) (by rw [topBase_smul]) t (g • a) _
    (mem_topPartOn.2 (by rw [topBase_smul]; exact Set.mem_singleton _))]
  exact hs _ t g ⟨a, _⟩

end Pieces

/-! ### The First Classification Theorem -/

section Classification

open scoped TubeTheorem

attribute [local instance] smulCommClass_range_straighteningHom smulCommClass_range_source
  smulCommClass_range_target balancedProductSMulLeft continuousConstSMul_balancedProductSMulLeft

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space W]

/-- **The collar homotopy over a closed connected piece `T ⊆ B`**, from the Tube Theorem V.4.2
applied to the part of `W` over `c(T × [0, 1])`. -/
theorem exists_collarHomotopy_of_tube (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : HereditarilyParacompact X) (εr : EquivariantHomeomorph G (s.part c.regular) E)
    (hεr : ∀ w, s₁.proj (εr w) = (s.restrict c.regular).proj w) {T : Set B} (hT : IsClosed T)
    (hTc : IsPreconnected T) {K H : Subgroup G} (hK : ∀ b ∈ T, τ (c.onI (b, 0)) = OrbitType.mk K)
    (hH : ∀ b ∈ T, ∀ t : I, t ≠ 0 → τ (c.onI (b, t)) = OrbitType.mk H) :
    ∃ H : C(I × topPartOn c s₁ T, W),
      (∀ a, H (0, a) = (εr.symm ((a : topPart c s₁) : E) : W)) ∧
      (∀ t (g : G) a, H (t, g • a) = g • H (t, a)) ∧
      ∀ t a, s.proj (H (t, a)) = c.onI (topBase c s₁ a, σ t) := by
  rcases T.eq_empty_or_nonempty with hT₀ | hT₀
  · have : IsEmpty (topPartOn c s₁ T) :=
      ⟨fun a => (Set.eq_empty_iff_forall_notMem.1 hT₀) _ (mem_topPartOn.1 a.2)⟩
    exact ⟨⟨fun p => isEmptyElim p.2, continuous_iff_continuousAt.2 fun p => isEmptyElim p.2⟩,
      fun a => isEmptyElim a, fun _ _ a => isEmptyElim a, fun _ a => isEmptyElim a⟩
  have : ConnectedSpace T := Subtype.connectedSpace ⟨hT₀, hTc⟩
  obtain ⟨H', hHK, -, -, -, ⟨Xb, _, _, _, pX, -, -, Fm, hFs, hFp⟩, -⟩ :=
    exists_tubeTheorem.{_, _, _, 0, 0} (s.collarPartOn c T) hG
      (hX.of_isClosedEmbedding (c.isClosedEmbedding_collarMapOn hT)) (H := H)
      (fun u => hK u u.2) fun z hz => hH z.2 z.2.2 z.1 hz
  exact exists_collarHomotopy_of_cylinder εr hεr T _ Fm hFs (balancedProj _ _ pX) hFp

variable [ContinuousSMul G E] [ContinuousSMul G F] [T2Space E] [T2Space F]

/-- **The First Classification Theorem, existence, over the pieces of `B`** (Bredon,
*Introduction to Compact Transformation Groups*, Theorem V.5.1 (p. 249)). Let `G` be a compact Lie
group, `X` hereditarily paracompact with a collar `c` of `B`, and `κ : B → ι` a continuous map to a
discrete space with connected fibres. Let the orbits over `c(b, 0)` have type `G/K_{κ(b)}` and
those over `c(b, t)`, `t > 0`, type `G/H_{κ(b)}`. Then every Hausdorff `G`-space `W` over `X`
whose parts over `X₁` and over `B` are equivalent to `E` and to `F` is equivalent over `X` to
`W(ρ, σ, ψ)` for some equivariant map `ψ : E(ρ|B₁) → F` over `c(·, 1) ↦ c(·, 0)`. -/
theorem exists_glueSpaceOver_equivalent_of_pieces (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : HereditarilyParacompact X) {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    {κ : B → ι} (hκ : Continuous κ) (hκc : ∀ i, IsPreconnected (κ ⁻¹' {i}))
    {K H : ι → Subgroup G} (hK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk (K (κ b)))
    (hH : ∀ b (t : I), t ≠ 0 → τ (c.onI (b, t)) = OrbitType.mk (H (κ b)))
    (hreg : (s.restrict c.regular).Equivalent s₁) (hsing : (s.singularPart c).Equivalent s₀) :
    ∃ (ψ : EquivariantMap G (topPart c s₁) F) (hψ : ∀ a, c.onI (s₀.proj (ψ a), 1) = s₁.proj a),
      (glueSpaceOver hψ (collar_orbitStructure hH)).Equivalent s := by
  obtain ⟨εr, hεr⟩ := hreg
  obtain ⟨ζ, hζ⟩ := hsing
  have hHi := fun i => exists_collarHomotopy_of_tube hG hX εr hεr
    ((isClosed_discrete {i}).preimage hκ) (hκc i) (K := K i) (H := H i)
    (fun b hb => (hK b).trans (by rw [show κ b = i from hb]))
    fun b hb t ht => (hH b t ht).trans (by rw [show κ b = i from hb])
  choose Hi h₀ hs hp using hHi
  obtain ⟨Hm, hm₀, hms, hmp⟩ := exists_collarHomotopy_of_pieces hκ εr Hi h₀ hs hp
  exact exists_glueSpaceOver_equivalent_of_collarHomotopy εr hεr ζ hζ Hm hm₀ hms hmp _

/-- **The First Classification Theorem, existence** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.5.1 (p. 249)). Let `G` be a compact Lie group, `X` a
hereditarily paracompact Hausdorff space with a collar `c` of its connected boundary `B`, with
orbit type `G/K` over `B` and `G/H` over `X - B`. Then every Hausdorff `G`-space `W` over `X` with
regular bundle `ρ` (`W|X₁ ≅ E` over `X₁`) and singular bundle `σ` (`W|B ≅ F` over `B`) is
equivalent over `X` to `W(ρ, σ, ψ)` for some equivariant map `ψ : E(ρ|B₁) → F` over
`c(b, 1) ↦ b`. -/
theorem exists_glueSpaceOver_equivalent [ConnectedSpace B]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : HereditarilyParacompact X)
    {K H : Subgroup G} (hK : ∀ b, τ (c.bottom b) = OrbitType.mk K)
    (hH : ∀ x ∉ range c.bottom, τ x = OrbitType.mk H)
    (hreg : (s.restrict c.regular).Equivalent s₁) (hsing : (s.singularPart c).Equivalent s₀) :
    ∃ (ψ : EquivariantMap G (topPart c s₁) F) (hψ : ∀ a, c.onI (s₀.proj (ψ a), 1) = s₁.proj a),
      (glueSpaceOver hψ (BoundaryCollar.orbitStructure_collar_eq hH)).Equivalent s :=
  exists_glueSpaceOver_equivalent_of_pieces hG hX (κ := fun _ : B => ()) continuous_const
    (fun _ => by
      rw [Set.preimage_const_of_mem (Set.mem_singleton _)]
      exact isPreconnected_univ) (K := fun _ => K) (H := fun _ => H) hK
    (BoundaryCollar.orbitStructure_collar hH) hreg hsing

end Classification

end TopComb

module

public import TopComb.TransformationGroups.SpaceOverGluingCollar
public import TopComb.TransformationGroups.CoveringHomotopy
public import TopComb.TransformationGroups.AssociatedBundle

/-!
# Homotopy invariance of `W(ρ, σ, ψ)`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.5
(p. 247). For a compact Lie group `G` and a hereditarily paracompact `X` with a collar, the
`G`-space `W(ρ, σ, ψ)` over `X` (`TopComb.glueSpaceOver`) depends, up to equivalence over `X`,
only on the equivariant homotopy class over `B` of the attaching map `ψ : E(ρ|B₁) → F`
(`TopComb.glueSpaceOver_equivalent_of_homotopy`).

**Proof.** An equivariant homotopy `Γ : I × E(ρ|B₁) → F` over `B` from `ψ₀` to `ψ₁` defines the
`G`-space `W(ρ × I, σ × I, Γ)` over `X × I`, for the collar `c × id` of `B × I` in `X × I`. Its
orbit types are constant along the lines `{x} × I`, so by Theorem II.7.1 it is equivalent to
`X' × I` over `X × I`, where `X'` is its part over `X × {0}`. The inclusions of `W(ρ, σ, ψ₀)` at
level `0` and of `W(ρ, σ, ψ₁)` at level `1`, followed by the projection to `X'`, are equivariant
maps over `X` between `G`-spaces over `X`, hence equivalences
(`TopComb.SpaceOver.equivalent_of_map`).

Along the way:
* `TopComb.SpaceOver.Equivalent.trans`, `TopComb.SpaceOver.transfer`;
* `TopComb.SpaceOver.prodI`: `W × I` is a `G`-space over `X × I` (with `G` acting trivially on
  `I`, `TopComb.intervalTrivialAction`);
* `TopComb.levelZeroSpaceOver`: the part over `X × {0}` of a `G`-space over `X × I` is a `G`-space
  over `X`;
* `TopComb.BoundaryCollar.prodI`: the collar `c × id` of `B × I` in `X × I`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti TauCeti.MappingCylinder unitInterval

namespace TopComb

/-! ### Equivalences over `X` -/

namespace SpaceOver

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] {τ : X → OrbitType G}
  {W W' W'' : Type*} [TopologicalSpace W] [MulAction G W] [TopologicalSpace W'] [MulAction G W']
  [TopologicalSpace W''] [MulAction G W'']

/-- **Equivalence over `X` is transitive.** -/
theorem Equivalent.trans {s : SpaceOver τ W} {s' : SpaceOver τ W'} {s'' : SpaceOver τ W''}
    (h : s.Equivalent s') (h' : s'.Equivalent s'') : s.Equivalent s'' := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨θ', hθ'⟩ := h'
  exact ⟨θ.trans θ', fun w => (hθ' (θ w)).trans (hθ w)⟩

/-- **Transport of a `G`-space over `X` along a homeomorphism `X ≅ X'`.** -/
def transfer {X' : Type*} [TopologicalSpace X'] {τ' : X' → OrbitType G} (s : SpaceOver τ W)
    (h : X ≃ₜ X') (hτ : ∀ x, τ' (h x) = τ x) : SpaceOver τ' W where
  homeo := s.homeo.trans h
  orbitStructure_homeo q := (hτ _).trans (s.orbitStructure_homeo q)

theorem transfer_proj {X' : Type*} [TopologicalSpace X'] {τ' : X' → OrbitType G}
    (s : SpaceOver τ W) (h : X ≃ₜ X') (hτ : ∀ x, τ' (h x) = τ x) (w : W) :
    (s.transfer h hτ).proj w = h (s.proj w) :=
  rfl

/-- **Equivariant maps over `X` are equivalences.** For a compact group `G`, an equivariant map
`f : W → W'` between `G`-spaces over `X` with `W'` Hausdorff, commuting with the projections, is
an equivalence over `X`: it induces the homeomorphism `W/G ≅ X ≅ W'/G` and keeps orbit types,
hence isotropy groups. -/
theorem equivalent_of_map [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [ContinuousSMul G W] [ContinuousSMul G W'] [T1Space W] [T2Space W']
    (s : SpaceOver τ W) (s' : SpaceOver τ W') (f : EquivariantMap G W W')
    (hf : ∀ w, s'.proj (f w) = s.proj w) : s.Equivalent s' := by
  have horb : orbitSpaceMap f f.map_smul = s'.homeo.symm ∘ s.homeo := by
    funext q
    induction q using Quotient.inductionOn with
    | h w =>
      rw [orbitSpaceMap_mk, comp_apply, Homeomorph.eq_symm_apply]
      exact hf w
  obtain ⟨θ, hθ⟩ := exists_equivariantHomeomorph_of_stabilizer_le f
    (fun w => (stabilizer_eq_of_orbitTypeOf_eq f.map_smul (by
      rw [s'.orbitTypeOf_eq, hf, s.orbitTypeOf_eq])).le)
    (by rw [horb]; exact (s.homeo.trans s'.homeo.symm).bijective)
    (by rw [horb]; exact (s.homeo.trans s'.homeo.symm).isOpenMap)
  exact ⟨θ, fun w => by rw [hθ]; exact hf w⟩

end SpaceOver

/-! ### Products with the unit interval -/

section ProdI

variable {G : Type*} [Group G]

/-- The trivial action of `G` on the unit interval. -/
@[instance_reducible]
def intervalTrivialAction : MulAction G I where
  smul _ t := t
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] intervalTrivialAction

theorem intervalTrivialAction_smul (g : G) (t : I) : g • t = t :=
  rfl

theorem intervalTrivialAction_continuousConstSMul : ContinuousConstSMul G I :=
  ⟨fun _ => continuous_id⟩

theorem intervalTrivialAction_continuousSMul [TopologicalSpace G] : ContinuousSMul G I :=
  ⟨continuous_snd⟩

attribute [local instance] intervalTrivialAction_continuousConstSMul
  intervalTrivialAction_continuousSMul

variable {W : Type*} [TopologicalSpace W] [MulAction G W]

omit [TopologicalSpace W] in
theorem stabilizer_prodI (w : W) (t : I) : stabilizer G (w, t) = stabilizer G w := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, Prod.smul_mk]
  exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩

variable [ContinuousConstSMul G W]

/-- **The orbit space `(W × I)/G ≅ W/G × I`.** -/
def orbitProdIHomeomorph : orbitRel.Quotient G (W × I) ≃ₜ orbitRel.Quotient G W × I :=
  homeomorphOfIsQuotientMap
    (IsOpenQuotientMap.prodMap isOpenQuotientMap_quotientMk IsOpenQuotientMap.id).isQuotientMap
    (a := Quotient.lift (fun p : W × I => (Quotient.mk (orbitRel G W) p.1, p.2))
      fun p p' h => by
        obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 h)
        exact Prod.ext (quotient_mk_orbitRel_smul g p'.1) rfl)
    (((continuous_quotient_mk'.comp continuous_fst).prodMk continuous_snd).quotient_lift _)
    (b := Quotient.mk _) continuous_quotient_mk'
    (fun p p' h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h₁))
      exact Quotient.sound (orbitRel_apply.2 ⟨g, Prod.ext hg h₂.symm⟩))
    (fun _ => rfl)
    (fun q => by
      induction q using Quotient.inductionOn with
      | h p => exact ⟨p, rfl, rfl⟩)

variable {X : Type*} [TopologicalSpace X] {τ : X → OrbitType G}

variable (τ) in
/-- The orbit structure `(x, t) ↦ τ(x)` on `X × I`. -/
def prodStructure (p : X × I) : OrbitType G :=
  τ p.1

/-- **`W × I` is a `G`-space over `X × I`** for a `G`-space `W` over `X`, with `G` acting
trivially on `I`. -/
def SpaceOver.prodI (s : SpaceOver τ W) : SpaceOver (prodStructure τ) (W × I) where
  homeo := orbitProdIHomeomorph.trans (s.homeo.prodCongr (Homeomorph.refl I))
  orbitStructure_homeo q := by
    induction q using Quotient.inductionOn with
    | h p =>
      obtain ⟨w, t⟩ := p
      change τ (s.proj w) = orbitTypeOf G (w, t)
      rw [orbitTypeOf, stabilizer_prodI, ← orbitTypeOf, s.orbitTypeOf_eq]

theorem SpaceOver.prodI_proj (s : SpaceOver τ W) (w : W) (t : I) :
    s.prodI.proj (w, t) = (s.proj w, t) :=
  rfl

end ProdI

/-! ### The part over `X × {0}` -/

section LevelZero

variable {G : Type*} [Group G] [TopologicalSpace G] {X : Type*} [TopologicalSpace X]
  {τ : X → OrbitType G} {W : Type*} [TopologicalSpace W] [MulAction G W]

/-- **The part over `X × {0}`** of a `G`-space `W` over `X × I`, with orbit structure pulled back
from `X`, is a `G`-space over `X`, given an equivariant retraction `r : W → X'` over `X` onto that
part `X'` (Theorem II.7.1 supplies one). -/
def levelZeroSpaceOver (s : SpaceOver (prodStructure τ) W) (r : W → levelZero s.homeo)
    (hr : Continuous r) (hrG : ∀ (g : G) w, r (g • w) = g • r w)
    (hrx : ∀ x : levelZero s.homeo, r x = x)
    (hre : ∀ w, productBase s.homeo (r w : W) = productBase s.homeo w) :
    SpaceOver τ (levelZero s.homeo) where
  homeo := levelZeroOrbitHomeomorph s.homeo r hr hrG hrx hre
  orbitStructure_homeo q := by
    induction q using Quotient.inductionOn with
    | h x =>
      change τ (s.proj (x : W)).1 = orbitTypeOf G x
      rw [orbitTypeOf, SubMulAction.stabilizer_of_subMul, ← orbitTypeOf, s.orbitTypeOf_eq]
      rfl

theorem levelZeroSpaceOver_proj (s : SpaceOver (prodStructure τ) W)
    (r : W → levelZero s.homeo) (hr : Continuous r) (hrG : ∀ (g : G) w, r (g • w) = g • r w)
    (hrx : ∀ x : levelZero s.homeo, r x = x)
    (hre : ∀ w, productBase s.homeo (r w : W) = productBase s.homeo w) (x : levelZero s.homeo) :
    (levelZeroSpaceOver s r hr hrG hrx hre).proj x = (s.proj (x : W)).1 :=
  rfl

end LevelZero

/-! ### The collar `c × id` of `B × I` in `X × I` -/

namespace BoundaryCollar

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)

/-- The rearrangement `(B × I) × [0, 2] ≅ (B × [0, 2]) × I`. -/
def prodIRearrange : (B × I) × Icc (0 : ℝ) 2 ≃ₜ (B × Icc (0 : ℝ) 2) × I where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
  continuous_invFun := (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd

/-- **The collar `c × id`** of `B × I` in `X × I`: `((b, s), u) ↦ (c(b, u), s)`. -/
def prodI : BoundaryCollar (B × I) (X × I) where
  toFun := ⟨fun p => (c.toFun (p.1.1, p.2), p.1.2),
    (c.toFun.continuous.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
      continuous_fst.snd⟩
  isClosedEmbedding :=
    (c.isClosedEmbedding.prodMap IsClosedEmbedding.id).comp
      (prodIRearrange (B := B)).isClosedEmbedding
  isOpen_image_lt := by
    have h : (fun p : (B × I) × Icc (0 : ℝ) 2 => (c.toFun (p.1.1, p.2), p.1.2)) ''
        {p | (p.2 : ℝ) < 2} = (c.toFun '' {p | (p.2 : ℝ) < 2}) ×ˢ univ := by
      ext ⟨x, s⟩
      constructor
      · rintro ⟨⟨⟨b, s'⟩, u⟩, hu, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        exact ⟨⟨(b, u), hu, rfl⟩, mem_univ _⟩
      · rintro ⟨⟨⟨b, u⟩, hu, rfl⟩, -⟩
        exact ⟨((b, s), u), hu, rfl⟩
    exact h ▸ c.isOpen_image_lt.prod isOpen_univ

theorem prodI_onI (b : B) (s t : I) : c.prodI.onI ((b, s), t) = (c.onI (b, t), s) :=
  rfl

theorem mem_regular_prodI {x : X × I} : x ∈ c.prodI.regular ↔ x.1 ∈ c.regular := by
  simp only [regular, mem_compl_iff, not_iff_not]
  constructor
  · rintro ⟨⟨⟨b, s⟩, t⟩, ht, h⟩
    exact ⟨(b, t), ht, congrArg Prod.fst h⟩
  · rintro ⟨⟨b, t⟩, ht, h⟩
    exact ⟨((b, x.2), t), ht, Prod.ext h rfl⟩

/-- The regular part of `X × I` is `X₁ × I`. -/
def regularProdIHomeomorph : c.regular × I ≃ₜ c.prodI.regular where
  toFun p := ⟨((p.1 : X), p.2), c.mem_regular_prodI.2 p.1.2⟩
  invFun x := (⟨(x : X × I).1, c.mem_regular_prodI.1 x.2⟩, (x : X × I).2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val)

end BoundaryCollar

/-! ### The space `W(ρ × I, σ × I, Γ)` over `X × I` -/

section Homotopy

attribute [local instance] intervalTrivialAction intervalTrivialAction_continuousConstSMul

variable {G : Type*} [Group G]
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {c : BoundaryCollar B X}
  {τ : X → OrbitType G}
  {E F : Type*} [TopologicalSpace E] [MulAction G E] [TopologicalSpace F] [MulAction G F]
  [ContinuousConstSMul G E] [ContinuousConstSMul G F]
  {s₁ : SpaceOver (fun x : c.regular => τ x) E} {s₀ : SpaceOver (fun b => τ (c.onI (b, 0))) F}

variable (s₁) in
/-- `E × I` over the regular part `X₁ × I` of `X × I`. -/
def regularProdI : SpaceOver (fun x : c.prodI.regular => prodStructure τ x) (E × I) :=
  s₁.prodI.transfer c.regularProdIHomeomorph fun _ => rfl

variable (s₀) in
/-- `F × I` over `B × I`. -/
def singularProdI : SpaceOver (fun b : B × I => prodStructure τ (c.prodI.onI (b, 0))) (F × I) :=
  s₀.prodI.transfer (Homeomorph.refl _) fun _ => rfl

theorem mem_topPart_prodI {p : E × I} :
    p ∈ topPart c.prodI (regularProdI s₁) ↔ p.1 ∈ topPart c s₁ :=
  ⟨fun ⟨b, hb⟩ => ⟨b.1, congrArg Prod.fst hb⟩, fun ⟨b, hb⟩ => ⟨(b, p.2), Prod.ext hb rfl⟩⟩

/-- The projection `E(ρ × I|B₁ × I) → E(ρ|B₁)`. -/
def topPartFst : C(topPart c.prodI (regularProdI s₁), topPart c s₁) :=
  ⟨fun p => ⟨(p : E × I).1, mem_topPart_prodI.1 p.2⟩,
    (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩

theorem topPartFst_smul (g : G) (p : topPart c.prodI (regularProdI s₁)) :
    topPartFst (g • p) = g • topPartFst p :=
  rfl

/-- The point `(a, t)` of `E(ρ × I|B₁ × I)`. -/
def levelPoint (t : I) (a : topPart c s₁) : topPart c.prodI (regularProdI s₁) :=
  ⟨((a : E), t), mem_topPart_prodI.2 a.2⟩

theorem continuous_levelPoint (t : I) : Continuous (levelPoint (s₁ := s₁) t) :=
  (continuous_subtype_val.prodMk continuous_const).subtype_mk _

theorem levelPoint_smul (t : I) (g : G) (a : topPart c s₁) :
    levelPoint t (g • a) = g • levelPoint t a :=
  rfl

variable {φ₀ φ₁ : EquivariantMap G (topPart c s₁) F} (Γ : EquivariantHomotopy φ₀ φ₁)

/-- **The homotopy `Γ` as an attaching map** `E(ρ × I|B₁ × I) → F × I`, `(a, t) ↦ (Γ(t, a), t)`. -/
def homotopyMap : EquivariantMap G (topPart c.prodI (regularProdI s₁)) (F × I) where
  toFun p := (Γ ((p : E × I).2, topPartFst p), (p : E × I).2)
  continuous_toFun := (Γ.continuous.comp ((continuous_snd.comp continuous_subtype_val).prodMk
    topPartFst.continuous)).prodMk (continuous_snd.comp continuous_subtype_val)
  map_smul' g p := by
    refine Prod.ext ?_ rfl
    change Γ ((p : E × I).2, topPartFst (g • p)) = g • Γ ((p : E × I).2, topPartFst p)
    rw [topPartFst_smul, Γ.map_smul]

omit [ContinuousConstSMul G F] in
theorem homotopyMap_levelPoint (t : I) (a : topPart c s₁) :
    homotopyMap Γ (levelPoint t a) = (Γ (t, a), t) :=
  rfl

variable {Γ}

omit [ContinuousConstSMul G E] [ContinuousConstSMul G F] in
theorem homotopy_over_zero (hΓ : ∀ t a, c.onI (s₀.proj (Γ (t, a)), 1) = s₁.proj a)
    (a : topPart c s₁) : c.onI (s₀.proj (φ₀ a), 1) = s₁.proj a := by
  rw [← Γ.apply_zero]
  exact hΓ 0 a

omit [ContinuousConstSMul G E] [ContinuousConstSMul G F] in
theorem homotopy_over_one (hΓ : ∀ t a, c.onI (s₀.proj (Γ (t, a)), 1) = s₁.proj a)
    (a : topPart c s₁) : c.onI (s₀.proj (φ₁ a), 1) = s₁.proj a := by
  rw [← Γ.apply_one]
  exact hΓ 1 a

theorem homotopyMap_over (hΓ : ∀ t a, c.onI (s₀.proj (Γ (t, a)), 1) = s₁.proj a)
    (p : topPart c.prodI (regularProdI s₁)) :
    c.prodI.onI ((singularProdI s₀).proj (homotopyMap Γ p), 1) = (regularProdI s₁).proj p :=
  Prod.ext (hΓ _ _) rfl

variable (Γ) in
/-- The inclusion `M_ψ → M_Γ` at level `t`, for `ψ = Γ(t, ·)`. -/
def levelCyl (t : I) {φ : EquivariantMap G (topPart c s₁) F} (ht : ∀ a, Γ (t, a) = φ a) :
    C(MappingCylinder φ.toContinuousMap, GlueSpace c.prodI (regularProdI s₁) (homotopyMap Γ)) :=
  lift ((CylinderAttach.cylMap (topIncl c.prodI (regularProdI s₁))
      (homotopyMap Γ).toContinuousMap).comp ⟨fun q : I × topPart c s₁ =>
      mkCyl (homotopyMap Γ).toContinuousMap (q.1, levelPoint t q.2),
      (mkCyl _).continuous.comp (continuous_fst.prodMk ((continuous_levelPoint t).comp
        continuous_snd))⟩)
    ((CylinderAttach.cylMap (topIncl c.prodI (regularProdI s₁))
      (homotopyMap Γ).toContinuousMap).comp
      ⟨fun y : F => mkBase (homotopyMap Γ).toContinuousMap (y, t),
      (mkBase _).continuous.comp (continuous_id.prodMk continuous_const)⟩)
    fun a => by
      change CylinderAttach.cylMap _ _ (mkCyl _ (1, levelPoint t a)) =
        CylinderAttach.cylMap _ _ (mkBase _ (φ a, t))
      rw [mkCyl_one]
      exact congrArg (fun y => CylinderAttach.cylMap _ _ (mkBase _ y)) (Prod.ext (ht a) rfl)

variable (Γ) in
/-- **The inclusion `W(ρ, σ, ψ) → W(ρ × I, σ × I, Γ)` at level `t`**, for `ψ = Γ(t, ·)`. -/
def levelMap (t : I) {φ : EquivariantMap G (topPart c s₁) F} (ht : ∀ a, Γ (t, a) = φ a) :
    C(GlueSpace c s₁ φ, GlueSpace c.prodI (regularProdI s₁) (homotopyMap Γ)) :=
  CylinderAttach.lift ((CylinderAttach.inlMap (topIncl c.prodI (regularProdI s₁))
      (homotopyMap Γ).toContinuousMap).comp
      ⟨fun e : E => (e, t), continuous_id.prodMk continuous_const⟩) (levelCyl Γ t ht)
    fun a => by
      rw [incl_apply, levelCyl, lift_mkCyl]
      change CylinderAttach.cylMap (topIncl c.prodI (regularProdI s₁))
        (homotopyMap Γ).toContinuousMap
        (mkCyl (homotopyMap Γ).toContinuousMap (0, levelPoint t a)) = _
      rw [← incl_apply, CylinderAttach.cylMap_incl]
      rfl

omit [ContinuousConstSMul G F] in
theorem levelMap_inlMap (t : I) {φ : EquivariantMap G (topPart c s₁) F}
    (ht : ∀ a, Γ (t, a) = φ a) (e : E) :
    levelMap Γ t ht (CylinderAttach.inlMap _ _ e) = CylinderAttach.inlMap _ _ (e, t) :=
  rfl

omit [ContinuousConstSMul G F] in
theorem levelMap_cylMap_mkCyl (t : I) {φ : EquivariantMap G (topPart c s₁) F}
    (ht : ∀ a, Γ (t, a) = φ a) (u : I) (a : topPart c s₁) :
    levelMap Γ t ht (CylinderAttach.cylMap _ _ (mkCyl φ.toContinuousMap (u, a))) =
      CylinderAttach.cylMap _ _ (mkCyl (homotopyMap Γ).toContinuousMap (u, levelPoint t a)) := by
  rw [levelMap, CylinderAttach.lift_cylMap, levelCyl, lift_mkCyl]
  rfl

omit [ContinuousConstSMul G F] in
theorem levelMap_cylMap_mkBase (t : I) {φ : EquivariantMap G (topPart c s₁) F}
    (ht : ∀ a, Γ (t, a) = φ a) (y : F) :
    levelMap Γ t ht (CylinderAttach.cylMap _ _ (mkBase φ.toContinuousMap y)) =
      CylinderAttach.cylMap _ _ (mkBase (homotopyMap Γ).toContinuousMap (y, t)) := by
  rw [levelMap, CylinderAttach.lift_cylMap, levelCyl, lift_mkBase]
  rfl

theorem levelMap_smul (t : I) {φ : EquivariantMap G (topPart c s₁) F}
    (ht : ∀ a, Γ (t, a) = φ a) (g : G) (w : GlueSpace c s₁ φ) :
    levelMap Γ t ht (g • w) = g • levelMap Γ t ht w := by
  induction w using CylinderAttach.ind with
  | inl e =>
    rw [CylinderAttach.smul_inlMap, levelMap_inlMap, levelMap_inlMap, CylinderAttach.smul_inlMap]
    rfl
  | cyl m =>
    rw [CylinderAttach.smul_cylMap topIncl_smul]
    induction m using TauCeti.MappingCylinder.ind with
    | cyl q =>
      obtain ⟨u, a⟩ := q
      rw [TopComb.MappingCylinder.smul_mkCyl, levelMap_cylMap_mkCyl, levelMap_cylMap_mkCyl,
        CylinderAttach.smul_cylMap topIncl_smul, TopComb.MappingCylinder.smul_mkCyl,
        levelPoint_smul]
    | base y =>
      rw [TopComb.MappingCylinder.smul_mkBase, levelMap_cylMap_mkBase, levelMap_cylMap_mkBase,
        CylinderAttach.smul_cylMap topIncl_smul, TopComb.MappingCylinder.smul_mkBase]
      rfl

theorem glueProj_levelMap (hΓ : ∀ t a, c.onI (s₀.proj (Γ (t, a)), 1) = s₁.proj a) (t : I)
    {φ : EquivariantMap G (topPart c s₁) F} (hφ : ∀ a, c.onI (s₀.proj (φ a), 1) = s₁.proj a)
    (ht : ∀ a, Γ (t, a) = φ a) (w : GlueSpace c s₁ φ) :
    glueProj (homotopyMap_over hΓ) (levelMap Γ t ht w) = (glueProj hφ w, t) := by
  induction w using CylinderAttach.ind with
  | inl e =>
    rw [levelMap_inlMap, glueProj_inlMap, glueProj_inlMap]
    rfl
  | cyl m =>
    induction m using TauCeti.MappingCylinder.ind with
    | cyl q =>
      obtain ⟨u, a⟩ := q
      rw [levelMap_cylMap_mkCyl, glueProj_cylMap_mkCyl, glueProj_cylMap_mkCyl]
      exact Prod.ext (congrArg (fun y => c.onI (s₀.proj y, σ u)) (ht a)) rfl
    | base y =>
      rw [levelMap_cylMap_mkBase, glueProj_cylMap_mkBase, glueProj_cylMap_mkBase]
      rfl

/-- **Homotopy invariance of `W(ρ, σ, ψ)`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 247). Let `G` be a compact Lie group and `X` hereditarily paracompact with a collar
`c`. If `Γ` is an equivariant homotopy from `ψ₀` to `ψ₁ : E(ρ|B₁) → F` over `B`, then the
`G`-spaces `W(ρ, σ, ψ₀)` and `W(ρ, σ, ψ₁)` over `X` are equivalent over `X`. -/
theorem glueSpaceOver_equivalent_of_homotopy [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : HereditarilyParacompact X)
    [ContinuousSMul G E] [ContinuousSMul G F] [T2Space E] [T2Space F]
    (hΓ : ∀ t a, c.onI (s₀.proj (Γ (t, a)), 1) = s₁.proj a)
    (hτ : ∀ b (t : I), 0 < t → τ (c.onI (b, t)) = τ (c.onI (b, 1))) :
    (glueSpaceOver (homotopy_over_zero hΓ) hτ).Equivalent
      (glueSpaceOver (homotopy_over_one hΓ) hτ) := by
  have := hG.isTopologicalGroup
  have : ContinuousSMul G I := intervalTrivialAction_continuousSMul
  have : ContinuousSMul G (GlueSpace c s₁ φ₀) := CylinderAttach.continuousSMul topIncl_smul
  have : ContinuousSMul G (GlueSpace c s₁ φ₁) := CylinderAttach.continuousSMul topIncl_smul
  have : ContinuousSMul G (GlueSpace c.prodI (regularProdI s₁) (homotopyMap Γ)) :=
    CylinderAttach.continuousSMul topIncl_smul
  set σ' := glueSpaceOver (τ := prodStructure τ) (s₀ := singularProdI s₀)
    (homotopyMap_over hΓ) (fun b t ht => hτ b.1 t ht) with hσ'
  obtain ⟨Φ, hΦG, hΦe, hΦ0⟩ := exists_homeomorph_levelZero_prod hG hX σ'.homeo
    fun x x' h => by
      rw [σ'.orbitTypeOf_eq, σ'.orbitTypeOf_eq]
      exact congrArg τ h
  set L := levelZeroSpaceOver σ' (fun w => (Φ w).1) (continuous_fst.comp Φ.continuous)
    (fun g w => congrArg Prod.fst (hΦG g w)) (fun x => congrArg Prod.fst (hΦ0 x))
    (fun w => (congrArg Prod.fst (hΦe w)).symm)
  have h0 : ∀ a, Γ (0, a) = φ₀ a := Γ.apply_zero
  have h1 : ∀ a, Γ (1, a) = φ₁ a := Γ.apply_one
  have hmem : ∀ w, levelMap Γ 0 h0 w ∈ levelZero σ'.homeo := fun w =>
    congrArg (fun p : X × I => (p.2 : ℝ)) (glueProj_levelMap hΓ 0 (homotopy_over_zero hΓ) h0 w)
  have e₀ : (glueSpaceOver (homotopy_over_zero hΓ) hτ).Equivalent L := by
    refine SpaceOver.equivalent_of_map _ _
      { toFun := fun w => ⟨levelMap Γ 0 h0 w, hmem w⟩
        continuous_toFun := (levelMap Γ 0 h0).continuous.subtype_mk hmem
        map_smul' := fun g w => Subtype.ext (levelMap_smul 0 h0 g w) } fun w => ?_
    exact congrArg Prod.fst (glueProj_levelMap hΓ 0 (homotopy_over_zero hΓ) h0 w)
  have e₁ : (glueSpaceOver (homotopy_over_one hΓ) hτ).Equivalent L := by
    refine SpaceOver.equivalent_of_map _ _
      { toFun := fun w => (Φ (levelMap Γ 1 h1 w)).1
        continuous_toFun := continuous_fst.comp (Φ.continuous.comp (levelMap Γ 1 h1).continuous)
        map_smul' := fun g w => by
          change (Φ (levelMap Γ 1 h1 (g • w))).1 = g • (Φ (levelMap Γ 1 h1 w)).1
          rw [levelMap_smul, hΦG] } fun w => ?_
    exact (congrArg Prod.fst (hΦe (levelMap Γ 1 h1 w))).symm.trans
      (congrArg Prod.fst (glueProj_levelMap hΓ 1 (homotopy_over_one hΓ) h1 w))
  exact e₀.trans e₁.symm

end Homotopy

end TopComb

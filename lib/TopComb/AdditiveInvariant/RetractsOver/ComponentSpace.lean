module

public import TopComb.AdditiveInvariant.RetractsOver.RetractGroup

@[expose] public section

/-!
# Pointed `G`-spaces with a decomposition over the component category

Let `X` be a `G`-space and `π(X) = π₀(G, X)` its component category, with the objects
`α : G/H → X`. A `π(X)`-space in the sense of T. tom Dieck, *Transformation Groups*, IV(1.25), is a
pointed `G`-space `Z` with pointed subspaces `Z_α`, for the objects `α` of `π(X)`, such that `Z^H`
is the wedge of the `Z_α` with `α : G/H → X`, and such that `σ* : Z^K → Z^H` maps `Z_β` into
`Z_α` for a morphism `σ : α → β`.

* `ComponentSpace X`: the `π(X)`-spaces; `ComponentSpace.IsMap f`: the `G`-map `f` is a `π(X)`-map.
* `ComponentSpace.functor`: the contravariant functor `α ↦ Z_α` to pointed spaces.
* `ComponentSpace.ofMap f`: for a `G`-map `f : Z → X` such that the subspaces `Z(f, α)` are open in
  the fixed point sets, `Z⁺` is a `π(X)`-space with `(Z⁺)_α = Z(f, α)⁺`. For `Z = G/H × S` and
  `f(g H, s) = α(g H)` this is the `π(X)`-space `((G/H, α) × S)⁺` (`ComponentSpace.cell`).
* `ComponentSpace.cellMap`: the map `((G/H, α) × S)⁺ → ((G/H, α) × D)⁺` of a map `S → D`; it is a
  `π(X)`-map, and a `G`-cofibration if `S → D` has the homotopy extension property.
* `ComponentSpace.pushout`: the pushout of `π(X)`-spaces along a `G`-cofibration inherits the
  structure of a `π(X)`-space (IV(1.26)).
-/

noncomputable section

open Set Topology CategoryTheory MulAction

universe u

namespace TopComb

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **A `π(X)`-space** (tom Dieck IV(1.25)): a pointed `G`-space `Z` with pointed subspaces `Z_α`
for the objects `α : G/H → X` of the component category of `X`, such that

* `Z^H` is the wedge of the subspaces `Z_α` with `α : G/H → X`, for all closed subgroups `H`: every
  point of `Z^H` different from the base point lies in exactly one `Z_α`, and a subset of `Z^H` is
  closed if its intersections with the subspaces `Z_α` are closed in `Z_α`;
* for a morphism `σ : α → β` from `α : G/H → X` to `β : G/K → X`, the map `σ* : Z^K → Z^H`,
  `z ↦ g z` for `σ(H) = g K`, maps `Z_β` into `Z_α`. -/
structure ComponentSpace (X : GSpaceCat.{u} G) where
  /-- The `G`-space `Z`. -/
  space : GSpaceCat.{u} G
  /-- The base point. -/
  pt : space
  smul_pt : ∀ g : G, g • pt = pt
  /-- The subspaces `Z_α`. -/
  sub : OrbitComponent G X → Set space
  pt_mem : ∀ α, pt ∈ sub α
  sub_subset : ∀ α, sub α ⊆ fixedSet α.sub space
  exists_mem : ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ z ∈ fixedSet H space,
    z = pt ∨ ∃ α : OrbitComponent G X, α.sub = H ∧ z ∈ sub α
  eq_pt : ∀ α β : OrbitComponent G X, α.sub = β.sub → α ≠ β → ∀ z ∈ sub α, z ∈ sub β → z = pt
  isClosed_of_forall : ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ C : Set space,
    (∀ α : OrbitComponent G X, α.sub = H → IsClosed (Subtype.val ⁻¹' C : Set (sub α))) →
      IsClosed (Subtype.val ⁻¹' C : Set (fixedSet H space))
  map_sub : ∀ {α β : OrbitComponent G X} (σ : α ⟶ β) (z : space) (hz : z ∈ sub β),
    cosetSMul (σ.1 ((1 : G) : G ⧸ α.sub)) (⟨z, sub_subset β hz⟩ : fixedSubMulAction β.sub space) ∈
      sub α

namespace ComponentSpace

variable {X : GSpaceCat.{u} G}

/-- **A `π(X)`-map** (tom Dieck, p. 236): a pointed `G`-map `f : Z → W` with `f(Z_α) ⊆ W_α` for all
objects `α`. -/
structure IsMap {Z W : ComponentSpace X} (f : Z.space ⟶ W.space) : Prop where
  map_pt : f.toFun Z.pt = W.pt
  mapsTo : ∀ α, MapsTo f.toFun (Z.sub α) (W.sub α)

/-- The map `σ* : Z_β → Z_α` for a morphism `σ : α → β`. -/
def restrict (Z : ComponentSpace X) {α β : OrbitComponent G X} (σ : α ⟶ β) :
    C(Z.sub β, Z.sub α) where
  toFun z := ⟨_, Z.map_sub σ z z.2⟩
  continuous_toFun := (continuous_cosetSMul.comp (continuous_const.prodMk
    (continuous_subtype_val.subtype_mk fun z => Z.sub_subset β z.2))).subtype_mk _

/-- If `σ(H) = g K`, then `σ*(z) = g z`. -/
theorem restrict_apply (Z : ComponentSpace X) {α β : OrbitComponent G X} (σ : α ⟶ β) {g : G}
    (hg : σ.1 ((1 : G) : G ⧸ α.sub) = ((g : G) : G ⧸ β.sub)) (z : Z.sub β) :
    (Z.restrict σ z : Z.space) = g • (z : Z.space) := by
  change cosetSMul (σ.1 ((1 : G) : G ⧸ α.sub)) _ = _
  rw [hg, cosetSMul_mk]

/-- `σ*` respects base points. -/
theorem restrict_pt (Z : ComponentSpace X) {α β : OrbitComponent G X} (σ : α ⟶ β) :
    Z.restrict σ ⟨Z.pt, Z.pt_mem β⟩ = ⟨Z.pt, Z.pt_mem α⟩ := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (σ.1 ((1 : G) : G ⧸ α.sub))
  exact Subtype.ext ((Z.restrict_apply σ hg.symm _).trans (Z.smul_pt g))

/-- `(σ τ)* = σ* τ*`. -/
theorem restrict_comp (Z : ComponentSpace X) {α β γ : OrbitComponent G X} (σ : α ⟶ β)
    (τ : β ⟶ γ) (z : Z.sub γ) : Z.restrict (σ ≫ τ) z = Z.restrict σ (Z.restrict τ z) := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (σ.1 ((1 : G) : G ⧸ α.sub))
  obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (τ.1 ((1 : G) : G ⧸ β.sub))
  have h₁ : (σ ≫ τ).1 ((1 : G) : G ⧸ α.sub) = ((g * h : G) : G ⧸ γ.sub) := by
    have h₂ : ((g : G) : G ⧸ β.sub) = g • ((1 : G) : G ⧸ β.sub) := by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    change τ.1 (σ.1 ((1 : G) : G ⧸ α.sub)) = _
    rw [← hg, h₂, τ.1.map_smul, ← hh, MulAction.Quotient.smul_coe, smul_eq_mul]
  refine Subtype.ext ((Z.restrict_apply _ h₁ z).trans ?_)
  rw [mul_smul, Z.restrict_apply σ hg.symm, Z.restrict_apply τ hh.symm]

/-- **The functor `α ↦ Z_α`** (tom Dieck, p. 236) from the component category to the category of
pointed spaces; it is contravariant. -/
def functor (Z : ComponentSpace X) :
    (OrbitComponent G X)ᵒᵖ ⥤ Under (TopCat.of PUnit.{u + 1}) where
  obj α := Under.mk (Y := TopCat.of (Z.sub α.unop))
    (TopCat.ofHom (ContinuousMap.const _ ⟨Z.pt, Z.pt_mem α.unop⟩))
  map σ := Under.homMk (TopCat.ofHom (Z.restrict σ.unop))
    (TopCat.hom_ext (ContinuousMap.ext fun _ => Z.restrict_pt σ.unop))
  map_id α := Under.UnderMorphism.ext (TopCat.hom_ext (ContinuousMap.ext fun z =>
    Subtype.ext ((Z.restrict_apply (𝟙 α.unop) (g := 1) rfl z).trans (one_smul G _))))
  map_comp σ τ := Under.UnderMorphism.ext (TopCat.hom_ext (ContinuousMap.ext fun z =>
    Z.restrict_comp τ.unop σ.unop z))

/-- The restriction `Z_α → W_α` of a `π(X)`-map. -/
def IsMap.mapSub {Z W : ComponentSpace X} {f : Z.space ⟶ W.space} (hf : IsMap f)
    (α : OrbitComponent G X) : C(Z.sub α, W.sub α) where
  toFun z := ⟨f.toFun z, hf.mapsTo α z.2⟩
  continuous_toFun := (f.toFun.continuous.comp continuous_subtype_val).subtype_mk _

/-- **A `π(X)`-map is a natural transformation** (tom Dieck, p. 236) of the functors `α ↦ Z_α`. -/
def natTrans {Z W : ComponentSpace X} {f : Z.space ⟶ W.space} (hf : IsMap f) :
    Z.functor ⟶ W.functor where
  app α := Under.homMk (U := Z.functor.obj α) (V := W.functor.obj α)
    (TopCat.ofHom (hf.mapSub α.unop))
    (TopCat.hom_ext (ContinuousMap.ext fun _ => Subtype.ext hf.map_pt))
  naturality {α β} σ := Under.UnderMorphism.ext (TopCat.hom_ext (ContinuousMap.ext fun z => by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (σ.unop.1 ((1 : G) : G ⧸ β.unop.sub))
    exact Subtype.ext (((congrArg f.toFun (Z.restrict_apply σ.unop hg.symm z)).trans
      (f.map_smul g _)).trans (W.restrict_apply σ.unop hg.symm (hf.mapSub α.unop z)).symm)))

/-! ### Spaces over `X` with a disjoint base point -/

/-- The `G`-space `Z⁺ = Z ⊔ {pt}`. -/
abbrev addPoint (Z : GSpaceCat.{u} G) : GSpaceCat.{u} G :=
  have : ContinuousSMul G PUnit.{u + 1} := ⟨continuous_const⟩
  Z.sum ⟨PUnit.{u + 1}⟩

/-- Two objects with the same subgroup and a common point of the components are equal. -/
theorem _root_.TopComb.OrbitComponent.eq_of_mem {α β : OrbitComponent G X} (h : α.sub = β.sub)
    {x : X} (hα : x ∈ α.component) (hβ : x ∈ β.component) : α = β := by
  have h₁ := OrbitComponent.eq_ofPoint hα
  have h₂ := OrbitComponent.eq_ofPoint hβ
  rw [h₁, h₂]
  have key : ∀ (H K : Subgroup G) (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
      (hx : x ∈ fixedSet H X) (hx' : x ∈ fixedSet K X), H = K →
        OrbitComponent.ofPoint H hH hx = OrbitComponent.ofPoint K hK hx' := by
    rintro H _ _ _ _ _ rfl
    rfl
  exact key _ _ _ _ _ _ h

/-- For a morphism `σ : α → β` with `σ(H) = g K` and a point `z ∈ Z(f, β)`, the point `g z` belongs
to `Z(f, α)`. -/
theorem _root_.TopComb.OrbitComponent.smul_mem_fiber_of_hom {Z : GSpaceCat.{u} G} (f : Z ⟶ X)
    {α β : OrbitComponent G X} (σ : α ⟶ β) {g : G}
    (hg : σ.1 ((1 : G) : G ⧸ α.sub) = ((g : G) : G ⧸ β.sub)) {z : Z} (hz : z ∈ β.fiber f) :
    g • z ∈ α.fiber f := by
  have hfix : ∀ k ∈ α.sub, g⁻¹ * k * g ∈ β.sub := fun k hk => by
    have h := OrbitComponent.map_one_mem_fixedSet σ.1 k hk
    rw [hg] at h
    have h : ((k * g : G) : G ⧸ β.sub) = (g : G ⧸ β.sub) := h
    simpa [mul_assoc] using QuotientGroup.eq.1 h.symm
  refine ⟨smul_mem_fixedSet hfix hz.1, ?_⟩
  obtain ⟨y, hy, hyβ⟩ := hz.2
  refine ⟨y.comp σ.1, ?_, ?_⟩
  · change y (σ.1 ((1 : G) : G ⧸ α.sub)) = _
    rw [hg, f.map_smul, ← hy, ← y.map_smul, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  · exact σ.2.symm.trans (congrArg (EquivariantHomotopyClasses.precomp σ.1) hyβ)

/-- **`Z⁺` as a `π(X)`-space**, for a `G`-map `f : Z → X` such that the path component of `f(z)` in
`X^H` is a locally constant function of `z ∈ Z^H`: the subspaces are `(Z⁺)_α = Z(f, α)⁺`. -/
def ofMap {Z : GSpaceCat.{u} G} (f : Z ⟶ X)
    (hf : ∀ (H : Subgroup G) (hH : IsClosed (H : Set G)),
      IsLocallyConstant (fixedPointComponent f hH)) : ComponentSpace X where
  space := addPoint Z
  pt := Sum.inr PUnit.unit
  smul_pt _ := rfl
  sub α := Sum.inl '' (α.fiber f : Set Z) ∪ {Sum.inr PUnit.unit}
  pt_mem _ := Or.inr rfl
  sub_subset α := by
    rintro _ (⟨z, hz, rfl⟩ | rfl) h hh
    exacts [congrArg Sum.inl (hz.1 h hh), rfl]
  exists_mem H hH := by
    rintro (z | ⟨⟩) hz
    · have hz' : z ∈ fixedSet H Z := fun h hh => Sum.inl_injective (hz h hh)
      exact Or.inr ⟨fixedPointComponent f hH ⟨z, hz'⟩, rfl, Or.inl ⟨z, ⟨hz',
        OrbitComponent.mem_component_ofPoint hH (f.map_mem_fixedSet hz')⟩, rfl⟩⟩
    · exact Or.inl rfl
  eq_pt α β h hne := by
    rintro _ (⟨z, hz, rfl⟩ | rfl) (⟨w, hw, hwz⟩ | h')
    · obtain rfl : w = z := Sum.inl_injective hwz
      exact absurd (OrbitComponent.eq_of_mem h hz.2 hw.2) hne
    · exact h'
    · rfl
    · rfl
  isClosed_of_forall H hH C hC := by
    -- the type of a point of `(Z⁺)^H`
    let ι : fixedSubMulAction H Z → fixedSet H (addPoint Z) := fun z =>
      ⟨Sum.inl (z : Z), fun h hh => congrArg Sum.inl (z.2 h hh)⟩
    have hι : IsOpenEmbedding ι := by
      have h₁ : IsEmbedding ι := .of_comp (Continuous.subtype_mk
        (continuous_inl.comp continuous_subtype_val) _) continuous_subtype_val
        (IsEmbedding.inl.comp .subtypeVal)
      refine ⟨h₁, ?_⟩
      have h₂ : range ι = Subtype.val ⁻¹' range (Sum.inl : Z → Z ⊕ PUnit.{u + 1}) := by
        ext ⟨p, hp⟩
        constructor
        · rintro ⟨z, hz⟩
          exact ⟨z, congrArg Subtype.val hz⟩
        · rintro ⟨z, rfl⟩
          exact ⟨⟨z, fun h hh => Sum.inl_injective (hp h hh)⟩, rfl⟩
      rw [h₂]
      exact isOpen_range_inl.preimage continuous_subtype_val
    refine ⟨isOpen_iff_mem_nhds.2 ?_⟩
    rintro ⟨z | ⟨⟩, hz⟩ hzC
    · let z' : fixedSubMulAction H Z := ⟨z, fun h hh => Sum.inl_injective (hz h hh)⟩
      set α := fixedPointComponent f hH z' with hα
      let U : Set (fixedSubMulAction H Z) := {w | fixedPointComponent f hH w = α}
      have hU : IsOpen U := (hf H hH).isOpen_fiber α
      let κ : U → ↥(Sum.inl '' (α.fiber f : Set Z) ∪ {Sum.inr PUnit.unit} :
          Set (Z ⊕ PUnit.{u + 1})) := fun w =>
        ⟨Sum.inl (w : Z), Or.inl ⟨w, (fixedPointComponent_eq_iff f α w.1).1 w.2, rfl⟩⟩
      have hκ : Continuous κ :=
        (continuous_inl.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      have h₃ : IsOpen (κ ⁻¹' (Subtype.val ⁻¹' C)ᶜ) := (hC α rfl).isOpen_compl.preimage hκ
      have h₄ := hι.isOpenMap _ (hU.isOpenMap_subtype_val _ h₃)
      refine Filter.mem_of_superset (h₄.mem_nhds ⟨z', ⟨⟨z', rfl⟩, hzC, rfl⟩, rfl⟩) ?_
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact hw
    · refine Filter.mem_of_superset ((isOpen_range_inr.preimage continuous_subtype_val).mem_nhds
        (⟨PUnit.unit, rfl⟩ : Sum.inr PUnit.unit ∈ range _)) ?_
      rintro ⟨_, hw⟩ ⟨⟨⟩, rfl⟩
      exact hzC
  map_sub {α β} σ z hz := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (σ.1 ((1 : G) : G ⧸ α.sub))
    rw [← hg, cosetSMul_mk]
    rcases hz with ⟨z, hz, rfl⟩ | rfl
    · exact Or.inl ⟨g • z, OrbitComponent.smul_mem_fiber_of_hom f σ hg.symm hz, rfl⟩
    · exact Or.inr rfl

/-! ### Pushouts -/

/-- **Pushouts of `π(X)`-spaces** (tom Dieck IV(1.26)): let `P` be the pushout of `k : Z₀ → Z₁` and
`l : Z₀ → Z₂`, for `π(X)`-spaces `Z₀`, `Z₁`, `Z₂`, the last two Hausdorff, and
`π(X)`-maps `k`, `l`, where `k` is a `G`-cofibration with `k⁻¹((Z₁)_α) = (Z₀)_α`. If the maps
`Z₁ → P` and `Z₂ → P` are closed, then `P` is a `π(X)`-space, `P_α` being the union of the images
of `(Z₁)_α` and `(Z₂)_α`. -/
def pushout [LocallyCompactSpace G] {Z₀ Z₁ Z₂ : ComponentSpace X} [T2Space Z₁.space]
    [T2Space Z₂.space] {P : GSpaceCat.{u} G}
    {k : Z₀.space ⟶ Z₁.space} {l : Z₀.space ⟶ Z₂.space} {j₁ : Z₁.space ⟶ P} {j₂ : Z₂.space ⟶ P}
    (hk : GSpaceCat.IsGCofibration k) (hP : IsPushout k l j₁ j₂) (hkm : IsMap k) (hlm : IsMap l)
    (hkr : ∀ α a, k.toFun a ∈ Z₁.sub α → a ∈ Z₀.sub α) (h₁ : IsClosedMap j₁.toFun)
    (h₂ : IsClosedMap j₂.toFun) : ComponentSpace X :=
  have hw : ∀ a, j₁.toFun (k.toFun a) = j₂.toFun (l.toFun a) := fun a =>
    congrArg (fun f : Z₀.space ⟶ P => f.toFun a) hP.w
  have hpt : j₁.toFun Z₁.pt = j₂.toFun Z₂.pt := by rw [← hkm.map_pt, hw, hlm.map_pt]
  have hset := GSpaceCat.points_of_isPushout hk hP
  -- a point of `P_α` which comes from `Z₂` lies in the image of `(Z₂)_α`
  have key : ∀ α, ∀ p ∈ j₁.toFun '' Z₁.sub α ∪ j₂.toFun '' Z₂.sub α,
      p ∈ j₂.toFun '' Z₂.sub α ∨ ∃ x ∈ Z₁.sub α, x ∉ range k.toFun ∧ j₁.toFun x = p := by
    rintro α _ (⟨x, hx, rfl⟩ | h)
    · by_cases hxk : x ∈ range k.toFun
      · obtain ⟨a, rfl⟩ := hxk
        exact Or.inl ⟨l.toFun a, hlm.mapsTo α (hkr α a hx), (hw a).symm⟩
      · exact Or.inr ⟨x, hx, hxk, rfl⟩
    · exact Or.inl h
  { space := P
    pt := j₂.toFun Z₂.pt
    smul_pt := fun g => by rw [← j₂.map_smul, Z₂.smul_pt]
    sub := fun α => j₁.toFun '' Z₁.sub α ∪ j₂.toFun '' Z₂.sub α
    pt_mem := fun α => Or.inr ⟨_, Z₂.pt_mem α, rfl⟩
    sub_subset := by
      rintro α _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      exacts [j₁.map_mem_fixedSet (Z₁.sub_subset α hx), j₂.map_mem_fixedSet (Z₂.sub_subset α hx)]
    exists_mem := by
      obtain ⟨-, hinj₂, hcov, -, hinj₁⟩ := hset
      have h₂' : ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ y : Z₂.space,
          j₂.toFun y ∈ fixedSet H P → j₂.toFun y = j₂.toFun Z₂.pt ∨ ∃ α : OrbitComponent G X,
            α.sub = H ∧ j₂.toFun y ∈ j₁.toFun '' Z₁.sub α ∪ j₂.toFun '' Z₂.sub α := by
        intro H hH y hy
        have hy' : y ∈ fixedSet H Z₂.space := fun h hh => hinj₂ (by rw [j₂.map_smul, hy h hh])
        rcases Z₂.exists_mem H hH y hy' with rfl | ⟨α, hα, hyα⟩
        exacts [Or.inl rfl, Or.inr ⟨α, hα, Or.inr ⟨y, hyα, rfl⟩⟩]
      intro H hH p hp
      rcases hcov p with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · by_cases hxk : x ∈ range k.toFun
        · obtain ⟨a, rfl⟩ := hxk
          rw [hw] at hp ⊢
          exact h₂' H hH _ hp
        · have hx : x ∈ fixedSet H Z₁.space := fun h hh => (hinj₁ x (h • x) hxk (by
            rw [j₁.map_smul, hp h hh])).symm
          rcases Z₁.exists_mem H hH x hx with rfl | ⟨α, hα, hxα⟩
          exacts [Or.inl hpt, Or.inr ⟨α, hα, Or.inl ⟨x, hxα, rfl⟩⟩]
      · exact h₂' H hH y hp
    eq_pt := by
      obtain ⟨-, hinj₂, -, hmeet, hinj₁⟩ := hset
      intro α β h hne p hpα hpβ
      rcases key α p hpα with ⟨y, hy, rfl⟩ | ⟨x, hx, hxk, rfl⟩
      · rcases key β _ hpβ with ⟨y', hy', he⟩ | ⟨x', -, hxk', he⟩
        · obtain rfl := hinj₂ he
          exact congrArg _ (Z₂.eq_pt α β h hne _ hy hy')
        · exact absurd (hmeet _ _ he) hxk'
      · rcases key β _ hpβ with ⟨y', -, he⟩ | ⟨x', hx', -, he⟩
        · exact absurd (hmeet _ _ he.symm) hxk
        · obtain rfl := hinj₁ x x' hxk he.symm
          rw [Z₁.eq_pt α β h hne _ hx hx', hpt]
    isClosed_of_forall := by
      obtain ⟨-, hinj₂, hcov, -, hinj₁⟩ := hset
      intro H hH C hC
      -- the parts of `C ∩ P^H` coming from `Z₁` and `Z₂`
      have part : ∀ (Z : ComponentSpace X) [T2Space Z.space] (j : Z.space ⟶ P)
          (_ : IsClosedMap j.toFun) (_ : ∀ α, MapsTo j.toFun (Z.sub α)
            (j₁.toFun '' Z₁.sub α ∪ j₂.toFun '' Z₂.sub α)),
          IsClosed (j.toFun '' (fixedSet H Z.space ∩ j.toFun ⁻¹' C)) := by
        intro Z _ j hj hjα
        refine hj _ ?_
        have h₃ : IsClosed (fixedSet H Z.space) := isClosed_fixedSubMulAction (X := Z.space)
        rw [← Subtype.image_preimage_coe]
        refine h₃.isClosedMap_subtype_val _ (Z.isClosed_of_forall H hH _ fun α hα => ?_)
        exact (hC α hα).preimage ((j.toFun.continuous.comp continuous_subtype_val).subtype_mk
          fun z : Z.sub α => hjα α z.2)
      have c₁ := part Z₁ j₁ h₁ fun α x hx => Or.inl ⟨x, hx, rfl⟩
      have c₂ := part Z₂ j₂ h₂ fun α x hx => Or.inr ⟨x, hx, rfl⟩
      have h₂' : ∀ y : Z₂.space, j₂.toFun y ∈ fixedSet H P → j₂.toFun y ∈ C →
          j₂.toFun y ∈ j₂.toFun '' (fixedSet H Z₂.space ∩ j₂.toFun ⁻¹' C) := fun y hy hyC =>
        ⟨y, ⟨fun h hh => hinj₂ (by rw [j₂.map_smul, hy h hh]), hyC⟩, rfl⟩
      convert (c₁.union c₂).preimage continuous_subtype_val using 1
      ext ⟨p, hp⟩
      constructor
      · intro hpC
        rcases hcov p with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · by_cases hxk : x ∈ range k.toFun
          · obtain ⟨a, rfl⟩ := hxk
            refine Or.inr ?_
            change j₁.toFun (k.toFun a) ∈ _
            rw [hw]
            exact h₂' _ (hw a ▸ hp) (hw a ▸ hpC)
          · exact Or.inl ⟨x, ⟨fun h hh => (hinj₁ x (h • x) hxk (by
              rw [j₁.map_smul, hp h hh])).symm, hpC⟩, rfl⟩
        · exact Or.inr (h₂' y hp hpC)
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        exacts [hx.2, hx.2]
    map_sub := by
      intro α β σ p hp
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (σ.1 ((1 : G) : G ⧸ α.sub))
      rw [← hg, cosetSMul_mk]
      rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · refine Or.inl ⟨_, Z₁.map_sub σ x hx, ?_⟩
        rw [← hg, cosetSMul_mk, j₁.map_smul]
      · refine Or.inr ⟨_, Z₂.map_sub σ x hx, ?_⟩
        rw [← hg, cosetSMul_mk, j₂.map_smul] }

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [CompactSpace G]

/-- The `G`-space `G/H × S`, for a space `S` with trivial action. -/
def cosetProd (H : Subgroup G) (S : Type u) [TopologicalSpace S] : GSpaceCat.{u} G :=
  let _ : MulAction G S :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have : ContinuousSMul G S := ⟨continuous_snd⟩
  ⟨(G ⧸ H) × S⟩

/-- The `G`-map `G/H × S → X`, `(g H, s) ↦ g x`, for `x ∈ X^H`. -/
def cosetProdHom {H : Subgroup G} {x : X} (hx : x ∈ fixedSet H X) (S : Type u)
    [TopologicalSpace S] : cosetProd H S ⟶ X where
  toFun := (cosetHom hx).toFun.comp (ContinuousMap.fst : C((G ⧸ H) × S, G ⧸ H))
  map_smul g p := (cosetHom hx).map_smul g (show (G ⧸ H) × S from p).1

include hG in
/-- For `f : G/H × S → X`, `(g H, s) ↦ g x`, the path component of `f(z)` in `X^K` is locally
constant on `(G/H × S)^K`. -/
theorem isLocallyConstant_cosetProdHom {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) (S : Type u) [TopologicalSpace S] (K : Subgroup G)
    (hK : IsClosed (K : Set G)) :
    IsLocallyConstant (fixedPointComponent (cosetProdHom hx S) hK) := by
  have h := isLocallyConstant_fixedPointComponent (CompactGENR.orbit hG H hH).isGENR
    (Z := cosetSpace H) (cosetHom hx) hK
  exact h.comp_continuous (f := fun z : fixedSubMulAction K (cosetProd H S) =>
    (⟨(show (G ⧸ H) × S from z.1).1, fun k hk => congrArg Prod.fst (z.2 k hk)⟩ :
      fixedSubMulAction K (cosetSpace H)))
    (((continuous_fst (X := G ⧸ H) (Y := S)).comp continuous_subtype_val).subtype_mk _)

/-- **The `π(X)`-space `((G/H, α) × S)⁺`** (tom Dieck, p. 236) for the object `α : G/H → X`,
`g H ↦ g x`, and a space `S` with trivial action. Its subspace for an object `β : G/K → X` is
`(Hom(β, α) × S)⁺`; here `Hom(β, α)` is the subspace `(G/H)^K ∩ α⁻¹(X^K_β)` of `G/H`. -/
def cell {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X} (hx : x ∈ fixedSet H X) (S : Type u)
    [TopologicalSpace S] : ComponentSpace X :=
  ofMap (cosetProdHom hx S) (isLocallyConstant_cosetProdHom hG hH hx S)

omit [CompactSpace G] in
/-- **The morphisms of the component category as points**: for objects `β : G/K → X` and
`α : G/H → X`, `g H ↦ g x`, the map `σ ↦ σ(K)` is a bijection from the set of morphisms `β → α` to
`(G/H)^K ∩ α⁻¹(X^K_β)`. -/
theorem bijective_hom_apply_one (β : OrbitComponent G X) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) {x : X} (hx : x ∈ fixedSet H X) :
    ∃ e : (β ⟶ OrbitComponent.ofPoint H hH hx) ≃ β.fiber (cosetHom hx),
      ∀ σ, (e σ : G ⧸ H) = σ.1 ((1 : G) : G ⧸ β.sub) := by
  have hmem : ∀ σ : β ⟶ OrbitComponent.ofPoint H hH hx,
      (σ.1 ((1 : G) : G ⧸ β.sub) : G ⧸ H) ∈ β.fiber (cosetHom hx) := fun σ => by
    refine ⟨OrbitComponent.map_one_mem_fixedSet σ.1, ?_⟩
    exact ⟨(OrbitComponent.pointMap H hx).comp σ.1, rfl, σ.2.symm⟩
  refine ⟨Equiv.ofBijective (fun σ => ⟨_, hmem σ⟩) ⟨fun σ τ h => ?_, fun q => ?_⟩, fun _ => rfl⟩
  · have h₁ : σ.1 ((1 : G) : G ⧸ β.sub) = τ.1 ((1 : G) : G ⧸ β.sub) := congrArg Subtype.val h
    refine Subtype.ext (DFunLike.ext _ _ fun p => ?_)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    have h₂ : ((g : G) : G ⧸ β.sub) = g • ((1 : G) : G ⧸ β.sub) := by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    rw [h₂, σ.1.map_smul, τ.1.map_smul, h₁]
  · refine ⟨⟨OrbitComponent.pointMap (X := G ⧸ H) β.sub q.2.1, ?_⟩, Subtype.ext
      (OrbitComponent.pointMap_one (X := G ⧸ H) β.sub q.2.1)⟩
    refine ((OrbitComponent.mem_component_iff _).1 ?_).symm
    have h := q.2.2
    change (OrbitComponent.pointMap H hx) (OrbitComponent.pointMap (X := G ⧸ H) β.sub q.2.1
      ((1 : G) : G ⧸ β.sub)) ∈ β.component
    rw [OrbitComponent.pointMap_one]
    exact h

/-- The map `((G/H, α) × S)⁺ → ((G/H, α) × D)⁺` given by a map `i : S → D`. -/
def cellMap {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X} (hx : x ∈ fixedSet H X)
    {S D : Type u} [TopologicalSpace S] [TopologicalSpace D] (i : C(S, D)) :
    (cell hG hH hx S).space ⟶ (cell hG hH hx D).space where
  toFun := ⟨Sum.map (Prod.map id i : (G ⧸ H) × S → (G ⧸ H) × D) id,
    (continuous_id.prodMap i.continuous).sumMap continuous_id⟩
  map_smul g := by rintro (p | p) <;> rfl

/-- The map `((G/H, α) × S)⁺ → ((G/H, α) × D)⁺` is a `π(X)`-map, and the subspaces of the source
are the preimages of the subspaces of the target. -/
theorem isMap_cellMap {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X} (hx : x ∈ fixedSet H X)
    {S D : Type u} [TopologicalSpace S] [TopologicalSpace D] (i : C(S, D)) :
    IsMap (cellMap hG hH hx i) ∧
      ∀ α a, (cellMap hG hH hx i).toFun a ∈ (cell hG hH hx D).sub α →
        a ∈ (cell hG hH hx S).sub α := by
  have h : ∀ (α : OrbitComponent G X) (p : (G ⧸ H) × S),
      (show cosetProd H S from p) ∈ α.fiber (cosetProdHom hx S) ↔
        (show cosetProd H D from (p.1, i p.2)) ∈ α.fiber (cosetProdHom hx D) := fun α p =>
    and_congr ⟨fun hp k hk => Prod.ext (congrArg Prod.fst (hp k hk) :) rfl,
      fun hp k hk => Prod.ext (congrArg Prod.fst (hp k hk) :) rfl⟩ Iff.rfl
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · rintro α _ (⟨p, hp, rfl⟩ | rfl)
    exacts [Or.inl ⟨_, (h α p).1 hp, rfl⟩, Or.inr rfl]
  · rintro α (p | ⟨⟩) (⟨q, hq, hqp⟩ | hp)
    · refine Or.inl ⟨p, (h α p).2 ?_, rfl⟩
      have h₁ : q = (show cosetProd H D from (p.1, i p.2)) := Sum.inl_injective hqp
      exact h₁ ▸ hq
    · exact absurd hp Sum.inl_ne_inr
    · exact Or.inr rfl
    · exact Or.inr rfl

/-- **The inclusion `((G/H, α) × S)⁺ → ((G/H, α) × D)⁺` is a `G`-cofibration**, if `i : S → D` has
the homotopy extension property, for example for `S^{n-1} ⊆ Dⁿ`. -/
theorem isGCofibration_cellMap {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) {S D : Type u} [TopologicalSpace S] [TopologicalSpace D] (i : C(S, D))
    (hi : ∀ (Y : Type u) [TopologicalSpace Y] (f : C(D, Y)) (h : C(unitInterval × S, Y)),
      (∀ a, h (0, a) = f (i a)) → ∃ F : C(unitInterval × D, Y), (∀ x, F (0, x) = f x) ∧
        ∀ t a, F (t, i a) = h (t, a)) :
    GSpaceCat.IsGCofibration (cellMap hG hH hx i) := by
  have := hG.t2Space
  have : IsClosed (H : Set G) := hH
  have : CompactSpace (cosetSpace H) := inferInstanceAs (CompactSpace (G ⧸ H))
  have : T2Space (cosetSpace H) := inferInstanceAs (T2Space (G ⧸ H))
  let k : cosetProd H S ⟶ cosetProd H D := ⟨⟨(Prod.map id i : (G ⧸ H) × S → (G ⧸ H) × D),
    continuous_id.prodMap i.continuous⟩, fun _ _ => rfl⟩
  have hk : GSpaceCat.IsGCofibration k := GSpaceCat.isGCofibration_prod (Z := cosetSpace H) hi
    (Homeomorph.refl ((G ⧸ H) × S)) (fun _ _ _ => rfl) (Homeomorph.refl ((G ⧸ H) × D))
    (fun _ _ => rfl) k fun _ => rfl
  intro T f h h0 hhG
  let inlS : C(cosetProd H S, addPoint (cosetProd H S)) := ⟨Sum.inl, continuous_inl⟩
  let inlD : cosetProd H D ⟶ (cell hG hH hx D).space := ⟨⟨Sum.inl, continuous_inl⟩, fun _ _ => rfl⟩
  obtain ⟨F, hF₀, hFG, hF⟩ := hk T (inlD ≫ f)
    (h.comp (ContinuousMap.prodMap (.id _) inlS)) (fun a => h0 (Sum.inl a))
    fun t g a => hhG t g (Sum.inl a)
  let F' : unitInterval × (cosetProd H D ⊕ PUnit.{u + 1}) → T := fun p =>
    Sum.elim (fun d => F (p.1, d)) (fun _ => h (p.1, Sum.inr PUnit.unit)) p.2
  have hF' : Continuous F' := by
    refine continuous_prod_sum_iff.2 ⟨F.continuous, ?_⟩
    exact h.continuous.comp (continuous_fst.prodMk continuous_const)
  refine ⟨⟨F', hF'⟩, ?_, ?_, ?_⟩
  · rintro (d | ⟨⟩)
    exacts [hF₀ d, h0 (Sum.inr PUnit.unit)]
  · rintro t g (d | ⟨⟩)
    exacts [hFG t g d, hhG t g (Sum.inr PUnit.unit)]
  · rintro t (a | ⟨⟩)
    exacts [hF t a, rfl]

end ComponentSpace

end TopComb

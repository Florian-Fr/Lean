module

public import TopComb.TransformationGroups.Pullback
public import TopComb.TransformationGroups.PrincipalBundleMaps

/-!
# Equivariant maps as sections

The description of equivariant maps by sections in T. tom Dieck, *Transformation Groups* (de
Gruyter, 1987), Section I.7 (pp. 50–53), after G. Segal. For `G`-spaces `X` and `Y`:

* `isotropyPairs G X Y`: the `G`-subspace `I(X, Y) = {(x, y) | G_x ⊆ G_y}` of `X × Y`; its orbit
  space `M(X, Y)` and the map `q = isotropyPairsProj G X Y : M(X, Y) → X / G` induced by the
  projection; for an equivariant map `f`, the section `s_f = isotropyPairsSection f` of `q`,
  `G x ↦ G (x, f x)`.
* `IsAdmissible G X Y`: the pair `(X, Y)` is admissible when the square formed by `I(X, Y) → X`,
  `I(X, Y) → M(X, Y)`, `q` and `X → X / G` is a pull-back, that is, the canonical map
  `I(X, Y) → M(X, Y) ×_{X/G} X` (`isotropyPairsToPullback`) is a homeomorphism.
* `IsAdmissible.bijective_isotropyPairsSection`: for an admissible pair, `f ↦ s_f` is a bijection
  from equivariant maps `X → Y` onto the sections of `q`;
  `IsAdmissible.equivariantHomotopic_iff`: two equivariant maps are equivariantly homotopic
  exactly when their sections are homotopic through sections.
* `isAdmissible_of_compactSpace`: for a compact group and Hausdorff `X`, `Y` every pair is
  admissible; `HasEquivariantCharts.isAdmissible`: if `X` is the total space of a principal
  bundle, every pair `(X, Y)` is admissible.
* `IsAdmissible.prod_trivial`, `isotropyPairsQuotientProdHomeomorph`, `isotropyPairsProj_prod`:
  with a space `T` with trivial action, `(X × T, Y)` is admissible when `(X, Y)` is, and
  `M(X × T, Y) ≅ M(X, Y) × T` over `X / G × T`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction

namespace TopComb

section Pairs

variable (G X Y : Type*) [Group G] [MulAction G X] [MulAction G Y]

/-- The `G`-subspace `I(X, Y) = {(x, y) | G_x ⊆ G_y}` of `X × Y` with the diagonal action (tom
Dieck, *Transformation Groups*, p. 50). -/
def isotropyPairs : SubMulAction G (X × Y) where
  carrier := {z | stabilizer G z.1 ≤ stabilizer G z.2}
  smul_mem' g z hz k hk := by
    rw [mem_stabilizer_iff] at hk ⊢
    have hx : (g⁻¹ * k * g) • z.1 = z.1 := by
      rw [mul_smul, mul_smul, ← Prod.smul_fst, hk, Prod.smul_fst, inv_smul_smul]
    have hy : (g⁻¹ * k * g) • z.2 = z.2 := hz hx
    rw [Prod.smul_snd]
    calc k • g • z.2 = g • (g⁻¹ * k * g) • z.2 := by rw [mul_smul, mul_smul, smul_inv_smul]
      _ = g • z.2 := by rw [hy]

variable {G X Y}

theorem mem_isotropyPairs {z : X × Y} :
    z ∈ isotropyPairs G X Y ↔ stabilizer G z.1 ≤ stabilizer G z.2 :=
  Iff.rfl

/-- The isotropy group of a point `(x, y)` of `I(X, Y)` is `G_x`. -/
theorem stabilizer_isotropyPairs (w : isotropyPairs G X Y) :
    stabilizer G w = stabilizer G (w : X × Y).1 := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff]
  refine ⟨fun h => congrArg (fun w : isotropyPairs G X Y => (w : X × Y).1) h, fun h => ?_⟩
  exact Subtype.ext (Prod.ext h (w.2 h))

theorem stabilizer_le_isotropyPairs_of_map (f : X → Y)
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) (x : X) :
    (x, f x) ∈ isotropyPairs G X Y :=
  stabilizer_le_stabilizer_apply hf x

variable [TopologicalSpace X] [TopologicalSpace Y]

instance [TopologicalSpace G] [ContinuousSMul G X] [ContinuousSMul G Y] :
    ContinuousSMul G (isotropyPairs G X Y) :=
  ⟨(continuous_smul.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

variable (G X Y) in
/-- The map `q : M(X, Y) → X / G` of orbit spaces induced by the projection `I(X, Y) → X`,
where `M(X, Y) = I(X, Y) / G` (tom Dieck, *Transformation Groups*, p. 51). -/
def isotropyPairsProj :
    C(orbitRel.Quotient G (isotropyPairs G X Y), orbitRel.Quotient G X) :=
  ⟨orbitSpaceMap (fun w : isotropyPairs G X Y => (w : X × Y).1) fun _ _ => rfl,
    continuous_orbitSpaceMap (continuous_fst.comp continuous_subtype_val) _⟩

@[simp]
theorem isotropyPairsProj_mk (w : isotropyPairs G X Y) :
    isotropyPairsProj G X Y (Quotient.mk _ w) = Quotient.mk _ (w : X × Y).1 :=
  rfl

/-- The section `s_f : X / G → M(X, Y)`, `G x ↦ G (x, f x)`, of `q` defined by an equivariant
map `f` (tom Dieck, *Transformation Groups*, p. 51). -/
def isotropyPairsSection (f : EquivariantMap G X Y) :
    C(orbitRel.Quotient G X, orbitRel.Quotient G (isotropyPairs G X Y)) :=
  ⟨orbitSpaceMap (fun x => (⟨(x, f x), stabilizer_le_isotropyPairs_of_map f f.map_smul x⟩ :
      isotropyPairs G X Y)) fun g x => Subtype.ext (Prod.ext rfl (f.map_smul g x)),
    continuous_orbitSpaceMap (Continuous.subtype_mk (continuous_id.prodMk f.continuous) _) _⟩

@[simp]
theorem isotropyPairsSection_mk (f : EquivariantMap G X Y) (x : X) :
    isotropyPairsSection f (Quotient.mk _ x) =
      Quotient.mk _ (⟨(x, f x), stabilizer_le_isotropyPairs_of_map f f.map_smul x⟩ :
        isotropyPairs G X Y) :=
  rfl

theorem isotropyPairsProj_isotropyPairsSection (f : EquivariantMap G X Y)
    (b : orbitRel.Quotient G X) : isotropyPairsProj G X Y (isotropyPairsSection f b) = b := by
  induction b using Quotient.inductionOn with
  | h x => rfl

variable (G X Y) in
/-- The canonical map `I(X, Y) → M(X, Y) ×_{X/G} X`, `w ↦ (G w, x)`, into the pull-back of the
orbit map of `X` along `q`. -/
def isotropyPairsToPullback :
    EquivariantMap G (isotropyPairs G X Y) (Pullback (isotropyPairsProj G X Y)) :=
  ⟨⟨fun w => Pullback.mk (Quotient.mk _ w) (w : X × Y).1 rfl,
    Continuous.subtype_mk (continuous_quotient_mk'.prodMk
      (continuous_fst.comp continuous_subtype_val)) _⟩,
    fun g w => Pullback.ext (quotient_mk_orbitRel_smul g w) rfl⟩

@[simp]
theorem fst_isotropyPairsToPullback (w : isotropyPairs G X Y) :
    Pullback.fst _ (isotropyPairsToPullback G X Y w) = Quotient.mk _ w :=
  rfl

@[simp]
theorem snd_isotropyPairsToPullback (w : isotropyPairs G X Y) :
    Pullback.snd _ (isotropyPairsToPullback G X Y w) = (w : X × Y).1 :=
  rfl

variable (G X Y) in
/-- **Admissible pairs** (tom Dieck, *Transformation Groups*, display I.(7.1)). The pair
`(X, Y)` is admissible when the square of `I(X, Y) → X`, `I(X, Y) → M(X, Y)`,
`q : M(X, Y) → X / G` and `X → X / G` is a pull-back: the canonical map
`I(X, Y) → M(X, Y) ×_{X/G} X` is a homeomorphism. -/
def IsAdmissible : Prop :=
  IsHomeomorph (isotropyPairsToPullback G X Y)

/-! ### Sections of admissible pairs -/

namespace IsAdmissible

variable (h : IsAdmissible G X Y)
include h

/-- The homeomorphism `I(X, Y) ≅ M(X, Y) ×_{X/G} X` of an admissible pair. -/
def homeomorph : isotropyPairs G X Y ≃ₜ Pullback (isotropyPairsProj G X Y) :=
  IsHomeomorph.homeomorph _ h

theorem homeomorph_apply (w : isotropyPairs G X Y) :
    h.homeomorph w = isotropyPairsToPullback G X Y w :=
  rfl

theorem homeomorph_symm_toPullback (w : isotropyPairs G X Y) :
    h.homeomorph.symm (isotropyPairsToPullback G X Y w) = w :=
  h.homeomorph.symm_apply_apply w

theorem fst_homeomorph_symm (P : Pullback (isotropyPairsProj G X Y)) :
    ((h.homeomorph.symm P : isotropyPairs G X Y) : X × Y).1 = Pullback.snd _ P := by
  conv_rhs => rw [← h.homeomorph.apply_symm_apply P]
  rfl

theorem mk_homeomorph_symm (P : Pullback (isotropyPairsProj G X Y)) :
    Quotient.mk _ (h.homeomorph.symm P) = Pullback.fst _ P := by
  conv_rhs => rw [← h.homeomorph.apply_symm_apply P]
  rfl

theorem homeomorph_symm_smul (g : G) (P : Pullback (isotropyPairsProj G X Y)) :
    h.homeomorph.symm (g • P) = g • h.homeomorph.symm P := by
  apply h.homeomorph.injective
  rw [h.homeomorph.apply_symm_apply, homeomorph_apply, (isotropyPairsToPullback G X Y).map_smul,
    ← h.homeomorph_apply, h.homeomorph.apply_symm_apply]

/-- The map `Z → Y` lifted from maps `σ : Z → M(X, Y)` and `α : Z → X` over `X / G`. -/
def lift {Z : Type*} [TopologicalSpace Z] (σ : C(Z, orbitRel.Quotient G (isotropyPairs G X Y)))
    (α : C(Z, X)) (hσα : ∀ z, isotropyPairsProj G X Y (σ z) = Quotient.mk _ (α z)) : C(Z, Y) :=
  ⟨fun z => ((h.homeomorph.symm (Pullback.mk (σ z) (α z) (hσα z)) : isotropyPairs G X Y) :
      X × Y).2,
    continuous_snd.comp (continuous_subtype_val.comp (h.homeomorph.symm.continuous.comp
      (Continuous.subtype_mk (σ.continuous.prodMk α.continuous) _)))⟩

theorem lift_apply_eq {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z']
    (σ : C(Z, orbitRel.Quotient G (isotropyPairs G X Y))) (α : C(Z, X))
    (hσα : ∀ z, isotropyPairsProj G X Y (σ z) = Quotient.mk _ (α z))
    (σ' : C(Z', orbitRel.Quotient G (isotropyPairs G X Y))) (α' : C(Z', X))
    (hσα' : ∀ z, isotropyPairsProj G X Y (σ' z) = Quotient.mk _ (α' z)) {z : Z} {z' : Z'}
    (h₁ : σ z = σ' z') (h₂ : α z = α' z') : h.lift σ α hσα z = h.lift σ' α' hσα' z' := by
  simp only [lift, ContinuousMap.coe_mk]
  have : Pullback.mk (σ z) (α z) (hσα z) = Pullback.mk (σ' z') (α' z') (hσα' z') :=
    Pullback.ext h₁ h₂
  rw [this]

theorem lift_smul {Z : Type*} [TopologicalSpace Z] [MulAction G Z]
    (σ : C(Z, orbitRel.Quotient G (isotropyPairs G X Y))) (α : C(Z, X))
    (hσα : ∀ z, isotropyPairsProj G X Y (σ z) = Quotient.mk _ (α z))
    (hσ : ∀ (g : G) z, σ (g • z) = σ z) (hα : ∀ (g : G) z, α (g • z) = g • α z) (g : G) (z : Z) :
    h.lift σ α hσα (g • z) = g • h.lift σ α hσα z := by
  have hP : Pullback.mk (σ (g • z)) (α (g • z)) (hσα _) =
      g • Pullback.mk (σ z) (α z) (hσα z) := Pullback.ext (hσ g z) (hα g z)
  simp only [lift, ContinuousMap.coe_mk, hP, h.homeomorph_symm_smul]
  rfl

/-- The lift of `(s_f, id)` is `f`. -/
theorem lift_isotropyPairsSection (f : EquivariantMap G X Y) (x : X) :
    h.lift ((isotropyPairsSection f).comp ⟨_, continuous_quotient_mk'⟩) (ContinuousMap.id X)
      (fun _ => rfl) x = f x := by
  simp only [lift, ContinuousMap.coe_mk]
  have : Pullback.mk (isotropyPairsSection f (Quotient.mk _ x)) x rfl =
      isotropyPairsToPullback G X Y ⟨(x, f x), stabilizer_le_isotropyPairs_of_map f f.map_smul x⟩ :=
    rfl
  erw [this, h.homeomorph_symm_toPullback]

/-- The lifted point of `I(X, Y)` is `(α z, lift z)`. -/
theorem coe_homeomorph_symm_mk {Z : Type*} [TopologicalSpace Z]
    (σ : C(Z, orbitRel.Quotient G (isotropyPairs G X Y))) (α : C(Z, X))
    (hσα : ∀ z, isotropyPairsProj G X Y (σ z) = Quotient.mk _ (α z)) (z : Z) :
    ((h.homeomorph.symm (Pullback.mk (σ z) (α z) (hσα z)) : isotropyPairs G X Y) : X × Y) =
      (α z, h.lift σ α hσα z) :=
  Prod.ext (h.fst_homeomorph_symm _) rfl

/-- The equivariant map `X → Y` defined by a section `s` of `q`. -/
def mapOfSection (s : C(orbitRel.Quotient G X, orbitRel.Quotient G (isotropyPairs G X Y)))
    (hs : ∀ b, isotropyPairsProj G X Y (s b) = b) : EquivariantMap G X Y :=
  ⟨h.lift (s.comp ⟨_, continuous_quotient_mk'⟩) (ContinuousMap.id X) (fun _ => hs _),
    h.lift_smul _ _ _ (fun g x => congrArg s (quotient_mk_orbitRel_smul g x)) fun _ _ => rfl⟩

theorem isotropyPairsSection_mapOfSection
    (s : C(orbitRel.Quotient G X, orbitRel.Quotient G (isotropyPairs G X Y)))
    (hs : ∀ b, isotropyPairsProj G X Y (s b) = b) :
    isotropyPairsSection (h.mapOfSection s hs) = s := by
  ext b
  induction b using Quotient.inductionOn with
  | h x =>
    have h1 := h.mk_homeomorph_symm (Pullback.mk (s (Quotient.mk _ x)) x (hs _))
    rw [Pullback.fst_mk] at h1
    rw [← h1, isotropyPairsSection_mk]
    congr 1
    exact Subtype.ext (h.coe_homeomorph_symm_mk (s.comp ⟨_, continuous_quotient_mk'⟩)
      (ContinuousMap.id X) (fun _ => hs _) x).symm

theorem mapOfSection_isotropyPairsSection (f : EquivariantMap G X Y) :
    h.mapOfSection (isotropyPairsSection f) (isotropyPairsProj_isotropyPairsSection f) = f :=
  EquivariantMap.ext fun x => h.lift_isotropyPairsSection f x

/-- **Equivariant maps are sections** (tom Dieck, *Transformation Groups*, Proposition I.(7.2),
first part). For an admissible pair `(X, Y)`, `f ↦ s_f` is a bijection from the equivariant maps
`X → Y` onto the sections of `q : M(X, Y) → X / G`. -/
theorem bijective_isotropyPairsSection :
    Bijective fun f : EquivariantMap G X Y =>
      (⟨isotropyPairsSection f, isotropyPairsProj_isotropyPairsSection f⟩ :
        {s : C(orbitRel.Quotient G X, orbitRel.Quotient G (isotropyPairs G X Y)) //
          ∀ b, isotropyPairsProj G X Y (s b) = b}) := by
  refine ⟨fun f f' hff' => ?_, fun s => ⟨h.mapOfSection s.1 s.2,
    Subtype.ext (h.isotropyPairsSection_mapOfSection s.1 s.2)⟩⟩
  rw [← h.mapOfSection_isotropyPairsSection f, ← h.mapOfSection_isotropyPairsSection f']
  have := congrArg Subtype.val hff'
  simp only at this
  simp_rw [this]

/-- **Equivariant homotopies are homotopies of sections** (tom Dieck, *Transformation Groups*,
Proposition I.(7.2), second part). For an admissible pair `(X, Y)`, two equivariant maps
`f₀, f₁ : X → Y` are equivariantly homotopic exactly when the sections `s_{f₀}` and `s_{f₁}` of
`q` are homotopic through sections of `q`. -/
theorem equivariantHomotopic_iff [TopologicalSpace G] [ContinuousConstSMul G X]
    (f₀ f₁ : EquivariantMap G X Y) :
    EquivariantHomotopic f₀ f₁ ↔
      ContinuousMap.HomotopicWith (isotropyPairsSection f₀) (isotropyPairsSection f₁)
        fun s => ∀ b, isotropyPairsProj G X Y (s b) = b := by
  have hQ : IsQuotientMap (Prod.map (id : unitInterval → unitInterval)
      (Quotient.mk (orbitRel G X))) :=
    (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_quotientMk).isQuotientMap
  constructor
  · rintro ⟨H⟩
    -- the homotopy of sections `(t, G x) ↦ G (x, H(t, x))`
    let S : unitInterval × orbitRel.Quotient G X → orbitRel.Quotient G (isotropyPairs G X Y) :=
      fun z => Quotient.liftOn z.2 (fun x => Quotient.mk _ (⟨(x, H (z.1, x)),
          stabilizer_le_isotropyPairs_of_map (fun x => H (z.1, x)) (fun g x => H.prop' z.1 g x)
            x⟩ : isotropyPairs G X Y)) fun x x' hxx' => by
        obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hxx')
        refine Quotient.sound (orbitRel_apply.2 ⟨g, Subtype.ext (Prod.ext rfl ?_)⟩)
        exact (H.prop' z.1 g x').symm
    have hS : Continuous S := by
      rw [hQ.continuous_iff]
      exact continuous_quotient_mk'.comp (Continuous.subtype_mk
        (continuous_snd.prodMk H.continuous) _)
    refine ⟨⟨⟨⟨S, hS⟩, fun b => ?_, fun b => ?_⟩, fun t b => ?_⟩⟩
    · induction b using Quotient.inductionOn with
      | h x =>
        show Quotient.mk _ _ = Quotient.mk _ _
        congr 2
        exact Prod.ext rfl (H.apply_zero x)
    · induction b using Quotient.inductionOn with
      | h x =>
        show Quotient.mk _ _ = Quotient.mk _ _
        congr 2
        exact Prod.ext rfl (H.apply_one x)
    · induction b using Quotient.inductionOn with
      | h x => rfl
  · rintro ⟨S⟩
    let σ : C(unitInterval × X, orbitRel.Quotient G (isotropyPairs G X Y)) :=
      ⟨fun z => S (z.1, Quotient.mk _ z.2), S.continuous.comp (continuous_fst.prodMk
        (continuous_quotient_mk'.comp continuous_snd))⟩
    have hσα : ∀ z : unitInterval × X,
        isotropyPairsProj G X Y (σ z) = Quotient.mk _ (ContinuousMap.snd z) := fun z =>
      S.prop' z.1 (Quotient.mk _ z.2)
    let L := h.lift σ ContinuousMap.snd hσα
    have hL : ∀ (t : unitInterval) (g : G) (x : X), L (t, g • x) = g • L (t, x) := by
      intro t g x
      let : MulAction G (unitInterval × X) :=
        { smul := fun g z => (z.1, g • z.2)
          one_smul := fun z => Prod.ext rfl (one_smul G z.2)
          mul_smul := fun g g' z => Prod.ext rfl (mul_smul g g' z.2) }
      exact h.lift_smul σ ContinuousMap.snd hσα
        (fun g z => congrArg (fun b => S (z.1, b)) (quotient_mk_orbitRel_smul g z.2))
        (fun _ _ => rfl) g (t, x)
    have h0 : ∀ x, L (0, x) = f₀ x := fun x =>
      (h.lift_apply_eq σ ContinuousMap.snd hσα _ (ContinuousMap.id X) (fun _ => rfl)
        (S.apply_zero (Quotient.mk _ x)) rfl).trans (h.lift_isotropyPairsSection f₀ x)
    have h1 : ∀ x, L (1, x) = f₁ x := fun x =>
      (h.lift_apply_eq σ ContinuousMap.snd hσα _ (ContinuousMap.id X) (fun _ => rfl)
        (S.apply_one (Quotient.mk _ x)) rfl).trans (h.lift_isotropyPairsSection f₁ x)
    exact ⟨⟨⟨L, h0, h1⟩, hL⟩⟩

end IsAdmissible

/-! ### Admissibility criteria -/

/-- **Compact groups give admissible pairs** (tom Dieck, *Transformation Groups*, Proposition
I.(7.3)). For a compact group `G` and Hausdorff `G`-spaces `X` and `Y`, the pair `(X, Y)` is
admissible. -/
theorem isAdmissible_of_compactSpace [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [ContinuousSMul G X] [ContinuousSMul G Y] [T2Space X] [T2Space Y] : IsAdmissible G X Y := by
  have := t2Space_orbitRel_quotient (G := G) (X := isotropyPairs G X Y)
  obtain ⟨θ, hθ⟩ := Pullback.exists_equivariantHomeomorph_lift (h := isotropyPairsProj G X Y)
    (Homeomorph.refl _) ⟨⟨fun w : isotropyPairs G X Y => (w : X × Y).1,
      continuous_fst.comp continuous_subtype_val⟩, fun _ _ => rfl⟩ (fun _ => rfl)
    (fun w => (stabilizer_isotropyPairs w).ge)
  have : ⇑θ = ⇑(isotropyPairsToPullback G X Y) :=
    funext fun w => Pullback.ext (hθ w).1 (hθ w).2
  rw [IsAdmissible, ← this]
  exact θ.toHomeomorph.isHomeomorph

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- For a free action on `X`, `I(X, Y) = X × Y`. -/
theorem mem_isotropyPairs_of_free (hX : ∀ (g : G) (x : X), g • x = x → g = 1) (z : X × Y) :
    z ∈ isotropyPairs G X Y := fun g hg => by
  rw [hX g z.1 hg]
  exact Subgroup.one_mem _

/-- **Principal bundles give admissible pairs** (tom Dieck, *Transformation Groups*, Exercise
I.(7.5).3, first part). If `X` is the total space of a principal `G`-bundle, every pair `(X, Y)`
is admissible, and `I(X, Y) = X × Y`, so that `M(X, Y) = (X × Y) / G`. -/
theorem HasEquivariantCharts.isAdmissible [TopologicalSpace G] [IsTopologicalGroup G]
    [ContinuousSMul G Y] {B : Type*} [TopologicalSpace B] {p : X → B}
    (hp : HasEquivariantCharts G p) :
    IsAdmissible G X Y ∧ ∀ z : X × Y, z ∈ isotropyPairs G X Y := by
  have hfree : ∀ (g : G) (x : X), g • x = x → g = 1 := fun _ _ => hp.eq_one_of_smul_eq
  refine ⟨?_, mem_isotropyPairs_of_free hfree⟩
  have := hp.continuousSMul
  -- the translation function of the pull-back is that of `X`
  let c : translationDomain G (Pullback (isotropyPairsProj G X Y)) → translationDomain G X :=
    fun z => ⟨(Pullback.snd (isotropyPairsProj G X Y) z.1.1,
      Pullback.snd (isotropyPairsProj G X Y) z.1.2), by
      obtain ⟨g, hg⟩ := z.2
      exact ⟨g, congrArg (Pullback.snd _) hg⟩⟩
  have hc : Continuous c := Continuous.subtype_mk
    (((Pullback.snd _).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((Pullback.snd _).continuous.comp (continuous_snd.comp continuous_subtype_val))) _
  have hPfree : ∀ (g : G) (P : Pullback (isotropyPairsProj G X Y)), g • P = P → g = 1 :=
    fun g P hP => hfree g _ (congrArg (Pullback.snd _) hP)
  have hτ : Continuous (translationFunction (G := G)
      (E := Pullback (isotropyPairsProj G X Y))) := by
    convert hp.continuous_translationFunction.comp hc using 1
    funext z
    refine translationFunction_eq hPfree (Pullback.ext ?_ ?_)
    · obtain ⟨g', hg'⟩ := z.2
      rw [Pullback.fst_smul, ← hg', Pullback.fst_smul]
    exact translationFunction_smul (c z)
  exact isHomeomorph_of_continuous_translationFunction (q := Pullback.fst _)
    ⟨Homeomorph.refl _, fun _ => rfl⟩ ⟨Pullback.orbitHomeomorph _, fun _ => rfl⟩ hPfree
    (isotropyPairsToPullback G X Y) (fun _ => rfl) hτ

/-! ### Products with a space with trivial action -/

section Trivial

variable [TopologicalSpace G] [ContinuousSMul G X] [ContinuousSMul G Y]
  {T : Type*} [TopologicalSpace T] [MulAction G T]

omit [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace G]
  [ContinuousSMul G X] [ContinuousSMul G Y] [TopologicalSpace T] in
theorem stabilizer_prod_of_trivial (hT : ∀ (g : G) (t : T), g • t = t) (x : X) (t : T) :
    stabilizer G (x, t) = stabilizer G x := by
  ext g
  simp only [mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq, hT, and_true]

/-- `I(X × T, Y) ≅ I(X, Y) × T` for a space `T` with trivial action. -/
def isotropyPairsProdHomeomorph (hT : ∀ (g : G) (t : T), g • t = t) :
    isotropyPairs G (X × T) Y ≃ₜ isotropyPairs G X Y × T where
  toFun w := (⟨((w : (X × T) × Y).1.1, (w : (X × T) × Y).2),
    (stabilizer_prod_of_trivial hT (w : (X × T) × Y).1.1 (w : (X × T) × Y).1.2).symm.le.trans
      w.2⟩, (w : (X × T) × Y).1.2)
  invFun v := ⟨(((v.1 : X × Y).1, v.2), (v.1 : X × Y).2),
    (stabilizer_prod_of_trivial hT (v.1 : X × Y).1 v.2).le.trans v.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (Continuous.subtype_mk ((continuous_fst.comp (continuous_fst.comp
    continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)) _).prodMk
    (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
  continuous_invFun := Continuous.subtype_mk (((continuous_fst.comp (continuous_subtype_val.comp
    continuous_fst)).prodMk continuous_snd).prodMk (continuous_snd.comp
    (continuous_subtype_val.comp continuous_fst))) _

/-- The `T`-coordinate `(X × T) / G → T`. -/
def orbitSnd (hT : ∀ (g : G) (t : T), g • t = t) : C(orbitRel.Quotient G (X × T), T) :=
  ⟨Quotient.lift (fun z : X × T => z.2) fun z z' hzz' => by
      obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hzz')
      exact hT g z'.2,
    continuous_snd.quotient_lift _⟩

/-- The `X`-coordinate `(X × T) / G → X / G`. -/
def orbitFst : C(orbitRel.Quotient G (X × T), orbitRel.Quotient G X) :=
  ⟨orbitSpaceMap Prod.fst fun _ _ => rfl, continuous_orbitSpaceMap continuous_fst _⟩

/-- **The space `M(X × T, Y)`** (tom Dieck, *Transformation Groups*, Exercise I.(7.5).1, first
part). For a space `T` with trivial action, `M(X × T, Y) ≅ M(X, Y) × T`; under this
homeomorphism, `q : M(X × T, Y) → (X × T) / G` becomes `q × id` (`isotropyPairsProj_prod`). -/
def isotropyPairsQuotientProdHomeomorph (hT : ∀ (g : G) (t : T), g • t = t) :
    orbitRel.Quotient G (isotropyPairs G (X × T) Y) ≃ₜ
      orbitRel.Quotient G (isotropyPairs G X Y) × T :=
  homeomorphOfIsQuotientMap
    (IsOpenQuotientMap.prodMap isOpenQuotientMap_quotientMk IsOpenQuotientMap.id).isQuotientMap
    (a := fun m => ((orbitSpaceMap (fun w => (isotropyPairsProdHomeomorph hT w).1)
      fun g w => rfl) m, orbitSnd hT (orbitSpaceMap (fun w : isotropyPairs G (X × T) Y =>
        (w : (X × T) × Y).1) (fun _ _ => rfl) m)))
    ((continuous_orbitSpaceMap (continuous_fst.comp (isotropyPairsProdHomeomorph hT).continuous)
      _).prodMk ((orbitSnd hT).continuous.comp (continuous_orbitSpaceMap
        (continuous_fst.comp continuous_subtype_val) _)))
    (b := fun v => Quotient.mk _ ((isotropyPairsProdHomeomorph hT).symm v))
    (continuous_quotient_mk'.comp (isotropyPairsProdHomeomorph hT).symm.continuous)
    (fun v v' hvv' => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hvv'
      obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h₁))
      refine Quotient.sound (orbitRel_apply.2 ⟨g, Subtype.ext ?_⟩)
      have hg' : g • (v'.1 : X × Y) = (v.1 : X × Y) := congrArg Subtype.val hg
      change ((g • (v'.1 : X × Y).1, g • v'.2), g • (v'.1 : X × Y).2) =
        (((v.1 : X × Y).1, v.2), (v.1 : X × Y).2)
      rw [hT, show v.2 = v'.2 from h₂, ← hg']
      rfl)
    (fun v => rfl)
    (fun m => by
      induction m using Quotient.inductionOn with
      | h w => exact ⟨isotropyPairsProdHomeomorph hT w, by
          simp only [Homeomorph.symm_apply_apply], rfl⟩)

@[simp]
theorem isotropyPairsQuotientProdHomeomorph_mk (hT : ∀ (g : G) (t : T), g • t = t)
    (w : isotropyPairs G (X × T) Y) :
    isotropyPairsQuotientProdHomeomorph hT (Quotient.mk _ w) =
      (Quotient.mk _ (isotropyPairsProdHomeomorph hT w).1, (w : (X × T) × Y).1.2) :=
  rfl

/-- **The map `q` of `(X × T, Y)`** (tom Dieck, *Transformation Groups*, Exercise I.(7.5).1):
under `M(X × T, Y) ≅ M(X, Y) × T` and `(X × T) / G → X / G × T`, the map `q` of `(X × T, Y)` is
`q × id`. -/
theorem isotropyPairsProj_prod (hT : ∀ (g : G) (t : T), g • t = t)
    (m : orbitRel.Quotient G (isotropyPairs G (X × T) Y)) :
    orbitFst (isotropyPairsProj G (X × T) Y m) =
        isotropyPairsProj G X Y (isotropyPairsQuotientProdHomeomorph hT m).1 ∧
      orbitSnd hT (isotropyPairsProj G (X × T) Y m) =
        (isotropyPairsQuotientProdHomeomorph hT m).2 := by
  induction m using Quotient.inductionOn with
  | h w => exact ⟨rfl, rfl⟩

/-- **Products with trivial `T` are admissible** (tom Dieck, *Transformation Groups*, Exercise
I.(7.5).1, second part). For a space `T` with trivial action, if `(X, Y)` is admissible, then so
is `(X × T, Y)`. -/
theorem IsAdmissible.prod_trivial (h : IsAdmissible G X Y) (hT : ∀ (g : G) (t : T), g • t = t) :
    IsAdmissible G (X × T) Y := by
  set E := isotropyPairsQuotientProdHomeomorph (X := X) (Y := Y) hT
  set e := isotropyPairsProdHomeomorph (X := X) (Y := Y) hT
  let P' := Pullback (isotropyPairsProj G (X × T) Y)
  let σ : C(P', orbitRel.Quotient G (isotropyPairs G X Y)) :=
    ⟨fun P => (E (Pullback.fst _ P)).1,
      continuous_fst.comp (E.continuous.comp (Pullback.fst _).continuous)⟩
  let α : C(P', X) := ⟨fun P => (Pullback.snd _ P).1,
    continuous_fst.comp (Pullback.snd _).continuous⟩
  have hσα : ∀ P, isotropyPairsProj G X Y (σ P) = Quotient.mk _ (α P) := fun P => by
    show isotropyPairsProj G X Y (E (Pullback.fst _ P)).1 = _
    rw [← (isotropyPairsProj_prod hT (Pullback.fst _ P)).1, Pullback.apply_fst]
    rfl
  have hsnd : ∀ P : P', (E (Pullback.fst _ P)).2 = (Pullback.snd _ P).2 := fun P => by
    rw [← (isotropyPairsProj_prod hT (Pullback.fst _ P)).2, Pullback.apply_fst]
    rfl
  let inv : P' → isotropyPairs G (X × T) Y := fun P =>
    e.symm (h.homeomorph.symm (Pullback.mk (σ P) (α P) (hσα P)), (Pullback.snd _ P).2)
  have hinv : Continuous inv := e.symm.continuous.comp ((h.homeomorph.symm.continuous.comp
    (Continuous.subtype_mk (σ.continuous.prodMk α.continuous) _)).prodMk
    (continuous_snd.comp (Pullback.snd _).continuous))
  refine isHomeomorph_iff_exists_inverse.2 ⟨(isotropyPairsToPullback G (X × T) Y).continuous,
    inv, fun w => ?_, fun P => ?_, hinv⟩
  · change e.symm _ = w
    have : Pullback.mk (σ (isotropyPairsToPullback G (X × T) Y w))
        (α (isotropyPairsToPullback G (X × T) Y w)) (hσα _) =
        isotropyPairsToPullback G X Y (e w).1 := rfl
    rw [this, h.homeomorph_symm_toPullback]
    exact e.symm_apply_apply w
  · have hc := h.coe_homeomorph_symm_mk σ α hσα P
    refine Pullback.ext ?_ ?_
    · apply E.injective
      rw [fst_isotropyPairsToPullback, isotropyPairsQuotientProdHomeomorph_mk]
      refine Prod.ext ?_ ?_
      · change Quotient.mk _ (e (e.symm _)).1 = _
        rw [e.apply_symm_apply, h.mk_homeomorph_symm]
        rfl
      · exact (hsnd P).symm
    · change (((inv P : isotropyPairs G (X × T) Y) : (X × T) × Y).1) = _
      exact Prod.ext (show ((h.homeomorph.symm (Pullback.mk (σ P) (α P) (hσα P)) :
        isotropyPairs G X Y) : X × Y).1 = (Pullback.snd _ P).1 from congrArg Prod.fst hc) rfl

end Trivial

end Pairs

end TopComb

module

public import TopComb.EquivariantHomotopy.StableSplitting.Sources
public import TopComb.EquivariantHomotopy.StableSplitting.ConeModel
public import TopComb.EquivariantHomotopy.StableSplitting.ClassifyingModels
public import TopComb.EquivariantHomotopy.FamilyHomology.SmashContraction

/-!
# The splitting maps for classifying spaces of families

Let `H` be a subgroup of the finite group `G`, `N = NH`, `W = NH/H`, let `EW` be a free `W`-space,
`E` a `G`-space and `X` a pointed `G`-space. The `N`-map
`(EW × E^H)⁺ ∧ X^H → E⁺ ∧ X`, `(w, e) ∧ x ↦ e ∧ x`, defines the splitting map
`ω₀ᵂ(T'; Sᵇ ∧ ((EW × E^H)⁺ ∧ X^H)) → ω₀ᴳ(T; Sᵇ ∧ (E⁺ ∧ X))` (`TopComb.familySplitting`), which is
natural in `E` (`TopComb.map_familySplitting`).

Let `(E₁, E₂)` be a pair of classifying spaces of the families `𝔉₂ ⊆ 𝔉₁ = 𝔉₂ ∪ (H)`. Then the
composite of the splitting map for `E₁` with the map to `ω₀ᴳ(T; C)`, for the mapping cone `C` of
`Sᵇ ∧ (E₂⁺ ∧ X) → Sᵇ ∧ (E₁⁺ ∧ X)`, is bijective (`TopComb.bijective_cone_familySplitting`). This is
the case of adjacent families in the splitting theorem of T. tom Dieck, *Transformation Groups*, de
Gruyter, 1987, Section II.7.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint

namespace TopComb

universe u v

/-! ### Preparations -/

section Basic

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}

omit [TopologicalSpace X] in
/-- The base point of `X^H` is fixed by `W = NH/H`. -/
theorem fixedBase_fix (H : Subgroup G) (hx₀ : ∀ g : G, g • x₀ = x₀) (w : NormalizerQuotient H) :
    w • fixedBase H hx₀ = fixedBase H hx₀ := by
  induction w using QuotientGroup.induction_on with
  | H n => exact Subtype.ext (hx₀ n)

/-- The inclusion `E^H → E` of a Hausdorff `G`-space is a closed embedding. -/
theorem isClosedEmbedding_fixedPoints (H : Subgroup G) (E : Type*) [TopologicalSpace E]
    [MulAction G E] [ContinuousConstSMul G E] [T2Space E] :
    IsClosedEmbedding (Subtype.val : MulAction.fixedPoints H E → E) := by
  refine IsClosed.isClosedEmbedding_subtypeVal ?_
  have h : MulAction.fixedPoints H E = ⋂ k : H, {x : E | (k : G) • x = x} := by
    ext x
    simp [MulAction.mem_fixedPoints, Subgroup.smul_def]
  rw [h]
  exact isClosed_iInter fun k ↦ isClosed_eq (continuous_const_smul (k : G)) continuous_id

/-- The space `X^H` is a model of the fixed points of `H` in the restriction of `X` to `NH`. -/
def fixedPointsModel (H : Subgroup G) (hx₀ : ∀ g : G, g • x₀ = x₀) [ContinuousConstSMul G X]
    [T2Space X] : FixedModel (weylProj H) (fixedBase H hx₀) x₀ where
  toMap := ⟨Subtype.val, continuous_subtype_val⟩
  map_base := rfl
  isClosedEmbedding := isClosedEmbedding_fixedPoints H X
  map_smul _ _ := rfl
  exists_eq y hy := ⟨⟨y, fun k ↦ hy ⟨k, Subgroup.le_normalizer k.2⟩
    (weylProj_eq_one_iff.2 k.2)⟩, rfl⟩
  isClosed_base := isClosed_singleton

/-- A point of a `G`-space with free `G`-action is fixed by the unit element only. -/
theorem IsFamilyNumerable.eq_one_of_smul_eq {G : Type*} [Group G] [TopologicalSpace G] {E : Type*}
    [TopologicalSpace E] [MulAction G E] (hE : IsFamilyNumerable (G := G) {⊥} E) {g : G} {e : E}
    (h : g • e = e) : g = 1 := by
  obtain ⟨L, rfl, a, ha⟩ := hE.exists_stabilizer_le e
  have h1 : a⁻¹ * g * a = 1 := ha g h
  have h2 : g = a * (a⁻¹ * g * a) * a⁻¹ := by group
  rw [h2, h1]
  group

namespace SphereHalfSmash

theorem isClosed_base (E : Type*) [TopologicalSpace E] [MulAction G E]
    (hx₀ : ∀ g : G, g • x₀ = x₀) (b : ℕ) (h₀ : IsClosed ({x₀} : Set X)) :
    IsClosed ({Smash.base} : Set (SphereHalfSmash E hx₀ b)) := by
  have h1 : IsClosed ({Sum.inr ()} : Set (AddBasepoint E)) := by
    have h := isClosedMap_inr (X := E) (Y := Unit) _ isClosed_univ
    rwa [image_univ, range_unique] at h
  have h2 : IsClosed ({Smash.base} : Set (HalfSmash E hx₀)) := by
    have h := Smash.isClosedMap_mk (hs₀ := AddBasepoint.smul_base) (hy₀ := hx₀) h1 h₀ _
      (h1.prod h₀)
    rwa [singleton_prod_singleton, image_singleton, Smash.mk_left] at h
  have h := Smash.isClosedMap_mk (S := OnePoint (TrivialRep G b)) (hs₀ := onePoint_smul_infty)
    (hy₀ := HalfSmash.fix E hx₀) OnePoint.isClosed_infty h2 _ (OnePoint.isClosed_infty.prod h2)
  rwa [singleton_prod_singleton, image_singleton, Smash.mk_left] at h

theorem continuousSMul [TopologicalSpace G] [DiscreteTopology G] (E : Type*) [TopologicalSpace E]
    [MulAction G E] (hx₀ : ∀ g : G, g • x₀ = x₀) (b : ℕ) [ContinuousConstSMul G E]
    [ContinuousConstSMul G X] : ContinuousSMul G (SphereHalfSmash E hx₀ b) :=
  have := continuousConstSMul (E := E) (hx₀ := hx₀) (b := b)
  continuousSMul_of_discreteTopology G _

omit [TopologicalSpace X] in
/-- If `G` acts freely on `E`, then it acts freely on `Sᵇ ∧ (E⁺ ∧ X)` outside the base point. -/
theorem free {E : Type*} [MulAction G E] (hx₀ : ∀ g : G, g • x₀ = x₀) (b : ℕ)
    (hE : ∀ (g : G) (e : E), g • e = e → g = 1) (g : G) (z : SphereHalfSmash E hx₀ b)
    (h : g • z = z) : g = 1 ∨ z = Smash.base := by
  induction z using induction with
  | hbase => exact .inr rfl
  | hmk s e x =>
    rw [smul_mk] at h
    rcases mk_eq_mk h.symm with h' | h'
    · exact .inr h'
    · exact .inl (hE g e h'.2.1.symm)

end SphereHalfSmash

end Basic

/-! ### The splitting maps -/

section Splitting

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {H : Subgroup G} {T T' : Type*} [TopologicalSpace T] [MulAction G T] [ContinuousConstSMul G T]
  {t₀ : T} {ht₀ : ∀ g : G, g • t₀ = t₀} [TopologicalSpace T']
  [MulAction (NormalizerQuotient H) T'] {t₀' : T'}
  {ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀'}
  {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [T2Space X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀) (b : ℕ) {EW : Type u} [TopologicalSpace EW]
  [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW]

local notation "𝒩" => Subgroup.normalizer (H : Set G)

variable (H) in
omit [Finite G] in
/-- The action of `W` on `X^H` is continuous. -/
theorem continuousConstSMul_weyl (E : Type*) [TopologicalSpace E] [MulAction G E]
    [ContinuousConstSMul G E] :
    ContinuousConstSMul (NormalizerQuotient H) (MulAction.fixedPoints H E) :=
  have := continuousSMul_of_discreteTopology G E
  have := continuousSMul_weyl_fixedPoints H E
  inferInstance

variable (H EW) in
/-- The map `(EW × E^H)⁺ ∧ X^H → E⁺ ∧ X`, `(w, e) ∧ x ↦ e ∧ x`, smashed with `Sᵇ`. -/
def familyWeylMap (E : Type*) [TopologicalSpace E] [MulAction G E] :
    PointedEquivariantMap 𝒩 (Inflated (weylProj H) (SphereHalfSmash
      (EW × MulAction.fixedPoints H E) (fixedBase_fix H hx₀) b)) (SphereHalfSmash E hx₀ b)
        (Inflated.of (weylProj H) Smash.base) Smash.base :=
  SphereHalfSmash.weylMap (fixedBase_fix H hx₀) hx₀ b (fixedPointsModel H hx₀)
    ⟨fun p ↦ p.2.1, continuous_subtype_val.comp continuous_snd⟩ fun _ _ ↦ rfl

variable (EW) in
/-- **The splitting map** `ω₀ᵂ(T'; Sᵇ ∧ ((EW × E^H)⁺ ∧ X^H)) → ω₀ᴳ(T; Sᵇ ∧ (E⁺ ∧ X))` for a
`G`-space `E`. -/
def familySplitting (s : SourceModel H t₀' t₀) (E : Type*) [TopologicalSpace E] [MulAction G E]
    [ContinuousConstSMul G E] :
    StableClasses ht₀' (SphereHalfSmash.fix (E := EW × MulAction.fixedPoints H E)
      (hx₀ := fixedBase_fix H hx₀) (b := b)) →+
        StableClasses ht₀ (SphereHalfSmash.fix (E := E) (hx₀ := hx₀) (b := b)) :=
  have := SphereHalfSmash.continuousSMul E hx₀ b
  have := continuousConstSMul_weyl H E
  have := continuousConstSMul_weyl H X
  have := SphereHalfSmash.continuousConstSMul (E := EW × MulAction.fixedPoints H E)
    (hx₀ := fixedBase_fix H hx₀) (b := b)
  StableClasses.splitting s.proj (familyWeylMap H hx₀ b EW E)

variable (H) in
/-- The `W`-map `E^H → E'^H` of a `G`-map `E → E'`. -/
def weylFixedMap {E E' : Type*} [TopologicalSpace E] [MulAction G E] [TopologicalSpace E']
    [MulAction G E'] (φ : EquivariantMap G E E') :
    EquivariantMap (NormalizerQuotient H) (MulAction.fixedPoints H E)
      (MulAction.fixedPoints H E') :=
  ⟨⟨fun e ↦ ⟨φ e.1, fun k ↦ (φ.map_smul (k : G) e.1).symm.trans (congrArg φ (e.2 k))⟩,
    (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩, fun w e ↦ by
      induction w using QuotientGroup.induction_on with
      | H n => exact Subtype.ext (φ.map_smul (n : G) e.1)⟩

variable (H EW) in
/-- The `W`-map `EW × E^H → EW × E'^H` of a `G`-map `E → E'`. -/
def weylProdMap {E E' : Type*} [TopologicalSpace E] [MulAction G E] [TopologicalSpace E']
    [MulAction G E'] (φ : EquivariantMap G E E') :
    EquivariantMap (NormalizerQuotient H) (EW × MulAction.fixedPoints H E)
      (EW × MulAction.fixedPoints H E') :=
  ⟨⟨fun p ↦ (p.1, weylFixedMap H φ p.2),
    continuous_fst.prodMk ((weylFixedMap H φ).continuous.comp continuous_snd)⟩, fun w p ↦
      Prod.ext rfl ((weylFixedMap H φ).map_smul w p.2)⟩

/-- **Naturality of the splitting maps** in the `G`-space `E`. -/
theorem map_familySplitting (s : SourceModel H t₀' t₀) {E E' : Type*} [TopologicalSpace E]
    [MulAction G E] [ContinuousConstSMul G E] [TopologicalSpace E'] [MulAction G E']
    [ContinuousConstSMul G E'] (φ : EquivariantMap G E E')
    (z : StableClasses ht₀' (SphereHalfSmash.fix (E := EW × MulAction.fixedPoints H E)
      (hx₀ := fixedBase_fix H hx₀) (b := b))) :
    (StableClasses.map (.id G t₀) (SphereHalfSmash.map hx₀ b φ)
      (familySplitting hx₀ b EW s E z : StableClasses ht₀ _) : StableClasses ht₀ _) =
      familySplitting hx₀ b EW s E' (StableClasses.map (.id _ t₀')
        (SphereHalfSmash.map (fixedBase_fix H hx₀) b (weylProdMap H EW φ)) z :
          StableClasses ht₀' _) := by
  have := SphereHalfSmash.continuousSMul E hx₀ b
  have := SphereHalfSmash.continuousSMul E' hx₀ b
  have := continuousConstSMul_weyl H E
  have := continuousConstSMul_weyl H E'
  have := continuousConstSMul_weyl H X
  have := SphereHalfSmash.continuousConstSMul (E := EW × MulAction.fixedPoints H E)
    (hx₀ := fixedBase_fix H hx₀) (b := b)
  have := SphereHalfSmash.continuousConstSMul (E := EW × MulAction.fixedPoints H E')
    (hx₀ := fixedBase_fix H hx₀) (b := b)
  refine (StableClasses.map_splitting s.proj (familyWeylMap H hx₀ b EW E) _ z).trans
    (Eq.trans ?_ (StableClasses.splitting_map s.proj (familyWeylMap H hx₀ b EW E') _ z).symm)
  refine congrArg (fun c ↦ StableClasses.splitting s.proj c z) ?_
  exact SphereHalfSmash.weylMap_ext _ _ fun _ _ _ ↦ rfl

end Splitting

/-! ### Homotopy equivalences -/

section Equivalence

variable {G : Type*} [Group G] {T : Type*}
  [TopologicalSpace T] [MulAction G T] {t₀ : T} {ht₀ : ∀ g : G, g • t₀ = t₀}

/-- A `G`-map with a `G`-homotopy inverse induces bijections of the groups
`ω₀ᴳ(T; Sᵇ ∧ (E⁺ ∧ X))`. -/
theorem SphereHalfSmash.bijective_map {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
    (hx₀ : ∀ g : G, g • x₀ = x₀) (b : ℕ) {E E' : Type*} [TopologicalSpace E] [MulAction G E]
    [TopologicalSpace E'] [MulAction G E'] {φ : EquivariantMap G E E'} {ψ : EquivariantMap G E' E}
    (h : EquivariantHomotopic (ψ.comp φ) (.id G E))
    (h' : EquivariantHomotopic (φ.comp ψ) (.id G E')) :
    Function.Bijective fun z : StableClasses ht₀ (SphereHalfSmash.fix (E := E) (hx₀ := hx₀)
      (b := b)) ↦ (StableClasses.map (.id G t₀) (SphereHalfSmash.map hx₀ b φ) z :
        StableClasses ht₀ (SphereHalfSmash.fix (E := E') (hx₀ := hx₀) (b := b))) := by
  refine (StableClasses.mapAddEquiv (.id G t₀) (SphereHalfSmash.map hx₀ b φ) (.id G t₀)
    (SphereHalfSmash.map hx₀ b ψ) (.refl _) (.refl _) ?_ ?_).bijective
  · rw [← SphereHalfSmash.map_comp, ← SphereHalfSmash.map_id]
    exact SphereHalfSmash.map_homotopic hx₀ b h
  · rw [← SphereHalfSmash.map_comp, ← SphereHalfSmash.map_id]
    exact SphereHalfSmash.map_homotopic hx₀ b h'

end Equivalence

end TopComb

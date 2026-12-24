module

public import TopComb.TransformationGroups.SecondClassificationSpace
public import TopComb.TransformationGroups.SpaceOverPartsCylinder

/-!
# The tube of `Y(ρ, (Q, f))`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.6
(p. 255). The part of `Y(ρ, (Q, f)) = W(ρ, σ, ψ)` over the collar `c(B × [0, 1])` is the mapping
cylinder `M_ψ`, and `M_ψ ≅ M_{π ×_S Q} ≅ M_π ×_S Q`: the space `Y(ρ, (Q, f))` is the union of
`G/H ×_N P` and `M_π ×_S Q`, glued along `G/H ×_S Q ≅ G/H ×_N P|B₁`. In particular it is proper
(`TopComb.isProper_secondClassSpaceOver`).

* `TopComb.cylinderHomeomorphOfSource`: `M_f ≅ M_ψ` for `ψ ∘ Φ = f`, `Φ` a homeomorphism.
* `TopComb.secondClassTubeHomeomorph`: the homeomorphism `M_π ×_S Q ≅ Y|c(B × [0, 1])`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval TauCeti TauCeti.MappingCylinder

open scoped TopComb.SecondClassification TopComb.CompactOpenHomeomorph

namespace TopComb

open MappingCylinder

/-! ### The mapping cylinder in `E ∪_A M_ψ` -/

section CylMap

variable {A E Y : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace Y]
  {i : C(A, E)} {ψ : C(A, Y)}

namespace CylinderAttach

theorem cylMap_eq_inlMap_iff {m : MappingCylinder ψ} {e : E} :
    cylMap i ψ m = inlMap i ψ e ↔ ∃ a, incl ψ a = m ∧ i a = e := by
  constructor
  · intro h
    by_cases hm : m ∈ range (incl ψ)
    · obtain ⟨a, rfl⟩ := hm
      rw [cylMap_incl] at h
      exact ⟨a, rfl, injective_inlMap h⟩
    · exact absurd h (cylMap_ne_inlMap hm e)
  · rintro ⟨a, rfl, rfl⟩
    exact cylMap_incl a

end CylinderAttach

end CylMap

/-! ### Mapping cylinders along a homeomorphism of the source -/

section Source

variable {X₀ A Y : Type*} [TopologicalSpace X₀] [TopologicalSpace A] [TopologicalSpace Y]
  (Φ : X₀ ≃ₜ A) {f : C(X₀, Y)} {ψ : C(A, Y)} (h : ∀ x, ψ (Φ x) = f x)

/-- **`M_f ≅ M_ψ` for `ψ ∘ Φ = f`**: `[t, x] ↦ [t, Φ x]`, `y ↦ y`. -/
def cylinderHomeomorphOfSource : MappingCylinder f ≃ₜ MappingCylinder ψ where
  toFun := lift ((mkCyl ψ).comp ⟨fun q => (q.1, Φ q.2), by fun_prop⟩) (mkBase ψ) fun x => by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, mkCyl_one, h]
  invFun := lift ((mkCyl f).comp ⟨fun q => (q.1, Φ.symm q.2), by fun_prop⟩) (mkBase f) fun a => by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, mkCyl_one, ← h,
      Homeomorph.apply_symm_apply]
  left_inv m := by
    induction m using ind with
    | cyl q => simp [lift_mkCyl]
    | base y => simp [lift_mkBase]
  right_inv m := by
    induction m using ind with
    | cyl q => simp [lift_mkCyl]
    | base y => simp [lift_mkBase]
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

@[simp]
theorem cylinderHomeomorphOfSource_mkCyl (q : I × X₀) :
    cylinderHomeomorphOfSource Φ h (mkCyl f q) = mkCyl ψ (q.1, Φ q.2) :=
  lift_mkCyl _ q

@[simp]
theorem cylinderHomeomorphOfSource_mkBase (y : Y) :
    cylinderHomeomorphOfSource Φ h (mkBase f y) = mkBase ψ y :=
  lift_mkBase _ y

end Source

/-! ### The tube of `Y(ρ, (Q, f))` -/

section Tube

attribute [local instance] balancedProductSMulLeft

universe u uQ

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {τ : X → OrbitType G}
  {P : Type*} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
  {Q : Type uQ} [TopologicalSpace Q] [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B}
  {f : Q → regularTop c hP}
  (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
  (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)

set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mem_topPart_iff_mem_range {E : Type*} [TopologicalSpace E] [MulAction G E]
    {s₁ : SpaceOver (fun x : c.regular => τ x) E} {e : E} :
    e ∈ topPart c s₁ ↔ (s₁.proj e : X) ∈ range c.onI := by
  change (∃ b, c.onI (b, 1) = (s₁.proj e : X)) ↔ _
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨(b, 1), hb⟩
  · rintro ⟨⟨b, t⟩, hbt⟩
    have ht : t = 1 := (c.onI_mem_regular_iff b t).1 (hbt ▸ (s₁.proj e).2)
    subst ht
    exact ⟨b, hbt⟩

/-- The homeomorphism `Φ = f' : G/H ×_S Q ≅ E(ρ|B₁)`, `[a, q] ↦ [a, f(q)]`. -/
def secondClassTopHomeomorph :
    BalancedProduct (normalizerInfQuotient hHK) (G ⧸ H) Q ≃ₜ
      topPart c (regularSpaceOver c hP (orbitType_regular_of_forall_ne c hτH)) :=
  (secondClassReductionHomeomorph hHK c hP hf).trans (regularTopHomeomorph c hP _)

theorem coe_secondClassTopHomeomorph_mk (a : G ⧸ H) (q : Q) :
    (secondClassTopHomeomorph hHK c hP hf hτH (BalancedProduct.mk _ a q) :
      BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) = BalancedProduct.mk _ a (f q : P) :=
  rfl

theorem secondClassPsi_secondClassTopHomeomorph
    (z : BalancedProduct (normalizerInfQuotient hHK) (G ⧸ H) Q) :
    secondClassPsi hHK c hP hf hτH (secondClassTopHomeomorph hHK c hP hf hτH z) =
      balancedProductMapLeft Q (cosetProjection_normalizerInfQuotient_smul hHK) z := by
  induction z using Quotient.inductionOn with
  | h z => exact secondClassPsi_apply hHK c hP hf hτH z.1 z.2

variable [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)

theorem secondClassSpaceOver_proj (w : secondClassSpace hHK c hP hf hτH) :
    (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj w =
      glueProj (secondClassPsi_proj hHK c hP hf hG hH hK hτK hτH) w :=
  rfl

/-- The part of `Y(ρ, (Q, f))` over the collar is the image of `M_ψ`. -/
theorem range_cylMap_secondClassSpace :
    range (CylinderAttach.cylMap (topIncl c _) (secondClassPsi hHK c hP hf hτH).toContinuousMap) =
      (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj ⁻¹' range c.onI := by
  ext w
  induction w using CylinderAttach.ind with
  | inl e =>
    rw [mem_preimage, secondClassSpaceOver_proj, glueProj_inlMap, ← mem_topPart_iff_mem_range c]
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨a, -, rfl⟩ := CylinderAttach.cylMap_eq_inlMap_iff.1 hm
      exact a.2
    · intro he
      exact ⟨incl _ ⟨e, he⟩, CylinderAttach.cylMap_incl _⟩
  | cyl m =>
    refine iff_of_true ⟨m, rfl⟩ ?_
    rw [mem_preimage, secondClassSpaceOver_proj]
    induction m using ind with
    | cyl q =>
      rw [glueProj_cylMap_mkCyl]
      exact mem_range_self _
    | base y =>
      rw [glueProj_cylMap_mkBase]
      exact mem_range_self _

/-- **`M_ψ ≅ Y|c(B × [0, 1])`**: the mapping cylinder of `ψ` is the part of `Y(ρ, (Q, f))` over
the collar. -/
def secondClassCylHomeomorph :
    MappingCylinder (secondClassPsi hHK c hP hf hτH).toContinuousMap ≃ₜ
      ↥((secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj ⁻¹' range c.onI) :=
  (CylinderAttach.isClosedEmbedding_cylMap
    (isClosedEmbedding_topIncl (c := c))).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_cylMap_secondClassSpace hHK c hP hf hτH hG hH hK hτK))

theorem coe_secondClassCylHomeomorph
    (m : MappingCylinder (secondClassPsi hHK c hP hf hτH).toContinuousMap) :
    (secondClassCylHomeomorph hHK c hP hf hτH hG hH hK hτK m : secondClassSpace hHK c hP hf hτH) =
      CylinderAttach.cylMap _ _ m :=
  rfl

/-- **The tube of `Y(ρ, (Q, f))`** (Bredon, *Introduction to Compact Transformation Groups*,
p. 255): the homeomorphism `M_π ×_S Q ≅ M_{π ×_S Q} ≅ M_ψ ≅ Y|c(B × [0, 1])`, `[[t, a], q] ↦
[t, f'[a, q]]` and `[y, q] ↦ [y, q]`. -/
def secondClassTubeHomeomorph :
    BalancedProduct (normalizerInfQuotient hHK) Mπ Q ≃ₜ
      ↥((secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj ⁻¹' range c.onI) :=
  haveI : IsClosed (H : Set G) := hH
  haveI : IsClosed (K : Set G) := hK
  (balancedCylinderHomeomorph (P := Q) (f := (cosetProjection hHK).toContinuousMap)
    (cosetProjection_normalizerInfQuotient_smul hHK) (normalizerInfQuotient_smul_mkCyl hHK)
    (normalizerInfQuotient_smul_mkBase hHK)).symm.trans
    ((cylinderHomeomorphOfSource (secondClassTopHomeomorph hHK c hP hf hτH)
      (secondClassPsi_secondClassTopHomeomorph hHK c hP hf hτH)).trans
      (secondClassCylHomeomorph hHK c hP hf hτH hG hH hK hτK))

theorem coe_secondClassTubeHomeomorph_mkCyl (t : I) (a : G ⧸ H) (q : Q) :
    (secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK
      (BalancedProduct.mk _ (mkCyl _ (t, a)) q) : secondClassSpace hHK c hP hf hτH) =
      CylinderAttach.cylMap _ _
        (mkCyl _ (t, secondClassTopHomeomorph hHK c hP hf hτH (BalancedProduct.mk _ a q))) := by
  simp only [secondClassTubeHomeomorph, Homeomorph.trans_apply,
    balancedCylinderHomeomorph_symm_mk_mkCyl, cylinderHomeomorphOfSource_mkCyl]
  rfl

theorem coe_secondClassTubeHomeomorph_mkBase (y : G ⧸ K) (q : Q) :
    (secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK
      (BalancedProduct.mk _ (mkBase _ y) q) : secondClassSpace hHK c hP hf hτH) =
      CylinderAttach.cylMap _ _ (mkBase _ (BalancedProduct.mk _ y q)) := by
  simp only [secondClassTubeHomeomorph, Homeomorph.trans_apply,
    balancedCylinderHomeomorph_symm_mk_mkBase, cylinderHomeomorphOfSource_mkBase]
  rfl

omit [CompactSpace G] in
theorem secondClassTopHomeomorph_smul (g : G) (a : G ⧸ H) (q : Q) :
    secondClassTopHomeomorph hHK c hP hf hτH (BalancedProduct.mk _ (g • a) q) =
      g • secondClassTopHomeomorph hHK c hP hf hτH (BalancedProduct.mk _ a q) :=
  Subtype.ext rfl

/-- **`Y(ρ, (Q, f))` is proper** (Bredon, *Introduction to Compact Transformation Groups*,
p. 255): its part over the collar is `M_π ×_S Q`. -/
theorem isProper_secondClassSpaceOver [T2Space Q] :
    IsProper.{u, _, _, uQ, _} hHK c (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH) := by
  refine ⟨Q, inferInstance, inferInstance, inferInstance, pQ, hf.hasEquivariantCharts,
    secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK, fun g m q => ?_, fun m q => ?_⟩
  · induction m using ind with
    | cyl p =>
      obtain ⟨t, a⟩ := p
      rw [TopComb.MappingCylinder.smul_mkCyl, coe_secondClassTubeHomeomorph_mkCyl,
        coe_secondClassTubeHomeomorph_mkCyl, CylinderAttach.smul_cylMap topIncl_smul,
        TopComb.MappingCylinder.smul_mkCyl, secondClassTopHomeomorph_smul]
    | base y =>
      rw [TopComb.MappingCylinder.smul_mkBase, coe_secondClassTubeHomeomorph_mkBase,
        coe_secondClassTubeHomeomorph_mkBase, CylinderAttach.smul_cylMap topIncl_smul,
        TopComb.MappingCylinder.smul_mkBase]
      rfl
  · induction m using ind with
    | cyl p =>
      obtain ⟨t, a⟩ := p
      rw [coe_secondClassTubeHomeomorph_mkCyl, secondClassSpaceOver_proj, glueProj_cylMap_mkCyl,
        secondClassPsi_secondClassTopHomeomorph, balancedProductMapLeft_mk,
        singularSpaceOver_proj, TopComb.MappingCylinder.height_mkCyl]
    | base y =>
      rw [coe_secondClassTubeHomeomorph_mkBase, secondClassSpaceOver_proj, glueProj_cylMap_mkBase,
        singularSpaceOver_proj, TopComb.MappingCylinder.height_mkBase, symm_one]

end Tube

end TopComb

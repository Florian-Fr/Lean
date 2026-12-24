module

public import TopComb.TransformationGroups.SecondClassificationTube
public import TopComb.TransformationGroups.SecondClassificationSections
public import TopComb.TransformationGroups.SpaceOverParts

/-!
# Every proper `G`-space is a `Y(ρ, (Q, f))`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.6
(pp. 254–255). Let `G` be a compact Lie group, `H ⊆ K` closed subgroups, `N = N(H)/H` and `S ⊆ N`
the image of `N(H) ∩ N(K)`. Let `Y` be a proper `G`-space over `X` with regular bundle
`ρ = G/H ×_N P`: an equivalence `h : G/H ×_N P ≅ Y|X₁` over `X₁` and an equivalence
`k' : M_π ×_S Q ≅ Y|c(B × [0, 1])` over the collar. The restriction
`k : G/H ×_S Q ≅ Y|B₁` of `k'` to the top gives the equivariant map `f' = h⁻¹ k` over `B₁`,
which is induced by an `S`-reduction `f : Q → P|B₁` (Theorem V.3.2), and `Y` is equivalent over
`X` to `Y(ρ, (Q, f))` (`TopComb.exists_secondClassSpaceOver_equivalent`).

**Proof.** The map `Y(ρ, (Q, f)) → Y` is `h` on `G/H ×_N P` and `k'` on
`M_ψ ≅ M_π ×_S Q`; it is an equivariant map over `X`, hence an equivalence since `G` is compact.

* `TopComb.t2Space_secondClassSpace`, `TopComb.continuousSMul_secondClassSpace`: `Y(ρ, (Q, f))`
  is a Hausdorff `G`-space.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval TauCeti TauCeti.MappingCylinder

open scoped TopComb.SecondClassification

namespace TopComb

open MappingCylinder

section Exists

attribute [local instance] balancedProductSMulLeft

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type u} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {τ : X → OrbitType G}
  {P : Type u} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)
  (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)

set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

/-! ### `Y(ρ, (Q, f))` is a Hausdorff `G`-space -/

section Instances

variable {Q : Type u} [TopologicalSpace Q] [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B}
  {f : Q → regularTop c hP}
  (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)

omit [CompactSpace G] in
include hP in
theorem continuousSMul_regularSpace :
    ContinuousSMul G (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) :=
  have := hP.continuousSMul
  continuousSMul_balancedProduct

include hf hG hH hK in
theorem continuousSMul_singularSpace :
    ContinuousSMul G (BalancedProduct (normalizerInfQuotient hHK) (G ⧸ K) Q) :=
  have := hf.hasEquivariantCharts.continuousSMul
  have := continuousSMul_normalizerInfQuotient_target hHK hH hK hG
  continuousSMul_balancedProductLeft

include hf hG hH hK in
theorem t2Space_singularSpace [T2Space Q] :
    T2Space (BalancedProduct (normalizerInfQuotient hHK) (G ⧸ K) Q) :=
  have := hf.hasEquivariantCharts.continuousSMul
  have := continuousSMul_normalizerInfQuotient_target hHK hH hK hG
  have := compactSpace_normalizerInfQuotient hHK hH hK
  have : IsClosed (K : Set G) := hK
  t2Space_orbitRel_quotient

include hG hH hK in
/-- **`Y(ρ, (Q, f))` is a `G`-space**: `G` acts continuously. -/
theorem continuousSMul_secondClassSpace :
    ContinuousSMul G (secondClassSpace hHK c hP hf hτH) :=
  have := continuousSMul_regularSpace c hP
  have := continuousSMul_singularSpace hHK c hP hG hH hK hf
  CylinderAttach.continuousSMul topIncl_smul

include hG hH hK in
/-- **`Y(ρ, (Q, f))` is Hausdorff** for Hausdorff `P` and `Q`. -/
theorem t2Space_secondClassSpace [T2Space P] [T2Space Q] :
    T2Space (secondClassSpace hHK c hP hf hτH) :=
  have := hP.continuousSMul
  have := t2Space_balancedProduct (E := P) hH
  have := t2Space_singularSpace hHK c hP hG hH hK hf
  CylinderAttach.t2Space

end Instances

/-! ### The tube of `Y(ρ, (Q, f))` -/

section Tube

variable {Q : Type u} [TopologicalSpace Q] [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B}
  {f : Q → regularTop c hP}
  (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)

/-- The tube `M_π ×_S Q ≅ Y(ρ, (Q, f))|c(B × [0, 1])` is equivariant. -/
theorem secondClassTubeHomeomorph_smul (g : G)
    (z : BalancedProduct (normalizerInfQuotient hHK) Mπ Q) :
    (secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK (g • z) :
        secondClassSpace hHK c hP hf hτH) =
      g • (secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK z :
        secondClassSpace hHK c hP hf hτH) := by
  induction z using Quotient.inductionOn with
  | h z =>
  obtain ⟨m, q⟩ := z
  change (secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK
    (BalancedProduct.mk _ (g • m) q) : secondClassSpace hHK c hP hf hτH) = _
  induction m using ind with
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

/-- The point `[m, q]` of the tube of `Y(ρ, (Q, f))` lies over `c(p_Q(q), 1 - height(m))`. -/
theorem proj_secondClassTubeHomeomorph (m : Mπ) (q : Q) :
    (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj
        (secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK (BalancedProduct.mk _ m q)) =
      c.onI (pQ q, σ (height (cosetProjection hHK).toContinuousMap m)) := by
  induction m using ind with
  | cyl p =>
    obtain ⟨t, a⟩ := p
    rw [coe_secondClassTubeHomeomorph_mkCyl, secondClassSpaceOver_proj, glueProj_cylMap_mkCyl,
      secondClassPsi_secondClassTopHomeomorph, balancedProductMapLeft_mk,
      singularSpaceOver_proj, TopComb.MappingCylinder.height_mkCyl]
  | base y =>
    rw [coe_secondClassTubeHomeomorph_mkBase, secondClassSpaceOver_proj, glueProj_cylMap_mkBase,
      singularSpaceOver_proj, TopComb.MappingCylinder.height_mkBase, symm_one]

/-- The cylinder `M_ψ` of `Y(ρ, (Q, f))` as `M_π ×_S Q`: `[t, f'[a, q]] ↦ [[t, a], q]`. -/
def secondClassCylinderTube :
    TauCeti.MappingCylinder (secondClassPsi hHK c hP hf hτH).toContinuousMap ≃ₜ
      BalancedProduct (normalizerInfQuotient hHK) Mπ Q :=
  (secondClassCylHomeomorph hHK c hP hf hτH hG hH hK hτK).trans
    (secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK).symm

theorem secondClassCylinderTube_mkCyl (t : I) (a : G ⧸ H) (q : Q) :
    secondClassCylinderTube hHK c hP hG hH hK hτK hτH hf
        (mkCyl _ (t, secondClassTopHomeomorph hHK c hP hf hτH (BalancedProduct.mk _ a q))) =
      BalancedProduct.mk _ (mkCyl (cosetProjection hHK).toContinuousMap (t, a)) q := by
  rw [secondClassCylinderTube, Homeomorph.trans_apply, Homeomorph.symm_apply_eq]
  exact Subtype.ext (coe_secondClassTubeHomeomorph_mkCyl hHK c hP hf hτH hG hH hK hτK t a q).symm

theorem cylMap_eq_secondClassTubeHomeomorph
    (m : TauCeti.MappingCylinder (secondClassPsi hHK c hP hf hτH).toContinuousMap) :
    CylinderAttach.cylMap _ _ m = (secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK
      (secondClassCylinderTube hHK c hP hG hH hK hτK hτH hf m) :
        secondClassSpace hHK c hP hf hτH) := by
  rw [secondClassCylinderTube, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  rfl

end Tube

/-! ### Surjectivity -/

section Surjective

variable {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [T2Space Y]
  {s : SpaceOver τ Y}

/-- The inclusion `G/H ×_S Q → M_π ×_S Q` of the top. -/
abbrev secondClassTopIncl (Q : Type u) [TopologicalSpace Q]
    [MulAction (normalizerInfQuotient hHK) Q] :
    C(BalancedProduct (normalizerInfQuotient hHK) (G ⧸ H) Q,
      BalancedProduct (normalizerInfQuotient hHK) Mπ Q) :=
  balancedProductMapLeft Q (f := incl (cosetProjection hHK).toContinuousMap) fun s x => by
    rw [incl_apply, incl_apply, normalizerInfQuotient_smul_mkCyl]

omit [CompactSpace G] in
theorem secondClassTopIncl_mk (Q : Type u) [TopologicalSpace Q]
    [MulAction (normalizerInfQuotient hHK) Q] (a : G ⧸ H) (q : Q) :
    secondClassTopIncl hHK Q (BalancedProduct.mk _ a q) =
      BalancedProduct.mk _ (mkCyl (cosetProjection hHK).toContinuousMap (0, a)) q := by
  rw [balancedProductMapLeft_mk, incl_apply]

include hP in
omit [CompactSpace G] in
theorem onI_balancedProj_regularTop (w : BalancedProduct (NormalizerQuotient H) (G ⧸ H)
    (regularTop c hP)) :
    c.onI (balancedProj _ (G ⧸ H) (regularTopProj c hP) w, 1) =
      ((regularSpaceOver c hP (orbitType_regular_of_forall_ne c hτH)).proj
        (regularTopHomeomorph c hP (orbitType_regular_of_forall_ne c hτH) w : _) : X) := by
  induction w using Quotient.inductionOn with
  | h w =>
  obtain ⟨a, p⟩ := w
  change c.onI (balancedProj _ (G ⧸ H) (regularTopProj c hP) (BalancedProduct.mk _ a p), 1) =
    ((regularSpaceOver c hP _).proj (BalancedProduct.mk _ a (p : P)) : X)
  rw [(hasEquivariantCharts_regularTop c hP).proj_balancedProj_mk, regularSpaceOver_proj,
    coe_pP_regularTop]

/-- **Every proper `G`-space with regular bundle `ρ` is a `Y(ρ, (Q, f))`** (Bredon,
*Introduction to Compact Transformation Groups*, pp. 254–255). Let `G` be a compact Lie group and
`Y` a Hausdorff `G`-space over `X`, with orbit types `G/K` over `c(B × 0)` and `G/H` elsewhere,
which is proper and has regular bundle `ρ = G/H ×_N P` (`Y|X₁ ≅ G/H ×_N P` over `X₁`). Then there
is an `S`-reduction `f : Q → P|B₁` such that `Y` is equivalent over `X` to `Y(ρ, (Q, f))`. -/
theorem exists_secondClassSpaceOver_equivalent [T2Space P]
    (hprop : IsProper.{u, u, u, u, u} hHK c s)
    (hreg : (s.restrict c.regular).Equivalent
      (regularSpaceOver c hP (orbitType_regular_of_forall_ne c hτH))) :
    ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : T2Space Q)
      (_ : MulAction (normalizerInfQuotient hHK) Q) (pQ : Q → B) (f : Q → regularTop c hP)
      (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f),
      (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).Equivalent s := by
  obtain ⟨Q, _, _, _, pQ, hQ, e, he, hep⟩ := hprop
  obtain ⟨θ, hθ⟩ := hreg
  set ρ := regularSpaceOver c hP (orbitType_regular_of_forall_ne c hτH)
  have hes : ∀ (g : G) z, (e (g • z) : Y) = g • (e z : Y) := fun g z => by
    induction z using Quotient.inductionOn with
    | h z => exact he g z.1 z.2
  -- the top `k : G/H ×_S Q → Y|X₁` of `e`
  have hkmem : ∀ z, (e (secondClassTopIncl hHK Q z) : Y) ∈ s.part c.regular := fun z => by
    induction z using Quotient.inductionOn with
    | h z =>
    change s.proj (e (BalancedProduct.mk _ (incl _ z.1) z.2) : Y) ∈ c.regular
    rw [hep, incl_apply, TopComb.MappingCylinder.height_mkCyl, symm_zero]
    exact c.top_mem_regular _
  let k : C(BalancedProduct (normalizerInfQuotient hHK) (G ⧸ H) Q, s.part c.regular) :=
    ⟨fun z => ⟨e (secondClassTopIncl hHK Q z), hkmem z⟩,
      ((continuous_subtype_val.comp e.continuous).comp
        (secondClassTopIncl hHK Q).continuous).subtype_mk _⟩
  have hkp : ∀ a q, (s.proj (k (BalancedProduct.mk _ a q)) : X) = c.onI (pQ q, 1) := fun a q => by
    change s.proj (e (BalancedProduct.mk _ (incl _ a) q) : Y) = _
    rw [hep, incl_apply, TopComb.MappingCylinder.height_mkCyl, symm_zero]
  have hθp : ∀ w, ((ρ.proj (θ w)) : X) = s.proj (w : Y) := fun w =>
    congrArg Subtype.val (hθ w)
  have hF₁mem : ∀ z, (θ (k z) : BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) ∈
      topPart c ρ := fun z => by
    induction z using Quotient.inductionOn with
    | h z => exact ⟨pQ z.2, by rw [hθp]; exact (hkp z.1 z.2).symm⟩
  let F₁ : C(BalancedProduct (normalizerInfQuotient hHK) (G ⧸ H) Q, topPart c ρ) :=
    ⟨fun z => ⟨θ (k z), hF₁mem z⟩, (θ.continuous.comp k.continuous).subtype_mk _⟩
  let F' : C(BalancedProduct (normalizerInfQuotient hHK) (G ⧸ H) Q,
      BalancedProduct (NormalizerQuotient H) (G ⧸ H) (regularTop c hP)) :=
    ⟨fun z => (regularTopHomeomorph c hP _).symm (F₁ z),
      (regularTopHomeomorph c hP _).symm.continuous.comp F₁.continuous⟩
  have hkp' : ∀ z, (s.proj (k z) : X) = c.onI (balancedProj _ (G ⧸ H) pQ z, 1) := fun z => by
    induction z using Quotient.inductionOn with
    | h z =>
    change (s.proj (k (BalancedProduct.mk _ z.1 z.2)) : X) =
      c.onI (balancedProj _ (G ⧸ H) pQ (BalancedProduct.mk _ z.1 z.2), 1)
    rw [hkp, hQ.proj_balancedProj_mk]
  have hF'p : ∀ z, balancedProj _ (G ⧸ H) (regularTopProj c hP) (F' z) =
      balancedProj _ (G ⧸ H) pQ z := fun z => by
    have h : c.onI (balancedProj _ (G ⧸ H) (regularTopProj c hP) (F' z), 1) =
        c.onI (balancedProj _ (G ⧸ H) pQ z, 1) := by
      rw [onI_balancedProj_regularTop c hP hτH]
      change ((ρ.proj ((regularTopHomeomorph c hP _) ((regularTopHomeomorph c hP _).symm
        (F₁ z)) : _)) : X) = _
      rw [Homeomorph.apply_symm_apply]
      change ((ρ.proj (θ (k z))) : X) = _
      rw [hθp, hkp']
    exact congrArg Prod.fst (c.isClosedEmbedding_onI.injective h)
  have hF₁s : ∀ (g : G) z, F₁ (g • z) = g • F₁ z := fun g z => by
    apply Subtype.ext
    change θ (k (g • z)) = g • θ (k z)
    rw [← θ.map_smul]
    congr 1
    apply Subtype.ext
    change (e (secondClassTopIncl hHK Q (g • z)) : Y) = g • (e (secondClassTopIncl hHK Q z) : Y)
    rw [← hes]
    congr 2
    induction z using Quotient.inductionOn with
    | h z =>
    change secondClassTopIncl hHK Q (BalancedProduct.mk _ (g • z.1) z.2) =
      g • secondClassTopIncl hHK Q (BalancedProduct.mk _ z.1 z.2)
    rw [secondClassTopIncl_mk, secondClassTopIncl_mk]
    change _ = BalancedProduct.mk _ (g • mkCyl _ (0, z.1)) z.2
    rw [TopComb.MappingCylinder.smul_mkCyl]
  have hRs : ∀ (g : G) w, (regularTopHomeomorph c hP (orbitType_regular_of_forall_ne c hτH)
      (g • w)) = g • regularTopHomeomorph c hP _ w := fun g w => by
    induction w using Quotient.inductionOn with
    | h w => exact Subtype.ext rfl
  have hF'G : ∀ (g : G) z, F' (g • z) = g • F' z := fun g z => by
    change (regularTopHomeomorph c hP _).symm (F₁ (g • z)) = g • (regularTopHomeomorph c hP _).symm
      (F₁ z)
    rw [Homeomorph.symm_apply_eq, hRs, Homeomorph.apply_symm_apply, hF₁s]
  obtain ⟨⟨f, hf⟩, hfF⟩ := (bijective_reductionExtension hH (hasEquivariantCharts_regularTop c hP)
    hQ).2 ⟨F', hF'p, hF'G⟩
  have hval : reductionExtension f hf.map_smul = F' := congrArg Subtype.val hfF
  have hfR : ∀ z, secondClassTopHomeomorph hHK c hP hf hτH z = F₁ z := fun z => by
    have h1 : secondClassTopHomeomorph hHK c hP hf hτH z =
        regularTopHomeomorph c hP _ (reductionExtension f hf.map_smul z) := by
      induction z using Quotient.inductionOn with
      | h z => rfl
    rw [h1, hval]
    exact (regularTopHomeomorph c hP _).apply_symm_apply _
  -- the map `Y(ρ, (Q, f)) → Y`
  set T := secondClassCylinderTube hHK c hP hG hH hK hτK hτH hf
  let g₁ : C(BalancedProduct (NormalizerQuotient H) (G ⧸ H) P, Y) :=
    ⟨fun x => (θ.symm x : Y), continuous_subtype_val.comp θ.symm.continuous⟩
  let g₂ : C(TauCeti.MappingCylinder (secondClassPsi hHK c hP hf hτH).toContinuousMap, Y) :=
    ⟨fun m => (e (T m) : Y), continuous_subtype_val.comp (e.continuous.comp T.continuous)⟩
  have hcomp : ∀ a, g₂ (incl _ a) = g₁ (topIncl c ρ a) := fun a => by
    obtain ⟨z, rfl⟩ := (secondClassTopHomeomorph hHK c hP hf hτH).surjective a
    induction z using Quotient.inductionOn with
    | h z =>
    obtain ⟨a', q⟩ := z
    change (e (T (incl _ (secondClassTopHomeomorph hHK c hP hf hτH
      (BalancedProduct.mk _ a' q)))) : Y) = (θ.symm (secondClassTopHomeomorph hHK c hP hf hτH
        (BalancedProduct.mk _ a' q) : BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) : Y)
    rw [incl_apply, secondClassCylinderTube_mkCyl, hfR]
    change _ = ((θ.symm (θ (k (BalancedProduct.mk _ a' q))) : s.part c.regular) : Y)
    rw [EquivariantHomeomorph.symm_apply_apply]
    change _ = (e (secondClassTopIncl hHK Q (BalancedProduct.mk _ a' q)) : Y)
    rw [secondClassTopIncl_mk]
  let Θ : C(secondClassSpace hHK c hP hf hτH, Y) := CylinderAttach.lift g₁ g₂ hcomp
  have hTs : ∀ (g : G) m, T (g • m) = g • T m := fun g m => by
    apply (secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK).injective
    apply Subtype.ext
    rw [secondClassTubeHomeomorph_smul, ← cylMap_eq_secondClassTubeHomeomorph,
      ← cylMap_eq_secondClassTubeHomeomorph, CylinderAttach.smul_cylMap topIncl_smul]
  have hΘs : ∀ (g : G) w, Θ (g • w) = g • Θ w := fun g w => by
    induction w using CylinderAttach.ind with
    | inl x =>
      rw [CylinderAttach.smul_inlMap]
      change ((θ.symm (g • x) : s.part c.regular) : Y) = g • ((θ.symm x : s.part c.regular) : Y)
      rw [θ.symm.map_smul]
      rfl
    | cyl m =>
      rw [CylinderAttach.smul_cylMap topIncl_smul, CylinderAttach.lift_cylMap,
        CylinderAttach.lift_cylMap]
      change (e (T (g • m)) : Y) = g • (e (T m) : Y)
      rw [hTs, hes]
  have hΘp : ∀ w, s.proj (Θ w) = (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj w :=
    fun w => by
    induction w using CylinderAttach.ind with
    | inl x =>
      change s.proj ((θ.symm x : s.part c.regular) : Y) = (ρ.proj x : X)
      rw [← hθp, EquivariantHomeomorph.apply_symm_apply]
    | cyl m =>
      rw [CylinderAttach.lift_cylMap]
      change s.proj (e (T m) : Y) = _
      rw [cylMap_eq_secondClassTubeHomeomorph hHK c hP hG hH hK hτK hτH hf m]
      induction T m using Quotient.inductionOn with
      | h z => exact (hep z.1 z.2).trans (proj_secondClassTubeHomeomorph hHK c hP hG hH hK hτK hτH
        hf z.1 z.2).symm
  have := continuousSMul_secondClassSpace hHK c hP hG hH hK hτH hf
  have := t2Space_secondClassSpace hHK c hP hG hH hK hτH hf
  exact ⟨Q, inferInstance, inferInstance, inferInstance, pQ, f, hf,
    SpaceOver.equivalent_of_map _ s ⟨Θ, hΘs⟩ hΘp⟩

end Surjective

end Exists

end TopComb

module

public import TopComb.TransformationGroups.SecondClassificationTheoremSections

/-!
# The map `π₀Γ(η|B₁)/Φ₀ → {proper G-spaces over X}/≈`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.6
(pp. 255–256). A cross section `τ` of `η|B₁ = (N ⧸ S) ×_N P|B₁` gives the `S`-reduction
`τ^* P|B₁ → P|B₁` (Theorem V.3.1) and hence the proper `G`-space `Y(ρ, τ)`
(`TopComb.sectionSpace`). Its class depends only on the class `[τ]* ∈ π₀Γ(η|B₁)/Φ₀`
(`TopComb.secondClassMap`):

* `TopComb.sectionSpace_rel_ofReduction`: for an `S`-reduction `(Q, f)` with section `τ`,
  `Y(ρ, (Q, f)) ≈ Y(ρ, τ)`;
* `TopComb.sectionSpace_rel_of_homotopic`: homotopic sections give equivalent spaces (by the remark
  preceding Theorem V.3.2, a homotopy of sections comes from an `S`-equivariant homotopy of
  reductions);
* `TopComb.sectionSpace_rel_smul`: `Y(ρ, φ₁ τ) ≈ Y(ρ, τ)` for an automorphism `φ` of `P`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval TauCeti

open scoped TopComb.SecondClassification

namespace TopComb

attribute [local instance] balancedProductSMulLeft

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type u} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {τ : X → OrbitType G}
  {P : Type u} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)
  (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)

/-- The sections of `η|B₁ = (N ⧸ S) ×_N P|B₁`. -/
abbrev RegularSections : Type u :=
  ReductionSections (normalizerInfQuotient hHK) (regularTopProj c hP)

include hG hH hK in
theorem isReduction_sectionSubMulAction_regularTop [CompactSpace G]
    (sec : RegularSections hHK c hP) :
    IsReduction (normalizerInfQuotient hHK)
      (fun y : sectionSubMulAction (normalizerInfQuotient hHK)
        (hasEquivariantCharts_regularTop c hP)
        sec.1 => regularTopProj c hP y) (regularTopProj c hP)
      (fun y : sectionSubMulAction (normalizerInfQuotient hHK)
        (hasEquivariantCharts_regularTop c hP) sec.1 => (y : regularTop c hP)) :=
  isReduction_sectionSubMulAction _ (exists_localSection_normalizerInfQuotient hHK hH hK hG)
    sec.1 sec.2

/-- **The proper `G`-space `Y(ρ, τ)` of a section `τ` of `η|B₁`**: `Y(ρ, (τ^* P|B₁, f))` for the
`S`-reduction `f : τ^* P|B₁ → P|B₁` of `τ` (Bredon, *Introduction to Compact Transformation Groups*,
pp. 255–256). -/
def sectionSpace [CompactSpace G] [T2Space P] (sec : RegularSections hHK c hP) :
    ProperSpaceOver hHK c hP hτH :=
  ProperSpaceOver.ofReduction hHK c hP hτH hG hH hK hτK
    (isReduction_sectionSubMulAction_regularTop hHK c hP hG hH hK sec)

variable {hHK c hP hG hH hK hτK hτH}

theorem balancedProj_reductionSection_regularTop {Q : Type u} [TopologicalSpace Q]
    [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B} {f : Q → regularTop c hP}
    (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f) (b : B) :
    balancedProj _ _ (regularTopProj c hP) (hf.reductionSection b) = b :=
  hf.balancedProj_reductionSection (hasEquivariantCharts_regularTop c hP) b

/-- The section `τ_f` of `η|B₁` of an `S`-reduction `f`. -/
def regularSection {Q : Type u} [TopologicalSpace Q]
    [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B} {f : Q → regularTop c hP}
    (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f) :
    RegularSections hHK c hP :=
  ⟨hf.reductionSection, balancedProj_reductionSection_regularTop hf⟩

/-- **`Y(ρ, (Q, f)) ≈ Y(ρ, τ_f)`**: the space of an `S`-reduction is equivalent over `X` to the
space of its section (Bredon, *Introduction to Compact Transformation Groups*, p. 255). -/
theorem sectionSpace_rel_ofReduction [CompactSpace G] [T2Space P] {Q : Type u} [TopologicalSpace Q]
    [T2Space Q] [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B} {f : Q → regularTop c hP}
    (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f) :
    (properSpaceSetoid hHK c hP hτH).r (ProperSpaceOver.ofReduction hHK c hP hτH hG hH hK hτK hf)
      (sectionSpace hHK c hP hG hH hK hτK hτH (regularSection hf)) := by
  have hsec := exists_localSection_normalizerInfQuotient hHK hH hK hG
  have hR := hasEquivariantCharts_regularTop c hP
  have hf' := isReduction_sectionSubMulAction_regularTop hHK c hP hG hH hK (regularSection hf)
  obtain ⟨ν, hν, hfν⟩ := (reductionSection_eq_iff hR hsec hf hf').1
    (reductionSection_sectionSubMulAction hR hsec _
      (balancedProj_reductionSection_regularTop hf)).symm
  exact secondClassSpaceOver_equivalent_of_map hHK c hP hG hH hK hτK hτH hf hf' 1 ν hν
    fun q => congrArg Subtype.val (hfν q)

omit [IsTopologicalGroup G] in
/-- The `S`-reduction `φ₁ ∘ f` of an `S`-reduction `f` and an automorphism `φ` of `P`. -/
theorem isReduction_regularTopAut {Q : Type u} [TopologicalSpace Q]
    [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B} {f : Q → regularTop c hP}
    (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
    (φ : bundleAutGroup (NormalizerQuotient H) pP) :
    IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP)
      fun q => ((regularTopAut c hP φ : bundleAutGroup _ _) : regularTop c hP ≃ₜ regularTop c hP)
        (f q) where
  hasEquivariantCharts := hf.hasEquivariantCharts
  continuous := (Homeomorph.continuous _).comp hf.continuous
  proj_apply q := by rw [bundleAutGroup_proj (φ := regularTopAut c hP φ), hf.proj_apply]
  map_smul s q := by rw [hf.map_smul, bundleAutGroup_smul]

omit [IsTopologicalGroup G] in
theorem reductionSection_regularTopAut {Q : Type u} [TopologicalSpace Q]
    [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B} {f : Q → regularTop c hP}
    (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
    (φ : bundleAutGroup (NormalizerQuotient H) pP) (b : B) :
    (isReduction_regularTopAut hf φ).reductionSection b =
      etaMap (normalizerInfQuotient hHK) (regularTopAut c hP φ) (hf.reductionSection b) := by
  obtain ⟨q, rfl⟩ := hf.hasEquivariantCharts.surjective b
  rw [IsReduction.reductionSection_apply, IsReduction.reductionSection_apply, etaMap_mk]

/-- **`Y(ρ, φ₁ τ) ≈ Y(ρ, τ)`** for an automorphism `φ` of `P` over `X₁` with restriction `φ₁` to
`P|B₁` (Bredon, *Introduction to Compact Transformation Groups*, p. 255). -/
theorem sectionSpace_rel_smul [CompactSpace G] [T2Space P]
    (φ : bundleAutGroup (NormalizerQuotient H) pP) (sec : RegularSections hHK c hP) :
    (properSpaceSetoid hHK c hP hτH).r
      (sectionSpace hHK c hP hG hH hK hτK hτH ((sectionAction (normalizerInfQuotient hHK)
        (hasEquivariantCharts_regularTop c hP).proj_smul).smul (regularTopAut c hP φ) sec))
      (sectionSpace hHK c hP hG hH hK hτK hτH sec) := by
  have hf := isReduction_sectionSubMulAction_regularTop hHK c hP hG hH hK sec
  have hf' := isReduction_regularTopAut hf φ
  have hsec : regularSection hf' = (sectionAction (normalizerInfQuotient hHK)
      (hasEquivariantCharts_regularTop c hP).proj_smul).smul (regularTopAut c hP φ) sec := by
    apply Subtype.ext
    ext b
    rw [coe_sectionAction_smul]
    change (isReduction_regularTopAut hf φ).reductionSection b = _
    rw [reductionSection_regularTopAut hf φ]
    exact congrArg _ (congrFun (congrArg DFunLike.coe (reductionSection_sectionSubMulAction _
      (exists_localSection_normalizerInfQuotient hHK hH hK hG) sec.1 sec.2)) b)
  rw [← hsec]
  refine ((sectionSpace_rel_ofReduction hf').symm.trans ?_)
  exact (secondClassSpaceOver_equivalent_of_map hHK c hP hG hH hK hτK hτH hf hf' φ
    (ContinuousMap.id _) (fun _ _ => rfl) fun _ => rfl).symm

/-- **Homotopic sections give equivalent spaces** (Bredon, *Introduction to Compact Transformation
Groups*, p. 256): by the remark preceding Theorem V.3.2, a homotopy of sections of `η|B₁` comes from
an `S`-equivariant homotopy of reductions. -/
theorem sectionSpace_rel_of_homotopic [CompactSpace G] [T2Space P] [T2Space X]
    (hX : HereditarilyParacompact X) {sec sec' : RegularSections hHK c hP}
    (h : sectionSetoid (normalizerInfQuotient hHK) (regularTopProj c hP) sec sec') :
    (properSpaceSetoid hHK c hP hτH).r (sectionSpace hHK c hP hG hH hK hτK hτH sec)
      (sectionSpace hHK c hP hG hH hK hτK hτH sec') := by
  have : T2Space B := c.isClosedEmbedding_bottom.isEmbedding.t2Space
  have : ParacompactSpace (univ : Set X) := hX univ isOpen_univ
  have : ParacompactSpace X := (Homeomorph.Set.univ X).symm.isClosedEmbedding.paracompactSpace
  have : ParacompactSpace B := c.isClosedEmbedding_bottom.paracompactSpace
  have hsec := exists_localSection_normalizerInfQuotient hHK hH hK hG
  have hR := hasEquivariantCharts_regularTop c hP
  have hf := isReduction_sectionSubMulAction_regularTop hHK c hP hG hH hK sec
  have hfs : hf.reductionSection = sec.1 := reductionSection_sectionSubMulAction hR hsec sec.1 sec.2
  obtain ⟨Hw⟩ := h
  let H' : C(B × I, BalancedProduct (NormalizerQuotient H)
      (NormalizerQuotient H ⧸ normalizerInfQuotient hHK) (regularTop c hP)) :=
    ⟨fun p => Hw (p.2, p.1), Hw.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  obtain ⟨F, hF0, hFs, hFp, hFH⟩ := exists_equivariantHomotopy_of_sectionHomotopy hR hsec hf H'
    (fun b => by
      change Hw (0, b) = _
      rw [Hw.apply_zero, hfs])
    (fun b t => Hw.prop' t b)
  have hf₁ : IsReduction (normalizerInfQuotient hHK) _ (regularTopProj c hP)
      fun q => F (q, 1) :=
    ⟨hf.hasEquivariantCharts, F.continuous.comp (continuous_id.prodMk continuous_const),
      fun q => hFp q 1, fun s q => hFs s q 1⟩
  have hsec₁ : regularSection hf₁ = sec' := by
    apply Subtype.ext
    ext b
    obtain ⟨q, rfl⟩ := hf.hasEquivariantCharts.surjective b
    change hf₁.reductionSection _ = _
    rw [IsReduction.reductionSection_apply, ← hFH q 1]
    exact Hw.apply_one _
  refine SpaceOver.Equivalent.trans (secondClassSpaceOver_equivalent_of_homotopy hHK c hP hG hH hK
    hτK hτH hf F hFs hFp hX hF0 hf₁) ?_
  rw [← hsec₁]
  exact sectionSpace_rel_ofReduction hf₁

variable (hHK c hP hG hH hK hτK hτH)

/-- **The map `π₀Γ(η|B₁) → {proper G-spaces over X}/≈`**, `[τ] ↦ Y(ρ, τ)`. -/
def sectionClassMap [CompactSpace G] [T2Space P] [T2Space X] (hX : HereditarilyParacompact X) :
    SectionClasses (normalizerInfQuotient hHK) (regularTopProj c hP) →
      ProperSpaceClasses hHK c hP hτH :=
  Quotient.lift (fun sec => Quotient.mk _ (sectionSpace hHK c hP hG hH hK hτK hτH sec))
    fun _ _ h => Quotient.sound (sectionSpace_rel_of_homotopic hX h)

/-- **The map `π₀Γ(η|B₁)/Φ₀ → {proper G-spaces over X}/≈`**, `[τ]* ↦ Y(ρ, [τ]*)` (Bredon,
*Introduction to Compact Transformation Groups*, Theorem V.6.1 (p. 257)). -/
def secondClassMap [CompactSpace G] [T2Space P] [T2Space X] (hX : HereditarilyParacompact X) :
    SecondClassInvariants hHK c hP → ProperSpaceClasses hHK c hP hτH :=
  Quotient.lift (sectionClassMap hHK c hP hG hH hK hτK hτH hX) fun x y h => by
    obtain ⟨φ, rfl⟩ := h
    induction y using Quotient.inductionOn with
    | h sec => exact Quotient.sound (sectionSpace_rel_smul φ sec)

variable {hHK c hP hG hH hK hτK hτH}

theorem secondClassMap_regularSection [CompactSpace G] [T2Space P] [T2Space X]
    (hX : HereditarilyParacompact X) {Q : Type u} [TopologicalSpace Q] [T2Space Q]
    [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B} {f : Q → regularTop c hP}
    (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f) :
    secondClassMap hHK c hP hG hH hK hτK hτH hX
        (Quotient.mk _ (Quotient.mk _ (regularSection hf))) =
      Quotient.mk _ (ProperSpaceOver.ofReduction hHK c hP hτH hG hH hK hτK hf) :=
  Quotient.sound (sectionSpace_rel_ofReduction hf).symm

/-- **Surjectivity in Theorem V.6.1**: every proper `G`-space over `X` with regular bundle `ρ` is
some `Y(ρ, [τ]*)` (Bredon, *Introduction to Compact Transformation Groups*, pp. 254–255). -/
theorem surjective_secondClassMap [CompactSpace G] [T2Space P] [T2Space X]
    (hX : HereditarilyParacompact X) :
    Surjective (secondClassMap hHK c hP hG hH hK hτK hτH hX) := by
  intro y
  induction y using Quotient.inductionOn with
  | h Y =>
  obtain ⟨Q, _, _, _, pQ, f, hf, hY⟩ :=
    exists_secondClassSpaceOver_equivalent hHK c hP hG hH hK hτK hτH Y.isProper Y.regular
  exact ⟨_, (secondClassMap_regularSection hX hf).trans (Quotient.sound hY)⟩

end TopComb

module

public import TopComb.TransformationGroups.SecondClassificationTheoremClasses
public import TopComb.TransformationGroups.SectionNaturality

/-!
# `Y(ρ, (Q, f))` depends only on the class of the section of `f`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.6
(pp. 255–256). The space `Y(ρ, (Q, f))` over `X` changes only by an equivalence over `X` when

* the `S`-reduction `(Q, f)` is changed by an equivalence, or `f` is composed with the
  restriction `φ₁` of an automorphism `φ` of `P` over `X₁`
  (`TopComb.secondClassSpaceOver_equivalent_of_map`);
* `f` is changed by an `S`-equivariant homotopy through maps over `B`
  (`TopComb.secondClassSpaceOver_equivalent_of_homotopy`): if `F_t = n_t f` with `n_t ∈ N`, the
  attaching maps `ψ_t[a, f q] = [π(n_t a), q]` form an equivariant homotopy.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval TauCeti TauCeti.MappingCylinder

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
  {Q : Type u} [TopologicalSpace Q] [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B}
  {f : Q → regularTop c hP}
  (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)

/-- The point `f'[a, q] = [a, f(q)]` of `E(ρ|B₁)`. -/
theorem coe_secondClassTopHomeomorph (a : G ⧸ H) (q : Q) :
    ((secondClassTopHomeomorph hHK c hP hf hτH (BalancedProduct.mk _ a q) :
      BalancedProduct (NormalizerQuotient H) (G ⧸ H) P)) =
      BalancedProduct.mk _ a ((f q : regularTop c hP) : P) :=
  rfl

/-! ### Maps of reductions -/

section Maps

variable {Q' : Type u} [TopologicalSpace Q'] [MulAction (normalizerInfQuotient hHK) Q']
  {pQ' : Q' → B} {f' : Q' → regularTop c hP}
  (hf' : IsReduction (normalizerInfQuotient hHK) pQ' (regularTopProj c hP) f')

/-- The map `G/H ×_N P → G/H ×_N P`, `[a, p] ↦ [a, φ p]`, of an automorphism `φ` of `P`. -/
def regularAutMap (φ : bundleAutGroup (NormalizerQuotient H) pP) :
    EquivariantMap G (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P)
      (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) where
  toFun := balancedProductMap id (fun _ _ => rfl) (φ : P ≃ₜ P) (bundleAutGroup_smul (φ := φ))
  continuous_toFun := continuous_balancedProductMap _ _ continuous_id (φ : P ≃ₜ P).continuous
  map_smul' g z := by
    induction z using Quotient.inductionOn with
    | h z => rfl

omit [IsTopologicalGroup G] in
theorem regularAutMap_mk (φ : bundleAutGroup (NormalizerQuotient H) pP) (a : G ⧸ H) (p : P) :
    regularAutMap (G := G) c φ (BalancedProduct.mk _ a p) =
      BalancedProduct.mk _ a ((φ : P ≃ₜ P) p) :=
  rfl

include hf hf' hG hH hK in
/-- **Maps of reductions give equivalences** (Bredon, *Introduction to Compact Transformation
Groups*, p. 255). For an automorphism `φ` of `P` over `X₁` with restriction `φ₁` to `P|B₁` and an
`S`-equivariant map `ν : Q → Q'` with `f' ∘ ν = φ₁ ∘ f`, the `G`-spaces `Y(ρ, (Q, f))` and
`Y(ρ, (Q', f'))` are equivalent over `X`. -/
theorem secondClassSpaceOver_equivalent_of_map [CompactSpace G] [T2Space P] [T2Space Q] [T2Space Q']
    (φ : bundleAutGroup (NormalizerQuotient H) pP) (ν : C(Q, Q'))
    (hν : ∀ (s : normalizerInfQuotient hHK) q, ν (s • q) = s • ν q)
    (hfν : ∀ q, ((f' (ν q) : regularTop c hP) : P) = (φ : P ≃ₜ P) (f q)) :
    (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).Equivalent
      (secondClassSpaceOver hHK c hP hf' hG hH hK hτK hτH) := by
  have := hP.continuousSMul
  have := continuousSMul_regularSpace c hP
  have := continuousSMul_singularSpace hHK c hP hG hH hK hf
  have := continuousSMul_singularSpace hHK c hP hG hH hK hf'
  have := t2Space_balancedProduct (E := P) hH
  have := t2Space_singularSpace hHK c hP hG hH hK hf
  have := t2Space_singularSpace hHK c hP hG hH hK hf'
  have := continuousSMul_secondClassSpace hHK c hP hG hH hK hτH hf'
  have := t2Space_secondClassSpace hHK c hP hG hH hK hτH hf'
  set ρ := regularSpaceOver c hP (orbitType_regular_of_forall_ne c hτH)
  have hα : ∀ e, ρ.proj (regularAutMap c φ e) = ρ.proj e := fun e => by
    induction e using Quotient.inductionOn with
    | h e =>
    change ρ.proj (BalancedProduct.mk _ e.1 ((φ : P ≃ₜ P) e.2)) =
      ρ.proj (BalancedProduct.mk _ e.1 e.2)
    rw [regularSpaceOver_proj, regularSpaceOver_proj, bundleAutGroup_proj (φ := φ)]
  have hpν : ∀ q, pQ' (ν q) = pQ q := fun q => by
    rw [← hf'.proj_apply, ← hf.proj_apply]
    have h1 : (pP ((f' (ν q) : regularTop c hP) : P) : X) = pP ((f q : regularTop c hP) : P) := by
      rw [hfν, bundleAutGroup_proj (φ := φ)]
    rw [coe_pP_regularTop, coe_pP_regularTop] at h1
    exact congrArg Prod.fst (c.isClosedEmbedding_onI.injective h1)
  let γ : EquivariantMap G (BalancedProduct (normalizerInfQuotient hHK) (G ⧸ K) Q)
      (BalancedProduct (normalizerInfQuotient hHK) (G ⧸ K) Q') :=
    ⟨⟨balancedProductMap id (fun _ _ => rfl) ν hν,
      continuous_balancedProductMap _ _ continuous_id ν.continuous⟩, fun g z => by
      induction z using Quotient.inductionOn with
      | h z => rfl⟩
  refine glueSpaceOver_equivalent_of_maps _ _ _ (regularAutMap c φ) hα γ (fun y => ?_) (fun a => ?_)
  · induction y using Quotient.inductionOn with
    | h y =>
    change (singularSpaceOver hHK c hG hH hK hf'.hasEquivariantCharts hτK).proj
        (BalancedProduct.mk _ y.1 (ν y.2)) =
      (singularSpaceOver hHK c hG hH hK hf.hasEquivariantCharts hτK).proj
        (BalancedProduct.mk _ y.1 y.2)
    rw [singularSpaceOver_proj, singularSpaceOver_proj, hpν]
  · obtain ⟨z, rfl⟩ := (secondClassTopHomeomorph hHK c hP hf hτH).surjective a
    induction z using Quotient.inductionOn with
    | h z =>
    obtain ⟨a, q⟩ := z
    have htop : topPartMap (regularAutMap c φ) hα
        (secondClassTopHomeomorph hHK c hP hf hτH (BalancedProduct.mk _ a q)) =
        secondClassTopHomeomorph hHK c hP hf' hτH (BalancedProduct.mk _ a (ν q)) := by
      apply Subtype.ext
      rw [coe_topPartMap]
      change regularAutMap c φ (BalancedProduct.mk _ a ((f q : regularTop c hP) : P)) =
        BalancedProduct.mk _ a ((f' (ν q) : regularTop c hP) : P)
      rw [regularAutMap_mk, hfν]
    change secondClassPsi hHK c hP hf' hτH (topPartMap (regularAutMap c φ) hα
        (secondClassTopHomeomorph hHK c hP hf hτH (BalancedProduct.mk _ a q))) =
      γ (secondClassPsi hHK c hP hf hτH
        (secondClassTopHomeomorph hHK c hP hf hτH (BalancedProduct.mk _ a q)))
    rw [htop, secondClassPsi_secondClassTopHomeomorph, secondClassPsi_secondClassTopHomeomorph,
      balancedProductMapLeft_mk, balancedProductMapLeft_mk]
    rfl

end Maps

/-! ### Homotopies of reductions -/

section Homotopy

variable (F : C(Q × I, regularTop c hP))
  (hFs : ∀ (s : normalizerInfQuotient hHK) q t,
    F (s • q, t) = (s : NormalizerQuotient H) • F (q, t))
  (hFp : ∀ q t, regularTopProj c hP (F (q, t)) = pQ q)

include hf hFp in
theorem mem_translationDomain_reductionHomotopy (p : Q × I) :
    ((f p.1, F p) : regularTop c hP × regularTop c hP) ∈
      translationDomain (NormalizerQuotient H) (regularTop c hP) :=
  (hasEquivariantCharts_regularTop c hP).exists_smul_eq (by rw [hFp, hf.proj_apply])

/-- The element `n(q, t) ∈ N` with `F(q, t) = n(q, t) f(q)`. -/
def reductionHomotopyTranslation (p : Q × I) : NormalizerQuotient H :=
  translationFunction ⟨_, mem_translationDomain_reductionHomotopy hHK c hP hf F hFp p⟩

theorem reductionHomotopyTranslation_smul (p : Q × I) :
    reductionHomotopyTranslation hHK c hP hf F hFp p • f p.1 = F p :=
  translationFunction_smul _

theorem reductionHomotopyTranslation_eq {p : Q × I} {n : NormalizerQuotient H}
    (h : n • f p.1 = F p) : reductionHomotopyTranslation hHK c hP hf F hFp p = n :=
  translationFunction_eq (fun _ _ h => (hasEquivariantCharts_regularTop c hP).eq_one_of_smul_eq h) h

theorem continuous_reductionHomotopyTranslation :
    Continuous (reductionHomotopyTranslation hHK c hP hf F hFp) :=
  (hasEquivariantCharts_regularTop c hP).continuous_translationFunction.comp
    (((hf.continuous.comp continuous_fst).prodMk F.continuous).subtype_mk _)

include hFs in
theorem reductionHomotopyTranslation_smul_left (s : normalizerInfQuotient hHK) (q : Q) (t : I) :
    reductionHomotopyTranslation hHK c hP hf F hFp (s • q, t) =
      (s : NormalizerQuotient H) * reductionHomotopyTranslation hHK c hP hf F hFp (q, t) *
        (s : NormalizerQuotient H)⁻¹ := by
  apply reductionHomotopyTranslation_eq
  change _ • f (s • q) = F (s • q, t)
  rw [hf.map_smul, hFs, smul_smul, inv_mul_cancel_right, mul_smul,
    reductionHomotopyTranslation_smul hHK c hP hf F hFp (q, t)]

/-- The homotopy `I × (G/H ×_S Q) → G/K ×_S Q`, `(t, [a, q]) ↦ [π(n(q, t) a), q]`. -/
def reductionHomotopyAttaching (p : I × BalancedProduct (normalizerInfQuotient hHK) (G ⧸ H) Q) :
    BalancedProduct (normalizerInfQuotient hHK) (G ⧸ K) Q :=
  Quotient.lift (fun z : (G ⧸ H) × Q => BalancedProduct.mk (normalizerInfQuotient hHK)
      (cosetProjection hHK (reductionHomotopyTranslation hHK c hP hf F hFp (z.2, p.1) • z.1)) z.2)
    (by
      rintro ⟨a, q⟩ ⟨a', q'⟩ ⟨s, hs⟩
      simp only [Prod.smul_mk, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      change BalancedProduct.mk _ (cosetProjection hHK
          (reductionHomotopyTranslation hHK c hP hf F hFp (s • q', p.1) •
            ((s : NormalizerQuotient H) • a'))) (s • q') = _
      rw [reductionHomotopyTranslation_smul_left hHK c hP hf F hFs hFp, smul_smul,
        inv_mul_cancel_right, mul_smul]
      change BalancedProduct.mk _ (cosetProjection hHK
          (s • (reductionHomotopyTranslation hHK c hP hf F hFp (q', p.1) • a'))) (s • q') = _
      rw [cosetProjection_normalizerInfQuotient_smul]
      exact Quotient.sound ⟨s, rfl⟩) p.2

theorem reductionHomotopyAttaching_mk (t : I) (a : G ⧸ H) (q : Q) :
    reductionHomotopyAttaching hHK c hP hf F hFs hFp (t, BalancedProduct.mk _ a q) =
      BalancedProduct.mk _
        (cosetProjection hHK (reductionHomotopyTranslation hHK c hP hf F hFp (q, t) • a)) q :=
  rfl

theorem continuous_reductionHomotopyAttaching :
    Continuous (reductionHomotopyAttaching hHK c hP hf F hFs hFp) := by
  have := hf.hasEquivariantCharts.continuousSMul
  have hq : IsOpenQuotientMap (Prod.map (id : I → I)
      (Quotient.mk (orbitRel (normalizerInfQuotient hHK) ((G ⧸ H) × Q)))) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_balancedProduct_mk
  rw [hq.isQuotientMap.continuous_iff]
  change Continuous fun p : I × ((G ⧸ H) × Q) => BalancedProduct.mk (normalizerInfQuotient hHK)
    (cosetProjection hHK (reductionHomotopyTranslation hHK c hP hf F hFp (p.2.2, p.1) • p.2.1))
    p.2.2
  have hn := continuous_reductionHomotopyTranslation hHK c hP hf F hFp
  exact continuous_quotient_mk'.comp (((cosetProjection hHK).continuous.comp
    ((hn.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)).smul
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))

theorem reductionHomotopyTranslation_zero (hF0 : ∀ q, F (q, 0) = f q) (q : Q) :
    reductionHomotopyTranslation hHK c hP hf F hFp (q, 0) = 1 :=
  reductionHomotopyTranslation_eq hHK c hP hf F hFp (by rw [one_smul, hF0])

include hFs hFp in
/-- **Homotopic reductions give equivalent spaces** (Bredon, *Introduction to Compact
Transformation Groups*, p. 256). Let `F_t : Q → P|B₁` be an `S`-equivariant homotopy over `B` of
`S`-reductions from `F_0 = f` to `f₁ = F_1`. Then `Y(ρ, (Q, f))` and `Y(ρ, (Q, f₁))` are
equivalent over `X`. -/
theorem secondClassSpaceOver_equivalent_of_homotopy [CompactSpace G] [T2Space P] [T2Space Q]
    (hX : HereditarilyParacompact X) (hF0 : ∀ q, F (q, 0) = f q)
    (hf₁ : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) fun q => F (q, 1)) :
    (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).Equivalent
      (secondClassSpaceOver hHK c hP hf₁ hG hH hK hτK hτH) := by
  have := hP.continuousSMul
  have := continuousSMul_regularSpace c hP
  have := continuousSMul_singularSpace hHK c hP hG hH hK hf
  have := t2Space_balancedProduct (E := P) hH
  have := t2Space_singularSpace hHK c hP hG hH hK hf
  set T := secondClassTopHomeomorph hHK c hP hf hτH
  have hT : ∀ (g : G) z, T (g • z) = g • T z := fun g z => by
    induction z using Quotient.inductionOn with
    | h z => exact secondClassTopHomeomorph_smul hHK c hP hf hτH g z.1 z.2
  let Γ : ContinuousMap.Homotopy (secondClassPsi hHK c hP hf hτH).toContinuousMap
      (secondClassPsi hHK c hP hf₁ hτH).toContinuousMap :=
    { toFun := fun p => reductionHomotopyAttaching hHK c hP hf F hFs hFp (p.1, T.symm p.2)
      continuous_toFun := (continuous_reductionHomotopyAttaching hHK c hP hf F hFs hFp).comp
        (continuous_fst.prodMk (T.symm.continuous.comp continuous_snd))
      map_zero_left := fun a => by
        obtain ⟨z, rfl⟩ := T.surjective a
        induction z using Quotient.inductionOn with
        | h z =>
        change reductionHomotopyAttaching hHK c hP hf F hFs hFp
          (0, T.symm (T (BalancedProduct.mk _ z.1 z.2))) =
          secondClassPsi hHK c hP hf hτH (T (BalancedProduct.mk _ z.1 z.2))
        rw [Homeomorph.symm_apply_apply, reductionHomotopyAttaching_mk,
          reductionHomotopyTranslation_zero hHK c hP hf F hFp hF0, one_smul,
          secondClassPsi_secondClassTopHomeomorph, balancedProductMapLeft_mk]
        rfl
      map_one_left := fun a => by
        obtain ⟨z, rfl⟩ := T.surjective a
        induction z using Quotient.inductionOn with
        | h z =>
        obtain ⟨a, q⟩ := z
        change reductionHomotopyAttaching hHK c hP hf F hFs hFp
          (1, T.symm (T (BalancedProduct.mk _ a q))) =
          secondClassPsi hHK c hP hf₁ hτH ((regularTopHomeomorph c hP _)
            (BalancedProduct.mk _ a (f q)))
        have hfq : f q = (reductionHomotopyTranslation hHK c hP hf F hFp (q, 1))⁻¹ • F (q, 1) :=
          eq_inv_smul_iff.2 (reductionHomotopyTranslation_smul hHK c hP hf F hFp (q, 1))
        rw [Homeomorph.symm_apply_apply, reductionHomotopyAttaching_mk, hfq,
          secondClassPsi_mk hHK c hP hf₁ hτH, inv_inv] }
  have hΓs : ∀ (t : I) (g : G) a, Γ (t, g • a) = g • Γ (t, a) := fun t g a => by
    obtain ⟨z, rfl⟩ := T.surjective a
    induction z using Quotient.inductionOn with
    | h z =>
    obtain ⟨a, q⟩ := z
    change reductionHomotopyAttaching hHK c hP hf F hFs hFp
        (t, T.symm (g • T (BalancedProduct.mk _ a q))) =
      g • reductionHomotopyAttaching hHK c hP hf F hFs hFp
        (t, T.symm (T (BalancedProduct.mk _ a q)))
    rw [← hT, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
    change reductionHomotopyAttaching hHK c hP hf F hFs hFp (t, BalancedProduct.mk _ (g • a) q) =
      g • reductionHomotopyAttaching hHK c hP hf F hFs hFp (t, BalancedProduct.mk _ a q)
    rw [reductionHomotopyAttaching_mk, reductionHomotopyAttaching_mk, ← smul_comm,
      (cosetProjection hHK).map_smul]
    rfl
  have hΓp : ∀ t a, c.onI ((singularSpaceOver hHK c hG hH hK hf.hasEquivariantCharts hτK).proj
      (Γ (t, a)), 1) =
      (regularSpaceOver c hP (orbitType_regular_of_forall_ne c hτH)).proj (a : _) := by
    intro t a
    obtain ⟨z, rfl⟩ := T.surjective a
    induction z using Quotient.inductionOn with
    | h z =>
    obtain ⟨a, q⟩ := z
    change c.onI ((singularSpaceOver hHK c hG hH hK hf.hasEquivariantCharts hτK).proj
      (reductionHomotopyAttaching hHK c hP hf F hFs hFp
        (t, T.symm (T (BalancedProduct.mk _ a q)))), 1) =
      ((regularSpaceOver c hP _).proj (BalancedProduct.mk _ a ((f q : regularTop c hP) : P)) : X)
    rw [Homeomorph.symm_apply_apply, reductionHomotopyAttaching_mk, singularSpaceOver_proj,
      regularSpaceOver_proj, coe_pP_regularTop, hf.proj_apply]
  exact glueSpaceOver_equivalent_of_homotopy (Γ := ⟨Γ, hΓs⟩) hG hX hΓp
    (orbitType_segment_of_forall_ne c hτH)

end Homotopy

end TopComb

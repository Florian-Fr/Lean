module

public import TopComb.TransformationGroups.SelfEquivalenceTrivial
public import TopComb.TransformationGroups.SecondClassificationTheoremContractible

/-!
# Self-equivalences of `Y(ρ, (Q, f))` over a contractible `X` with trivial `[τ]*`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Corollary
V.7.3 (p. 263), for `X` contractible and trivial class `[τ]* ∈ [B, N ⧸ S]/π₀(N)`.

* `TopComb.SpaceOver.selfEquivalenceClassesCongr`: an equivalence `θ : W ≅ W'` over `X` gives the
  bijection `π₀Homeo_X^G(W) ≅ π₀Homeo_X^G(W')`, `[φ] ↦ [θ φ θ⁻¹]`.
* `TopComb.exists_isReduction_constant`: for a trivialization `e : N × X₁ ≅ P` there is an
  `S`-reduction `f' : Q' → P|B₁` with `e(1, b) ∈ f'(Q')` for all `b ∈ B₁` (`τ` constant).
* `TopComb.exists_pairClasses_equiv_selfEquivalenceClasses_of_contractible`: when the class of the
  map `B → N ⧸ S` of `f` is that of the constant map, `Y(ρ, (Q, f))` is equivalent over `X` to
  `Y(ρ, (Q', f'))` for such an `f'` by Corollary V.6.2, and
  `[X₁, B₁; N, S] ≅ π₀Homeo_X^G(Y(ρ, (Q, f)))`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti
open scoped unitInterval TopComb.SecondClassification

namespace TopComb

namespace SpaceOver

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] {τ : X → OrbitType G}
  {W W' : Type*} [TopologicalSpace W] [MulAction G W] [TopologicalSpace W'] [MulAction G W']
  {s : SpaceOver τ W} {s' : SpaceOver τ W'}

/-- The conjugate `θ φ θ⁻¹` of a map `φ : W → W` by an equivalence `θ : W ≅ W'`. -/
def equivConjMap (θ : EquivariantHomeomorph G W W') (φ : C(W, W)) : C(W', W') :=
  ⟨fun w => θ (φ (θ.symm w)), θ.continuous.comp (φ.continuous.comp θ.symm.continuous)⟩

theorem equivConjMap_apply (θ : EquivariantHomeomorph G W W') (φ : C(W, W)) (w : W') :
    equivConjMap θ φ w = θ (φ (θ.symm w)) :=
  rfl

theorem isSelfEquivalence_equivConjMap {θ : EquivariantHomeomorph G W W'}
    (hθ : ∀ w, s'.proj (θ w) = s.proj w) {φ : C(W, W)} (hφ : s.IsSelfEquivalence φ) :
    s'.IsSelfEquivalence (equivConjMap θ φ) := by
  obtain ⟨⟨α, hα⟩, hp⟩ := hφ
  refine ⟨⟨(θ.symm.trans α).trans θ, funext fun w => ?_⟩, fun w => ?_⟩
  · change θ (α (θ.symm w)) = θ (φ (θ.symm w))
    rw [hα]
  · rw [equivConjMap_apply, hθ, hp, ← hθ, θ.apply_symm_apply]

/-- The self-equivalence `θ φ θ⁻¹` of `W'` over `X`, for an equivalence `θ : W ≅ W'` over `X`. -/
def selfEquivalenceConj (θ : EquivariantHomeomorph G W W') (hθ : ∀ w, s'.proj (θ w) = s.proj w)
    (φ : SelfEquivalence s) : SelfEquivalence s' :=
  ⟨equivConjMap θ φ.1, isSelfEquivalence_equivConjMap hθ φ.2⟩

theorem selfEquivalenceConj_apply (θ : EquivariantHomeomorph G W W')
    (hθ : ∀ w, s'.proj (θ w) = s.proj w) (φ : SelfEquivalence s) (w : W') :
    (selfEquivalenceConj θ hθ φ).1 w = θ (φ.1 (θ.symm w)) :=
  rfl

theorem selfEquivalenceConj_rel (θ : EquivariantHomeomorph G W W')
    (hθ : ∀ w, s'.proj (θ w) = s.proj w) {φ ψ : SelfEquivalence s}
    (h : (selfEquivalenceSetoid s).r φ ψ) :
    (selfEquivalenceSetoid s').r (selfEquivalenceConj θ hθ φ) (selfEquivalenceConj θ hθ ψ) := by
  obtain ⟨F⟩ := h
  refine ⟨⟨⟨⟨fun p => θ (F (p.1, θ.symm p.2)), θ.continuous.comp (F.continuous.comp
    (continuous_fst.prodMk (θ.symm.continuous.comp continuous_snd)))⟩, fun w => ?_, fun w => ?_⟩,
    fun t => isSelfEquivalence_equivConjMap hθ (F.prop t)⟩⟩
  · change θ (F (0, θ.symm w)) = θ (φ.1 (θ.symm w))
    rw [F.apply_zero]
  · change θ (F (1, θ.symm w)) = θ (ψ.1 (θ.symm w))
    rw [F.apply_one]

/-- **`π₀Homeo_X^G(W) ≅ π₀Homeo_X^G(W')`, `[φ] ↦ [θ φ θ⁻¹]`**, for an equivalence `θ : W ≅ W'` over
`X`. -/
def selfEquivalenceClassesCongr (θ : EquivariantHomeomorph G W W')
    (hθ : ∀ w, s'.proj (θ w) = s.proj w) :
    SelfEquivalenceClasses s ≃ SelfEquivalenceClasses s' where
  toFun := Quotient.map (selfEquivalenceConj θ hθ) fun _ _ h => selfEquivalenceConj_rel θ hθ h
  invFun := Quotient.map (selfEquivalenceConj θ.symm fun w => by
      rw [← hθ (θ.symm w), θ.apply_symm_apply])
    fun _ _ h => selfEquivalenceConj_rel θ.symm _ h
  left_inv x := by
    induction x using Quotient.inductionOn with
    | h φ =>
    refine congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun w => ?_))
    change θ.symm (θ (φ.1 (θ.symm (θ w)))) = φ.1 w
    rw [θ.symm_apply_apply, θ.symm_apply_apply]
  right_inv x := by
    induction x using Quotient.inductionOn with
    | h φ =>
    refine congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun w => ?_))
    change θ (θ.symm (φ.1 (θ (θ.symm w)))) = φ.1 w
    rw [θ.apply_symm_apply, θ.apply_symm_apply]

end SpaceOver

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
  (e : NormalizerQuotient H × c.regular ≃ₜ P)
  (he : ∀ n n' x, e (n * n', x) = n • e (n', x)) (hep : ∀ n x, pP (e (n, x)) = x)

/-- The constant map `B → N ⧸ S` with value `S`. -/
def constantCosetMap (B : Type*) [TopologicalSpace B] :
    C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK) :=
  ContinuousMap.const B ((1 : NormalizerQuotient H) : NormalizerQuotient H ⧸ _)

include hG hH hK he hep in
/-- **An `S`-reduction with constant `τ`**: for a trivialization `e : N × X₁ ≅ P` there is an
`S`-reduction `f' : Q' → P|B₁` with `e(1, b) ∈ f'(Q')` for all `b ∈ B₁`; its map `B → N ⧸ S` is
constant. -/
theorem exists_isReduction_constant [T2Space P] :
    ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : T2Space Q)
      (_ : MulAction (normalizerInfQuotient hHK) Q) (pQ : Q → B) (f : Q → regularTop c hP),
      IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f ∧
        (∀ q, constantCosetMap hHK B (pQ q) =
          (((e.symm (f q : P)).1⁻¹ : NormalizerQuotient H) :
            NormalizerQuotient H ⧸ normalizerInfQuotient hHK)) ∧
        ∀ b, e (1, c.top b) ∈ range fun q => (f q : P) := by
  obtain ⟨Q, _, _, _, pQ, f, hf, hg⟩ :=
    exists_isReduction_of_map hHK e he hG hH hK hep (constantCosetMap hHK B) (hP := hP)
  refine ⟨Q, inferInstance, inferInstance, inferInstance, pQ, f, hf, hg, fun b => ?_⟩
  obtain ⟨q, rfl⟩ := hf.hasEquivariantCharts.surjective b
  set n := (e.symm (f q : P)).1 with hn
  have hnS : n⁻¹ ∈ normalizerInfQuotient hHK := by
    have h := QuotientGroup.eq.1 (hg q)
    rwa [inv_one, one_mul] at h
  refine ⟨(⟨n⁻¹, hnS⟩ : normalizerInfQuotient hHK) • q, ?_⟩
  change ((f _ : regularTop c hP) : P) = _
  rw [hf.map_smul]
  change n⁻¹ • ((f q : regularTop c hP) : P) = _
  rw [trivialization_eq_smul e he hep (f q : P), ← hn, inv_smul_smul, pP_regularTop (pP := pP),
    hf.proj_apply]

include hτK hG hH hK he hep in
/-- **Corollary V.7.3** (Bredon, *Introduction to Compact Transformation Groups*, p. 263). Let `X`
be contractible, `e : N × X₁ ≅ P` a trivialization, and let the map `g : B → N ⧸ S` of the
`S`-reduction `f : Q → P|B₁` have the class of the constant map in `[B, N ⧸ S]/π₀(N)`. Then there
are an `S`-reduction `f' : Q' → P|B₁` with `e(1, b) ∈ f'(Q')` for all `b ∈ B₁`, an equivalence
`θ : Y(ρ, (Q', f')) ≅ Y(ρ, (Q, f))` over `X` and a bijection
`[X₁, B₁; N, S] ≅ π₀Homeo_X^G(Y(ρ, (Q, f)))` sending the class of `k` to the class of `θ φ_k θ⁻¹`,
`φ_k` the self-equivalence of `Y(ρ, (Q', f'))` given by `e(n, x) ↦ e(n k(x), x)`. -/
theorem exists_pairClasses_equiv_selfEquivalenceClasses_of_contractible [T2Space P] [T2Space X]
    [ContractibleSpace X] (hX : HereditarilyParacompact X)
    {Q : Type u} [TopologicalSpace Q] [T2Space Q] [MulAction (normalizerInfQuotient hHK) Q]
    {pQ : Q → B} {f : Q → regularTop c hP}
    (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
    {g : C(B, NormalizerQuotient H ⧸ normalizerInfQuotient hHK)}
    (hg : ∀ q, g (pQ q) = (((e.symm (f q : P)).1⁻¹ : NormalizerQuotient H) :
      NormalizerQuotient H ⧸ normalizerInfQuotient hHK))
    (htriv : (Quotient.mk _ (Quotient.mk _ g) : RegularMapInvariants hHK B) =
      Quotient.mk _ (Quotient.mk _ (constantCosetMap hHK B))) :
    ∃ (Q' : Type u) (_ : TopologicalSpace Q') (_ : T2Space Q')
      (_ : MulAction (normalizerInfQuotient hHK) Q') (pQ' : Q' → B) (f' : Q' → regularTop c hP)
      (hf' : IsReduction (normalizerInfQuotient hHK) pQ' (regularTopProj c hP) f')
      (hef : ∀ b, e (1, c.top b) ∈ range fun q => (f' q : P))
      (θ : EquivariantHomeomorph G (secondClassSpace hHK c hP hf' hτH)
        (secondClassSpace hHK c hP hf hτH))
      (hθ : ∀ w, (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj (θ w) =
        (secondClassSpaceOver hHK c hP hf' hG hH hK hτK hτH).proj w)
      (F : PairClasses c.regular (NormalizerQuotient H) (range c.top)
          (normalizerInfQuotient hHK : Set (NormalizerQuotient H)) ≃
        SpaceOver.SelfEquivalenceClasses (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH)),
      ∀ k, F (Quotient.mk _ k) = Quotient.mk _ (SpaceOver.selfEquivalenceConj θ hθ
        (secondClassSelfEquiv hHK c hP hf' hτH hG hH hK hτK
          (pairSecondClassAut hHK c hP hf' e he hep hef k))) := by
  obtain ⟨Q', _, _, _, pQ', f', hf', hg', hef⟩ :=
    exists_isReduction_constant hHK c hP hG hH hK e he hep
  obtain ⟨Ψ, hΨ⟩ := secondClassification_contractible hHK c hP hG hH hK hτK hτH hX
  have h : (secondClassSpaceOver hHK c hP hf' hG hH hK hτK hτH).Equivalent
      (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH) :=
    Quotient.exact ((hΨ e he hep hf' _ hg').symm.trans
      ((congrArg Ψ htriv.symm).trans (hΨ e he hep hf g hg)))
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨F, hF⟩ := exists_pairClasses_equiv_selfEquivalenceClasses hHK c hP hf' e he hep hτH hG hH
    hK hτK hX hef
  refine ⟨Q', inferInstance, inferInstance, inferInstance, pQ', f', hf', hef, θ, hθ,
    F.trans (SpaceOver.selfEquivalenceClassesCongr θ hθ), fun k => ?_⟩
  rw [Equiv.trans_apply, hF]
  rfl

end TopComb

module

public import TopComb.TransformationGroups.SelfEquivalenceBasic

/-!
# Self-maps of `Y(ρ, (Q, f))` from their two parts

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.7
(pp. 261–263). The space `Y = Y(ρ, (Q, f))` is the union of the closed parts `E = G/H ×_N P` over
`X₁` and the tube `M_π ×_S Q` over the collar `c(B × [0, 1])`.

* `TopComb.secondClassAutMap_tube`: on the tube, the self-equivalence induced by an automorphism
  `φ` of `P` carrying `f(Q)` into itself is `[m, q] ↦ [m, k q]`.
* `TopComb.secondClassSpace_ext`, `TopComb.continuous_secondClassSpace_of_parts`: maps on `Y`
  (with a parameter) are determined by, and continuous with, their restrictions to the two parts.
* `TopComb.secondClassSelfEquiv_rel_of_rel`: homotopic automorphisms give homotopic
  self-equivalences (the natural map of Theorem V.7.1 on classes).
* `TopComb.exists_secondClassAut_of_homotopy`: a homotopy of equivariant self-maps over `X` that
  are `S`-equivalences on the tube comes from a homotopy of automorphisms of `P` carrying `f(Q)`
  into itself.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval TauCeti TauCeti.MappingCylinder

open scoped TopComb.SecondClassification

namespace TopComb

/-! ### Maps of balanced products with a parameter -/

section Param

variable {L A R R' Z : Type*} [Group L] [MulAction L A] [MulAction L R] [MulAction L R']

/-- The map `([a, r], z) ↦ [a, κ(r, z)]` of an `L`-equivariant family `κ : R × Z → R'`. -/
def balancedParamMap (κ : R × Z → R') (hκ : ∀ (l : L) r z, κ (l • r, z) = l • κ (r, z))
    (w : BalancedProduct L A R × Z) : BalancedProduct L A R' :=
  Quotient.liftOn w.1 (fun ar => BalancedProduct.mk L ar.1 (κ (ar.2, w.2))) fun ar ar' h => by
    obtain ⟨l, hl⟩ := h
    rw [← hl]
    change BalancedProduct.mk L (l • ar'.1) (κ (l • ar'.2, w.2)) =
      BalancedProduct.mk L ar'.1 (κ (ar'.2, w.2))
    rw [hκ, BalancedProduct.mk_smul_left, inv_smul_smul]

theorem balancedParamMap_mk (κ : R × Z → R') (hκ : ∀ (l : L) r z, κ (l • r, z) = l • κ (r, z))
    (a : A) (r : R) (z : Z) :
    balancedParamMap κ hκ (BalancedProduct.mk L a r, z) = BalancedProduct.mk L a (κ (r, z)) :=
  rfl

theorem continuous_balancedParamMap [TopologicalSpace A] [TopologicalSpace R]
    [TopologicalSpace R'] [TopologicalSpace Z] [ContinuousConstSMul L A] [ContinuousConstSMul L R]
    {κ : R × Z → R'} (hκ : ∀ (l : L) r z, κ (l • r, z) = l • κ (r, z)) (hκc : Continuous κ) :
    Continuous (balancedParamMap (A := A) κ hκ) := by
  have hq : IsOpenQuotientMap (Prod.map (Quotient.mk (orbitRel L (A × R))) (id : Z → Z)) :=
    isOpenQuotientMap_balancedProduct_mk.prodMap IsOpenQuotientMap.id
  rw [hq.isQuotientMap.continuous_iff]
  exact continuous_quotient_mk'.comp (continuous_fst.fst.prodMk
    (hκc.comp (continuous_fst.snd.prodMk continuous_snd)))

end Param

section Free

attribute [local instance] balancedProductSMulLeft

/-- **`N(H)/H` acts freely on `G/H`**: `[a, p] = [a, p']` in `G/H ×_N P` only for `p = p'`. -/
theorem eq_of_normalizerQuotient_mk_eq {G : Type*} [Group G] {H : Subgroup G} {P : Type*}
    [MulAction (NormalizerQuotient H) P] {a : G ⧸ H} {p p' : P}
    (h : BalancedProduct.mk (NormalizerQuotient H) a p =
      BalancedProduct.mk (NormalizerQuotient H) a p') : p = p' := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  refine associatedFixedMap_injective (G := G) (H := H) (E := P) ?_
  change BalancedProduct.mk _ ((1 : G) : G ⧸ H) p = BalancedProduct.mk _ ((1 : G) : G ⧸ H) p'
  have h1 : ((g⁻¹ : G) • (g : G ⧸ H)) = ((1 : G) : G ⧸ H) := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel]
  rw [← h1, ← smul_balancedProduct_mk, ← smul_balancedProduct_mk, h]

end Free

/-! ### The two parts of `Y(ρ, (Q, f))` -/

section Second

attribute [local instance] balancedProductSMulLeft

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {τ : X → OrbitType G}
  {P : Type*} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
  {Q : Type*} [TopologicalSpace Q] [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B}
  {f : Q → regularTop c hP}
  (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
  (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)

set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

omit [CompactSpace G] in
/-- The map `[a, f q] ↦ [a, φ (f q)]` of `E(ρ|B₁)` is `[a, q] ↦ [a, k q]` on `G/H ×_S Q`. -/
theorem topPartMap_regularPartAutMap_secondClassTopHomeomorph (φ : SecondClassAut c hP f)
    (a : G ⧸ H) (q : Q) :
    topPartMap (regularPartAutMap φ.1 φ.2.smul)
      (regularSpaceOver_proj_regularPartAutMap c hP _ φ.1 φ.2.smul φ.2.proj)
      (secondClassTopHomeomorph hHK c hP hf hτH (BalancedProduct.mk _ a q)) =
      secondClassTopHomeomorph hHK c hP hf hτH
        (BalancedProduct.mk _ a (secondClassAutQ hHK c hP hf φ q)) := by
  refine Subtype.ext ?_
  rw [coe_topPartMap, coe_secondClassTopHomeomorph_mk, coe_secondClassTopHomeomorph_mk,
    regularPartAutMap_mk, apply_secondClassAutQ]

/-- The tube at the top level `M_π ⊇ G/H × {0}` is `E(ρ|B₁)`: `[[0, a], q] = [a, f q]`. -/
theorem coe_secondClassTubeHomeomorph_mkCyl_zero (a : G ⧸ H) (q : Q) :
    (secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK
      (BalancedProduct.mk _ (mkCyl _ (0, a)) q) : secondClassSpace hHK c hP hf hτH) =
      CylinderAttach.inlMap _ _ (BalancedProduct.mk _ a (f q : P)) := by
  rw [coe_secondClassTubeHomeomorph_mkCyl, CylinderAttach.cylMap_mkCyl_zero]
  rfl

/-- **The induced self-equivalence on the tube** is `[m, q] ↦ [m, k q]` for the
`S`-automorphism `k` of `Q` with `f ∘ k = φ ∘ f`. -/
theorem secondClassAutMap_tube (φ : SecondClassAut c hP f) (m : Mπ) (q : Q) :
    secondClassAutMap hHK c hP hf hτH φ
      (secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK (BalancedProduct.mk _ m q)) =
      secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK
        (BalancedProduct.mk _ m (secondClassAutQ hHK c hP hf φ q)) := by
  induction m using ind with
  | cyl p =>
    obtain ⟨t, a⟩ := p
    rw [coe_secondClassTubeHomeomorph_mkCyl, coe_secondClassTubeHomeomorph_mkCyl,
      secondClassAutMap, glueMap_cylMap, MappingCylinder.map_mkCyl]
    erw [topPartMap_regularPartAutMap_secondClassTopHomeomorph]
  | base y =>
    rw [coe_secondClassTubeHomeomorph_mkBase, coe_secondClassTubeHomeomorph_mkBase,
      secondClassAutMap, glueMap_cylMap, MappingCylinder.map_mkBase]
    rfl

/-- Every point of `Y` lies over `X₁` (in `E`) or over the collar (in the tube). -/
theorem mem_range_inlMap_or_mem_tube (w : secondClassSpace hHK c hP hf hτH) :
    w ∈ range (CylinderAttach.inlMap (topIncl c _)
      (secondClassPsi hHK c hP hf hτH).toContinuousMap) ∨
    (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj w ∈ range c.onI := by
  rcases (c.regular_union_range ▸ mem_univ _ :
    (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj w ∈ c.regular ∪ range c.onI) with
    h | h
  · exact Or.inl ((mem_range_inlMap_iff (secondClassPsi_proj hHK c hP hf hG hH hK hτK hτH) w).2 h)
  · exact Or.inr h

/-- **Maps on `Y` agree when they agree on `E` and on the tube.** -/
theorem secondClassSpace_ext {Z : Type*} {F F' : secondClassSpace hHK c hP hf hτH → Z}
    (h₁ : ∀ a p, F (CylinderAttach.inlMap _ _ (BalancedProduct.mk _ a p)) =
      F' (CylinderAttach.inlMap _ _ (BalancedProduct.mk _ a p)))
    (h₂ : ∀ m q, F (secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK
      (BalancedProduct.mk _ m q)) = F' (secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK
      (BalancedProduct.mk _ m q))) (w : secondClassSpace hHK c hP hf hτH) : F w = F' w := by
  rcases mem_range_inlMap_or_mem_tube hHK c hP hf hτH hG hH hK hτK w with ⟨e, rfl⟩ | h
  · induction e using Quotient.inductionOn with
    | h e => exact h₁ e.1 e.2
  · obtain ⟨z, hz⟩ := (secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK).surjective ⟨w, h⟩
    have hw : w = secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK z := by rw [hz]
    rw [hw]
    induction z using Quotient.inductionOn with
    | h z => exact h₂ z.1 z.2

/-- **Continuity from the two parts**: a map on `Y × Z`, `Z` locally compact, is continuous when
its restrictions to `E × Z` and to `(M_π ×_S Q) × Z` are. -/
theorem continuous_secondClassSpace_of_parts {Z W : Type*} [TopologicalSpace Z]
    [LocallyCompactSpace Z] [TopologicalSpace W] {F : secondClassSpace hHK c hP hf hτH × Z → W}
    (h₁ : Continuous fun p : BalancedProduct (NormalizerQuotient H) (G ⧸ H) P × Z =>
      F (CylinderAttach.inlMap _ _ p.1, p.2))
    (h₂ : Continuous fun p : BalancedProduct (normalizerInfQuotient hHK) Mπ Q × Z =>
      F (secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK p.1, p.2)) : Continuous F := by
  refine (CylinderAttach.isQuotientMap_toAttach (i := topIncl c _)
    (ψ := (secondClassPsi hHK c hP hf hτH).toContinuousMap)).continuous_lift_prod_left ?_
  have : Continuous fun p : (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P × Z) ⊕
      (MappingCylinder (secondClassPsi hHK c hP hf hτH).toContinuousMap × Z) =>
      Sum.elim (fun p => F (CylinderAttach.inlMap _ _ p.1, p.2))
        (fun p => F (CylinderAttach.cylMap _ _ p.1, p.2)) p := by
    refine continuous_sum_dom.2 ⟨h₁, ?_⟩
    let j := (secondClassCylHomeomorph hHK c hP hf hτH hG hH hK hτK).trans
      (secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK).symm
    have hj : ∀ m, CylinderAttach.cylMap _ _ m =
        (secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK (j m) :
          secondClassSpace hHK c hP hf hτH) := fun m => by
      simp only [j, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
      rfl
    exact (h₂.comp ((j.continuous.comp continuous_fst).prodMk continuous_snd)).congr fun p =>
      congrArg (fun w => F (w, p.2)) (hj p.1).symm
  have hd := (Homeomorph.sumProdDistrib (X := BalancedProduct (NormalizerQuotient H) (G ⧸ H) P)
    (Y := MappingCylinder (secondClassPsi hHK c hP hf hτH).toContinuousMap) (Z := Z)).continuous
  refine (this.comp hd).congr fun p => ?_
  obtain ⟨x, z⟩ := p
  cases x with
  | inl e => rfl
  | inr m => rfl

omit [CompactSpace G] in
/-- **The natural map is injective on automorphisms**: the self-equivalence `[a, p] ↦ [a, φ p]`
determines `φ`. -/
theorem secondClassAutMap_injective {φ φ' : SecondClassAut c hP f}
    (h : ∀ w, secondClassAutMap hHK c hP hf hτH φ w = secondClassAutMap hHK c hP hf hτH φ' w) :
    φ = φ' := by
  refine Subtype.ext (ContinuousMap.ext fun p => ?_)
  have := h (CylinderAttach.inlMap _ _ (BalancedProduct.mk _ ((1 : G) : G ⧸ H) p))
  rw [secondClassAutMap_inlMap, secondClassAutMap_inlMap] at this
  exact eq_of_normalizerQuotient_mk_eq (CylinderAttach.injective_inlMap this)

omit [CompactSpace G] in
/-- **`k` depends continuously on `φ`**: for a family `φ_z` of automorphisms, continuous in
`(p, z)`, the induced `S`-automorphisms `k_z` of `Q` are continuous in `(q, z)`. -/
theorem continuous_secondClassAutQ_param {Z : Type*} [TopologicalSpace Z]
    (φ : Z → SecondClassAut c hP f) (hφ : Continuous fun p : P × Z => (φ p.2).1 p.1) :
    Continuous fun p : Q × Z => secondClassAutQ hHK c hP hf (φ p.2) p.1 := by
  have := hf.hasEquivariantCharts.continuousSMul
  have hc := continuous_coe_reduction hHK c hP hf
  have h1 : Continuous fun p : Q × Z => translationFunction (⟨((f p.1 : P), (φ p.2).1 (f p.1)),
      mem_translationDomain_reductionAut hP (fun q => (f q : P)) (φ p.2).2.proj p.1⟩ :
        translationDomain (NormalizerQuotient H) P) :=
    hP.continuous_translationFunction.comp (((hc.comp continuous_fst).prodMk
      (hφ.comp ((hc.comp continuous_fst).prodMk continuous_snd))).subtype_mk _)
  have h2 : Continuous fun p : Q × Z => (⟨_, reductionAutElt_mem hP hf.hasEquivariantCharts
      (pP_reduction hHK c hP hf) (coe_reduction_smul hHK c hP hf) c.isEmbedding_top.injective
      (φ p.2).2.proj (φ p.2).2.2 p.1⟩ : normalizerInfQuotient hHK) := h1.subtype_mk _
  exact h2.smul continuous_fst

omit [CompactSpace G] in
/-- `[a, p] ↦ p` over `X₁`: the projection of `G/H ×_N P` is that of `P`. -/
theorem balancedProj_eq_regularSpaceOver_proj
    (z : BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) :
    balancedProj (NormalizerQuotient H) (G ⧸ H) pP z =
      (regularSpaceOver c hP (orbitType_regular_of_forall_ne c hτH)).proj z := by
  induction z using Quotient.inductionOn with
  | h z =>
    change balancedProj _ (G ⧸ H) pP (BalancedProduct.mk _ z.1 z.2) =
      (regularSpaceOver c hP _).proj (BalancedProduct.mk _ z.1 z.2)
    rw [hP.proj_balancedProj_mk, regularSpaceOver_proj]

variable [T2Space P] [T2Space Q]

/-- **Homotopic automorphisms give homotopic self-equivalences**: the natural map of Theorem V.7.1
is defined on classes. -/
theorem secondClassSelfEquiv_rel_of_rel {φ₀ φ₁ : SecondClassAut c hP f}
    (h : (reductionAutSetoid pP fun q => (f q : P)).r φ₀ φ₁) :
    (SpaceOver.selfEquivalenceSetoid (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH)).r
      (secondClassSelfEquiv hHK c hP hf hτH hG hH hK hτK φ₀)
      (secondClassSelfEquiv hHK c hP hf hτH hG hH hK hτK φ₁) := by
  obtain ⟨F⟩ := h
  let φ : I → SecondClassAut c hP f := fun t => ⟨F.toHomotopy.curry t, F.prop t⟩
  have hφc : Continuous fun p : P × I => (φ p.2).1 p.1 :=
    F.continuous.comp (continuous_snd.prodMk continuous_fst)
  have hφ0 : φ 0 = φ₀ := Subtype.ext (ContinuousMap.ext fun p => F.apply_zero p)
  have hφ1 : φ 1 = φ₁ := Subtype.ext (ContinuousMap.ext fun p => F.apply_one p)
  have := hP.continuousSMul
  have := hf.hasEquivariantCharts.continuousSMul
  have := continuousSMul_normalizerInfQuotient_cylinder hHK hH hK hG
  let Ff : secondClassSpace hHK c hP hf hτH × I → secondClassSpace hHK c hP hf hτH :=
    fun p => secondClassAutMap hHK c hP hf hτH (φ p.2) p.1
  have hFc : Continuous Ff := by
    refine continuous_secondClassSpace_of_parts hHK c hP hf hτH hG hH hK hτK ?_ ?_
    · have hκ : ∀ (n : NormalizerQuotient H) (p : P) (t : I),
          (φ t).1 (n • p) = n • (φ t).1 p := fun n p t => (φ t).2.smul n p
      refine ((CylinderAttach.inlMap _ _).continuous.comp
        (continuous_balancedParamMap (A := G ⧸ H) hκ hφc)).congr fun p => ?_
      obtain ⟨z, t⟩ := p
      induction z using Quotient.inductionOn with
      | h z => rfl
    · have hκ : ∀ (s : normalizerInfQuotient hHK) (q : Q) (t : I),
          secondClassAutQ hHK c hP hf (φ t) (s • q) = s • secondClassAutQ hHK c hP hf (φ t) q :=
        fun s q t => secondClassAutQ_smul hHK c hP hf (φ t) s q
      refine (continuous_subtype_val.comp
        ((secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK).continuous.comp
        (continuous_balancedParamMap (A := Mπ) hκ
          (continuous_secondClassAutQ_param hHK c hP hf φ hφc)))).congr fun p => ?_
      obtain ⟨z, t⟩ := p
      induction z using Quotient.inductionOn with
      | h z =>
        exact (secondClassAutMap_tube hHK c hP hf hτH hG hH hK hτK (φ t) z.1 z.2).symm
  refine ⟨⟨⟨⟨fun p => Ff (p.2, p.1), hFc.comp (continuous_snd.prodMk continuous_fst)⟩,
    fun w => ?_, fun w => ?_⟩, fun t => ?_⟩⟩
  · change secondClassAutMap hHK c hP hf hτH (φ 0) w = _
    rw [hφ0]
    rfl
  · change secondClassAutMap hHK c hP hf hτH (φ 1) w = _
    rw [hφ1]
    rfl
  · exact (secondClassSelfEquiv hHK c hP hf hτH hG hH hK hτK (φ t)).2

omit [T2Space P] [T2Space Q] in
/-- **The `E`-part of an equivariant homotopy over `X`**: `F_t[a, p] = [a, α_t p]` for a unique
`N`-equivariant homotopy `α_t` of `P` over `X₁` (Theorem V.3.2 with a parameter). -/
theorem exists_regularPart_homotopy
    (F : C(secondClassSpace hHK c hP hf hτH × I, secondClassSpace hHK c hP hf hτH))
    (hFG : ∀ (g : G) w t, F (g • w, t) = g • F (w, t))
    (hFp : ∀ w t, (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj (F (w, t)) =
      (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj w) :
    ∃ α : C(P × I, P), (∀ (n : NormalizerQuotient H) p t, α (n • p, t) = n • α (p, t)) ∧
      (∀ p t, pP (α (p, t)) = pP p) ∧
      ∀ a p t, F (CylinderAttach.inlMap _ _ (BalancedProduct.mk _ a p), t) =
        CylinderAttach.inlMap _ _ (BalancedProduct.mk _ a (α (p, t))) := by
  let N := NormalizerQuotient H
  let ι := CylinderAttach.inlMap (topIncl c (regularSpaceOver c hP
    (orbitType_regular_of_forall_ne c hτH))) (secondClassPsi hHK c hP hf hτH).toContinuousMap
  have hemb := (CylinderAttach.isClosedEmbedding_inlMap (i := topIncl c (regularSpaceOver c hP
    (orbitType_regular_of_forall_ne c hτH)))
    (ψ := (secondClassPsi hHK c hP hf hτH).toContinuousMap)).isEmbedding
  have hmem : ∀ (e : BalancedProduct N (G ⧸ H) P) (t : I), F (ι e, t) ∈ range ι := fun e t => by
    rw [mem_range_inlMap_iff (secondClassPsi_proj hHK c hP hf hG hH hK hτK hτH)]
    exact (show (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj (F (ι e, t)) ∈ c.regular
      by rw [hFp]; exact ((regularSpaceOver c hP _).proj e).2)
  let Fe : C(BalancedProduct N (G ⧸ H) P × I, BalancedProduct N (G ⧸ H) P) :=
    ⟨fun p => hemb.toHomeomorph.symm ⟨F (ι p.1, p.2), hmem p.1 p.2⟩,
      hemb.toHomeomorph.symm.continuous.comp ((F.continuous.comp
        ((ι.continuous.comp continuous_fst).prodMk continuous_snd)).subtype_mk _)⟩
  have hFe : ∀ p, ι (Fe p) = F (ι p.1, p.2) := fun p =>
    congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨F (ι p.1, p.2), hmem p.1 p.2⟩)
  have hTop : IsHomeomorph (Subgroup.topEquiv (G := N)) :=
    ⟨continuous_subtype_val, (show IsOpen ((⊤ : Subgroup N) : Set N) by
      rw [Subgroup.coe_top]; exact isOpen_univ).isOpenMap_subtype_val,
      Subgroup.topEquiv.bijective⟩
  have hP' : HasEquivariantCharts (⊤ : Subgroup N) pP :=
    hP.transport Subgroup.topEquiv hTop fun _ _ => rfl
  let tr := balancedProductTransport (A := G ⧸ H) (X := P) (Subgroup.topEquiv (G := N))
    (fun _ _ => rfl) fun _ _ => rfl
  let Fe' : C(BalancedProduct (⊤ : Subgroup N) (G ⧸ H) P × I, BalancedProduct N (G ⧸ H) P) :=
    Fe.comp ((ContinuousMap.mk tr tr.continuous).prodMap (ContinuousMap.id I))
  have hFe'p : ∀ z t, balancedProj N (G ⧸ H) pP (Fe' (z, t)) =
      balancedProj (⊤ : Subgroup N) (G ⧸ H) pP z := fun z t => by
    induction z using Quotient.inductionOn with
    | h z =>
      change balancedProj N (G ⧸ H) pP (Fe (BalancedProduct.mk _ z.1 z.2, t)) =
        balancedProj (⊤ : Subgroup N) (G ⧸ H) pP (BalancedProduct.mk _ z.1 z.2)
      rw [hP'.proj_balancedProj_mk, balancedProj_eq_regularSpaceOver_proj c hP hτH]
      apply Subtype.ext
      have h1 := hFp (ι (BalancedProduct.mk _ z.1 z.2)) t
      rw [← hFe (BalancedProduct.mk _ z.1 z.2, t)] at h1
      change ((regularSpaceOver c hP _).proj (Fe _) : X) =
        ((regularSpaceOver c hP _).proj (BalancedProduct.mk _ z.1 z.2) : X) at h1
      rw [h1, regularSpaceOver_proj]
  have hFe'G : ∀ (g : G) z t, Fe' (g • z, t) = g • Fe' (z, t) := fun g z t => by
    apply CylinderAttach.injective_inlMap (i := topIncl c (regularSpaceOver c hP
      (orbitType_regular_of_forall_ne c hτH)))
      (ψ := (secondClassPsi hHK c hP hf hτH).toContinuousMap)
    change ι (Fe (tr (g • z), t)) = ι (g • Fe (tr z, t))
    have htr : tr (g • z) = g • tr z := by
      induction z using Quotient.inductionOn with | h z => rfl
    rw [← CylinderAttach.smul_inlMap, hFe, hFe, htr]
    dsimp only
    rw [← CylinderAttach.smul_inlMap]
    exact hFG g _ t
  obtain ⟨α, ⟨hαs, hαp, hαF⟩, -⟩ :=
    exists_unique_reductionHomotopy hH hP' hP Fe' hFe'p hFe'G
  refine ⟨α, fun n p t => hαs ⟨n, Subgroup.mem_top n⟩ p t, hαp, fun a p t => ?_⟩
  rw [← hαF]
  exact (hFe (BalancedProduct.mk _ a p, t)).symm

omit [T2Space P] [T2Space Q] in
/-- **Homotopies of `S`-equivalences come from automorphisms** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem V.7.1, p. 262). Let `F_t` be an equivariant homotopy of
self-maps of `Y(ρ, (Q, f))` over `X` which on the tube are `S`-equivalences,
`F_t[m, q] = [m, q']`. Then `F_t` is induced by a homotopy `φ_t` of automorphisms of `P` carrying
`f(Q)` into itself. -/
theorem exists_secondClassAut_of_homotopy
    (F : C(secondClassSpace hHK c hP hf hτH × I, secondClassSpace hHK c hP hf hτH))
    (hFG : ∀ (g : G) w t, F (g • w, t) = g • F (w, t))
    (hFp : ∀ w t, (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj (F (w, t)) =
      (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH).proj w)
    (hFS : ∀ t q, ∃ q', ∀ m : Mπ,
      F (secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK (BalancedProduct.mk _ m q), t) =
        secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK (BalancedProduct.mk _ m q')) :
    ∃ φ₀ φ₁ : SecondClassAut c hP f,
      (∀ w, secondClassAutMap hHK c hP hf hτH φ₀ w = F (w, 0)) ∧
      (∀ w, secondClassAutMap hHK c hP hf hτH φ₁ w = F (w, 1)) ∧
      (reductionAutSetoid pP fun q => (f q : P)).r φ₀ φ₁ := by
  obtain ⟨α, hαs, hαp, hαF⟩ := exists_regularPart_homotopy hHK c hP hf hτH hG hH hK hτK F hFG hFp
  have := hP.continuousSMul
  have hinj : Injective fun q => (f q : P) :=
    injective_of_reduction hP hf.hasEquivariantCharts (pP_reduction hHK c hP hf)
      (coe_reduction_smul hHK c hP hf) c.isEmbedding_top.injective
  let αt : I → C(P, P) := fun t => α.comp ((ContinuousMap.id P).prodMk (ContinuousMap.const P t))
  have hαf : ∀ t q, ∃ q', αt t (f q : P) = (f q' : P) := fun t q => by
    obtain ⟨q', hq'⟩ := hFS t q
    have h := hq' (mkCyl _ (0, ((1 : G) : G ⧸ H)))
    rw [coe_secondClassTubeHomeomorph_mkCyl_zero, coe_secondClassTubeHomeomorph_mkCyl_zero,
      hαF] at h
    exact ⟨q', eq_of_normalizerQuotient_mk_eq (CylinderAttach.injective_inlMap h)⟩
  have hαaut : ∀ t, IsReductionAut (T := NormalizerQuotient H) pP (fun q => (f q : P)) (αt t) :=
    fun t => by
      have hh := isHomeomorph_of_continuous_translationFunction
        ⟨hP.orbitHomeomorph, hP.orbitHomeomorph_mk⟩ ⟨hP.orbitHomeomorph, hP.orbitHomeomorph_mk⟩
        (fun _ _ => hP.eq_one_of_smul_eq) ⟨αt t, fun n p => hαs n p t⟩ (fun p => hαp p t)
        hP.continuous_translationFunction
      exact ⟨⟨⟨hh.homeomorph, fun n p => hαs n p t, fun p => hαp p t⟩, rfl⟩, hαf t⟩
  let φ : I → SecondClassAut c hP f := fun t => ⟨αt t, hαaut t⟩
  have hφ : ∀ t w, secondClassAutMap hHK c hP hf hτH (φ t) w = F (w, t) := fun t =>
    secondClassSpace_ext hHK c hP hf hτH hG hH hK hτK (fun a p => (hαF a p t).symm) fun m q => by
      obtain ⟨q', hq'⟩ := hFS t q
      rw [secondClassAutMap_tube, hq' m]
      have h1 := hq' (mkCyl _ (0, ((1 : G) : G ⧸ H)))
      rw [coe_secondClassTubeHomeomorph_mkCyl_zero, coe_secondClassTubeHomeomorph_mkCyl_zero,
        hαF] at h1
      have h2 : (f (secondClassAutQ hHK c hP hf (φ t) q) : P) = (f q' : P) := by
        rw [apply_secondClassAutQ]
        exact eq_of_normalizerQuotient_mk_eq (CylinderAttach.injective_inlMap h1)
      rw [hinj h2]
  refine ⟨φ 0, φ 1, hφ 0, hφ 1, ⟨⟨⟨⟨fun p => α (p.2, p.1),
    α.continuous.comp (continuous_snd.prodMk continuous_fst)⟩, fun p => rfl, fun p => rfl⟩,
    fun t => hαaut t⟩⟩⟩

end Second

end TopComb

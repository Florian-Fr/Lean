module

public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
public import TopComb.Cohomology.BorelBasics
public import TopComb.Cohomology.BorelVectorBundle
public import TopComb.TransformationGroups.TwistedProduct

/-!
# Induction in Borel cohomology

Let `K` be a subgroup of a discrete group `G` and `X` a `K`-space. The induced `G`-space is
`G ×_K X` (`TopComb.TwistedProduct K X`). This file proves that the map

`EK ×_K X → EG ×_G (G ×_K X)`, `[e, x] ↦ [e, [1, x]]` (`TopComb.borelInductionMap`),

induces isomorphisms `H*_G(G ×_K X; k) ≅ H*_K(X; k)` for every field `k`
(`TopComb.bijective_borelInduction`), and that the isomorphism is a module map over the
restriction `H*(BG) → H*(BK)` (`TopComb.borelInduction_borelCupAction`). This is T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987), III.(1.9), p. 179, for discrete groups.

The book composes the canonical homeomorphism `EG ×_G (G ×_K X) ≅ EG ×_K X`
(`TopComb.borelInductionHomeomorph`) with the identification of `EG`, with the action restricted
to `K`, as a model of `EK`. Here that identification is proved by a zig-zag through
`W = EG ×_K (EK × X)`:

* the projection `W → EK ×_K X`, `[e, (e', x)] ↦ [e', x]`, is a weak homotopy equivalence: it is
  the projection of a balanced product with the contractible space `EG` over the quotient
  covering `EK × X → EK ×_K X` (`TopComb.isWeakHomotopyEquivalence_quotientProj`, the
  Cartan–Borel argument of PaperLib for an arbitrary contractible free space);
* the projection `W → EG ×_K X`, `[e, (e', x)] ↦ [e, x]`, is one by the same argument after
  exchanging the two free factors (`TopComb.balancedProductSwap`);
* `[e', x] ↦ [ι e', (e', x)]`, `ι : EK → EG` Milnor's map of `K → G`, is a section of the first
  projection and lifts `[e', x] ↦ [ι e', x]` through the second.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Topology TauCeti AlgebraicTopology
open scoped ContinuousMap

namespace TopComb

/-! ### Cartan–Borel for a contractible free space -/

section CartanBorel

variable {K E X B : Type} [Group K] [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace B]
  [MulAction K E] [ContinuousConstSMul K E] [ContractibleSpace E] [MulAction K X] {q : X → B}

/-- **Cartan–Borel for a contractible space.** If `E` is a contractible `K`-space and
`q : X → B` the quotient covering map of a free action, then the projection
`E ×_K X → B`, `[e, x] ↦ q x`, is a weak homotopy equivalence (it is a Serre fibration with
fibre `E`). PaperLib's `isWeakHomotopyEquivalence_borelQuotientProj` is the case `E = EK`. -/
theorem isWeakHomotopyEquivalence_quotientProj (hq : IsQuotientCoveringMap q K) :
    (BalancedProduct.quotientProj E hq).IsWeakHomotopyEquivalence := by
  set pMor : TopCat.of (BalancedProduct K E X) ⟶ TopCat.of B :=
    TopCat.ofHom (BalancedProduct.quotientProj E hq)
  have sq : CommSq pMor pMor (𝟙 (TopCat.of B)) (𝟙 (TopCat.of B)) := ⟨by simp⟩
  refine TauCeti.TopCat.isWeakHomotopyEquivalence_of_commSq
    (BalancedProduct.mem_serreFibrations_quotientProj hq)
    (MorphismProperty.id_mem TauCeti.TopCat.serreFibrations (.of B)) sq .id fun b ↦ ?_
  set F := TopCat.Hom.fiber pMor b
  set F' := TopCat.Hom.fiber (𝟙 (.of B)) ((𝟙 (TopCat.of B) : TopCat.of B ⟶ TopCat.of B) b)
  have : ContractibleSpace (BalancedProduct.quotientProj E hq ⁻¹' {b}) := by
    obtain ⟨x₀, rfl⟩ := hq.surjective b
    exact (BalancedProduct.quotientFiberHomeomorph E hq x₀).symm.contractibleSpace
  obtain ⟨z₀, hz₀⟩ := id_nullhomotopic F
  have : Subsingleton F' := ⟨fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ Subtype.ext (hy₁.trans hy₂.symm)⟩
  exact (⟨(sq.fiberMap b).hom, .const F' z₀,
    (ContinuousMap.ext fun _ ↦ rfl : (ContinuousMap.const F' z₀).comp (sq.fiberMap b).hom =
      .const F z₀) ▸ hz₀.symm,
    (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _ :
      ((sq.fiberMap b).hom).comp (.const F' z₀) = .id F') ▸ .refl _⟩ : F ≃ₕ F')
    |>.isWeakHomotopyEquivalence

end CartanBorel

/-! ### Exchanging the free factors of a balanced product -/

section Swap

variable {K A B X : Type} [Group K] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  [MulAction K A] [MulAction K B] [MulAction K X]

/-- The homeomorphism `A ×_K (B × X) ≅ B ×_K (A × X)`, `[a, (b, x)] ↦ [b, (a, x)]`. -/
def balancedProductSwap : BalancedProduct K A (B × X) ≃ₜ BalancedProduct K B (A × X) where
  toFun := Quotient.map' (fun p => (p.2.1, (p.1, p.2.2))) fun _ _ ⟨k, hk⟩ => ⟨k, by rw [← hk]; rfl⟩
  invFun := Quotient.map' (fun p => (p.2.1, (p.1, p.2.2))) fun _ _ ⟨k, hk⟩ => ⟨k, by rw [← hk]; rfl⟩
  left_inv z := Quotient.inductionOn' z fun _ => rfl
  right_inv z := Quotient.inductionOn' z fun _ => rfl
  continuous_toFun := Continuous.quotient_map' (by fun_prop) _
  continuous_invFun := Continuous.quotient_map' (by fun_prop) _

@[simp]
theorem balancedProductSwap_mk (a : A) (b : B) (x : X) :
    balancedProductSwap (BalancedProduct.mk K a (b, x)) = BalancedProduct.mk K b (a, x) :=
  rfl

end Swap

/-! ### Singular cohomology of homeomorphisms and weak equivalences, field coefficients -/

section FieldCohomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (k : Type) [Field k]

/-- A weak homotopy equivalence induces bijections in singular cohomology with coefficients in a
field. -/
theorem bijective_singularCohomologyMap_of_isWeakHomotopyEquivalence {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) (n : ℕ) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom f) n) := by
  have h := (hf.singularCohomologyFieldEquiv k n).bijective
  have he : ⇑(hf.singularCohomologyFieldEquiv k n) = ⇑(TopCat.singularCohomologyMap
      (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) (TopCat.ofHom f) n) :=
    funext fun α => hf.singularCohomologyFieldEquiv_apply k n α
  rwa [he] at h

/-- A homeomorphism induces bijections in singular cohomology. -/
theorem bijective_singularCohomologyMap_homeomorph (h : X ≃ₜ Y) (n : ℕ) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom (h : C(X, Y))) n) := by
  have h₁ : TopCat.ofHom (h : C(X, Y)) ≫ TopCat.ofHom (h.symm : C(Y, X)) = 𝟙 _ := by
    ext x; simp
  have h₂ : TopCat.ofHom (h.symm : C(Y, X)) ≫ TopCat.ofHom (h : C(X, Y)) = 𝟙 _ := by
    ext x; simp
  have e₁ := congrArg (fun f => TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) f n) h₁
  have e₂ := congrArg (fun f => TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) f n) h₂
  simp only [TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_id] at e₁ e₂
  refine ⟨fun a b hab => ?_, fun a => ⟨TopCat.singularCohomologyMap (TopCat.ofHom
    (h.symm : C(Y, X))) n a, ?_⟩⟩
  · have := congrArg (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom (h.symm : C(Y, X))) n) hab
    rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, e₂,
      CategoryTheory.id_apply, CategoryTheory.id_apply] at this
  · rw [← ConcreteCategory.comp_apply, e₁, CategoryTheory.id_apply]

/-- Bijectivity in singular cohomology is preserved under composition. -/
theorem bijective_singularCohomologyMap_comp {Z : Type} [TopologicalSpace Z] {f : C(X, Y)}
    {g : C(Y, Z)} {n : ℕ}
    (hf : Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom f) n))
    (hg : Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom g) n)) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom (g.comp f)) n) := by
  have : ⇑(TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom (g.comp f)) n) =
      ⇑(TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) (TopCat.ofHom f) n) ∘
      ⇑(TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) (TopCat.ofHom g) n) := by
    funext a
    rw [TopCat.ofHom_comp, TopCat.singularCohomologyMap_comp]
    rfl
  rw [this]
  exact hf.comp hg

end FieldCohomology

/-! ### `EG` as a model of `EK` -/

section Model

variable {G : Type} [Group G] (K : Subgroup G)

/-- A subgroup `K` acts on `EG` by homeomorphisms. -/
instance instContinuousConstSMulSubgroupUniversalGSpace :
    ContinuousConstSMul K (universalGSpace G) :=
  ⟨fun k => continuous_const_smul (k : G)⟩

/-- The restriction to a subgroup `K` of the free action of `G` on `EG` has quotient covering
map `EG → EG/K`. -/
theorem isQuotientCoveringMap_subgroup_universalGSpace :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel K (universalGSpace G))) K := by
  have h := isQuotientCoveringMap_classifyingSpaceProj G
  refine isQuotientCoveringMap_quotientMk_of_smul_disjoint fun e => ?_
  obtain ⟨U, hU, hd⟩ := h.disjoint e
  exact ⟨U, hU, fun k hk => Subtype.ext (hd k hk)⟩

variable (X : Type) [TopologicalSpace X] [MulAction K X] [ContinuousConstSMul K X]

/-- The map `EK ×_K X → EG ×_K X`, `[e, x] ↦ [ι e, x]`, along Milnor's map `ι : EK → EG` of the
inclusion `K → G`. -/
def borelSubgroupModelMap : C(borelSpace K X, BalancedProduct K (universalGSpace G) X) :=
  ⟨Quotient.map' (fun p => (K.subtype.universalGSpaceMap p.1, p.2)) fun _ _ ⟨k, hk⟩ =>
    ⟨k, by rw [← hk]; exact Prod.ext (K.subtype.universalGSpaceMap_smul k _).symm rfl⟩,
    Continuous.quotient_map' ((K.subtype.universalGSpaceMap.continuous.comp continuous_fst).prodMk
      continuous_snd) _⟩

/-- The section `EK ×_K X → EG ×_K (EK × X)`, `[e, x] ↦ [ι e, (e, x)]`. -/
def borelSubgroupSection :
    C(borelSpace K X, BalancedProduct K (universalGSpace G) (universalGSpace K × X)) :=
  ⟨Quotient.map' (fun p => (K.subtype.universalGSpaceMap p.1, p)) fun _ _ ⟨k, hk⟩ =>
    ⟨k, by rw [← hk]; exact Prod.ext (K.subtype.universalGSpaceMap_smul k _).symm rfl⟩,
    Continuous.quotient_map' ((K.subtype.universalGSpaceMap.continuous.comp continuous_fst).prodMk
      continuous_id) _⟩

/-- The projection `EG ×_K (EK × X) → EK ×_K X`, `[e, (e', x)] ↦ [e', x]`. -/
abbrev borelSubgroupProjRight :
    C(BalancedProduct K (universalGSpace G) (universalGSpace K × X), borelSpace K X) :=
  BalancedProduct.quotientProj (universalGSpace G) (isQuotientCoveringMap_borelMk K X)

/-- The projection `EK ×_K (EG × X) → EG ×_K X`, `[e', (e, x)] ↦ [e, x]`. -/
abbrev borelSubgroupProjLeft :
    C(BalancedProduct K (universalGSpace K) (universalGSpace G × X),
      BalancedProduct K (universalGSpace G) X) :=
  BalancedProduct.quotientProj (universalGSpace K)
    (BalancedProduct.isQuotientCoveringMap_mk X (isQuotientCoveringMap_subgroup_universalGSpace K))

theorem borelSubgroupProjRight_comp_section :
    (borelSubgroupProjRight K X).comp (borelSubgroupSection K X) = ContinuousMap.id _ := by
  ext z
  obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
  rfl

theorem borelSubgroupProjLeft_comp_swap_comp_section :
    ((borelSubgroupProjLeft K X).comp ((balancedProductSwap (K := K) (A := universalGSpace G)
      (B := universalGSpace K) (X := X)) : C(_, _))).comp
      (borelSubgroupSection K X) = borelSubgroupModelMap K X := by
  ext z
  obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
  rfl

/-- **`EG` is a model of `EK`**: for a field `k`, the map `EK ×_K X → EG ×_K X`,
`[e, x] ↦ [ι e, x]`, induces bijections in singular cohomology. -/
theorem bijective_borelSubgroupModelMap (k : Type) [Field k] (n : ℕ) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom (borelSubgroupModelMap K X)) n) := by
  have hR := bijective_singularCohomologyMap_of_isWeakHomotopyEquivalence k
    (isWeakHomotopyEquivalence_quotientProj (E := universalGSpace G)
      (isQuotientCoveringMap_borelMk K X)) n
  have hL := bijective_singularCohomologyMap_of_isWeakHomotopyEquivalence k
    (isWeakHomotopyEquivalence_quotientProj (E := universalGSpace K)
      (BalancedProduct.isQuotientCoveringMap_mk X
        (isQuotientCoveringMap_subgroup_universalGSpace K))) n
  have hW := bijective_singularCohomologyMap_homeomorph k
    (balancedProductSwap (K := K) (A := universalGSpace G) (B := universalGSpace K) (X := X)) n
  set mS := TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) (TopCat.ofHom (borelSubgroupSection K X)) n
  set mR := TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) (TopCat.ofHom (borelSubgroupProjRight K X)) n
  have hSR : ∀ a, mS (mR a) = a := by
    intro a
    have := congrArg (fun f => TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom f) n a) (borelSubgroupProjRight_comp_section K X)
    simp only [TopCat.ofHom_comp, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
      at this
    rw [this]
    exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ n) a
  have hS : Function.Bijective mS := by
    refine ⟨fun a b hab => ?_, fun a => ⟨mR a, hSR a⟩⟩
    obtain ⟨a', rfl⟩ := hR.2 a
    obtain ⟨b', rfl⟩ := hR.2 b
    rw [hSR, hSR] at hab
    rw [hab]
  rw [← borelSubgroupProjLeft_comp_swap_comp_section]
  exact bijective_singularCohomologyMap_comp k hS (bijective_singularCohomologyMap_comp k hW hL)

end Model

/-! ### The induction isomorphism (1.9) -/

section Induction

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] (K : Subgroup G)
  (X : Type) [TopologicalSpace X] [MulAction K X] [ContinuousConstSMul K X]

/-- The map `EK ×_K X → EG ×_G (G ×_K X)`, `[e, x] ↦ [ι e, [1, x]]`. It is the restriction
`res^G_K` followed by the pullback along the `K`-map `X → G ×_K X`, `x ↦ [1, x]`. -/
def borelInductionMap : C(borelSpace K X, borelSpace G (TwistedProduct K X)) :=
  borelChangeOfGroup K.subtype ⟨fun x => TwistedProduct.mk 1 x, TwistedProduct.continuous_mk_one⟩
    fun k x => TwistedProduct.mk_one_smul k x

omit [ContinuousConstSMul K X] in
theorem borelInductionMap_mk (e : universalGSpace K) (x : X) :
    borelInductionMap K X (borelMk K e x) =
      borelMk G (K.subtype.universalGSpaceMap e) (TwistedProduct.mk 1 x) :=
  rfl

/-- The map `EG ×_K X → EG ×_G (G ×_K X)`, `[e, x] ↦ [e, [1, x]]`. -/
def borelInductionFun :
    BalancedProduct K (universalGSpace G) X → borelSpace G (TwistedProduct K X) :=
  Quotient.lift (fun p => borelMk G p.1 (TwistedProduct.mk 1 p.2)) fun _ _ ⟨k, hk⟩ => by
    rw [← hk]
    change borelMk G ((k : G) • _) (TwistedProduct.mk 1 (k • _)) = _
    rw [TwistedProduct.mk_one_smul, borelMk_smul_diag]

omit [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [ContinuousConstSMul K X] in
theorem borelInductionInv_wd (e : universalGSpace G) (g : G) (h : K) (x : X) :
    BalancedProduct.mk K ((g * h)⁻¹ • e) x = BalancedProduct.mk K (g⁻¹ • e) (h • x) := by
  have := BalancedProduct.mk_smul_left (G := K) h⁻¹ (g⁻¹ • e) x
  rw [inv_inv] at this
  rw [← this, mul_inv_rev, mul_smul]
  rfl

/-- The map `EG ×_G (G ×_K X) → EG ×_K X`, `[e, [g, x]] ↦ [g⁻¹ e, x]`. -/
def borelInductionInv :
    borelSpace G (TwistedProduct K X) → BalancedProduct K (universalGSpace G) X :=
  Quotient.lift (fun p : universalGSpace G × TwistedProduct K X =>
      TwistedProduct.lift (fun g x => BalancedProduct.mk K (g⁻¹ • p.1) x)
        (borelInductionInv_wd K X p.1) p.2)
    fun _ b ⟨g, hg⟩ => by
      rw [← hg]
      obtain ⟨e, z⟩ := b
      induction z using TwistedProduct.ind with
      | hp g' x =>
        change TwistedProduct.lift _ _ (g • TwistedProduct.mk g' x) =
          TwistedProduct.lift _ _ (TwistedProduct.mk g' x)
        rw [TwistedProduct.smul_mk, TwistedProduct.lift_mk, TwistedProduct.lift_mk]
        show BalancedProduct.mk K ((g * g')⁻¹ • g • e) x = BalancedProduct.mk K (g'⁻¹ • e) x
        rw [mul_inv_rev, mul_smul, inv_smul_smul]

omit [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [ContinuousConstSMul K X] in
theorem borelInductionFun_mk (e : universalGSpace G) (x : X) :
    borelInductionFun K X (BalancedProduct.mk K e x) = borelMk G e (TwistedProduct.mk 1 x) :=
  rfl

omit [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [ContinuousConstSMul K X] in
theorem borelInductionInv_mk (e : universalGSpace G) (g : G) (x : X) :
    borelInductionInv K X (borelMk G e (TwistedProduct.mk g x)) =
      BalancedProduct.mk K (g⁻¹ • e) x :=
  TwistedProduct.lift_mk (H := K) (fun g x => BalancedProduct.mk K (g⁻¹ • e) x)
    (borelInductionInv_wd K X e) g x

/-- **The canonical homeomorphism** `EG ×_K X ≅ EG ×_G (G ×_K X)`, `[e, x] ↦ [e, [1, x]]`
(tom Dieck, III.(1.9), p. 179). -/
def borelInductionHomeomorph :
    BalancedProduct K (universalGSpace G) X ≃ₜ borelSpace G (TwistedProduct K X) where
  toFun := borelInductionFun K X
  invFun := borelInductionInv K X
  left_inv z := Quotient.inductionOn' z fun ⟨e, x⟩ => by
    change borelInductionInv K X (borelInductionFun K X (BalancedProduct.mk K e x)) =
      BalancedProduct.mk K e x
    rw [borelInductionFun_mk, borelInductionInv_mk, inv_one, one_smul]
  right_inv w := by
    obtain ⟨⟨e, z⟩, rfl⟩ := borelMk_surjective w
    induction z using TwistedProduct.ind with
    | hp g x =>
      change borelInductionFun K X (borelInductionInv K X (borelMk G e (TwistedProduct.mk g x))) = _
      rw [borelInductionInv_mk, borelInductionFun_mk, TwistedProduct.mk_eq_smul_mk_one g x,
        ← borelMk_smul_diag g, smul_inv_smul]
  continuous_toFun := Continuous.quotient_lift (continuous_quotient_mk'.comp
    (continuous_fst.prodMk (TwistedProduct.continuous_mk_one.comp continuous_snd))) _
  continuous_invFun := by
    refine Continuous.quotient_lift ?_ _
    have hq : IsOpenQuotientMap (Prod.map (id : universalGSpace G → universalGSpace G)
        (TwistedProduct.mk' (H := K) (A := X))) :=
      IsOpenQuotientMap.id.prodMap (TwistedProduct.isOpenQuotientMap_mk' (H := K) (A := X))
    rw [hq.isQuotientMap.continuous_iff]
    have hc : Continuous fun r : G × (universalGSpace G × X) =>
        BalancedProduct.mk K (r.1⁻¹ • r.2.1) r.2.2 :=
      continuous_prod_of_discrete_left.mpr fun g => continuous_quotient_mk'.comp
        (((continuous_const_smul g⁻¹).comp continuous_fst).prodMk continuous_snd)
    refine (hc.comp (by fun_prop : Continuous fun r : universalGSpace G × (G × X) =>
      (r.2.1, (r.1, r.2.2)))).congr fun r => ?_
    exact (TwistedProduct.lift_mk (H := K) (fun g x => BalancedProduct.mk K (g⁻¹ • r.1) x)
      (borelInductionInv_wd K X r.1) r.2.1 r.2.2).symm

theorem borelInductionMap_eq :
    borelInductionMap K X =
      (borelInductionHomeomorph K X : C(_, _)).comp (borelSubgroupModelMap K X) := by
  ext z
  obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
  rfl

/-- **Induction, III.(1.9)**: for a subgroup `K` of a discrete group `G`, a `K`-space `X` and a
field `k`, the map `EK ×_K X → EG ×_G (G ×_K X)`, `[e, x] ↦ [ι e, [1, x]]`, induces isomorphisms
`H*_G(G ×_K X; k) ≅ H*_K(X; k)`. -/
theorem bijective_borelInduction (k : Type) [Field k] (n : ℕ) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom (borelInductionMap K X)) n) := by
  rw [borelInductionMap_eq]
  exact bijective_singularCohomologyMap_comp k (bijective_borelSubgroupModelMap K X k n)
    (bijective_singularCohomologyMap_homeomorph k _ n)

omit [ContinuousConstSMul K X] in
/-- **The induction isomorphism is a module map** over the restriction `H*(BG) → H*(BK)`:
`r(x y) = res(x) r(y)` for `x ∈ H*(BG)` and `y ∈ H*_G(G ×_K X)` (tom Dieck, III.(1.9)). -/
theorem borelInduction_borelCupAction (k : Type) [CommRing k] (M : ModuleCat.{0} k)
    (p q n : ℕ) (h : p + q = n)
    (c : (TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (α : borelCohomology G (TwistedProduct K X) (ModuleCat.of k k) k M q) :
    TopCat.singularCohomologyMap (TopCat.ofHom (borelInductionMap K X)) n
        (borelCupAction k M p q n h c α) =
      borelCupAction k M p q n h
        (TopCat.singularCohomologyMap (TopCat.ofHom K.subtype.classifyingSpaceMap) p c)
        (TopCat.singularCohomologyMap (TopCat.ofHom (borelInductionMap K X)) q α) := by
  have hmor : TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) (TopCat.ofHom K.subtype.classifyingSpaceMap) p ≫
        TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj K X)) p =
      TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) (TopCat.ofHom (borelBaseProj G (TwistedProduct K X))) p ≫
        TopCat.singularCohomologyMap (TopCat.ofHom (borelInductionMap K X)) p := by
    rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp,
      ← TopCat.ofHom_comp, ← TopCat.ofHom_comp]
    exact congrArg (fun f => TopCat.singularCohomologyMap (TopCat.ofHom f) p)
      (borelBaseProj_comp_borelChangeOfGroup (X := TwistedProduct K X) K.subtype
        ⟨fun x => TwistedProduct.mk 1 x, TwistedProduct.continuous_mk_one⟩
        fun k x => TwistedProduct.mk_one_smul k x).symm
  have hc : borelBaseCohomologyPullback K X (ModuleCat.of k k) k (ModuleCat.of k k) p
      (TopCat.singularCohomologyMap (TopCat.ofHom K.subtype.classifyingSpaceMap) p c) =
      TopCat.singularCohomologyMap (TopCat.ofHom (borelInductionMap K X)) p
        (borelBaseCohomologyPullback G (TwistedProduct K X) (ModuleCat.of k k) k
          (ModuleCat.of k k) p c) := by
    have := ConcreteCategory.congr_hom hmor c
    simp only [ConcreteCategory.comp_apply] at this
    exact this
  rw [borelCupAction_apply]
  refine Eq.trans ?_ (borelCupAction_apply k M p q n h _ _).symm
  rw [hc]
  exact (TopCat.singularCup_naturality (TopCat.ofHom (borelInductionMap K X)) k
    (λ_ (ModuleCat.of k k)).inv (λ_ M).hom p q n h _ α).symm

end Induction

end TopComb

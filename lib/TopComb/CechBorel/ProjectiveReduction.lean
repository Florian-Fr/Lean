module

public import TopComb.CechBorel.ProjectiveCohomologyRing

/-!
# Reduction mod `q` of the integral Čech cohomology ring

For a prime `q` the reduction `Ȟⁿ(X, A; ℤ) → Ȟⁿ(X, A; ℤ_q)` of the coefficients is induced by the
reduction of the values of cochains (`TopComb.Cech.reduceHom_toCohomology`). It is natural in the
pair, multiplicative, and gives the ring map
`TopComb.Cech.reduceRingHom : Ȟ^*(X; ℤ) → Ȟ^*(X; ℤ_q)`.

The universal coefficient formula in the form of the exact sequence of `0 → ℤ → ℤ → ℤ_q → 0`
(G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, p. 393)
says that the kernel of the reduction is `q Ȟⁿ(X; ℤ)` and that the reduction is onto if
`Ȟⁿ⁺¹(X; ℤ)` has no `q`-torsion.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum Finset

universe u

namespace TopComb.Smith

/- The cochains over `ℤ` are built with the `ℤ`-linear structure of `ModuleCat ℤ`. -/
attribute [local instance 2000] ModuleCat.instLinear

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L L₁ L₂ L₃ : PreAbstractSimplicialComplex ι} (q : ℕ) [Fact q.Prime]

/-- The cochain `φ'` with values in `ℤ_q` is the reduction of the integral cochain `φ`. -/
def IsReduction {n : ℕ} (φ : (relChainComplex K L ℤ).X n ⟶ fieldCoeff.{0, u} ℤ)
    (φ' : (relChainComplex K L (ZMod q)).X n ⟶ fieldCoeff.{0, u} (ZMod q)) : Prop :=
  ∀ x : RelChain K L ℤ n, (cochainHom φ' (reduction q n x) : ULift.{u} (ZMod q)).down =
    (((cochainHom φ x : ULift.{u} ℤ).down : ℤ) : ZMod q)

variable {q}

/-- Reductions of cochains are recognized on the cells. -/
theorem IsReduction.of_single {n : ℕ} {φ : (relChainComplex K L ℤ).X n ⟶ fieldCoeff.{0, u} ℤ}
    {φ' : (relChainComplex K L (ZMod q)).X n ⟶ fieldCoeff.{0, u} (ZMod q)}
    (h : ∀ c : RelCell K L n, (cochainHom φ' (Finsupp.single c 1) : ULift.{u} (ZMod q)).down =
      (((cochainHom φ (Finsupp.single c 1) : ULift.{u} ℤ).down : ℤ) : ZMod q)) :
    IsReduction q φ φ' := by
  intro x
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]; exact Int.cast_zero.symm
  | add x y hx hy =>
    rw [map_add, map_add, map_add]
    exact (congrArg₂ (· + ·) hx hy).trans (Int.cast_add _ _).symm
  | single c r =>
    have h1 : (Finsupp.single c r : RelChain K L ℤ n) = r • Finsupp.single c 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have h2 : (Finsupp.single c ((r : ℤ) : ZMod q) : RelChain K L (ZMod q) n) =
        ((r : ℤ) : ZMod q) • Finsupp.single c 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [reduction_single, h2, h1, map_smul, map_smul]
    refine (congrArg (((r : ℤ) : ZMod q) * ·) (h c)).trans ?_
    exact (Int.cast_mul _ _).symm

/-- Every integral cochain has a reduction. -/
theorem exists_isReduction {n : ℕ} (φ : (relChainComplex K L ℤ).X n ⟶ fieldCoeff.{0, u} ℤ) :
    ∃ φ' : (relChainComplex K L (ZMod q)).X n ⟶ fieldCoeff.{0, u} (ZMod q),
      IsReduction q φ φ' := by
  let f : RelChain K L (ZMod q) n →ₗ[ZMod q] ULift.{u} (ZMod q) :=
    Finsupp.linearCombination (ZMod q) fun c =>
      ⟨(((cochainHom φ (Finsupp.single c 1) : ULift.{u} ℤ).down : ℤ) : ZMod q)⟩
  refine ⟨ModuleCat.ofHom f, .of_single fun c => ?_⟩
  exact congrArg ULift.down ((Finsupp.linearCombination_single _ _ _).trans (one_smul _ _))

/-- The coboundary of a reduction is the reduction of the coboundary. -/
theorem IsReduction.d_comp {n : ℕ} {φ : (relChainComplex K L ℤ).X n ⟶ fieldCoeff.{0, u} ℤ}
    {φ' : (relChainComplex K L (ZMod q)).X n ⟶ fieldCoeff.{0, u} (ZMod q)}
    (h : IsReduction q φ φ') : IsReduction q ((relChainComplex K L ℤ).d (n + 1) n ≫ φ)
      ((relChainComplex K L (ZMod q)).d (n + 1) n ≫ φ') := by
  intro x
  rw [cochainHom_d_comp, cochainHom_d_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    ← reduction_boundary]
  exact h _

/-- The reduction of a cocycle is a cocycle. -/
theorem IsReduction.d_comp_eq_zero {n : ℕ}
    {φ : (relChainComplex K L ℤ).X n ⟶ fieldCoeff.{0, u} ℤ}
    {φ' : (relChainComplex K L (ZMod q)).X n ⟶ fieldCoeff.{0, u} (ZMod q)}
    (h : IsReduction q φ φ') (hφ : (relChainComplex K L ℤ).d (n + 1) n ≫ φ = 0) :
    (relChainComplex K L (ZMod q)).d (n + 1) n ≫ φ' = 0 := by
  refine cochain_ext fun c => ULift.down_injective ?_
  have h1 := h.d_comp (Finsupp.single c 1)
  rw [reduction_single, Int.cast_one, hφ] at h1
  exact h1.trans Int.cast_zero

/-- The values of a reduction on the vertex tuples. -/
theorem IsReduction.tupleEval {n : ℕ} {φ : (relChainComplex K L ℤ).X n ⟶ fieldCoeff.{0, u} ℤ}
    {φ' : (relChainComplex K L (ZMod q)).X n ⟶ fieldCoeff.{0, u} (ZMod q)}
    (h : IsReduction q φ φ') (g : Fin (n + 1) → ι) :
    (Smith.tupleEval φ' g : ULift.{u} (ZMod q)).down =
      (((Smith.tupleEval φ g : ULift.{u} ℤ).down : ℤ) : ZMod q) := by
  have h1 : RelChain.proj (ZMod q) L n (TauCeti.OrderedSimplicialChain.tupleChain (K := K)
      (ZMod q) g) = reduction q n (RelChain.proj ℤ L n
        (TauCeti.OrderedSimplicialChain.tupleChain (K := K) ℤ g)) := by
    by_cases hK : univ.image g ∈ K
    · by_cases hinj : Function.Injective g
      · obtain ⟨c, σ, rfl⟩ :=
          AbstractSimplicialComplex.RealizationCell.exists_eq_vertexEmbedding_comp hinj hK
        rw [TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp,
          TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp]
        ext d
        simp only [reduction_apply, RelChain.proj_apply, Finsupp.smul_apply, Units.smul_def,
          Finsupp.single_apply]
        split_ifs <;> simp
      · rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj,
          TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, map_zero,
          map_zero, map_zero]
    · rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_image_notMem hK,
        TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_image_notMem hK, map_zero, map_zero,
        map_zero]
  rw [Smith.tupleEval, Smith.tupleEval, h1]
  exact h _

/-- **Reduction is multiplicative on cochains**, for the Alexander–Whitney product. -/
theorem IsReduction.cupCochain {a b n : ℕ}
    {φ : (relChainComplex K L₁ ℤ).X a ⟶ fieldCoeff.{0, u} ℤ}
    {φ' : (relChainComplex K L₁ (ZMod q)).X a ⟶ fieldCoeff.{0, u} (ZMod q)}
    (hφ : IsReduction q φ φ') {ψ : (relChainComplex K L₂ ℤ).X b ⟶ fieldCoeff.{0, u} ℤ}
    {ψ' : (relChainComplex K L₂ (ZMod q)).X b ⟶ fieldCoeff.{0, u} (ZMod q)}
    (hψ : IsReduction q ψ ψ') :
    IsReduction q (cupCochain L₃ (smulPairing ℤ (fieldCoeff.{0, u} ℤ)) n φ ψ)
      (cupCochain L₃ (smulPairing (ZMod q) (fieldCoeff.{0, u} (ZMod q))) n φ' ψ') := by
  refine .of_single fun c => ?_
  rw [cupCochain_single, cupCochain_single, one_smul, one_smul, seqCup, seqCup]
  refine (congrArg₂ (· * ·) (hφ.tupleEval _) (hψ.tupleEval _)).trans ?_
  exact (Int.cast_mul _ _).symm

/-- The unit cochains correspond under reduction. -/
theorem isReduction_unitCochain : IsReduction q (unitCochain K L ℤ) (unitCochain K L (ZMod q)) := by
  refine .of_single fun c => ?_
  have h1 : (cochainHom (unitCochain K L (ZMod q)) (Finsupp.single c 1) : ULift.{u} (ZMod q)) = 1 :=
    (Finsupp.linearCombination_single (ZMod q) 1 c).trans (one_smul (ZMod q) _)
  have h2 : (cochainHom (unitCochain K L ℤ) (Finsupp.single c 1) : ULift.{u} ℤ) = 1 :=
    (Finsupp.linearCombination_single ℤ 1 c).trans (one_smul ℤ _)
  rw [h1, h2]
  exact Int.cast_one.symm

end TopComb.Smith

namespace TopComb.Cech

attribute [local instance 2000] ModuleCat.instLinear

section Nerve

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  (L : PreAbstractSimplicialComplex ι) (q : ℕ) [Fact q.Prime]

/-- The comparison `Cech.nerveModCohomologyIso` on classes of cocycles. -/
theorem nerveModCohomologyIso_homologyπ {n : ℕ}
    (a' : (Smith.relCochainComplex K L (ZMod q) (Smith.fieldCoeff.{0, u} (ZMod q))).cycles n) :
    ∃ b : (Smith.relCochainComplex K L ℤ (modCoeff.{u} q)).cycles n,
      (nerveModCohomologyIso q K L n).hom ((Smith.relCochainComplex K L (ZMod q)
        (Smith.fieldCoeff.{0, u} (ZMod q))).homologyπ n a') =
          (Smith.relCochainComplex K L ℤ (modCoeff.{u} q)).homologyπ n b ∧
      (Smith.relCochainComplex K L ℤ (modCoeff.{u} q)).iCycles n b =
        cochainReductionLinear q K L n ((Smith.relCochainComplex K L (ZMod q)
          (Smith.fieldCoeff.{0, u} (ZMod q))).iCycles n a') := by
  let F := Smith.restrictModP.{u} q
  let S := (Smith.relCochainComplex K L (ZMod q) (Smith.fieldCoeff.{0, u} (ZMod q))).sc n
  let c := (S.mapCyclesIso F).inv a'
  have hc : (S.mapHomologyIso F).inv ((Smith.relCochainComplex K L (ZMod q)
      (Smith.fieldCoeff.{0, u} (ZMod q))).homologyπ n a') = (S.map F).homologyπ c := by
    have h1 := ConcreteCategory.congr_hom (S.homologyπ_comp_mapHomologyIso_hom F) c
    have h2 : (S.mapCyclesIso F).hom c = a' :=
      ConcreteCategory.congr_hom (S.mapCyclesIso F).inv_hom_id a'
    have h3 : (S.mapHomologyIso F).hom ((S.map F).homologyπ c) = F.map S.homologyπ a' :=
      h1.trans (congrArg (fun z => F.map S.homologyπ z) h2)
    exact (congrArg (fun z => (S.mapHomologyIso F).inv z) h3.symm).trans
      (ConcreteCategory.congr_hom (S.mapHomologyIso F).hom_inv_id _)
  refine ⟨HomologicalComplex.cyclesMap (cochainReduction q K L) n c, ?_, ?_⟩
  · refine (congrArg (fun z => HomologicalComplex.homologyMap (cochainReduction q K L) n z)
      hc).trans ?_
    exact HomologicalComplex.moduleCat_homologyMap_homologyπ (cochainReduction q K L) n c
  · refine (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ n (cochainReduction q K L)
      c).trans ?_
    exact congrArg (fun z => cochainReductionLinear q K L n z)
      (ConcreteCategory.congr_hom (S.mapCyclesIso_inv_comp_iCycles F) a')

end Nerve

section Reduce

variable (q : ℕ) [Fact q.Prime] {X : Type u} [TopologicalSpace X] (A : Set X)

/-- **Reduction mod `q` in Čech cohomology**, `Ȟⁿ(X, A; ℤ) → Ȟⁿ(X, A; ℤ_q)`. -/
def reduceHom (n : ℕ) : cohomology PUnit.{1} X A intCoeff.{u} n →+
    cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod q)) n :=
  ((modCohomologyIso q .rel A n).inv.hom ∘ₗ
    (coefficientMap .rel A (reductionCoeff.{u} q) n).hom).toAddMonoidHom

variable {A}

/-- **Reduction is computed on cocycles.** -/
theorem reduceHom_toCohomology {n : ℕ} (𝒰 : GCovering PUnit.{1} X)
    (a : (Smith.relCochainComplex 𝒰.nerve (𝒰.subnerve .rel A) ℤ intCoeff.{u}).cycles n)
    (a' : (Smith.relCochainComplex 𝒰.nerve (𝒰.subnerve .rel A) (ZMod q)
      (Smith.fieldCoeff.{0, u} (ZMod q))).cycles n)
    (h : Smith.IsReduction q ((Smith.relCochainComplex 𝒰.nerve (𝒰.subnerve .rel A) ℤ
      intCoeff.{u}).iCycles n a) ((Smith.relCochainComplex 𝒰.nerve (𝒰.subnerve .rel A) (ZMod q)
        (Smith.fieldCoeff.{0, u} (ZMod q))).iCycles n a')) :
    reduceHom q A n ((toCohomology .rel A intCoeff.{u} n 𝒰).hom
      ((Smith.relCochainComplex _ _ _ _).homologyπ n a)) =
        (toCohomology .rel A (Smith.fieldCoeff.{0, u} (ZMod q)) n 𝒰).hom
          ((Smith.relCochainComplex _ _ _ _).homologyπ n a') := by
  obtain ⟨b, hb, hb'⟩ := nerveModCohomologyIso_homologyπ 𝒰.nerve (𝒰.subnerve .rel A) q a'
  have h1 := ConcreteCategory.congr_hom (map_toCohomology_modCohomologyIso_hom q .rel A n 𝒰)
    ((Smith.relCochainComplex _ _ _ _).homologyπ n a')
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomology_coefficientMap .rel A (reductionCoeff.{u} q) n 𝒰))
      ((Smith.relCochainComplex _ _ _ _).homologyπ n a)
  have h3 : HomologicalComplex.homologyMap ((Smith.relChainComplex 𝒰.nerve (𝒰.subnerve .rel A)
      ℤ).linearYonedaObjMap ℤ (reductionCoeff.{u} q)) n
        ((Smith.relCochainComplex _ _ _ _).homologyπ n a) =
      (Smith.relCochainComplex _ _ ℤ (modCoeff.{u} q)).homologyπ n b := by
    refine (HomologicalComplex.moduleCat_homologyMap_homologyπ _ n a).trans (congrArg _ ?_)
    apply HomologicalComplex.moduleCat_iCycles_injective
    refine (ChainComplex.iCycles_cyclesMap_linearYonedaObjMap_apply _ _ _ _ _).trans (Eq.trans ?_
      hb'.symm)
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ULift.down_injective ?_)
    exact (h x).symm
  have h4 : (coefficientMap .rel A (reductionCoeff.{u} q) n).hom
      ((toCohomology .rel A intCoeff.{u} n 𝒰).hom ((Smith.relCochainComplex _ _ _ _).homologyπ n a))
      = (modCohomologyIso q .rel A n).hom ((toCohomology .rel A
        (Smith.fieldCoeff.{0, u} (ZMod q)) n 𝒰).hom
          ((Smith.relCochainComplex _ _ _ _).homologyπ n a')) := by
    refine h2.trans (Eq.trans ?_ h1.symm)
    exact congrArg (fun z => (toCohomology .rel A (modCoeff.{u} q) n 𝒰).hom z) (h3.trans hb.symm)
  refine (congrArg (fun z => (modCohomologyIso q .rel A n).inv z) h4).trans ?_
  exact ConcreteCategory.congr_hom (modCohomologyIso q .rel A n).hom_inv_id _

end Reduce

end TopComb.Cech

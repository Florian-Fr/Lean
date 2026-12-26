module

public import TopComb.CircleBoundaryIndex.PairEvaluation
public import TopComb.FramedManifolds.EndDuality

@[expose] public section

/-!
# Cochains of pairs with integral chains

The cohomology `Hⁿ(X, A; k)` of a pair can be computed by cochains on the chain complex with
coefficients in `k` or on the integral chain complex. This file compares the two for the evaluation
on integral classes (`TopComb.InvolutionSignature.pairEval_eq_kronecker`) and for the product of a
relative class with an absolute class (`TopComb.InvolutionSignature.relRepresents_leftCup`,
`TopComb.InvolutionSignature.relRepresentsInt_leftCupInt`).
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti Set Topology HomologicalComplex
open TopComb.SimplexCochains TopComb.FramedManifolds

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopComb.InvolutionSignature

variable {k : Type} [CommRing k] {n p q : ℕ}

theorem isIso_lowerChain (X : TopCat.{0}) : IsIso (lowerChain X) := by
  have : IsIso (ModuleCat.ofHom (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toLinearMap :
      intObj ⟶ ModuleCat.of ℤ ℤ) :=
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso.isIso_hom
  unfold lowerChain
  infer_instance

theorem bijective_chainValue (X : TopCat.{0}) :
    Function.Bijective (chainValue (k := k) (X := X) (n := n)) := by
  have := isIso_lowerChain X
  have : IsIso ((lowerChain X).f n) := inferInstance
  refine ⟨fun φ ψ h ↦ ?_, fun g ↦ ⟨cochainValuesEquiv ℤ (intCoeff k) (TopCat.toSSet.obj X) n
    (inv ((lowerChain X).f n) ≫ g), ?_⟩⟩
  · unfold chainValue at h
    exact (cochainValuesEquiv ℤ (intCoeff k) (TopCat.toSSet.obj X) n).symm.injective
      ((cancel_epi _).1 h)
  · unfold chainValue
    rw [LinearEquiv.symm_apply_apply, IsIso.hom_inv_id_assoc]

variable {X : Type} [TopologicalSpace X] {A : Set X}

/-- Relative cohomology with values in `k`, computed from the integral chains. -/
abbrev IntPairH (k : Type) [CommRing k] (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) :=
  (TopPair.ofSubset (X := TopCat.of X) A).singularCohomology intObj ℤ (intCoeff k) n

/-- The function `φ` is a cocycle of the class `x` of the pair `(X, A)`. -/
def RelRepresentsInt (φ : Sing (TopCat.of X) n → k) (x : IntPairH k X A n) : Prop :=
  ∃ z : ((TopPair.ofSubset (X := TopCat.of X) A).singularCochainComplex intObj ℤ
      (intCoeff k)).cycles n,
    ((TopPair.ofSubset (X := TopCat.of X) A).singularCochainComplex intObj ℤ
      (intCoeff k)).homologyπ n z = x ∧
    (pairChains X A).g.f n ≫ ((TopPair.ofSubset (X := TopCat.of X) A).singularCochainComplex
      intObj ℤ (intCoeff k)).iCycles n z = chainValue φ

theorem exists_relRepresentsInt (x : IntPairH k X A n) :
    ∃ φ : Sing (TopCat.of X) n → k, RelRepresentsInt φ x := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n x
  obtain ⟨φ, hφ⟩ := (bijective_chainValue (k := k) (n := n) (TopCat.of X)).2
    ((pairChains X A).g.f n ≫ ((TopPair.ofSubset (X := TopCat.of X) A).singularCochainComplex
      intObj ℤ (intCoeff k)).iCycles n z)
  exact ⟨φ, z, rfl, hφ.symm⟩

theorem RelRepresentsInt.isCocycle {φ : Sing (TopCat.of X) n → k} {x : IntPairH k X A n}
    (h : RelRepresentsInt φ x) : IsCocycle φ := by
  obtain ⟨z, -, hz⟩ := h
  have h0 := ConcreteCategory.congr_hom (((TopPair.ofSubset (X := TopCat.of X)
    A).singularCochainComplex intObj ℤ (intCoeff k)).iCycles_d n (n + 1)) z
  have h1 : (pairChains X A).X₃.d (n + 1) n ≫ ((TopPair.ofSubset
      (X := TopCat.of X) A).singularCochainComplex intObj ℤ (intCoeff k)).iCycles n z = 0 := h0
  refine congrFun ((bijective_chainValue (k := k) (n := n + 1) (TopCat.of X)).1 ?_)
  rw [chainValue_coboundary, ← hz]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((pairChains X A).g.comm (n + 1) n).symm).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg _ h1).trans comp_zero) |>.trans ?_
  unfold chainValue
  exact ((congrArg _ (map_zero _)).trans comp_zero).symm

theorem RelRepresentsInt.vanishesOn {φ : Sing (TopCat.of X) n → k} {x : IntPairH k X A n}
    (h : RelRepresentsInt φ x) : VanishesOn (X := TopCat.of X) A φ := by
  obtain ⟨z, -, hz⟩ := h
  refine congrFun ((bijective_chainValue (k := k) (n := n) (TopCat.of A)).1 ?_)
  refine (chainValue_push (inclusionOf (X := TopCat.of X) A) φ).trans ?_
  rw [← hz]
  have h0 : (pairChains X A).f.f n ≫ (pairChains X A).g.f n = 0 :=
    congrArg (fun F ↦ HomologicalComplex.Hom.f F n) (pairChains X A).zero
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h0).trans zero_comp) |>.trans ?_
  unfold chainValue
  exact ((congrArg _ (map_zero _)).trans comp_zero).symm

/-- **The Kronecker product with a relative class** is the value on a relative cycle. -/
theorem RelRepresentsInt.kronecker_eq {φ : Sing (TopCat.of X) n → k} {x : IntPairH k X A n}
    (h : RelRepresentsInt φ x) {w : PairHomology X A n} {s : (pairChains X A).X₂.X n}
    (hs : IsChainOf s w) :
    (TopPair.ofSubset (X := TopCat.of X) A).singularKronecker ℤ n x w = chainValue φ s := by
  obtain ⟨z, rfl, hz⟩ := h
  obtain ⟨c, hc, rfl⟩ := hs
  have h1 := ConcreteCategory.congr_hom (TopPair.singularKronecker_homologyπ
    (TopPair.ofSubset (X := TopCat.of X) A) ℤ n z) c
  refine h1.trans ?_
  rw [← hz]
  let ζ : (pairChains X A).X₃.X n ⟶ intCoeff k :=
    ((TopPair.ofSubset (X := TopCat.of X) A).singularCochainComplex intObj ℤ
      (intCoeff k)).iCycles n z
  exact (congrArg ζ hc).symm

/-- The two evaluations on a relative class agree. -/
theorem pairEval_eq_kronecker {φ : Sing (TopCat.of X) (n + 1) → k} {a : PairH k X A (n + 1)}
    (ha : RelRepresents (k := k) (M := ModuleCat.of k k) φ a) {x : IntPairH k X A (n + 1)}
    (hx : RelRepresentsInt φ x) (w : PairHomology X A (n + 1)) :
    pairEval w a = (TopPair.ofSubset (X := TopCat.of X) A).singularKronecker ℤ (n + 1) x w := by
  obtain ⟨s, hs⟩ := exists_isChainOf w
  exact (pairEval_eq ha hs).trans (hx.kronecker_eq hs).symm

/-! ### Products with the relative class first -/

/-- The product of two functions on the simplices, `σ ↦ φ(σ|[0,…,p]) ψ(σ|[p,…,n])`. -/
def cupValue {X : TopCat.{0}} (h : p + q = n) (φ : Sing X p → k) (ψ : Sing X q → k) :
    Sing X n → k :=
  fun σ ↦ φ (SimplexCochains.face 0 p (by omega) σ) *
    ψ (SimplexCochains.face p q (by omega) σ)

section Pairing

variable {M N P : ModuleCat.{0} k} (μ : M ⊗ N ⟶ P)

theorem singularChainComplexπ_f_cupCochain {C : Type*} [Category C] [Abelian C]
    [HasCoproducts.{0} C] [MonoidalCategory C] [MonoidalPreadditive C]
    {K : Type} [CommRing K] [Linear K C] [MonoidalLinear K C] {R S T M N L : C} (P : TopPair.{0})
    (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (h : p + q = n) (ζ : (P.singularChainComplex R).X p ⟶ M)
    (η : ((TopCat.toSSet.obj P.fst).chainComplex S).X q ⟶ N) :
    (P.singularChainComplexπ T).f n ≫ TauCeti.ChainComplex.cupCochain K
        (P.alexanderWhitneyDiagonal u) μ p q n h ζ η =
      TauCeti.ChainComplex.cupCochain K (P.fst.alexanderWhitneyDiagonal u) μ p q n h
        ((P.singularChainComplexπ R).f p ≫ ζ) η := by
  have h₁ := TauCeti.ChainComplex.cupCochain_naturality (k := K) (P.alexanderWhitneyDiagonal u) μ
    (P.fst.alexanderWhitneyDiagonal u) (P.singularChainComplexπ T) (P.singularChainComplexπ R)
    (𝟙 _) (TopPair.singularChainComplexπ_alexanderWhitneyDiagonal P u) p q n h ζ η
  refine h₁.symm.trans (congrArg _ ?_)
  exact Category.id_comp η

theorem RelRepresents.leftCup_pairing {φ : Sing (TopCat.of X) p → M}
    {ψ : Sing (TopCat.of X) q → N}
    {a : (TopPair.ofSubset (X := TopCat.of X) A).singularCohomology (ModuleCat.of k k) k M p}
    {b : (TopCat.of X).singularCohomology (ModuleCat.of k k) k N q}
    (hφ : RelRepresents φ a) (hψ : Represents ψ b) (h : p + q = n) :
    RelRepresents (fun σ ↦ μ (φ (SimplexCochains.face 0 p (by omega) σ) ⊗ₜ[k]
        ψ (SimplexCochains.face p q (by omega) σ)))
      (TauCeti.ChainComplex.cup k ((TopPair.ofSubset (X := TopCat.of X)
        A).alexanderWhitneyDiagonal (λ_ (ModuleCat.of k k)).inv) μ p q n h a b) := by
  obtain ⟨z, rfl, rfl⟩ := hφ
  obtain ⟨y, rfl, rfl⟩ := hψ
  refine ⟨_, (TauCeti.ChainComplex.cup_homologyπ _ _ p q n h z y).symm, ?_⟩
  refine (congrArg (relValues (X := TopCat.of X) A n)
    (TauCeti.ChainComplex.iCycles_cupCycles _ _ p q n h z y)).trans ?_
  have h₁ := singularChainComplexπ_f_cupCochain (K := k) (TopPair.ofSubset (X := TopCat.of X) A)
    (λ_ (ModuleCat.of k k)).inv μ h (((TopPair.ofSubset (X := TopCat.of X)
      A).singularCochainComplex (ModuleCat.of k k) k M).iCycles p z)
    (((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k N).iCycles q y)
  exact (congrArg (cochainValuesEquiv k P (TopCat.toSSet.obj (TopCat.of X)) n) h₁).trans
    (funext fun σ ↦ values_cupCochain μ h _ _ σ)

end Pairing

/-- **The product** `Hᵖ(X, A; k) × H^q(X; k) → Hⁿ(X, A; k)` with the relative class first. -/
def leftCup (A : Set X) (h : p + q = n) : PairH k X A p →ₗ[k] AbsH k X q →ₗ[k] PairH k X A n :=
  TauCeti.ChainComplex.cup k ((TopPair.ofSubset (X := TopCat.of X)
    A).alexanderWhitneyDiagonal (λ_ (ModuleCat.of k k)).inv) (λ_ (ModuleCat.of k k)).hom
    p q n h

theorem relRepresents_leftCup {φ : Sing (TopCat.of X) p → k} {ψ : Sing (TopCat.of X) q → k}
    {a : PairH k X A p} {b : AbsH k X q}
    (hφ : RelRepresents (k := k) (M := ModuleCat.of k k) φ a)
    (hψ : Represents (k := k) (M := ModuleCat.of k k) ψ b) (h : p + q = n) :
    RelRepresents (k := k) (M := ModuleCat.of k k) (cupValue h φ ψ) (leftCup A h a b) :=
  RelRepresents.leftCup_pairing (λ_ (ModuleCat.of k k)).hom hφ hψ h

theorem ι_chainValue {X : TopCat.{0}} (φ : Sing X n → k) (σ : Sing X n) (x : intObj) :
    chainValue φ ((TopCat.toSSet.obj X).ιChainComplex (R := intObj) σ x) =
      (x.down • φ σ : k) := by
  have h := SSet.ιChainComplex_chainComplexFunctor_map_app_f (C := ModuleCat.{0} ℤ)
    (ModuleCat.ofHom (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toLinearMap :
      intObj ⟶ ModuleCat.of ℤ ℤ) (X := TopCat.toSSet.obj X) σ
  have h₁ := ConcreteCategory.congr_hom h x
  exact (congrArg ((cochainValuesEquiv ℤ (intCoeff k) (TopCat.toSSet.obj X) n).symm φ) h₁).trans
    (cochainValuesEquiv_symm_apply ℤ (intCoeff k) _ n φ σ x.down)

theorem cupCochain_chainValue {X : TopCat.{0}} (h : p + q = n) (φ : Sing X p → k)
    (η : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).X q ⟶ intCoeff k) :
    TauCeti.ChainComplex.cupCochain ℤ (X.alexanderWhitneyDiagonal (S := 𝟙_ (ModuleCat.{0} ℤ))
        (ρ_ intObj).inv) (mulPairing k) p q n h (chainValue φ) η =
      chainValue (cupValue h φ (cochainValuesEquiv ℤ (intCoeff k) (TopCat.toSSet.obj X) q η)) := by
  refine Cofan.IsColimit.hom_ext ((TopCat.toSSet.obj X).isColimitChainComplexXCofan intObj n) _ _
    fun σ ↦ ?_
  refine (TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal (k := ℤ) X
    (S := 𝟙_ (ModuleCat.{0} ℤ)) (ρ_ intObj).inv (mulPairing k) p q n h _ η σ).trans ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  refine Eq.trans ?_ (ι_chainValue _ σ x).symm
  have h₁ := ι_chainValue φ (SimplexCochains.face 0 p (by omega) σ) x
  have h₂ := cochainValuesEquiv_apply ℤ (intCoeff k) (TopCat.toSSet.obj X) q η
    (SimplexCochains.face p q (by omega) σ)
  refine (congrArg₂ (fun a b : k ↦ a * b) h₁ h₂.symm).trans ?_
  exact smul_mul_assoc x.down (φ (SimplexCochains.face 0 p (by omega) σ)) _

/-- The product with the relative class first, for the integral chains. -/
def leftCupInt (A : Set X) (h : p + q = n) (a : IntPairH k X A p) (b : IntH k X q) :
    IntPairH k X A n :=
  TauCeti.ChainComplex.cup ℤ ((TopPair.ofSubset (X := TopCat.of X)
    A).alexanderWhitneyDiagonal (S := 𝟙_ (ModuleCat.{0} ℤ)) (ρ_ intObj).inv) (mulPairing k)
    p q n h a b

theorem relRepresentsInt_leftCupInt {φ : Sing (TopCat.of X) p → k}
    {ψ : Sing (TopCat.of X) q → k} {a : IntPairH k X A p} {b : IntH k X q}
    (hφ : RelRepresentsInt φ a) (hψ : RepresentsInt (M := intCoeff k) ψ b) (h : p + q = n) :
    RelRepresentsInt (cupValue h φ ψ) (leftCupInt A h a b) := by
  obtain ⟨z, rfl, hz⟩ := hφ
  obtain ⟨y, rfl, rfl⟩ := hψ
  refine ⟨_, (TauCeti.ChainComplex.cup_homologyπ _ _ p q n h z y).symm, ?_⟩
  have h₁ := singularChainComplexπ_f_cupCochain (K := ℤ) (TopPair.ofSubset (X := TopCat.of X) A)
    (S := 𝟙_ (ModuleCat.{0} ℤ)) (ρ_ intObj).inv (mulPairing k) h
    (((TopPair.ofSubset (X := TopCat.of X) A).singularCochainComplex intObj ℤ
      (intCoeff k)).iCycles p z)
    (((TopCat.of X).singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (intCoeff k)).iCycles q y)
  refine (congrArg ((pairChains X A).g.f n ≫ ·)
    (TauCeti.ChainComplex.iCycles_cupCycles _ _ p q n h z y)).trans (h₁.trans ?_)
  refine (congrArg (fun ζ ↦ TauCeti.ChainComplex.cupCochain ℤ _ (mulPairing k) p q n h ζ _)
    hz).trans ?_
  exact cupCochain_chainValue h φ _

end TopComb.InvolutionSignature

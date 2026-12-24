module

public import TopComb.Mackey.OrdinaryTheory.OrbitTransfer

/-!
# Invariants in cohomology with coefficients in a module

Singular cohomology `H^n(X, A; M)` with values in a module `M` over a commutative ring `R` can be
computed from singular chains with coefficients in `R` and `R`-linear cochains, or from integral
chains and additive cochains. The comparison is an isomorphism, natural in the pair. It is used to
state the theorem on invariants for modules: let `(X, A)` be a pair of `G`-spaces for a finite
group `G`, for example a relative `G`-complex, and let multiplication by `|G|` be bijective on `M`.
Then `π^* : H^n(X/G, A/G; M) → H^n(X, A; M)` is injective, and its image consists of the
`G`-invariant elements (T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (9.13), p. 166,
for cohomology).

* `TopPair.unitClass R P n σ`: the chain `[σ]` with coefficient `1 ∈ R`;
* `TopPair.integralCochains`, `TopPair.integralComparison`,
  `TopPair.bijective_integralComparison`, `TopPair.integralComparison_naturality`;
* `injective_toOrbitPair`, `mem_range_toOrbitPair_iff`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial

universe u

namespace TopPair

open TopComb

variable (R : Type u) [CommRing R] (P : TopPair.{u}) (n : ℕ)

/-- The chain `[σ]` of a singular simplex, with coefficient `1`, in the relative singular chains
with coefficients in a ring. -/
def unitClass (σ : P.AmbientSimplex n) : (P.singularChainComplex (ModuleCat.of R R)).X n :=
  (P.singularChainComplexπ (ModuleCat.of R R)).f n
    ((TopCat.toSSet.obj P.fst).ιChainComplex (R := ModuleCat.of R R) σ (1 : R))

variable {R P n}

theorem unitClass_eq_zero {σ : P.AmbientSimplex n} (h : σ ∈ P.subSimplices n) :
    P.unitClass R n σ = 0 := by
  obtain ⟨τ, rfl⟩ := h
  have h1 := ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f _ _
    (TopCat.toSSet.map P.map) (ModuleCat.of R R) τ) (1 : R)
  have h2 := ConcreteCategory.congr_hom ((P.toSSetPair_obj_hom ▸
    (toSSetPair.obj P).chainComplex_condition_f (ModuleCat.of R R) n :))
    ((TopCat.toSSet.obj P.snd).ιChainComplex (R := ModuleCat.of R R) τ (1 : R))
  refine Eq.trans ?_ h2
  exact congrArg ((P.singularChainComplexπ (ModuleCat.of R R)).f n) h1.symm

theorem unitClass_map {Q : TopPair.{u}} (f : P ⟶ Q) (σ : P.AmbientSimplex n) :
    (singularChainComplexMap f (ModuleCat.of R R)).f n (P.unitClass R n σ) =
      Q.unitClass R n ((TopCat.toSSet.map (Hom.fst f)).app _ σ) := by
  have h1 := ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f _ _
    (TopCat.toSSet.map (Hom.fst f)) (ModuleCat.of R R) σ) (1 : R)
  have h2 := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (singularChainComplexπ_pair_naturality f (ModuleCat.of R R)) n)
    ((TopCat.toSSet.obj P.fst).ιChainComplex (R := ModuleCat.of R R) σ (1 : R))
  exact h2.symm.trans (congrArg ((Q.singularChainComplexπ (ModuleCat.of R R)).f n) h1)

theorem unitClass_d (σ : P.AmbientSimplex (n + 1)) :
    (P.singularChainComplex (ModuleCat.of R R)).d (n + 1) n (P.unitClass R (n + 1) σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        P.unitClass R n ((TopCat.toSSet.obj P.fst).δ i σ) := by
  have h1 := ConcreteCategory.congr_hom ((TopCat.toSSet.obj P.fst).ιChainComplex_d
    (R := ModuleCat.of R R) σ) (1 : R)
  have h2 := ConcreteCategory.congr_hom ((P.singularChainComplexπ
    (ModuleCat.of R R)).comm (n + 1) n)
    ((TopCat.toSSet.obj P.fst).ιChainComplex (R := ModuleCat.of R R) σ (1 : R))
  have h3 : ConcreteCategory.hom (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      (TopCat.toSSet.obj P.fst).ιChainComplex (R := ModuleCat.of R R)
        ((TopCat.toSSet.obj P.fst).δ i σ)) (1 : R) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (TopCat.toSSet.obj P.fst).ιChainComplex
        (R := ModuleCat.of R R) ((TopCat.toSSet.obj P.fst).δ i σ) (1 : R) := by
    change ModuleCat.Hom.hom _ _ = _
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    rfl
  refine h2.trans ((congrArg ((P.singularChainComplexπ (ModuleCat.of R R)).f n)
    (h1.trans h3)).trans ?_)
  refine (map_sum ((P.singularChainComplexπ (ModuleCat.of R R)).f n).hom _ _).trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    map_zsmul ((P.singularChainComplexπ (ModuleCat.of R R)).f n).hom _ _

variable {M : ModuleCat.{u} R}

/-- Linear maps out of the relative singular chains are determined by the values on simplices. -/
theorem unitClass_hom_ext {φ ψ : (P.singularChainComplex (ModuleCat.of R R)).X n ⟶ M}
    (h : ∀ σ, φ (P.unitClass R n σ) = ψ (P.unitClass R n σ)) : φ = ψ := by
  refine (cancel_epi ((P.singularChainComplexπ (ModuleCat.of R R)).f n)).1 ?_
  refine ModuleCat.hom_ext ((TopCat.toSSet.obj P.fst).chainComplex_linearMap_ext fun σ v => ?_)
  have h1 : (TopCat.toSSet.obj P.fst).ιChainComplex (R := ModuleCat.of R R) (n := n) σ v =
      v • (TopCat.toSSet.obj P.fst).ιChainComplex (R := ModuleCat.of R R) σ (1 : R) := by
    refine Eq.trans ?_ (map_smul ((TopCat.toSSet.obj P.fst).ιChainComplex
      (R := ModuleCat.of R R) σ).hom v (1 : R))
    exact congrArg _ (mul_one v).symm
  rw [h1]
  refine (map_smul (((P.singularChainComplexπ (ModuleCat.of R R)).f n ≫ φ).hom) v _).trans
    (Eq.trans (congrArg (v • ·) (h σ)) ?_)
  exact (map_smul (((P.singularChainComplexπ (ModuleCat.of R R)).f n ≫ ψ).hom) v _).symm

/-- Linear maps out of the relative singular chains with prescribed values on simplices. -/
theorem exists_unitClass_eq (b : P.AmbientSimplex n → M) (hb : ∀ σ ∈ P.subSimplices n, b σ = 0) :
    ∃ φ : (P.singularChainComplex (ModuleCat.of R R)).X n ⟶ M, ∀ σ,
      φ (P.unitClass R n σ) = b σ := by
  let X := TopCat.toSSet.obj P.fst
  let k : (X.chainComplex (ModuleCat.of R R)).X n ⟶ M :=
    ModuleCat.ofHom ((Finsupp.linearCombination R b) ∘ₗ
      (X.chainsLinearEquivFinsupp R n).toLinearMap)
  have hk (σ : P.AmbientSimplex n) (v : R) :
      k (X.ιChainComplex (R := ModuleCat.of R R) σ v) = v • b σ := by
    refine (congrArg (Finsupp.linearCombination R b)
      (X.chainsLinearEquivFinsupp_ιChainComplex σ v)).trans ?_
    exact Finsupp.linearCombination_single R v σ
  have hex := (SSetPair.chainComplexXSplitting (ModuleCat.of R R) (toSSetPair.obj P) n).exact
  have h0 : (SSet.chainComplexMap (TopCat.toSSet.map P.map) (ModuleCat.of R R)).f n ≫ k = 0 := by
    refine ModuleCat.hom_ext ((TopCat.toSSet.obj P.snd).chainComplex_linearMap_ext fun τ v => ?_)
    have h1 := ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f _ _
      (TopCat.toSSet.map P.map) (ModuleCat.of R R) τ) v
    refine (congrArg k h1).trans ((hk _ v).trans ?_)
    rw [hb _ ⟨τ, rfl⟩, smul_zero]
    rfl
  have : Epi ((P.singularChainComplexπ (ModuleCat.of R R)).f n) := inferInstance
  obtain ⟨φ, hφ⟩ : ∃ φ : (P.singularChainComplex (ModuleCat.of R R)).X n ⟶ M,
      (P.singularChainComplexπ (ModuleCat.of R R)).f n ≫ φ = k :=
    ⟨hex.desc k h0, hex.g_desc k h0⟩
  exact ⟨φ, fun σ => (ConcreteCategory.congr_hom hφ _).trans ((hk σ 1).trans (one_smul R _))⟩

/-- Homomorphisms out of the integral relative singular chains are determined by the values on
simplices. -/
theorem intClass_hom_ext {B : ModuleCat.{u} ℤ}
    {φ ψ : (P.singularChainComplex (coeffModule IntLift.{u})).X n ⟶ B}
    (h : ∀ σ, φ (P.coeffClass IntLift.{u} n σ 1) = ψ (P.coeffClass IntLift.{u} n σ 1)) : φ = ψ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine DFunLike.congr_fun (coeff_hom_ext (φ := φ.hom.toAddMonoidHom)
    (ψ := ψ.hom.toAddMonoidHom) fun σ k => ?_) x
  exact DFunLike.congr_fun (uliftInt_hom_ext
    (φ := φ.hom.toAddMonoidHom.comp (P.coeffClass IntLift.{u} n σ))
    (ψ := ψ.hom.toAddMonoidHom.comp (P.coeffClass IntLift.{u} n σ)) (h σ)) k

theorem integralCochain_aux (φ : (P.singularChainComplex (ModuleCat.of R R)).X n ⟶ M)
    (σ : P.AmbientSimplex n) (hσ : σ ∈ P.subSimplices n) :
    uliftIntHom.{u} (φ (P.unitClass R n σ)) = 0 := by
  rw [unitClass_eq_zero hσ, map_zero, uliftIntHom_zero]

/-- The integral cochain with the same values on simplices as an `R`-linear cochain. -/
def integralCochain (φ : (P.singularChainComplex (ModuleCat.of R R)).X n ⟶ M) :
    (P.singularChainComplex (coeffModule IntLift.{u})).X n ⟶ ModuleCat.of ℤ M :=
  intHom (coeffLift (fun σ => uliftIntHom.{u} (φ (P.unitClass R n σ))) (integralCochain_aux φ))

theorem integralCochain_class (φ : (P.singularChainComplex (ModuleCat.of R R)).X n ⟶ M)
    (σ : P.AmbientSimplex n) :
    integralCochain φ (P.coeffClass IntLift.{u} n σ 1) = φ (P.unitClass R n σ) :=
  (coeffLift_class _ (integralCochain_aux φ) σ 1).trans (uliftIntHom_one _)

theorem integralCochain_d (φ : (P.singularChainComplex (ModuleCat.of R R)).X n ⟶ M) :
    integralCochain ((P.singularChainComplex (ModuleCat.of R R)).d (n + 1) n ≫ φ) =
      (P.singularChainComplex (coeffModule IntLift.{u})).d (n + 1) n ≫ integralCochain φ :=
  intClass_hom_ext fun σ => by
    refine (integralCochain_class _ σ).trans ?_
    refine (congrArg φ (unitClass_d σ)).trans ((map_sum φ.hom _ _).trans ?_)
    refine Eq.trans ?_ ((congrArg (integralCochain φ) (coeffClass_d σ 1)).trans
      (map_sum (integralCochain φ).hom _ _)).symm
    exact Finset.sum_congr rfl fun i _ => (map_zsmul φ.hom _ _).trans ((congrArg _
      (integralCochain_class φ _).symm).trans (map_zsmul (integralCochain φ).hom _ _).symm)

variable (P M) in
/-- The homomorphisms from the `R`-linear cochains to the integral cochains with the same values on
singular simplices. -/
def integralCochains : AdditiveChainMap (P.singularCochainComplex (ModuleCat.of R R) R M)
    (P.singularCochainComplex (coeffModule IntLift.{u}) ℤ (ModuleCat.of ℤ M)) where
  f n :=
    { toFun := fun φ : (P.singularChainComplex (ModuleCat.of R R)).X n ⟶ M => integralCochain φ
      map_zero' := intClass_hom_ext fun σ => integralCochain_class 0 σ
      map_add' := fun φ ψ => intClass_hom_ext fun σ => (integralCochain_class _ σ).trans
        (congrArg₂ (· + ·) (integralCochain_class φ σ) (integralCochain_class ψ σ)).symm }
  comm i j φ := by
    let φ' : (P.singularChainComplex (ModuleCat.of R R)).X i ⟶ M := φ
    by_cases hij : i + 1 = j
    · subst hij
      exact integralCochain_d φ'
    · change integralCochain ((P.singularChainComplex (ModuleCat.of R R)).d j i ≫ φ') =
        (P.singularChainComplex (coeffModule IntLift.{u})).d j i ≫ integralCochain φ'
      rw [HomologicalComplex.shape _ _ _ hij, HomologicalComplex.shape _ _ _ hij, zero_comp,
        zero_comp]
      exact intClass_hom_ext fun σ => integralCochain_class 0 σ

theorem bijective_integralCochains (n : ℕ) : Function.Bijective ((P.integralCochains M).f n) := by
  constructor
  · intro φ ψ h
    let φ' : (P.singularChainComplex (ModuleCat.of R R)).X n ⟶ M := φ
    let ψ' : (P.singularChainComplex (ModuleCat.of R R)).X n ⟶ M := ψ
    have h : integralCochain φ' = integralCochain ψ' := h
    refine unitClass_hom_ext (φ := φ') (ψ := ψ') fun σ => ?_
    rw [← integralCochain_class, ← integralCochain_class, h]
  · intro χ
    let χ' : (P.singularChainComplex (coeffModule IntLift.{u})).X n ⟶ ModuleCat.of ℤ M := χ
    obtain ⟨φ, hφ⟩ := exists_unitClass_eq (R := R) (M := M)
      (fun σ => χ' (P.coeffClass IntLift.{u} n σ 1)) fun σ hσ =>
        (congrArg χ' (DFunLike.congr_fun (coeffClass_eq_zero hσ) 1)).trans (map_zero χ'.hom)
    exact ⟨φ, intClass_hom_ext fun σ => (integralCochain_class φ σ).trans (hφ σ)⟩

variable (P M) in
/-- **The comparison of `H^n(X, A; M)`** for a module `M` over a ring `R`, computed with `R`-linear
cochains, with the cohomology computed with additive cochains on the integral chains. -/
def integralComparison (n : ℕ) : P.singularCohomology (ModuleCat.of R R) R M n →+
    P.singularCohomology (coeffModule IntLift.{u}) ℤ (ModuleCat.of ℤ M) n :=
  (P.integralCochains M).homologyHom n

theorem bijective_integralComparison (n : ℕ) :
    Function.Bijective (P.integralComparison M n) :=
  (P.integralCochains M).bijective_homologyHom bijective_integralCochains n

theorem integralComparison_naturality {Q : TopPair.{u}} (f : P ⟶ Q) (n : ℕ)
    (x : Q.singularCohomology (ModuleCat.of R R) R M n) :
    P.integralComparison M n (TopPair.singularCohomologyMap f n x) =
      TopPair.singularCohomologyMap f n (Q.integralComparison M n x) :=
  AdditiveChainMap.homologyHom_naturality (Q.integralCochains M) (P.integralCochains M)
    (TopPair.singularCochainComplexMap f) (TopPair.singularCochainComplexMap f)
    (fun i φ => by
      let φ' : (Q.singularChainComplex (ModuleCat.of R R)).X i ⟶ M := φ
      refine intClass_hom_ext fun σ => (integralCochain_class
        ((singularChainComplexMap f (ModuleCat.of R R)).f i ≫ φ') σ).trans ?_
      refine (congrArg φ' (unitClass_map f σ)).trans ((integralCochain_class φ' _).symm.trans ?_)
      exact congrArg (integralCochain φ') (coeffClass_map f σ 1).symm) n x

end TopPair

namespace TopComb

open TopPair GSpacePair

variable {G : Type u} [Group G] {P : GSpacePair G} {n : ℕ} {R : Type u} [CommRing R]
  {M : ModuleCat.{u} R}

theorem translation_toOrbitPair (g : G) : P.translation g ≫ P.toOrbitPair = P.toOrbitPair := by
  ext x
  · exact Quotient.sound (s := MulAction.orbitRel G P.sub) ⟨g, rfl⟩
  · exact Quotient.sound (s := MulAction.orbitRel G P.carrier) ⟨g, rfl⟩

variable [Finite G]

/-- **`π^* : H^n(X/G, A/G; M) → H^n(X, A; M)` is injective** if `|G|` acts bijectively on the
module `M`, for the pairs `(X, A)` for which the comparison of the integral chain complexes is a
quasi-isomorphism, for example relative `G`-complexes. -/
theorem injective_toOrbitPair (h : QuasiIso ((orbitComparison G IntLift).app P))
    (hM : Function.Bijective fun m : M => Nat.card G • m) :
    Function.Injective (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      P.toOrbitPair n) := by
  intro x y hxy
  refine (bijective_integralComparison n).1 (injective_toOrbitPair_int h hM ?_)
  rw [← integralComparison_naturality, hxy, integralComparison_naturality]

/-- **The image of `π^* : H^n(X/G, A/G; M) → H^n(X, A; M)` is the group of invariant elements** if
`|G|` acts bijectively on the module `M`. -/
theorem mem_range_toOrbitPair_iff (h : QuasiIso ((orbitComparison G IntLift).app P))
    (hM : Function.Bijective fun m : M => Nat.card G • m)
    (x : P.toTopPair.singularCohomology (ModuleCat.of R R) R M n) :
    (∃ y : ((orbitPair G).obj P).singularCohomology (ModuleCat.of R R) R M n,
      TopPair.singularCohomologyMap P.toOrbitPair n y = x) ↔
      ∀ g : G, TopPair.singularCohomologyMap (P.translation g) n x = x := by
  constructor
  · rintro ⟨y, rfl⟩ g
    rw [← singularCohomologyMap_comp_apply, translation_toOrbitPair]
  · intro hx
    obtain ⟨z, hz⟩ := mem_range_toOrbitPair_int h hM (P.toTopPair.integralComparison M n x)
      fun g => by rw [← integralComparison_naturality, hx]
    obtain ⟨y, rfl⟩ := (bijective_integralComparison (M := M) n).2 z
    exact ⟨y, (bijective_integralComparison n).1 (by rw [integralComparison_naturality, hz])⟩

end TopComb

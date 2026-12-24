module

public import TopComb.Mackey.OrdinaryTheory.OrbitHomology
public import TopComb.Mackey.OrdinaryTheory.DualCoefficients
public import TauCeti.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.AlgebraicTopology.Cohomology.Relative

/-!
# The cohomology of orbit spaces as Bredon cohomology

The cohomological form of T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (9.9): for an
abelian group `K` and relative `G`-complexes `(X, A)`, the singular cohomology `H^n(X/G, A/G; K)` is
naturally isomorphic to the Bredon cohomology `H^n(X, A; M')`. Here `M'(S) = Hom(Abb(S/G, ℤ), K)`,
that is, `M'(S)` is the group of functions `S/G → K`, where `f^*` is the composition with
`S/G → T/G` and `f_*` is the summation over the fibres with the weights `|C| / |f C|`.

* `projective_of_generators`: a module with free generators, some of which vanish, is projective;
* `homotopyEquiv_orbitComparison`: for relative `G`-complexes the comparison of chain complexes with
  integral coefficients is a chain homotopy equivalence;
* `orbitCohomologyHom`, `orbitCohomologyHom_naturality`, `bijective_orbitCohomologyHom`: the natural
  isomorphism `H^n(X/G, A/G; K) ≅ H^n(X, A; M')`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite HomologicalComplex TopPair

open scoped Classical

namespace TopComb

universe u w

/-- An abelian group with generators `c_i`, `i ∈ I`, such that homomorphisms are determined by their
values on the `c_i`, and such that these values are arbitrary up to the condition that they vanish
for `i ∈ Z`, is projective. -/
theorem projective_of_generators {A : ModuleCat.{w} ℤ} {I : Type*} (c : I → A) (Z : Set I)
    (hc : ∀ i ∈ Z, c i = 0)
    (hext : ∀ {B : ModuleCat.{w} ℤ} (φ ψ : A →+ B), (∀ i, φ (c i) = ψ (c i)) → φ = ψ)
    (hlift : ∀ {B : ModuleCat.{w} ℤ} (b : I → B), (∀ i ∈ Z, b i = 0) →
      ∃ φ : A →+ B, ∀ i, φ (c i) = b i) : Projective A := by
  refine ⟨fun {E X} f e _ => ?_⟩
  have he := (ModuleCat.epi_iff_surjective e).1 inferInstance
  choose s hs using he
  obtain ⟨φ, hφ⟩ := hlift (fun i => if i ∈ Z then 0 else s (f (c i))) fun i hi => ite_eq_left hi
  refine ⟨intHom φ, ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  refine DFunLike.congr_fun (hext (e.hom.toAddMonoidHom.comp φ) f.hom.toAddMonoidHom fun i => ?_) x
  refine (congrArg e (hφ i)).trans ?_
  by_cases hi : i ∈ Z
  · rw [ite_eq_left hi, map_zero]
    exact ((congrArg f (hc i hi)).trans (map_zero _)).symm
  · rw [ite_eq_right hi]
    exact hs _

variable {G : Type u} [Group G] [Finite G]

open GSpacePair

/-- The integers in the universe `u`. -/
abbrev IntLift : Type u := ULift.{u} ℤ

/-- The Mackey functor `S ↦ Abb(S/G, ℤ)`. -/
local notation "𝐙" => MackeyFunctor.orbitFunctions G IntLift

theorem uliftInt_hom_ext {B : Type*} [AddCommGroup B] {φ ψ : IntLift.{u} →+ B}
    (h : φ 1 = ψ 1) : φ = ψ := by
  have h1 : φ.comp AddEquiv.ulift.symm.toAddMonoidHom = ψ.comp AddEquiv.ulift.symm.toAddMonoidHom :=
    AddMonoidHom.ext_int h
  exact AddMonoidHom.ext fun x => DFunLike.congr_fun h1 x.down

/-- The homomorphism from the integers with a given value at `1`. -/
def uliftIntHom {B : Type*} [AddCommGroup B] (b : B) : IntLift.{u} →+ B :=
  (zmultiplesHom B b).comp AddEquiv.ulift.toAddMonoidHom

theorem uliftIntHom_one {B : Type*} [AddCommGroup B] (b : B) : uliftIntHom.{u} b 1 = b :=
  one_zsmul b

theorem uliftIntHom_zero {B : Type*} [AddCommGroup B] : uliftIntHom.{u} (0 : B) = 0 :=
  uliftInt_hom_ext (uliftIntHom_one 0)

instance projective_bredonChains (P : GSpacePair G) (n : ℕ) :
    Projective (((𝐙).bredonChains.obj P).X n) :=
  projective_of_generators (fun C => orbitClass IntLift P n C 1)
    {C | ∃ σ ∈ P.simplexSub n, Quotient.mk _ σ = C}
    (by
      rintro _ ⟨σ, hσ, rfl⟩
      exact DFunLike.congr_fun (orbitClass_eq_zero hσ) 1)
    (fun φ ψ h => orbitClass_hom_ext fun C k => DFunLike.congr_fun
      (uliftInt_hom_ext (φ := φ.comp (orbitClass _ P n C)) (ψ := ψ.comp (orbitClass _ P n C))
        (h C)) k)
    fun b hb => ⟨orbitClassLift (fun C => uliftIntHom (b C)) fun σ hσ => by
        rw [hb _ ⟨σ, hσ, rfl⟩, uliftIntHom_zero],
      fun C => (orbitClassLift_class _ _ C 1).trans (uliftIntHom_one _)⟩

omit [Finite G] in
instance projective_orbitSingularChainsUp (P : GSpacePair G) (n : ℕ) :
    Projective (((orbitSingularChainsUp G IntLift).obj P).X n) :=
  projective_of_generators
    (fun σ => ULift.up (((orbitPair G).obj P).coeffClass IntLift n σ 1))
    (((orbitPair G).obj P).subSimplices n)
    (fun σ hσ => congrArg ULift.up (DFunLike.congr_fun (coeffClass_eq_zero hσ) 1))
    (fun φ ψ h => by
      let up :=
        (AddEquiv.ulift (α := ((orbitSingularChains G IntLift).obj P).X n)).symm.toAddMonoidHom
      have h1 : φ.comp up = ψ.comp up := coeff_hom_ext fun σ k => DFunLike.congr_fun
        (uliftInt_hom_ext (φ := (φ.comp up).comp (((orbitPair G).obj P).coeffClass _ n σ))
          (ψ := (ψ.comp up).comp (((orbitPair G).obj P).coeffClass _ n σ)) (h σ)) k
      exact AddMonoidHom.ext fun x => DFunLike.congr_fun h1 x.down)
    fun b hb => by
      have hz : ∀ σ ∈ ((orbitPair G).obj P).subSimplices n, uliftIntHom.{u} (b σ) = 0 :=
        fun σ hσ => by rw [hb _ hσ, uliftIntHom_zero]
      exact ⟨(coeffLift (fun σ => uliftIntHom (b σ)) hz).comp
          (AddEquiv.ulift (α := ((orbitSingularChains G IntLift).obj P).X n)).toAddMonoidHom,
        fun σ => (coeffLift_class _ hz σ 1).trans (uliftIntHom_one.{u} (b σ))⟩

/-- A quasi-isomorphism `C_*(X, A; M) → C_*(X/G, A/G; ℤ)` is a chain homotopy equivalence. -/
theorem homotopyEquivalences_orbitComparison (P : GSpacePair G)
    (h : QuasiIso ((orbitComparison G IntLift).app P)) :
    homotopyEquivalences _ _ ((orbitComparison G IntLift).app P) :=
  (ChainComplex.quasiIso_iff_of_projective _).1 h

variable (K : Type u) [AddCommGroup K]

/-- The singular cohomology group `H^n(X/G, A/G; K)` of the pair of orbit spaces. -/
abbrev orbitCohomology (n : ℕ) (P : GSpacePair G) : ModuleCat.{u} ℤ :=
  TopPair.singularCohomology ((orbitPair G).obj P) (coeffModule IntLift) ℤ
    (ModuleCat.of ℤ K) n

/-- The homomorphisms of cochains `C^n(X/G, A/G; K) → C^n(X, A; M')`: composition with
`C_n(X, A; Abb(?/G, ℤ)) → C_n(X/G, A/G; ℤ)`. -/
def orbitCochainMap (P : GSpacePair G) :
    AdditiveChainMap (((orbitPair G).obj P).singularCochainComplex (coeffModule IntLift) ℤ
      (ModuleCat.of ℤ K)) (((𝐙).homCoefficients K).bredonCochains.obj (op P)) where
  f n := (𝐙).cochainOfHom K |>.comp
    { toFun := fun φ : ((orbitSingularChains G IntLift).obj P).X n ⟶ ModuleCat.of ℤ K =>
        φ.hom.toAddMonoidHom.comp (orbitComparisonHom IntLift P n)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  comm i j φ := MackeyFunctor.homCochain_ext fun S x m => by
    let φ' : ((orbitSingularChains G IntLift).obj P).X i ⟶ ModuleCat.of ℤ K := φ
    refine Eq.trans ?_ ((𝐙).homCochainValue_d K i j S x m _).symm
    refine Eq.trans ?_ (congrArg (fun y => φ' (orbitComparisonHom IntLift P i y))
      ((𝐙).tensorMk_d j i S x m))
    exact congrArg φ' ((orbitComparisonChainMap IntLift P).comm j i _).symm

/-- **The homomorphisms `H^n(X/G, A/G; K) → H^n(X, A; M')`**, `M'(S) = Hom(Abb(S/G, ℤ), K)`. -/
def orbitCohomologyHom (n : ℕ) (P : GSpacePair G) :
    orbitCohomology K n P →+ (((𝐙).homCoefficients K).bredonCohomology n).obj (op P) :=
  (orbitCochainMap K P).homologyHom n

/-- Naturality of the homomorphisms `H^n(X/G, A/G; K) → H^n(X, A; M')`. -/
theorem orbitCohomologyHom_naturality (n : ℕ) {P Q : GSpacePair G} (f : P ⟶ Q)
    (x : orbitCohomology K n Q) :
    orbitCohomologyHom K n P (TopPair.singularCohomologyMap ((orbitPair G).map f) n x) =
      (((𝐙).homCoefficients K).bredonCohomology n).map f.op (orbitCohomologyHom K n Q x) :=
  AdditiveChainMap.homologyHom_naturality (orbitCochainMap K Q) (orbitCochainMap K P)
    (TopPair.singularCochainComplexMap ((orbitPair G).map f))
    (((𝐙).homCoefficients K).bredonCochains.map f.op)
    (fun i φ => MackeyFunctor.homCochain_ext fun S x m => by
      let φ' : ((orbitSingularChains G IntLift).obj Q).X i ⟶ ModuleCat.of ℤ K := φ
      refine Eq.trans ?_ ((𝐙).homCochainValue_map K f S x m _).symm
      refine Eq.trans ?_ (congrArg (fun y => φ' (orbitComparisonHom IntLift Q i y))
        ((𝐙).tensorMk_mapPair f S x m))
      exact congrArg φ' (orbitComparisonHom_map IntLift f _).symm) n x

/-- The passage of cochains to a larger universe. -/
def uliftCochains (P : GSpacePair G) :
    AdditiveChainMap (((orbitPair G).obj P).singularCochainComplex (coeffModule IntLift) ℤ
      (ModuleCat.of ℤ K)) (homCochains ((orbitSingularChainsUp G IntLift).obj P) K) where
  f n :=
    { toFun := fun φ : ((orbitSingularChains G IntLift).obj P).X n ⟶ ModuleCat.of ℤ K =>
        (ModuleCat.uliftFunctor.{u + 1, u} ℤ).map φ
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  comm _ _ _ := rfl

omit [Finite G] in
theorem bijective_uliftCochains (P : GSpacePair G) (n : ℕ) :
    Function.Bijective ((uliftCochains K P).f n) :=
  ⟨fun _ _ h => (ModuleCat.uliftFunctor.{u + 1, u} ℤ).map_injective h,
    fun φ => (ModuleCat.uliftFunctor.{u + 1, u} ℤ).map_surjective
      (X := ((orbitSingularChains G IntLift).obj P).X n) (Y := ModuleCat.of ℤ K) φ⟩

/-- The homomorphism `H^*(X/G, A/G; K) → H^*(X, A; M')` is an isomorphism whenever the comparison
of chain complexes with integral coefficients is a quasi-isomorphism. -/
theorem bijective_orbitCohomologyHom_of_quasiIso (P : GSpacePair G)
    (h : QuasiIso ((orbitComparison G IntLift).app P)) (n : ℕ) :
    Function.Bijective (orbitCohomologyHom K n P) := by
  let ψ := (TauCeti.ChainComplex.linearYonedaFunctor ℤ (ModuleCat.of ℤ (ULift.{u + 1} K))).map
    ((orbitComparison G IntLift).app P).op
  have hψ : QuasiIso ψ := ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective _ ℤ _
  have h1 : Function.Bijective ((AdditiveChainMap.ofHom ψ).homologyHom n) := by
    have : ⇑((AdditiveChainMap.ofHom ψ).homologyHom n) = homologyMap ψ n :=
      funext (AdditiveChainMap.homologyHom_ofHom ψ n)
    rw [this]
    exact (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  have h2 : ⇑(orbitCohomologyHom K n P) = ⇑(((𝐙).cochainsOfHom K P).homologyHom n) ∘
      ⇑((AdditiveChainMap.ofHom ψ).homologyHom n) ∘ ⇑((uliftCochains K P).homologyHom n) := by
    funext x
    refine Eq.trans ?_ ((AdditiveChainMap.homologyHom_comp ((𝐙).cochainsOfHom K P)
      ((AdditiveChainMap.ofHom ψ).comp (uliftCochains K P)) n x).trans
        (congrArg _ (AdditiveChainMap.homologyHom_comp _ _ n x)))
    rfl
  rw [h2]
  exact (((𝐙).cochainsOfHom K P).bijective_homologyHom (MackeyFunctor.bijective_cochainsOfHom _ K)
    n).comp (h1.comp ((uliftCochains K P).bijective_homologyHom (bijective_uliftCochains K P) n))

variable [TopologicalSpace G] [DiscreteTopology G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {C D : Set X} (L : RelGCWComplex G C D)

/-- **`H^n(X/G, A/G; K) ≅ H^n(X, A; M')` for relative `G`-complexes** (the cohomological form of
tom Dieck, *Transformation Groups*, II (9.9)), where `M'(S) = Hom(Abb(S/G, ℤ), K)`. -/
theorem bijective_orbitCohomologyHom (n : ℕ) :
    Function.Bijective (orbitCohomologyHom K n L.spacePair) :=
  bijective_orbitCohomologyHom_of_quasiIso K _ (quasiIso_orbitComparison L IntLift) n

/-- The isomorphism `H^n(X/G, A/G; K) ≅ H^n(X, A; M')` for relative `G`-complexes. -/
def orbitCohomologyEquiv (n : ℕ) : orbitCohomology K n L.spacePair ≃+
    (((𝐙).homCoefficients K).bredonCohomology n).obj (op L.spacePair) :=
  AddEquiv.ofBijective _ (bijective_orbitCohomologyHom K L n)

end TopComb

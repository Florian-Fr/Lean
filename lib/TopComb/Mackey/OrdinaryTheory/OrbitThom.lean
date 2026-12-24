module

public import TopComb.Mackey.OrdinaryTheory.GysinSequence
public import TopComb.Mackey.OrdinaryTheory.RingCoefficients
public import TopComb.Mackey.OrdinaryTheory.SphereProducts
public import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Isomorphism
public import TauCeti.AlgebraicTopology.Cohomology.Local.Linear
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Complex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The Thom isomorphism for orbit spaces

Let `G` be a finite group, `V ≠ 0` a complex representation of real dimension `r = 2n`, and `X` a
`G`-complex. Let `R` be a commutative ring in which `|G|` is invertible and `M` an `R`-module. The
projection `q : (X × V)/G → X/G` is not a vector bundle in general. Nevertheless there is exactly
one class `t(X) ∈ H^r((X × V)/G, (X × V₀)/G; R)`, `V₀ = V ∖ 0`, which is mapped to the pull-back of
a given generator of `H^r(V, V₀; R)` by the projection `X × V → (X × V)/G`, and

`H^p(X/G; M) → H^{p+r}((X × V)/G, (X × V₀)/G; M)`, `a ↦ q^*a ⌣ t(X)`,

is an isomorphism (T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (9.14), p. 167, with
`(V, V₀)` in place of `(DV, SV)` and `A = ∅`). The exact sequence of the pair becomes the exact
Gysin sequence II (9.15).

* `singularCohomologyMap_smul_representation`: `G` acts trivially on `H^*(V, V₀)`;
* `fibreClass`: the pull-back of a class of `H^r(V, V₀)` to `X × V`; it is invariant;
* `existsUnique_orbitThomClass`, `orbitThomClass`, `orbitThomClass_map`;
* `bijective_orbitThomMap`: the Thom isomorphism;
* `orbitProj_orbitZero`, `orbitZero_orbitProj`: the zero section, which give the Gysin sequence
  with the theorems on `TopPair.eulerCup`, `TopPair.gysinRestrict`, `TopPair.gysinMap`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite TopPair TauCeti Module

namespace TopComb

universe u

open GSpacePair

variable {G : Type u} [Group G] {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousConstSMul G V]

omit [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V] [ContinuousConstSMul G V] in
theorem smulCommClass_real_of_complex [NormedAddCommGroup V] [NormedSpace ℂ V]
    [DistribMulAction G V] [SMulCommClass G ℂ V] : SMulCommClass G ℝ V :=
  ⟨fun g r v => by rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm]⟩

section Fibre

variable (V) in
/-- The action of a group element on a complex representation, as a linear map. -/
def representationMap (g : G) : V →ₗ[ℂ] V where
  toFun v := g • v
  map_add' := smul_add g
  map_smul' c v := smul_comm g c v

omit [FiniteDimensional ℂ V] [ContinuousConstSMul G V] in
theorem det_representationMap_ne_zero (g : G) : (representationMap V g).det ≠ 0 := by
  have h : (representationMap V g).comp (representationMap V g⁻¹) = LinearMap.id :=
    LinearMap.ext fun v => smul_inv_smul g v
  have h1 := congrArg LinearMap.det h
  rw [LinearMap.det_comp, LinearMap.det_id] at h1
  exact left_ne_zero_of_mul_eq_one h1

omit [FiniteDimensional ℂ V] [ContinuousConstSMul G V] in
theorem sign_det_representationMap (g : G) :
    SignType.sign ((representationMap V g).restrictScalars ℝ).det = 1 := by
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact sign_pos (Complex.normSq_pos.2 (det_representationMap_ne_zero g))

variable (V) in
/-- The pair `(V, V₀)` of a representation and its nonzero vectors. -/
abbrev fibrePair : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)

variable (V) in
/-- The action of a group element on the pair `(V, V₀)`. -/
def fibrePairMap (g : G) : fibrePair V ⟶ fibrePair V :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨fun v => g • v, continuous_const_smul g⟩)
    fun _ hv h => hv ((smul_eq_zero_iff_eq g).1 h)

variable {R : Type u} [CommRing R]

/-- **The group acts trivially on `H^*(V, V₀)`** for a complex representation `V`: complex linear
automorphisms preserve the orientation. -/
theorem singularCohomologyMap_smul_representation (g : G) {M : ModuleCat.{u} R} (n : ℕ)
    (w : (fibrePair V).singularCohomology (ModuleCat.of R R) R M n) :
    TopPair.singularCohomologyMap (fibrePairMap V g) n w = w := by
  have : FiniteDimensional ℝ V := inferInstance
  let f : V →L[ℝ] V :=
    ⟨(representationMap V g).restrictScalars ℝ, continuous_const_smul g⟩
  have h := singularCohomologyMap_continuousLinearMap_compl_zero (ModuleCat.of R R) M f
    (fun _ hv h => hv ((smul_eq_zero_iff_eq g).1 h)) n
  have hd : SignType.sign f.det = 1 := sign_det_representationMap g
  rw [hd, SignType.coe_one, one_smul] at h
  exact ConcreteCategory.congr_hom h w

variable (P : GSpacePair G) {r : ℕ}

variable (V) in
/-- The projection `(X × V, X × V₀) → (V, V₀)`. -/
def fibreProj : prodThomPair P.carrier V ⟶ fibrePair V :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) fun _ hx => hx

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
  [ContinuousConstSMul G V] in
theorem fibreProj_apply (x : P.carrier × V) : TopPair.Hom.fst (fibreProj V P) x = x.2 :=
  ofSubsetMap_fst_apply _ _ _

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
theorem fibrePairMap_apply (g : G) (v : V) : TopPair.Hom.fst (fibrePairMap V g) v = g • v :=
  ofSubsetMap_fst_apply _ _ _

/-- The pull-back of a class of `H^r(V, V₀; R)` to `H^r(X × V, X × V₀; R)`. -/
def fibreClass (w : (fibrePair V).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) r) :
    (thomPair V P).toTopPair.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) r :=
  TopPair.singularCohomologyMap (fibreProj V P) r w

variable (w : (fibrePair V).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) r)

theorem translation_fibreClass (g : G) :
    TopPair.singularCohomologyMap ((thomPair V P).translation g) r (fibreClass P w) =
      fibreClass P w := by
  have h : (thomPair V P).translation g ≫ fibreProj V P = fibreProj V P ≫ fibrePairMap V g := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x => ?_)
    refine (fibreProj_apply P (g • x.1, g • x.2)).trans ?_
    exact ((congrArg (TopPair.Hom.fst (fibrePairMap V g)) (fibreProj_apply P x)).trans
      (fibrePairMap_apply g x.2)).symm
  refine (singularCohomologyMap_comp_apply _ _ _ _).symm.trans ?_
  refine (congrArg (fun f => TopPair.singularCohomologyMap f r w) h).trans ?_
  refine (singularCohomologyMap_comp_apply _ _ _ _).trans ?_
  exact congrArg _ (singularCohomologyMap_smul_representation g r w)

end Fibre

section Thom

variable [Finite G] {R : Type u} [CommRing R]

omit [Group G] [Finite G] in
/-- If `|G|` is invertible in a ring, then it acts bijectively on all modules. -/
theorem bijective_card_smul_of_isUnit (hR : IsUnit (Nat.card G : R)) (M : ModuleCat.{u} R) :
    Function.Bijective fun m : M => Nat.card G • m := by
  obtain ⟨c, hc⟩ := hR
  have h : (fun m : M => Nat.card G • m) = fun m => c • m :=
    funext fun m => by rw [Units.smul_def, hc, Nat.cast_smul_eq_nsmul]
  rw [h]
  exact MulAction.bijective c

variable {P Q : GSpacePair G} (hR : IsUnit (Nat.card G : R))
  (hT : QuasiIso ((orbitComparison G IntLift).app (thomPair V P)))
  (hTQ : QuasiIso ((orbitComparison G IntLift).app (thomPair V Q))) {r : ℕ}
  (w : (fibrePair V).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) r)

include hR hT in
/-- **The class `t(X)`**: there is exactly one class in `H^r((X × V)/G, (X × V₀)/G; R)` which is
mapped to the pull-back of `w ∈ H^r(V, V₀; R)` in `H^r(X × V, X × V₀; R)`. -/
theorem existsUnique_orbitThomClass :
    ∃! t : ((orbitPair G).obj (thomPair V P)).singularCohomology (ModuleCat.of R R) R
      (ModuleCat.of R R) r,
      TopPair.singularCohomologyMap (thomPair V P).toOrbitPair r t = fibreClass P w := by
  have hM := bijective_card_smul_of_isUnit hR (ModuleCat.of R R)
  obtain ⟨t, ht⟩ := (mem_range_toOrbitPair_iff hT hM (fibreClass P w)).2
    (translation_fibreClass P w)
  exact ⟨t, ht, fun t' ht' => injective_toOrbitPair hT hM (ht'.trans ht.symm)⟩

/-- The class `t(X) ∈ H^r((X × V)/G, (X × V₀)/G; R)` of a class of `H^r(V, V₀; R)`. -/
def orbitThomClass : ((orbitPair G).obj (thomPair V P)).singularCohomology (ModuleCat.of R R) R
    (ModuleCat.of R R) r :=
  (existsUnique_orbitThomClass hR hT w).choose

theorem toOrbitPair_orbitThomClass :
    TopPair.singularCohomologyMap (thomPair V P).toOrbitPair r (orbitThomClass hR hT w) =
      fibreClass P w :=
  (existsUnique_orbitThomClass hR hT w).choose_spec.1

omit [Finite G] in
theorem toOrbitPair_naturality (f : P ⟶ Q) :
    P.toOrbitPair ≫ (orbitPair G).map f = toTopPairMap f ≫ Q.toOrbitPair :=
  rfl

/-- **Naturality of the classes `t(X)`**. -/
theorem orbitThomClass_map (f : P ⟶ Q) :
    TopPair.singularCohomologyMap ((orbitPair G).map (thomPairMap (V := V) f)) r
      (orbitThomClass hR hTQ w) = orbitThomClass hR hT w := by
  refine (existsUnique_orbitThomClass hR hT w).unique ?_ (toOrbitPair_orbitThomClass hR hT w)
  rw [← singularCohomologyMap_comp_apply, toOrbitPair_naturality,
    singularCohomologyMap_comp_apply, toOrbitPair_orbitThomClass]
  refine (singularCohomologyMap_comp_apply _ _ _ _).symm.trans ?_
  refine congrArg (fun h => TopPair.singularCohomologyMap h r w) ?_
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x => ?_)
  exact (fibreProj_apply Q (f.toMap x.1, x.2)).trans (fibreProj_apply P x).symm

section Absolute

variable {M : ModuleCat.{u} R} {n : ℕ}

variable (P) in
/-- The projection `X → X/G`. -/
def _root_.TopComb.GSpacePair.orbitProjection : TopCat.of P.carrier ⟶ P.orbitSpace :=
  TopPair.Hom.fst P.toOrbitPair

variable (P) in
/-- The action of a group element on the space `X`. -/
def _root_.TopComb.GSpacePair.translationMap (g : G) : TopCat.of P.carrier ⟶ TopCat.of P.carrier :=
  TopPair.Hom.fst (P.translation g)

variable (hP : QuasiIso ((orbitComparison G IntLift).app P)) (hs : P.sub = ∅)
  (hM : Function.Bijective fun m : M => Nat.card G • m)

include hs in
omit [Finite G] in
theorem isEmpty_snd : IsEmpty P.toTopPair.snd ∧ IsEmpty ((orbitPair G).obj P).snd := by
  have h : IsEmpty P.sub := by rw [hs]; infer_instance
  exact ⟨h, ⟨fun x => (Quotient.exists_rep x).elim fun y _ => h.elim y⟩⟩

omit [Finite G] in
theorem bijective_singularCohomologyπ (E : TopPair.{u}) (h : IsEmpty E.snd) :
    Function.Bijective (E.singularCohomologyπ (ModuleCat.of R R) R M n) :=
  (ConcreteCategory.isIso_iff_bijective _).1 inferInstance

omit [Finite G] in
theorem singularCohomologyπ_naturality_apply {E E' : TopPair.{u}} (f : E ⟶ E')
    (x : E'.singularCohomology (ModuleCat.of R R) R M n) :
    TopCat.singularCohomologyMap (TopPair.Hom.fst f) n (E'.singularCohomologyπ _ R M n x) =
      E.singularCohomologyπ _ R M n (TopPair.singularCohomologyMap f n x) :=
  ConcreteCategory.congr_hom (singularCohomologyπ_naturality f n) x

include hP hs hM in
/-- `H^n(X/G; M) → H^n(X; M)` is injective if `|G|` acts bijectively on `M`. -/
theorem injective_orbitProjection :
    Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      P.orbitProjection n) := by
  intro x y hxy
  obtain ⟨x, rfl⟩ := (bijective_singularCohomologyπ _ (isEmpty_snd hs).2).2 x
  obtain ⟨y, rfl⟩ := (bijective_singularCohomologyπ _ (isEmpty_snd hs).2).2 y
  refine congrArg _ (injective_toOrbitPair hP hM
    ((bijective_singularCohomologyπ _ (isEmpty_snd hs).1).1 ?_))
  exact (singularCohomologyπ_naturality_apply P.toOrbitPair x).symm.trans
    (hxy.trans (singularCohomologyπ_naturality_apply P.toOrbitPair y))

include hP hs hM in
/-- The image of `H^n(X/G; M) → H^n(X; M)` contains the invariant elements if `|G|` acts
bijectively on `M`. -/
theorem mem_range_orbitProjection
    (x : (TopCat.of P.carrier).singularCohomology (ModuleCat.of R R) R M n)
    (hx : ∀ g : G, TopCat.singularCohomologyMap (P.translationMap g) n x = x) :
    ∃ y : P.orbitSpace.singularCohomology (ModuleCat.of R R) R M n,
      TopCat.singularCohomologyMap P.orbitProjection n y = x := by
  have hb := bijective_singularCohomologyπ (R := R) (M := M) (n := n) _ (isEmpty_snd hs).1
  obtain ⟨x, rfl⟩ := hb.2 x
  obtain ⟨y, rfl⟩ := (mem_range_toOrbitPair_iff hP hM x).2 fun g => hb.1
    ((singularCohomologyπ_naturality_apply (P.translation g) x).symm.trans (hx g))
  exact ⟨_, singularCohomologyπ_naturality_apply P.toOrbitPair y⟩

end Absolute

section Isomorphism

variable (V P) in
/-- The projection `(X × V)/G → X/G`. -/
def orbitProj : ((orbitPair G).obj (thomPair V P)).fst ⟶ P.orbitSpace :=
  orbitSpaceMap (P := (absSpace G).obj (thomPair V P)) (Q := (absSpace G).obj P)
    (thomPairProj V P)

variable (V P) in
/-- The zero section `X/G → (X × V)/G`. -/
def orbitZero : P.orbitSpace ⟶ ((orbitPair G).obj (thomPair V P)).fst :=
  orbitSpaceMap (P := (absSpace G).obj P) (Q := (absSpace G).obj (thomPair V P))
    ⟨⟨fun x => (x, 0), by fun_prop⟩, fun g _ => Prod.ext rfl (smul_zero g).symm,
      fun h => h.elim⟩

variable (M : ModuleCat.{u} R)

omit [Finite G] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
theorem orbitZero_orbitProj (n : ℕ) (b : P.orbitSpace.singularCohomology (ModuleCat.of R R) R M n) :
    TopCat.singularCohomologyMap (orbitZero V P) n
      (TopCat.singularCohomologyMap (orbitProj V P) n b) = b := by
  have h : orbitZero V P ≫ orbitProj V P = 𝟙 _ := by
    ext x
    induction x using Quotient.inductionOn with
    | h x => rfl
  rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, h,
    TopCat.singularCohomologyMap_id]
  rfl

omit [Finite G] [FiniteDimensional ℂ V] in
/-- The zero section and the projection induce inverse isomorphisms on cohomology. -/
theorem orbitProj_orbitZero (n : ℕ) (x : ((orbitPair G).obj (thomPair V P)).fst.singularCohomology
    (ModuleCat.of R R) R M n) :
    TopCat.singularCohomologyMap (orbitProj V P) n
      (TopCat.singularCohomologyMap (orbitZero V P) n x) = x := by
  let z : (absSpace G).obj P ⟶ (absSpace G).obj (thomPair V P) :=
    ⟨⟨fun x => (x, 0), by fun_prop⟩, fun g _ => Prod.ext rfl (smul_zero g).symm, fun h => h.elim⟩
  have hc := smulCommClass_real_of_complex (G := G) (V := V)
  have h : GHomotopic (thomPairProj V P ≫ z) (𝟙 ((absSpace G).obj (thomPair V P))) := by
    refine ⟨⟨⟨fun x => (x.1.1, (x.2 : ℝ) • x.1.2), ?_⟩, fun g x => ?_, fun hx => hx⟩, ?_, ?_⟩
    · exact (continuous_fst.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_snd).smul (continuous_snd.comp continuous_fst))
    · exact Prod.ext rfl (smul_comm g (x.2 : ℝ) x.1.2).symm
    · exact hom_ext fun x => Prod.ext rfl (zero_smul ℝ x.2)
    · exact hom_ext fun x => Prod.ext rfl (one_smul ℝ x.2)
  obtain ⟨H⟩ := h.orbitPair_homotopic
  have h1 := ConcreteCategory.congr_hom (TopCat.Homotopy.congr_singularCohomologyMap H.fst
    (ModuleCat.of R R) R M n) x
  have h2 : TopPair.Hom.fst ((orbitPair G).map (thomPairProj V P ≫ z)) =
      orbitProj V P ≫ orbitZero V P := by
    ext x
    induction x using Quotient.inductionOn with
    | h x => rfl
  have h3 : TopPair.Hom.fst ((orbitPair G).map (𝟙 ((absSpace G).obj (thomPair V P)))) = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  refine Eq.trans ?_ (h1.trans ?_)
  · refine Eq.trans ?_ (congrArg (fun f => TopCat.singularCohomologyMap f n x) h2.symm)
    exact (ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMap_comp (orbitProj V P) (orbitZero V P) n) x).symm
  · refine (congrArg (fun f => TopCat.singularCohomologyMap f n x) h3).trans ?_
    exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ n) x

omit [Finite G] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
theorem toOrbitPair_orbitProj : TopPair.Hom.fst (thomPair V P).toOrbitPair ≫ orbitProj V P =
    prodThomPairProj P.carrier V ≫ P.orbitProjection := by
  refine TopCat.ext fun x => ?_
  exact congrArg (P.orbitProjection) (prodThomPairProj_apply (B := P.carrier) (F := V) x).symm

omit [Finite G] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
theorem translation_prodThomPairProj (g : G) :
    TopPair.Hom.fst ((thomPair V P).translation g) ≫ prodThomPairProj P.carrier V =
      prodThomPairProj P.carrier V ≫ P.translationMap g := by
  refine TopCat.ext fun x => ?_
  refine (prodThomPairProj_apply (B := P.carrier) (F := V) (g • x.1, g • x.2)).trans ?_
  exact congrArg (P.translationMap g) (prodThomPairProj_apply (B := P.carrier) (F := V) x).symm

omit [Finite G] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
/-- The generators of `H^r(V, V₀; R)` give isomorphisms
`H^p(X; M) → H^{p+r}(X × V, X × V₀; M)`. -/
theorem bijective_pullbackCup_fibreClass (hV : 1 ≤ finrank ℂ V)
    (w : (fibrePair V).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) (finrank ℝ V))
    (hw : Submodule.span R {w} = ⊤) (P : GSpacePair G) {p m : ℕ} (h : p + finrank ℝ V = m) :
    Function.Bijective ((prodThomPair P.carrier V).pullbackCup M (prodThomPairProj P.carrier V)
      _ p m h (fibreClass P w)) := by
  have hF : 2 ≤ finrank ℝ V := by rw [finrank_real_of_complex]; omega
  refine bijective_pullbackCup_prodThomPair M hF _ (fun b => ?_) h
  have h1 : prodThomPairFiberMap V b ≫ fibreProj V P = 𝟙 _ := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun (x : V) => ?_)
    exact (congrArg (TopPair.Hom.fst (fibreProj V P))
      (prodThomPairFiberMap_fst_apply (F := V) b x)).trans (fibreProj_apply (V := V) P (b, x))
  have h2 : TopPair.singularCohomologyMap (prodThomPairFiberMap V b) (finrank ℝ V)
      (fibreClass P w) = w := by
    refine (singularCohomologyMap_comp_apply _ _ _ _).symm.trans ?_
    rw [h1, singularCohomologyMap_id]
    rfl
  rw [h2, hw]

variable (hP : QuasiIso ((orbitComparison G IntLift).app P)) (hs : P.sub = ∅)

include hP hs in
/-- **The Thom isomorphism for orbit spaces** (tom Dieck, *Transformation Groups*, II (9.14)): for
a finite group `G`, a complex representation `V ≠ 0` of real dimension `r`, a commutative ring `R`
in which `|G|` is invertible, an `R`-module `M`, and a `G`-space `X` for which the comparisons of
the chain complexes of `X` and `(X × V, X × V₀)` are quasi-isomorphisms, the homomorphism
`H^p(X/G; M) → H^{p+r}((X × V)/G, (X × V₀)/G; M)`, `a ↦ q^*a ⌣ t(X)`, is an isomorphism. -/
theorem bijective_orbitThomMap (hV : 1 ≤ finrank ℂ V)
    (w : (fibrePair V).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) (finrank ℝ V))
    (hw : Submodule.span R {w} = ⊤) {p m : ℕ} (h : p + finrank ℝ V = m) :
    Function.Bijective (((orbitPair G).obj (thomPair V P)).pullbackCup M (orbitProj V P)
      _ p m h (orbitThomClass hR hT w)) := by
  let E := (orbitPair G).obj (thomPair V P)
  let Φ := E.pullbackCup M (orbitProj V P) _ p m h (orbitThomClass hR hT w)
  let Ψ := (prodThomPair P.carrier V).pullbackCup M (prodThomPairProj P.carrier V) _ p m h
    (fibreClass P w)
  have hΨ : Function.Bijective Ψ := bijective_pullbackCup_fibreClass M hV w hw P h
  have hM := bijective_card_smul_of_isUnit hR M
  -- the two Thom maps commute with the projections onto the orbit spaces
  have hc (a : P.orbitSpace.singularCohomology (ModuleCat.of R R) R M p) :
      Ψ (TopCat.singularCohomologyMap P.orbitProjection p a) =
        TopPair.singularCohomologyMap (thomPair V P).toOrbitPair m (Φ a) := by
    refine Eq.trans ?_ (TopPair.pullbackCup_naturality (thomPair V P).toOrbitPair
      (prodThomPairProj P.carrier V) (orbitProj V P) P.orbitProjection toOrbitPair_orbitProj h
      (orbitThomClass hR hT w) a)
    exact congrArg (fun u => (prodThomPair P.carrier V).pullbackCup M (prodThomPairProj P.carrier V)
      _ p m h u (TopCat.singularCohomologyMap P.orbitProjection p a))
      (toOrbitPair_orbitThomClass hR hT w).symm
  -- the Thom map of the product is equivariant
  have he (g : G) (a : (TopCat.of P.carrier).singularCohomology (ModuleCat.of R R) R M p) :
      Ψ (TopCat.singularCohomologyMap (P.translationMap g) p a) =
        TopPair.singularCohomologyMap ((thomPair V P).translation g) m (Ψ a) := by
    refine Eq.trans ?_ (TopPair.pullbackCup_naturality ((thomPair V P).translation g)
      (prodThomPairProj P.carrier V) (prodThomPairProj P.carrier V) (P.translationMap g)
      (translation_prodThomPairProj g) h
      (fibreClass P w) a)
    exact congrArg (fun u => (prodThomPair P.carrier V).pullbackCup M (prodThomPairProj P.carrier V)
      _ p m h u (TopCat.singularCohomologyMap (P.translationMap g) p a))
      (translation_fibreClass P w g).symm
  constructor
  · intro a b hab
    refine injective_orbitProjection hP hs hM (hΨ.1 ?_)
    rw [hc, hc]
    exact congrArg _ hab
  · intro y
    obtain ⟨a', ha'⟩ := hΨ.2 (TopPair.singularCohomologyMap (thomPair V P).toOrbitPair m y)
    have hinv := (mem_range_toOrbitPair_iff hT hM _).1 ⟨y, rfl⟩
    obtain ⟨a, rfl⟩ := mem_range_orbitProjection hP hs hM a' fun g => hΨ.1 (by
      rw [he, ha']
      exact hinv g)
    exact ⟨a, injective_toOrbitPair hT hM ((hc a).symm.trans ha')⟩

end Isomorphism

end Thom

end TopComb

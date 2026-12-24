module

public import TopComb.SerreSecondPage.BalancedClasses
public import TopComb.SerreCollapse.OneSkeleton
public import Mathlib.RepresentationTheory.Rep.Basic

/-!
# The theory of the balanced products on discrete spaces

Let `(X, A)` be a pair of a `G`-space and an invariant subset, for a discrete group `G`. For a
`G`-space `Y` and `y ∈ Y` the map `x ↦ [y, x]` induces the restriction
`TopComb.fiberRes y : hⁿ(Y) → Hⁿ(X, A; k)` of the theory `TopComb.balancedTheory A k` to the fibre.
The restrictions satisfy `fiberRes (g y) = g · fiberRes y` for the representation
`TopComb.pairRep A k n` of `G` on `Hⁿ(X, A; k)`, in which `g` acts as `(l_g⁻¹)^*`. If `Y` is
discrete with free action, `hⁿ(Y)` is the group of equivariant functions `Y → Hⁿ(X, A; k)`
(`TopComb.eq_zero_of_fiberRes_eq_zero`, `TopComb.exists_fiberRes_eq`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial Set Topology TauCeti HomologicalComplex

namespace TopComb

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
  (A : SubMulAction G X) (k : Type) [CommRing k]

/-- The cohomology `Hⁿ(X, A; k)`. -/
abbrev pairCohomology (n : ℕ) : ModuleCat k :=
  (TopPair.ofSubset (X := TopCat.of X) (A : Set X)).singularCohomology (ModuleCat.of k k) k
    (ModuleCat.of k k) n

/-- The pair `(Y ×_G X, Y ×_G A)`. -/
abbrev fiberSubPair (P : GSpacePair G) : TopPair.{0} := TopPair.ofSubset (balancedFiberSub A P)

/-! ### Spaces with empty subspace -/

/-- A cochain on the simplices of `Y ×_G X` relative to `Y ×_G A` and `B ×_G X` as a relative
cochain of `(Y ×_G X, Y ×_G A)`. -/
def cochainToPair (P : GSpacePair G) (n : ℕ) : (balancedCochains A k P).X n →+
    ((fiberSubPair A P).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).X n where
  toFun z := (SSetPair.chainComplexMap (ofSubsetToUnionPair (balancedFiberSub A P) true subset_rfl
    (S := balancedBaseSub X P)) (ModuleCat.of k k)).f n ≫
      (show ((balancedChains A k).obj P).X n ⟶ ModuleCat.of k k from z)
  map_zero' := comp_zero
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _

theorem cochainToPair_d (P : GSpacePair G) (n m : ℕ) (z : (balancedCochains A k P).X n) :
    cochainToPair A k P m ((balancedCochains A k P).d n m z) =
      ((fiberSubPair A P).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).d n m
        (cochainToPair A k P n z) := by
  let φ := SSetPair.chainComplexMap (ofSubsetToUnionPair (balancedFiberSub A P) true subset_rfl
    (S := balancedBaseSub X P)) (ModuleCat.of k k)
  let z' : ((balancedChains A k).obj P).X n ⟶ ModuleCat.of k k := z
  change φ.f m ≫ ((balancedChains A k).obj P).d m n ≫ z' = _ ≫ φ.f n ≫ z'
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ z') (φ.comm m n)).trans (Category.assoc _ _ _))

theorem bijective_cochainToPair {P : GSpacePair G} (hP : P.sub = ∅) (n : ℕ) :
    Function.Bijective (cochainToPair A k P n) := by
  have h₀ := balancedBaseSub_eq_empty (X := X) hP
  have := isIso_ofSubsetToUnionPair (ModuleCat.of k k) (balancedFiberSub A P) true subset_rfl
    subset_rfl (S := balancedBaseSub X P) (by rw [h₀]; exact empty_subset _)
  let φ : ((fiberSubPair A P).singularChainComplex (ModuleCat.of k k)).X n ⟶
      ((balancedChains A k).obj P).X n := (SSetPair.chainComplexMap (ofSubsetToUnionPair
    (balancedFiberSub A P) true subset_rfl (S := balancedBaseSub X P)) (ModuleCat.of k k)).f n
  have h₁ : IsIso φ := Functor.map_isIso (HomologicalComplex.eval (ModuleCat k) _ n)
    (SSetPair.chainComplexMap (ofSubsetToUnionPair (balancedFiberSub A P) true subset_rfl
      (S := balancedBaseSub X P)) (ModuleCat.of k k))
  exact ⟨fun z z' h ↦ (cancel_epi φ).1 h, fun z ↦ ⟨inv φ ≫ z, IsIso.hom_inv_id_assoc φ z⟩⟩

variable {A k}

/-- The map of pairs `(Y ×_G X, Y ×_G A) → (Y' ×_G X, Y' ×_G A)` of a `G`-map `Y → Y'`. -/
def fiberSubMap (A : SubMulAction G X) {P Q : GSpacePair G} (f : P ⟶ Q) :
    fiberSubPair A P ⟶ fiberSubPair A Q :=
  TopPair.ofSubsetMap (balancedMap X f) (mapsTo_balancedFiberSub A f)

theorem cochainToPair_pull {P Q : GSpacePair G} (f : P ⟶ Q) {n : ℕ}
    (z : (balancedCochains A k Q).X n) :
    cochainToPair A k P n (cochainPull f n z) =
      (TopPair.singularCochainComplexMap (fiberSubMap A f)).f n (cochainToPair A k Q n z) := by
  have h := congrArg (fun φ ↦ (SSetPair.chainComplexMap φ (ModuleCat.of k k)).f n)
    (ofSubsetToUnionPair_naturality true subset_rfl subset_rfl (balancedMap X f)
      (mapsTo_balancedFiberSub A f) (mapsTo_balancedBaseSub f) (mapsTo_balancedFiberSub A f))
  have h₁ := (congrArg (fun φ ↦ HomologicalComplex.Hom.f φ n) (Functor.map_comp
    ((SSetPair.chainComplexFunctor _).obj (ModuleCat.of k k)) _ _)).symm.trans
      (h.trans (congrArg (fun φ ↦ HomologicalComplex.Hom.f φ n) (Functor.map_comp
        ((SSetPair.chainComplexFunctor _).obj (ModuleCat.of k k)) _ _)))
  let z' : ((balancedChains A k).obj Q).X n ⟶ ModuleCat.of k k := z
  refine (Category.assoc _ _ z').symm.trans ((congrArg (· ≫ z') h₁.symm).trans ?_)
  exact Category.assoc _ _ z'

variable [ContinuousConstSMul G X]

/-- The homomorphism from the theory of the balanced products to the cohomology of
`(Y ×_G X, Y ×_G A)`. -/
def absoluteClass (P : GSpacePair G) (n : ℕ) : ((balancedTheory A k).h (n : ℤ)).obj (op P) →+
    (fiberSubPair A P).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n :=
  homologyAddMap (K := balancedCochains A k P) (cochainToPair A k P) (cochainToPair_d A k P) n

theorem absoluteClass_balancedClass {P : GSpacePair G} {n : ℕ} (z : (balancedCochains A k P).X n)
    (hz : (balancedCochains A k P).d n (n + 1) z = 0) :
    absoluteClass P n (balancedClass z hz) = kerClass (cochainToPair A k P n z)
      (d_addMap_eq_zero (cochainToPair A k P) (cochainToPair_d A k P) hz) :=
  homologyAddMap_kerClass (cochainToPair A k P) (cochainToPair_d A k P) z hz

theorem bijective_absoluteClass {P : GSpacePair G} (hP : P.sub = ∅) (n : ℕ) :
    Function.Bijective (absoluteClass (A := A) (k := k) P n) :=
  bijective_homologyAddMap (cochainToPair A k P) (cochainToPair_d A k P)
    (bijective_cochainToPair A k hP) n

theorem absoluteClass_pull {P Q : GSpacePair G} (f : P ⟶ Q) {n : ℕ}
    (c : ((balancedTheory A k).h (n : ℤ)).obj (op Q)) :
    absoluteClass P n ((balancedTheory A k).pull n f c) =
      TopPair.singularCohomologyMap (fiberSubMap A f) n (absoluteClass Q n c) := by
  obtain ⟨z, hz, rfl⟩ := exists_balancedClass c
  rw [pull_balancedClass, absoluteClass_balancedClass, absoluteClass_balancedClass]
  exact (kerClass_congr (cochainToPair_pull f z) _).trans (homologyMap_kerClass _ _ _).symm

theorem absoluteClass_scalar (r : k) {P : GSpacePair G} {n : ℕ}
    (c : ((balancedTheory A k).h (n : ℤ)).obj (op P)) :
    absoluteClass P n ((balancedScalar A r).app n P c) = r • absoluteClass P n c := by
  obtain ⟨z, hz, rfl⟩ := exists_balancedClass c
  rw [balancedScalar_class, absoluteClass_balancedClass, absoluteClass_balancedClass]
  have h := d_addMap_eq_zero (cochainToPair A k P) (cochainToPair_d A k P) hz
  have h₁ : cochainToPair A k P n (cochainSmul r P n z) = r • cochainToPair A k P n z :=
    Linear.comp_smul _ _ _ _ r (show ((balancedChains A k).obj P).X n ⟶ ModuleCat.of k k from z)
  exact (kerClass_congr h₁ _).trans (kerClass_smul r h _)

/-! ### Restriction to the fibres -/

omit [ContinuousConstSMul G X] in
theorem continuous_balancedMk_right (P : GSpacePair G) (y : P.carrier) :
    Continuous fun x : X ↦ balancedMk P y x :=
  (continuous_balancedMk P).comp (continuous_const.prodMk continuous_id)

/-- The inclusion `x ↦ [y, x]` of the fibre `(X, A)`. -/
def fiberPairMap (A : SubMulAction G X) (P : GSpacePair G) (y : P.carrier) :
    TopPair.ofSubset (X := TopCat.of X) (A : Set X) ⟶ fiberSubPair A P :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨fun x : X ↦ balancedMk P y x, continuous_balancedMk_right P y⟩)
    fun x hx ↦ ⟨y, x, hx, rfl⟩

omit [ContinuousConstSMul G X] in
theorem fiberPairMap_fst_apply (P : GSpacePair G) (y : P.carrier) (x : X) :
    TopPair.Hom.fst (fiberPairMap A P y) x = balancedMk P y x :=
  TopPair.ofSubsetMap_fst_apply ..

omit [ContinuousConstSMul G X] in
theorem fiberPairMap_comp {P Q : GSpacePair G} (f : P ⟶ Q) (y : P.carrier) :
    fiberPairMap A P y ≫ fiberSubMap A f = fiberPairMap A Q (f.toMap y) :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
    let x' : X := x
    refine (congrArg (TopPair.Hom.fst (fiberSubMap A f)) (fiberPairMap_fst_apply P y x')).trans ?_
    exact (TopPair.ofSubsetMap_fst_apply (balancedMap X f) (mapsTo_balancedFiberSub A f) _).trans
      (fiberPairMap_fst_apply Q _ x').symm)

theorem fiberPairMap_smul (P : GSpacePair G) (g : G) (y : P.carrier) :
    fiberPairMap A P (g • y) = smulPairMap A g⁻¹ ≫ fiberPairMap A P y :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
    let x' : X := x
    refine (fiberPairMap_fst_apply P _ x').trans ?_
    refine Eq.trans ?_ (congrArg (TopPair.Hom.fst (fiberPairMap A P y))
      (smulPairMap_fst_apply A g⁻¹ x')).symm
    refine Eq.trans ?_ (fiberPairMap_fst_apply P y (g⁻¹ • x')).symm
    exact balancedMk_eq_iff.2 ⟨g, rfl, smul_inv_smul g x'⟩)

/-- **The restriction to the fibre** over `y ∈ Y`. -/
def fiberRes (P : GSpacePair G) (y : P.carrier) (n : ℕ) :
    ((balancedTheory A k).h (n : ℤ)).obj (op P) →+ pairCohomology A k n :=
  (TopPair.singularCohomologyMap (fiberPairMap A P y) n).hom.toAddMonoidHom.comp
    (absoluteClass P n)

theorem fiberRes_apply (P : GSpacePair G) (y : P.carrier) {n : ℕ}
    (c : ((balancedTheory A k).h (n : ℤ)).obj (op P)) : fiberRes P y n c =
      TopPair.singularCohomologyMap (fiberPairMap A P y) n (absoluteClass P n c) := rfl

theorem fiberRes_pull {P Q : GSpacePair G} (f : P ⟶ Q) (y : P.carrier) {n : ℕ}
    (c : ((balancedTheory A k).h (n : ℤ)).obj (op Q)) :
    fiberRes P y n ((balancedTheory A k).pull n f c) = fiberRes Q (f.toMap y) n c := by
  rw [fiberRes_apply, absoluteClass_pull, ← TopPair.singularCohomologyMap_comp_apply,
    fiberPairMap_comp, fiberRes_apply]

theorem fiberRes_scalar (r : k) (P : GSpacePair G) (y : P.carrier) {n : ℕ}
    (c : ((balancedTheory A k).h (n : ℤ)).obj (op P)) :
    fiberRes P y n ((balancedScalar A r).app n P c) = r • fiberRes P y n c := by
  rw [fiberRes_apply, absoluteClass_scalar, map_smul, fiberRes_apply]

variable (A k) in
/-- **The representation of `G` on `Hⁿ(X, A; k)`**: `g` acts as `(l_g⁻¹)^*`, where
`l_g x = g x`. -/
def pairRepresentation (n : ℕ) : Representation k G (pairCohomology A k n) where
  toFun g := (TopPair.singularCohomologyMap (smulPairMap A g⁻¹) n).hom
  map_one' := by
    have h : smulPairMap A (1 : G)⁻¹ = 𝟙 _ := TopPair.hom_ext_of_fst _ (TopCat.ext fun (x : X) ↦
      (smulPairMap_fst_apply A _ x).trans (by rw [inv_one]; exact one_smul G x))
    rw [h, TopPair.singularCohomologyMap_id]
    rfl
  map_mul' g h := by
    have h₁ : smulPairMap A (g * h)⁻¹ = smulPairMap A g⁻¹ ≫ smulPairMap A h⁻¹ :=
      TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
        let x' : X := x
        refine (smulPairMap_fst_apply A _ x').trans ?_
        refine Eq.trans ?_ (congrArg (TopPair.Hom.fst (smulPairMap A h⁻¹))
          (smulPairMap_fst_apply A g⁻¹ x')).symm
        refine Eq.trans ?_ (smulPairMap_fst_apply A h⁻¹ (g⁻¹ • x')).symm
        exact (congrArg (· • x') (mul_inv_rev g h)).trans (mul_smul h⁻¹ g⁻¹ x'))
    rw [h₁, TopPair.singularCohomologyMap_comp]
    rfl

variable (A k) in
/-- **The coefficient module** `Hⁿ(X, A; k)` as a representation of `G`. -/
abbrev pairRep (n : ℕ) : Rep k G := Rep.of (pairRepresentation A k n)

theorem pairRepresentation_apply (n : ℕ) (g : G) (u : pairCohomology A k n) :
    pairRepresentation A k n g u = TopPair.singularCohomologyMap (smulPairMap A g⁻¹) n u := rfl

/-- **Equivariance** of the restrictions to the fibres. -/
theorem fiberRes_smul (P : GSpacePair G) (g : G) (y : P.carrier) {n : ℕ}
    (c : ((balancedTheory A k).h (n : ℤ)).obj (op P)) :
    fiberRes P (g • y) n c = pairRepresentation A k n g (fiberRes P y n c) := by
  rw [fiberRes_apply, fiberPairMap_smul, TopPair.singularCohomologyMap_comp_apply]
  rfl

/-! ### Discrete spaces with free action -/

section Discrete

variable (P : GSpacePair G) [DiscreteTopology P.carrier]
  (hfree : ∀ (g : G) (y : P.carrier), g • y = y → g = 1)

/-- A representative of an orbit. -/
def orbitRepr (r : MulAction.orbitRel.Quotient G P.carrier) : P.carrier := r.out

omit [DiscreteTopology P.carrier] in
theorem exists_smul_orbitRepr (y : P.carrier) : ∃ (r : _) (g : G), g • orbitRepr P r = y := by
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (MulAction.orbitRel G P.carrier |>.symm
    (Quotient.mk_out (s := MulAction.orbitRel G P.carrier) y))
  exact ⟨_, g, hg⟩

variable (A) in
/-- The map of pairs of the disjoint union over the orbits of `Y` to `(Y ×_G X, Y ×_G A)`. -/
def orbitsPairMap : TopPair.sigma (fun _ : MulAction.orbitRel.Quotient G P.carrier ↦
    TopPair.ofSubset (X := TopCat.of X) (A : Set X)) ⟶ fiberSubPair A P :=
  Cofan.IsColimit.desc (TopPair.sigmaCofanIsColimit _) fun r ↦ fiberPairMap A P (orbitRepr P r)

theorem isOpenMap_balancedMk_right (y : P.carrier) :
    IsOpenMap fun x : X ↦ balancedMk P y x := by
  intro U hU
  have h := (isOpenQuotientMap_balancedMk (X := X) P).isOpenMap _
    ((isOpen_discrete {y}).prod hU)
  convert h using 1
  ext w
  simp

include hfree in
theorem isIso_orbitsPairMap : IsIso (orbitsPairMap A P) := by
  have hf (r) (x : X) : TopPair.Hom.fst (orbitsPairMap A P) ⟨r, x⟩ =
      balancedMk P (orbitRepr P r) x :=
    (TopPair.sigmaCofanIsColimit_desc_fst_apply _ _ _).trans (fiberPairMap_fst_apply ..)
  have hinj : Function.Injective (TopPair.Hom.fst (orbitsPairMap A P)) := by
    rintro ⟨r, x⟩ ⟨r', x'⟩ h
    obtain ⟨g, hg, hx⟩ := balancedMk_eq_iff.1 ((hf r x).symm.trans (h.trans (hf r' x')))
    have hr : r = r' := by
      rw [← Quotient.out_eq r, ← Quotient.out_eq r']
      exact Quotient.sound ⟨g, hg⟩
    subst hr
    obtain rfl := hfree g _ hg
    exact Sigma.ext rfl (heq_of_eq ((one_smul G _).symm.trans hx).symm)
  have hsurj : Function.Surjective (TopPair.Hom.fst (orbitsPairMap A P)) := by
    intro w
    obtain ⟨y, x, rfl⟩ := balancedMk_surjective P w
    obtain ⟨r, g, rfl⟩ := exists_smul_orbitRepr P y
    refine ⟨⟨r, g⁻¹ • x⟩, (hf r _).trans ?_⟩
    refine (balancedMk_smul P g _ _).symm.trans ?_
    rw [smul_inv_smul]
  have hopen : IsOpenMap (TopPair.Hom.fst (orbitsPairMap A P)) := by
    refine isOpenMap_sigma.2 fun r ↦ ?_
    have := isOpenMap_balancedMk_right (X := X) P (orbitRepr P r)
    exact (funext (hf r) : _ = _) ▸ this
  have : IsIso (TopPair.Hom.fst (orbitsPairMap A P)) :=
    TopCat.isIso_of_bijective_of_isOpenMap _ ⟨hinj, hsurj⟩ hopen
  refine TopPair.isIso_of_isIso_fst_of_surjective_snd _ ?_
  rintro ⟨w, hw⟩
  obtain ⟨⟨r, x⟩, rfl⟩ := hsurj w
  have hx : x ∈ A := (balancedMk_mem_fiberSub A).1 (hf r x ▸ hw)
  exact ⟨⟨r, ⟨x, hx⟩⟩, (fiberSubPair A P).isEmbedding_map.injective
    (TopPair.Hom.w_apply (orbitsPairMap A P) ⟨r, ⟨x, hx⟩⟩)⟩

omit [ContinuousConstSMul G X] [DiscreteTopology P.carrier] in
theorem sigmaι_orbitsPairMap (r : MulAction.orbitRel.Quotient G P.carrier) :
    TopPair.sigmaι _ r ≫ orbitsPairMap A P = fiberPairMap A P (orbitRepr P r) :=
  Cofan.IsColimit.fac (TopPair.sigmaCofanIsColimit _) _ r

include hfree in
theorem bijective_orbitsPairMap (n : ℕ) : Function.Bijective (TopPair.singularCohomologyMap
    (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) (orbitsPairMap A P) n) := by
  have := isIso_orbitsPairMap (A := A) P hfree
  let e := asIso (orbitsPairMap A P)
  refine Function.bijective_iff_has_inverse.2 ⟨TopPair.singularCohomologyMap e.inv n,
    fun c ↦ ?_, fun c ↦ ?_⟩
  · refine (TopPair.singularCohomologyMap_comp_apply e.inv e.hom n c).symm.trans ?_
    rw [e.inv_hom_id, TopPair.singularCohomologyMap_id]
    rfl
  · refine (TopPair.singularCohomologyMap_comp_apply e.hom e.inv n c).symm.trans ?_
    rw [e.hom_inv_id, TopPair.singularCohomologyMap_id]
    rfl

omit [DiscreteTopology P.carrier] in
theorem sigmaι_orbitsPairMap_apply (r : MulAction.orbitRel.Quotient G P.carrier) {n : ℕ}
    (c : ((balancedTheory A k).h (n : ℤ)).obj (op P)) :
    TopPair.singularCohomologyMap (TopPair.sigmaι _ r) n
        (TopPair.singularCohomologyMap (orbitsPairMap A P) n (absoluteClass P n c)) =
      fiberRes P (orbitRepr P r) n c := by
  rw [← TopPair.singularCohomologyMap_comp_apply, sigmaι_orbitsPairMap]
  rfl

include hfree in
/-- A class on a discrete space with free action is determined by its restrictions to the fibres. -/
theorem eq_zero_of_fiberRes_eq_zero (hP : P.sub = ∅) {n : ℕ}
    (c : ((balancedTheory A k).h (n : ℤ)).obj (op P)) (hc : ∀ y, fiberRes P y n c = 0) :
    c = 0 := by
  refine (bijective_absoluteClass hP n).1 (Eq.trans ?_ (map_zero _).symm)
  refine (bijective_orbitsPairMap (k := k) P hfree n).1 (Eq.trans ?_ (map_zero _).symm)
  refine Concrete.isLimit_ext _ (TopPair.isLimitFanSingularCohomology _ (ModuleCat.{0} k)
    (ModuleCat.of k k) k (ModuleCat.of k k) n) _ _ fun ⟨r⟩ ↦ ?_
  exact (sigmaι_orbitsPairMap_apply P r c).trans ((hc _).trans (map_zero _).symm)

include hfree in
/-- **Classes on discrete spaces with free action**: every equivariant function `Y → Hⁿ(X, A; k)`
is given by the restrictions of a class of `Y` to the fibres. -/
theorem exists_fiberRes_eq (hP : P.sub = ∅) {n : ℕ} (φ : P.carrier → pairCohomology A k n)
    (hφ : ∀ (g : G) y, φ (g • y) = pairRepresentation A k n g (φ y)) :
    ∃ c : ((balancedTheory A k).h (n : ℤ)).obj (op P), ∀ y, fiberRes P y n c = φ y := by
  let hl := TopPair.isLimitFanSingularCohomology (fun _ : MulAction.orbitRel.Quotient G P.carrier ↦
    TopPair.ofSubset (X := TopCat.of X) (A : Set X)) (ModuleCat.{0} k)
      (ModuleCat.of k k) k (ModuleCat.of k k) n
  let f (r : MulAction.orbitRel.Quotient G P.carrier) : ModuleCat.of k k ⟶ pairCohomology A k n :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (φ (orbitRepr P r)))
  let l := Fan.IsLimit.lift hl f
  obtain ⟨b, hb⟩ := (bijective_orbitsPairMap (k := k) P hfree n).2 (l (1 : k))
  obtain ⟨c, rfl⟩ := (bijective_absoluteClass hP n).2 b
  refine ⟨c, fun y ↦ ?_⟩
  obtain ⟨r, g, rfl⟩ := exists_smul_orbitRepr P y
  rw [fiberRes_smul, hφ, ← sigmaι_orbitsPairMap_apply, hb]
  have h := ConcreteCategory.congr_hom (Fan.IsLimit.fac hl f r) (1 : k)
  exact congrArg _ (h.trans (one_smul k _))

end Discrete

end TopComb

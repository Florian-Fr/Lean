module

public import TopComb.CechBorel.FixedPointModules.CentralCover
public import TopComb.CechBorel.FixedPointModules.OrderTwoEvaluation
public import TopComb.Cohomology.BorelDimension.SphereGysin

/-!
# The evaluation homomorphism and the invariant classes

Let `G` be a discrete group and `ι : C → G` an injective homomorphism from the group of order two
with central image, and let `(F, B)` be a pair of `G`-spaces on which `C` acts trivially.

* The values of the homomorphism `Θ : H*_G(F, B; 𝔽₂) → H*(F, B; 𝔽₂)` are invariant under the action
  of `G` on `H*(F, B; 𝔽₂)` (`TopComb.FixedPointModules.centralPairEvaluation_mem_invariants`). It
  follows that `Θ` is not surjective if this action is not trivial.
* If `G/C` is finite and the representations of `G/C` on the groups `Hⁿ(F, B; 𝔽₂)` have
  endomorphisms of trace one, for instance if they are projective modules over the group ring, then
  `Θ` maps `Hⁿ_G(F, B; 𝔽₂)` isomorphically onto the sum of the groups `Hⁱ(F, B; 𝔽₂)^G` with
  `i ≤ n` (`TopComb.FixedPointModules.centralPairEvaluation_injective_degree`,
  `TopComb.FixedPointModules.exists_centralPairEvaluation_eq`).

These are the statements that take the place of T. tom Dieck, *Transformation Groups* (de Gruyter
1987), III.(4.34), for actions of `G` that are not trivial on the cohomology of the fixed points of
the centre.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Set
open scoped DirectSum

namespace TopComb.FixedPointModules

open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing (Coh one)
open BorelCyclicDegrees (Base eta)
open CyclicPairs RelativeDouble

/-! ### The action on the cohomology of a pair -/

section Plain

variable (K : Type) [Field K] {G : Type} [Group G] {F : Type} [TopologicalSpace F] [MulAction G F]
  [ContinuousConstSMul G F] (B : SubMulAction G F)

/-- **The representation of `G` on `Hⁿ(F, B; K)`**, `g ↦ (g⁻¹)^*`. -/
def plainRep (n : ℕ) : Representation K G (PlainGroup K B n) where
  toFun g := PairLocalization.rel (ModuleCat.of K K) (smulPairMap B g⁻¹) n
  map_one' := by
    rw [inv_one, BorelDimension.smulPairMap_one]
    exact congrArg ModuleCat.Hom.hom (TopPair.singularCohomologyMap_id _ n)
  map_mul' g h := by
    rw [mul_inv_rev, BorelDimension.smulPairMap_mul]
    exact congrArg ModuleCat.Hom.hom (TopPair.singularCohomologyMap_comp _ _ n)

/-- **The invariant classes** `H*(F, B; K)^G`. -/
def plainInvariants : Submodule K (⨁ n, PlainGroup K B n) where
  carrier := {y | ∀ g : G, PairCohomology.map (smulPairMap B g) y = y}
  add_mem' h h' g := (map_add _ _ _).trans (congrArg₂ (· + ·) (h g) (h' g))
  zero_mem' _ := map_zero _
  smul_mem' a y h g := (map_smul _ a y).trans (congrArg (a • ·) (h g))

variable {K B}

/-- The components of the map of a map of pairs. -/
theorem pairCohomology_map_apply {P Q : TopPair.{0}} (f : Q ⟶ P) (y : PairCohomology.Total K P)
    (n : ℕ) : PairCohomology.map f y n = PairLocalization.rel (ModuleCat.of K K) f n (y n) := by
  classical
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hx, hy]
  | of m x =>
    refine (congrArg (fun z : PairCohomology.Total K Q ↦ z n)
      (PairCohomology.map_of f m x)).trans ?_
    by_cases h : n = m
    · subst h
      exact (DirectSum.of_eq_same _ _).trans (congrArg _ (DirectSum.of_eq_same _ _).symm)
    · exact (DirectSum.of_eq_of_ne _ _ _ h).trans ((congrArg (PairLocalization.rel _ f n)
        (DirectSum.of_eq_of_ne (β := PairCohomology.Group K P) m n x h)).trans (map_zero _)).symm

/-- A class is invariant if and only if its components are invariant. -/
theorem mem_plainInvariants_iff {y : ⨁ n, PlainGroup K B n} :
    y ∈ plainInvariants K B ↔ ∀ n (g : G), plainRep K B n g (y n) = y n := by
  constructor
  · intro h n g
    exact (pairCohomology_map_apply (smulPairMap B g⁻¹) y n).symm.trans
      (congrArg (fun z : ⨁ n, PlainGroup K B n ↦ z n) (h g⁻¹))
  · intro h g
    refine DirectSum.ext_component K fun n ↦ ?_
    refine (pairCohomology_map_apply (smulPairMap B g) y n).trans ?_
    have h₁ := h n g⁻¹
    rwa [plainRep, MonoidHom.coe_mk, OneHom.coe_mk, inv_inv] at h₁

end Plain

/-! ### The evaluation on the cover -/

section CoverEvaluation

/-- Commutative squares of maps induce commutative squares of homomorphisms. -/
theorem cohomologyRingMap_square {K : Type} [CommRing K] {W X Y Z : TopCat.{0}} {a : W ⟶ X}
    {q : X ⟶ Z} {q' : W ⟶ Y} {b : Y ⟶ Z} (h : a ≫ q = q' ≫ b) (x : CohomologyRing K Z) :
    cohomologyRingMap a (cohomologyRingMap q x) =
      cohomologyRingMap q' (cohomologyRingMap b x) := by
  rw [← cohomologyRingMap_comp, h, cohomologyRingMap_comp]

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {ι : Cg p →* G}
  (hc : ∀ (a : Cg p) (g : G), ι a * g = g * ι a) {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1}
  (hs : s ≠ 0) {F : Type} [TopologicalSpace F] [MulAction G F] [ContinuousConstSMul G F]
  (hF : ∀ (a : Cg p) (x : F), ι a • x = x) (B : SubMulAction G F)

/-- The value at `s = 1` of a class of `EG/C`. -/
def baseEta (a : ℕ) :
    CohomologyGroup (ZMod p) (TopCat.of (CentralBase ι)) a →ₗ[ZMod p] ZMod p :=
  eta p ht hs a ∘ₗ cohomologyMap (TopCat.ofHom (baseCompare ι)) a

/-- The evaluation `H*(EG/C × F, EG/C × B; 𝔽_p) → H*(F, B; 𝔽_p)`. -/
def coverEvaluation : PairCohomology.Total (ZMod p) (centralPair ι B) →ₗ[ZMod p] PlainTotal p B :=
  pairEvaluation p ht hs (F := Along ι F) hF (alongPart ι B) ∘ₗ
    PairCohomology.map (fromCyclicPair hF B)

/-- The evaluation on the classes of `(EG ×_G F, EG ×_G B)` is `Θ`. -/
theorem coverEvaluation_toBorelPair (x : PairTotal (ZMod p) B) :
    coverEvaluation ht hs hF B (PairCohomology.map (toBorelPair hF B) x) =
      centralPairEvaluation ι ht hs hF B x := by
  have h := PairCohomology.map_comp (fromCyclicPair hF B) (toBorelPair hF B) x
  rw [fromCyclicPair_comp_toBorelPair] at h
  exact congrArg (pairEvaluation p ht hs (F := Along ι F) hF (alongPart ι B)) h.symm

variable (ι) in
/-- The projection of pairs `(EG/C × F, EG/C × B) → (F, B)`. -/
def coverFibre : centralPair ι B ⟶ pair (B : Set F) :=
  TopPair.ofHom (X := centralPair ι B) (Y := pair (B : Set F))
    (TopCat.ofHom ContinuousMap.snd) (TopCat.ofHom ContinuousMap.snd) rfl

/-- The evaluation is the identity on the classes of the fibre. -/
theorem coverEvaluation_coverFibre (y : PlainTotal p B) :
    coverEvaluation ht hs hF B (PairCohomology.map (coverFibre ι B) y) = y := by
  have h : fromCyclicPair hF B ≫ coverFibre ι B =
      pairToFiber p (F := Along ι F) hF (alongPart ι B) :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ rfl)
  have h₁ := PairCohomology.map_comp (fromCyclicPair hF B) (coverFibre ι B) y
  rw [h] at h₁
  exact (congrArg _ h₁.symm).trans
    (pairEvaluation_pairToFiber p ht hs (F := Along ι F) hF (alongPart ι B) _)

variable (ι) in
/-- The product with a class of `EG/C`. -/
def coverAction {a : ℕ} (u : CohomologyGroup (ZMod p) (TopCat.of (CentralBase ι)) a) :
    Module.End (ZMod p) (PairCohomology.Total (ZMod p) (centralPair ι B)) :=
  Algebra.lsmul (ZMod p) (ZMod p) (PairCohomology.Total (ZMod p) (centralPair ι B))
    (A := CohomologyRing (ZMod p) (centralPair ι B).fst)
    (cohomologyRingMap (TopCat.ofHom ContinuousMap.fst :
      (centralPair ι B).fst ⟶ TopCat.of (CentralBase ι)) (cohomologyOf a u))

/-- The action of `G` on a product with a class of `EG/C`. -/
theorem translate_coverAction (g : G) {a : ℕ}
    (u : CohomologyGroup (ZMod p) (TopCat.of (CentralBase ι)) a)
    (x : PairCohomology.Total (ZMod p) (centralPair ι B)) :
    PairCohomology.map (translatePair hc B g) (coverAction ι B u x) =
      coverAction ι B (cohomologyMap (TopCat.ofHom (translateBase ι hc g)) a u)
        (PairCohomology.map (translatePair hc B g) x) := by
  let q : (centralPair ι B).fst ⟶ TopCat.of (CentralBase ι) := TopCat.ofHom ContinuousMap.fst
  refine (PairCohomology.map_smul_along (translatePair hc B g)
    (cohomologyRingMap q (cohomologyOf a u)) x).trans ?_
  suffices h : cohomologyRingMap (K := ZMod p) (TopPair.Hom.fst (translatePair hc B g))
      (cohomologyRingMap q (cohomologyOf a u)) = cohomologyRingMap q
        (cohomologyOf a (cohomologyMap (TopCat.ofHom (translateBase ι hc g)) a u)) from
    congrArg (fun c : CohomologyRing (ZMod p) (centralPair ι B).fst ↦
      c • PairCohomology.map (translatePair hc B g) x) h
  have h₁ : TopPair.Hom.fst (translatePair hc B g) ≫ q =
      q ≫ TopCat.ofHom (translateBase ι hc g) := rfl
  rw [← cohomologyRingMap_of (TopCat.ofHom (translateBase ι hc g)) a u]
  exact cohomologyRingMap_square h₁ _

/-- The restriction to `C` of a product with a class of `EG/C`. -/
theorem fromCyclicPair_coverAction {a : ℕ}
    (u : CohomologyGroup (ZMod p) (TopCat.of (CentralBase ι)) a)
    (x : PairCohomology.Total (ZMod p) (centralPair ι B)) :
    PairCohomology.map (fromCyclicPair hF B) (coverAction ι B u x) =
      classAction p (alongPart ι B) (cohomologyOf a
        (cohomologyMap (TopCat.ofHom (baseCompare ι)) a u))
        (PairCohomology.map (fromCyclicPair hF B) x) := by
  let q : (centralPair ι B).fst ⟶ TopCat.of (CentralBase ι) := TopCat.ofHom ContinuousMap.fst
  refine (PairCohomology.map_smul_along (fromCyclicPair hF B)
    (cohomologyRingMap q (cohomologyOf a u)) x).trans ?_
  suffices h : cohomologyRingMap (K := ZMod p) (TopPair.Hom.fst (fromCyclicPair hF B))
      (cohomologyRingMap q (cohomologyOf a u)) = pairBase p (alongPart ι B)
        (cohomologyOf a (cohomologyMap (TopCat.ofHom (baseCompare ι)) a u)) from
    congrArg (fun c : CohomologyRing (ZMod p) (borelPair (alongPart ι B)).fst ↦
      c • PairCohomology.map (fromCyclicPair hF B) x) h
  have h₁ : TopPair.Hom.fst (fromCyclicPair hF B) ≫ q =
      projPair p (alongPart ι B) ≫ TopCat.ofHom (baseCompare ι) := rfl
  rw [← cohomologyRingMap_of (TopCat.ofHom (baseCompare ι)) a u]
  exact cohomologyRingMap_square h₁ _

/-- The evaluation of a product with a class of `EG/C`. -/
theorem coverEvaluation_coverAction {a : ℕ}
    (u : CohomologyGroup (ZMod p) (TopCat.of (CentralBase ι)) a)
    (x : PairCohomology.Total (ZMod p) (centralPair ι B)) :
    coverEvaluation ht hs hF B (coverAction ι B u x) =
      baseEta ht hs a u • coverEvaluation ht hs hF B x := by
  refine (congrArg (pairEvaluation p ht hs (F := Along ι F) hF (alongPart ι B))
    (fromCyclicPair_coverAction hF B u x)).trans ?_
  exact pairEvaluation_classAction p ht hs (F := Along ι F) hF (alongPart ι B) _ _

end CoverEvaluation

/-! ### The cohomology of `EG/C` -/

section Base

variable {G : Type} [Group G] {ι : Cg 2 →* G} (hι : Function.Injective ι)
  (hc : ∀ (a : Cg 2) (g : G), ι a * g = g * ι a)

include hι in
/-- `BC → EG/C` induces isomorphisms in cohomology. -/
theorem bijective_baseCompare (a : ℕ) :
    Function.Bijective (cohomologyMap (K := ZMod 2) (TopCat.ofHom (baseCompare ι)) a) := by
  let f : EquivariantMap (Cg 2) (universalGSpace (Cg 2)) (Along ι (universalGSpace G)) :=
    { toContinuousMap := ι.universalGSpaceMap
      map_smul' := fun a z ↦ ι.universalGSpaceMap_smul a z }
  let c (E : Type) [TopologicalSpace E] [ContractibleSpace E] : C(E, Unit) :=
    ContinuousMap.const E ()
  have h (E : Type) [TopologicalSpace E] [ContractibleSpace E] :
      (c E).IsWeakHomotopyEquivalence :=
    (ContractibleSpace.hequiv E Unit).some.isWeakHomotopyEquivalence
  have : ContractibleSpace (Along ι (universalGSpace G)) :=
    inferInstanceAs (ContractibleSpace (universalGSpace G))
  exact PeriodicExtensions.bijective_cohomology_quotients
    (isQuotientCoveringMap_classifyingSpaceProj (Cg 2)) (isQuotientCoveringMap_centralBaseMk hι) f
    (ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp (h (Along ι (universalGSpace G)))
      (h (universalGSpace (Cg 2)))) (baseCompare ι) (fun e ↦ baseCompare_mk ι e) (ZMod 2) a

variable {t : Coh 2 2} (ht : t ≠ 0) {s : Coh 2 1} (hs : s ≠ 0)

include hι in
/-- The value does not change under the action of `G` on `EG/C`. -/
theorem baseEta_translate (a : ℕ) (g : G)
    (u : CohomologyGroup (ZMod 2) (TopCat.of (CentralBase ι)) a) :
    baseEta ht hs a (cohomologyMap (TopCat.ofHom (translateBase ι hc g)) a u) =
      baseEta ht hs a u := by
  have hinj : Function.Injective (baseEta (ι := ι) ht hs a) :=
    (eta_two_injective ht hs a).comp (bijective_baseCompare hι a).1
  have h₁ : cohomologyMap (K := ZMod 2) (TopCat.ofHom (translateBase ι hc g⁻¹)) a
      (cohomologyMap (TopCat.ofHom (translateBase ι hc g)) a u) = u := by
    have h₂ : TopCat.ofHom (translateBase ι hc g⁻¹) ≫ TopCat.ofHom (translateBase ι hc g) =
        𝟙 (TopCat.of (CentralBase ι)) := TopCat.ext fun z ↦ by
      obtain ⟨e, rfl⟩ := centralBaseMk_surjective ι z
      exact congrArg (centralBaseMk ι) (smul_inv_smul g e)
    refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (TopCat.singularCohomologyMap_comp (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2)
        (M := ModuleCat.of (ZMod 2) (ZMod 2)) _ _ a)) u).symm.trans ?_
    rw [h₂]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (TopCat.singularCohomologyMap_id _ a)) u
  have h₃ : ∀ x y : ZMod 2, (x = 0 ↔ y = 0) → x = y := by decide
  refine h₃ _ _ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h₄ := hinj (h.trans (map_zero _).symm)
    rw [h₄, map_zero] at h₁
    rw [← h₁, map_zero]
  · rw [hinj (h.trans (map_zero _).symm), map_zero, map_zero]

end Base

/-! ### The action on the cover -/

section Cover

variable {G : Type} [Group G] {ι : Cg 2 →* G} (hι : Function.Injective ι)
  (hc : ∀ (a : Cg 2) (g : G), ι a * g = g * ι a) {t : Coh 2 2} (ht : t ≠ 0) {s : Coh 2 1}
  (hs : s ≠ 0) {F : Type} [TopologicalSpace F] [MulAction G F] [ContinuousConstSMul G F]
  (hF : ∀ (a : Cg 2) (x : F), ι a • x = x) (B : SubMulAction G F)

include hι in
/-- The kernel of the evaluation is mapped into itself by the action of `G`. -/
theorem coverEvaluation_translate_eq_zero (g : G)
    {z : PairCohomology.Total (ZMod 2) (centralPair ι B)} (hz : coverEvaluation ht hs hF B z = 0) :
    coverEvaluation ht hs hF B (PairCohomology.map (translatePair hc B g) z) = 0 := by
  let e := LinearEquiv.ofBijective _ (bijective_fromCyclicPair hι hF B)
  let L := coverEvaluation ht hs hF B ∘ₗ PairCohomology.map (translatePair hc B g) ∘ₗ
    e.symm.toLinearMap
  have h₁ : pairBalancing 2 ht hs (alongPart ι B) ≤ LinearMap.ker L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, u, x, rfl⟩
    obtain ⟨u, rfl⟩ := (bijective_baseCompare hι a).2 u
    obtain ⟨x, rfl⟩ := e.surjective x
    have h₂ : classAction 2 (alongPart ι B) (cohomologyOf a
        (cohomologyMap (TopCat.ofHom (baseCompare ι)) a u)) (e x) = e (coverAction ι B u x) :=
      (fromCyclicPair_coverAction hF B u x).symm
    refine LinearMap.mem_ker.2 ?_
    rw [h₂, ← map_smul, ← map_sub]
    change coverEvaluation ht hs hF B (PairCohomology.map (translatePair hc B g)
      (e.symm (e _))) = 0
    rw [e.symm_apply_apply, map_sub, map_sub, map_smul, map_smul, translate_coverAction,
      coverEvaluation_coverAction, baseEta_translate hι hc]
    exact sub_self _
  have h₃ := h₁ (mem_pairBalancing_of_pairEvaluation 2 ht hs (F := Along ι F) hF (alongPart ι B) hz)
  have h₄ : L (e z) = 0 := h₃
  change coverEvaluation ht hs hF B (PairCohomology.map (translatePair hc B g)
    (e.symm (e z))) = 0 at h₄
  rwa [e.symm_apply_apply] at h₄

include hι in
/-- **The evaluation on the cover is compatible with the action of `G`.** -/
theorem coverEvaluation_translate (g : G)
    (x : PairCohomology.Total (ZMod 2) (centralPair ι B)) :
    coverEvaluation ht hs hF B (PairCohomology.map (translatePair hc B g) x) =
      PairCohomology.map (smulPairMap B g) (coverEvaluation ht hs hF B x) := by
  let r := PairCohomology.map (K := ZMod 2) (coverFibre ι B)
  let y := coverEvaluation ht hs hF B x
  have h₁ := coverEvaluation_translate_eq_zero hι hc ht hs hF B g (z := x - r y)
    ((map_sub _ _ _).trans (sub_eq_zero.2 (coverEvaluation_coverFibre ht hs hF B y).symm))
  rw [map_sub, map_sub, sub_eq_zero] at h₁
  refine h₁.trans ?_
  have h₂ : PairCohomology.map (translatePair hc B g) (r y) =
      r (PairCohomology.map (smulPairMap B g) y) := by
    have h₃ : translatePair hc B g ≫ coverFibre ι B = coverFibre ι B ≫ smulPairMap B g :=
      TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ (smulPairMap_fst_apply B g z.2).symm)
    refine (PairCohomology.map_comp (translatePair hc B g) (coverFibre ι B) y).symm.trans ?_
    rw [h₃]
    exact PairCohomology.map_comp (coverFibre ι B) (smulPairMap B g) y
  rw [h₂]
  exact coverEvaluation_coverFibre ht hs hF B _

include hι hc in
/-- **The values of `Θ` are invariant** under the action of `G` on `H*(F, B; 𝔽₂)`. -/
theorem centralPairEvaluation_mem_invariants (x : PairTotal (ZMod 2) B) :
    centralPairEvaluation ι ht hs hF B x ∈ plainInvariants (ZMod 2) B := by
  intro g
  rw [← coverEvaluation_toBorelPair]
  refine (coverEvaluation_translate hι hc ht hs hF B g _).symm.trans ?_
  refine congrArg (coverEvaluation ht hs hF B) ?_
  refine (PairCohomology.map_comp _ _ x).symm.trans (congrArg (PairCohomology.map · x) ?_)
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ ?_)
  obtain ⟨z, x⟩ := z
  obtain ⟨e, rfl⟩ := centralBaseMk_surjective ι z
  exact borelMk_smul_diag g e x

end Cover

end TopComb.FixedPointModules

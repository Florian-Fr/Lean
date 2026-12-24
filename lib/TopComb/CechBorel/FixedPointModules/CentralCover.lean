module

public import TopComb.CechBorel.FixedPointModules.EvaluationDegrees
public import TopComb.CechBorel.FixedPointModules.RegularCover
public import TopComb.Cohomology.PeriodicExtensions.FreeQuotientComparison
public import TopComb.Cohomology.PeriodicExtensions.SemidirectBorel

/-!
# The Borel construction and its cover for a central cyclic subgroup

Let `G` be a discrete group and `ι : C → G` an injective homomorphism from a cyclic group of prime
order `p` with central image, and let `(F, B)` be a pair of `G`-spaces on which `C` acts trivially.
Then `(EG ×_C F, EG ×_C B) = (EG/C × F, EG/C × B)`, with the diagonal action of `G`, is a regular
cover of `(EG ×_G F, EG ×_G B)` with group `G/C`
(`TopComb.FixedPointModules.centralPairCover`), and it has the cohomology of
`(EC ×_C F, EC ×_C B)` (`TopComb.FixedPointModules.bijective_fromCyclicPair`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Set Topology Opposite Simplicial
open scoped DirectSum

namespace TopComb.FixedPointModules

open Volovikov.Periodicity (Cg Fp BG)
open CyclicPairs RelativeDouble

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (ι : Cg p →* G)

/-! ### The quotient of the universal space by the subgroup -/

section Base

/-- The quotient `EG/C` of the universal `G`-space by the group `C`. -/
def CentralBase : Type :=
  MulAction.orbitRel.Quotient (Cg p) (Along ι (universalGSpace G))

instance : TopologicalSpace (CentralBase ι) :=
  inferInstanceAs (TopologicalSpace
    (Quotient (MulAction.orbitRel (Cg p) (Along ι (universalGSpace G)))))

/-- The projection `EG → EG/C`. -/
def centralBaseMk : C(universalGSpace G, CentralBase ι) :=
  ⟨fun e ↦ Quotient.mk (MulAction.orbitRel (Cg p) (Along ι (universalGSpace G))) e,
    continuous_quotient_mk' (X := Along ι (universalGSpace G))⟩

/-- The projection `EG → EG/C` is surjective. -/
theorem centralBaseMk_surjective : Function.Surjective (centralBaseMk ι) :=
  Quotient.mk_surjective

/-- The fibres of `EG → EG/C` are the orbits. -/
theorem centralBaseMk_eq_iff {e e' : universalGSpace G} :
    centralBaseMk ι e = centralBaseMk ι e' ↔ ∃ a : Cg p, ι a • e' = e :=
  Quotient.eq''

variable {ι} (hι : Function.Injective ι)

include hι

/-- `EG → EG/C` is a covering with group `C`. -/
theorem isQuotientCoveringMap_centralBaseMk :
    IsQuotientCoveringMap (E := Along ι (universalGSpace G)) (centralBaseMk ι) (Cg p) := by
  refine isQuotientCoveringMap_quotientMk_of_smul_disjoint fun e ↦ ?_
  obtain ⟨U, hU, hd⟩ := (isQuotientCoveringMap_classifyingSpaceProj G).disjoint e
  exact ⟨U, hU, fun a ha ↦ hι ((hd (ι a) ha).trans (map_one ι).symm)⟩

/-- For a space `X` with trivial action of `C` the map `EG × X → EG/C × X` is a covering with
group `C`. -/
theorem isQuotientCoveringMap_product (X : Type) [TopologicalSpace X] [MulAction G X]
    (hX : ∀ (a : Cg p) (x : X), ι a • x = x) :
    IsQuotientCoveringMap (E := Along ι (universalGSpace G) × Along ι X)
      (fun z ↦ ((centralBaseMk ι z.1, z.2) : CentralBase ι × X)) (Cg p) := by
  have h := isQuotientCoveringMap_centralBaseMk hι
  have hX' : ContinuousConstSMul (Cg p) (Along ι X) := ⟨fun a ↦ by
    have : (fun x : Along ι X ↦ a • x) = id := funext (hX a)
    rw [this]
    exact continuous_id⟩
  refine { (h.isOpenQuotientMap.prodMap (IsOpenQuotientMap.id (X := X))).isQuotientMap,
    (inferInstance : ContinuousConstSMul (Cg p) (Along ι (universalGSpace G) × Along ι X)) with
    apply_eq_iff_mem_orbit := ?_
    disjoint := ?_ }
  · rintro ⟨e, x⟩ ⟨e', x'⟩
    constructor
    · intro he
      obtain ⟨a, ha⟩ := (centralBaseMk_eq_iff ι).1 (congrArg Prod.fst he)
      refine ⟨a, Prod.ext ha ((hX a x').trans ?_)⟩
      exact (congrArg Prod.snd he).symm
    · rintro ⟨a, ha⟩
      refine Prod.ext ((centralBaseMk_eq_iff ι).2 ⟨a, congrArg Prod.fst ha⟩) ?_
      exact (congrArg Prod.snd ha).symm.trans (hX a x')
  · rintro ⟨e, x⟩
    obtain ⟨U, hU, hd⟩ := h.disjoint e
    refine ⟨U ×ˢ univ, prod_mem_nhds hU Filter.univ_mem, fun a ha ↦ hd a ?_⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := ha
    exact ⟨a • z.1, ⟨z.1, hz.1, rfl⟩, hz'.1⟩

end Base

/-! ### The translations and the projections -/

section Maps

variable (hc : ∀ (a : Cg p) (g : G), ι a * g = g * ι a)

/-- The action of `g ∈ G` on `EG/C`, for a central subgroup `C`. -/
def translateBase (g : G) : C(CentralBase ι, CentralBase ι) where
  toFun := Quotient.map' (s₁ := MulAction.orbitRel (Cg p) (Along ι (universalGSpace G)))
    (s₂ := MulAction.orbitRel (Cg p) (Along ι (universalGSpace G)))
    (fun e : universalGSpace G ↦ g • e) (by
      rintro _ e ⟨a, rfl⟩
      refine ⟨a, ?_⟩
      change ι a • g • (show universalGSpace G from e) = g • ι a • (show universalGSpace G from e)
      rw [← mul_smul, ← mul_smul, hc])
  continuous_toFun := Continuous.quotient_map'
    (continuous_const_smul (T := universalGSpace G) g) _

/-- The action on the class of a point. -/
theorem translateBase_mk (g : G) (e : universalGSpace G) :
    translateBase ι hc g (centralBaseMk ι e) = centralBaseMk ι (g • e) := rfl

/-- The map `BC → EG/C` induced by `EC → EG`. -/
def baseCompare : C(classifyingSpace (Cg p), CentralBase ι) :=
  classifyingSpaceLift ((centralBaseMk ι).comp ι.universalGSpaceMap) fun a e ↦
    (centralBaseMk_eq_iff ι).2 ⟨a, (ι.universalGSpaceMap_smul a e).symm⟩

/-- The map `BC → EG/C` on the class of a point. -/
theorem baseCompare_mk (e : universalGSpace (Cg p)) :
    baseCompare ι (classifyingSpaceProj (Cg p) e) = centralBaseMk ι (ι.universalGSpaceMap e) :=
  classifyingSpaceLift_apply _ _ e

variable (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- The diagonal action of `g ∈ G` on `EG/C × X`. -/
def translateTotal (g : G) : C(CentralBase ι × X, CentralBase ι × X) :=
  (translateBase ι hc g).prodMap ⟨fun x ↦ g • x, continuous_const_smul g⟩

variable {X}
variable (hX : ∀ (a : Cg p) (x : X), ι a • x = x)

/-- The projection `EG/C × X → EG ×_G X`, for a space `X` with trivial action of `C`. -/
def toBorel : C(CentralBase ι × X, borelSpace G X) where
  toFun z := Quotient.lift (s := MulAction.orbitRel (Cg p) (Along ι (universalGSpace G)))
    (fun e : universalGSpace G ↦ borelMk G e z.2) (by
      rintro _ e ⟨a, rfl⟩
      refine Eq.trans ?_ (borelMk_smul_diag (ι a) _ z.2)
      exact congrArg (borelMk G _) (hX a z.2).symm) z.1
  continuous_toFun := by
    have h₁ : IsOpenQuotientMap (centralBaseMk ι) :=
      MulAction.isOpenQuotientMap_quotientMk (T := Along ι (universalGSpace G)) (Γ := Cg p)
    refine (h₁.prodMap (IsOpenQuotientMap.id (X := X))).isQuotientMap.continuous_iff.2 ?_
    exact continuous_quotient_mk' (X := universalGSpace G × X)

omit [ContinuousConstSMul G X] in
/-- The projection on the class of a point. -/
theorem toBorel_mk (e : universalGSpace G) (x : X) :
    toBorel ι hX (centralBaseMk ι e, x) = borelMk G e x := rfl

/-- The map `EC ×_C X → EG/C × X`, for a space `X` with trivial action of `C`. -/
def fromCyclic : C(borelSpace (Cg p) (Along ι X), CentralBase ι × X) where
  toFun z := (baseCompare ι (borelBaseProj (Cg p) (Along ι X) z),
    (borelTrivialHomeomorph (X := Along ι X) hX z).2)
  continuous_toFun := by
    refine Continuous.prodMk ((baseCompare ι).comp (borelBaseProj (Cg p) (Along ι X))).continuous ?_
    exact continuous_snd.comp (borelTrivialHomeomorph (X := Along ι X) hX).continuous

omit [ContinuousConstSMul G X] in
/-- The map `EC ×_C X → EG/C × X` on the class of a point. -/
theorem fromCyclic_mk (e : universalGSpace (Cg p)) (x : X) :
    fromCyclic ι hX (borelMk (Cg p) (X := Along ι X) e x) =
      (centralBaseMk ι (ι.universalGSpaceMap e), x) := by
  refine Prod.ext ?_ ?_
  · exact (congrArg (baseCompare ι) (borelBaseProj_mk e (show Along ι X from x))).trans
      (baseCompare_mk ι e)
  · have h := borelTrivialHomeomorph_mk (X := Along ι X) hX e x
    exact (congrArg Prod.snd h : _)

/-- **`EG ×_C X` has the cohomology of `EC ×_C X`.** -/
theorem bijective_fromCyclic (hι : Function.Injective ι) (n : ℕ) :
    Function.Bijective (cohomologyMap (K := ZMod p) (TopCat.ofHom (fromCyclic ι hX)) n) := by
  let f : EquivariantMap (Cg p) (universalGSpace (Cg p) × Along ι X)
      (Along ι (universalGSpace G) × Along ι X) :=
    { toContinuousMap := ContinuousMap.prodMap ι.universalGSpaceMap (ContinuousMap.id X)
      map_smul' := fun a z ↦ Prod.ext (ι.universalGSpaceMap_smul a z.1) rfl }
  have : ContractibleSpace (Along ι (universalGSpace G)) :=
    inferInstanceAs (ContractibleSpace (universalGSpace G))
  refine PeriodicExtensions.bijective_cohomology_quotients
    (isQuotientCoveringMap_borelMk (Cg p) (Along ι X)) (isQuotientCoveringMap_product hι X hX) f
    (ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp
      (PeriodicExtensions.isWeakHomotopyEquivalence_snd (Along ι (universalGSpace G)) X)
      (PeriodicExtensions.isWeakHomotopyEquivalence_snd (universalGSpace (Cg p)) X))
    (fromCyclic ι hX) (fun z ↦ fromCyclic_mk ι hX z.1 z.2) (ZMod p) n

end Maps

/-! ### The cover of pairs -/

section Pair

/-- A map of pairs that induces isomorphisms of the cohomology of both spaces induces an isomorphism
of the relative cohomology. -/
theorem bijective_pairMap_of_bijective {K : Type} [CommRing K] {P Q : TopPair.{0}} (f : Q ⟶ P)
    (h₁ : ∀ n, Function.Bijective (cohomologyMap (K := K) (TopPair.Hom.fst f) n))
    (h₂ : ∀ n, Function.Bijective (cohomologyMap (K := K) (TopPair.Hom.snd f) n)) :
    Function.Bijective (PairCohomology.map (K := K) f) := by
  have hone : (cohomologyOf 0 (cohomologyOne (K := K) (X := P.fst))) = 1 := cohomologyOf_one
  have key {Z W : TopCat.{0}} (g : Z ⟶ W)
      (h : ∀ n, Function.Bijective (cohomologyMap (K := K) g n))
      (T : Module.End K (CohomologyRing K W)) (T' : Module.End K (CohomologyRing K Z)) :
      EndLocalIso T T' (cohomologyRingMap (K := K) g).toLinearMap := by
    refine ⟨fun x hx ↦ ⟨0, ?_⟩, fun y ↦ ⟨0, ?_⟩⟩
    · refine DirectSum.ext_component K fun n ↦ (h n).1 ?_
      refine (cohomologyRingMap_apply g x n).symm.trans ?_
      exact (congrArg (fun z : CohomologyRing K Z ↦ z n) hx).trans
        (map_zero (cohomologyMap (K := K) g n)).symm
    · induction y using DirectSum.induction_on with
      | zero => exact ⟨0, map_zero _⟩
      | of n y =>
        obtain ⟨x, rfl⟩ := (h n).2 y
        exact ⟨cohomologyOf n x, cohomologyRingMap_of g n x⟩
      | add y y' hy hy' =>
        obtain ⟨x, hx⟩ := hy
        obtain ⟨x', hx'⟩ := hy'
        exact ⟨x + x', (map_add _ _ _).trans (congrArg₂ (· + ·) hx hx')⟩
  have h := endLocalIso_map f Even.zero (cohomologyOne (K := K) (X := P.fst))
    (key _ h₁ _ _) (key _ h₂ _ _)
  rw [hone, map_one, map_one, map_one] at h
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨r, hr⟩ := h.1 x hx
    rwa [one_pow] at hr
  · obtain ⟨r, x, hx⟩ := h.2 y
    rw [one_pow] at hx
    exact ⟨x, hx⟩

variable {ι} (hι : Function.Injective ι) (hc : ∀ (a : Cg p) (g : G), ι a * g = g * ι a)
  {F : Type} [TopologicalSpace F] [MulAction G F] [ContinuousConstSMul G F]
  (hF : ∀ (a : Cg p) (x : F), ι a • x = x) (B : SubMulAction G F)

variable (ι) in
/-- The pair `(EG/C × F, EG/C × B)`. -/
def centralPair : TopPair :=
  TopPair.of (A := TopCat.of (CentralBase ι × B)) (X := TopCat.of (CentralBase ι × F))
    (TopCat.ofHom ((ContinuousMap.id (CentralBase ι)).prodMap
      ⟨Subtype.val, continuous_subtype_val⟩))
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)

/-- The diagonal action of `g ∈ G` on the pair `(EG/C × F, EG/C × B)`. -/
def translatePair (g : G) : centralPair ι B ⟶ centralPair ι B :=
  TopPair.ofHom (X := centralPair ι B) (Y := centralPair ι B)
    (TopCat.ofHom (translateTotal ι hc F g)) (TopCat.ofHom (translateTotal ι hc B g)) rfl

/-- The projection of pairs `(EG/C × F, EG/C × B) → (EG ×_G F, EG ×_G B)`. -/
def toBorelPair : centralPair ι B ⟶ borelPair B :=
  TopPair.ofHom (X := centralPair ι B) (Y := borelPair B)
    (TopCat.ofHom (toBorel ι hF))
    (TopCat.ofHom (toBorel ι (X := B) fun a x ↦ Subtype.ext (hF a x.1)))
    (TopCat.ext fun z ↦ by
      obtain ⟨z, x⟩ := z
      obtain ⟨e, rfl⟩ := centralBaseMk_surjective ι z
      exact borelMap_mk (Volovikov.subMulActionIncl B) e x)

/-- The map of pairs `(EC ×_C F, EC ×_C B) → (EG/C × F, EG/C × B)`. -/
def fromCyclicPair : borelPair (alongPart ι B) ⟶ centralPair ι B :=
  TopPair.ofHom (X := borelPair (alongPart ι B)) (Y := centralPair ι B)
    (TopCat.ofHom (fromCyclic ι hF))
    (TopCat.ofHom (fromCyclic ι (X := B) fun a x ↦ Subtype.ext (hF a x.1)))
    (TopCat.ext fun z ↦ by
      obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
      have h₁ := fromCyclic_mk ι (X := B) (fun a x ↦ Subtype.ext (hF a x.1)) e x
      have h₂ := fromCyclic_mk ι hF e x.1
      have h₃ := (congrArg (fromCyclic ι hF) (borelMap_mk (Volovikov.subMulActionIncl
        (alongPart ι B)) e x)).trans h₂
      exact (congrArg (fun w : CentralBase ι × B ↦ (w.1, w.2.1)) h₁).trans h₃.symm)

/-- The composition of the two maps of pairs is the restriction to `C`. -/
theorem fromCyclicPair_comp_toBorelPair :
    fromCyclicPair hF B ≫ toBorelPair hF B = alongPairMap ι B := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ ?_)
  obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
  exact (congrArg (toBorel ι hF) (fromCyclic_mk ι hF e x)).trans (alongBorel_mk ι F e x).symm

include hι in
/-- **The pair `(EG/C × F, EG/C × B)` has the cohomology of `(EC ×_C F, EC ×_C B)`.** -/
theorem bijective_fromCyclicPair :
    Function.Bijective (PairCohomology.map (K := ZMod p) (fromCyclicPair hF B)) :=
  bijective_pairMap_of_bijective _ (bijective_fromCyclic ι hF hι)
    (bijective_fromCyclic ι (X := B) (fun a x ↦ Subtype.ext (hF a x.1)) hι)

/-- The projection `EG × X → EG/C × X`. -/
def coverProj (X : Type) [TopologicalSpace X] :
    TopCat.of (universalGSpace G × X) ⟶ TopCat.of (CentralBase ι × X) :=
  TopCat.ofHom ((centralBaseMk ι).prodMap (ContinuousMap.id X))

/-- The projection `EG × X → EG ×_G X`. -/
def borelProj (X : Type) [TopologicalSpace X] [MulAction G X] :
    TopCat.of (universalGSpace G × X) ⟶ TopCat.of (borelSpace G X) :=
  TopCat.ofHom ⟨fun z ↦ borelMk G z.1 z.2, continuous_quotient_mk'⟩

omit [ContinuousConstSMul G F] in
include hι hF in
/-- Every singular simplex of `EG/C × X` lifts to `EG × X`. -/
theorem coverProj_surjective (n : ℕ) :
    Function.Surjective ((TopCat.toSSet.map (coverProj (ι := ι) F)).app (op ⦋n⦌)) :=
  IsQuotientCoveringMap.toSSet_map_app_surjective
    (E := TopCat.of (Along ι (universalGSpace G) × Along ι F)) (p := coverProj F)
    (isQuotientCoveringMap_product hι F hF) _

/-- The action of `g` on the singular simplices of `EG × X`. -/
def shiftSimplex (g : G) (n : ℕ)
    (τ : (TopCat.toSSet.obj (TopCat.of (universalGSpace G × F))) _⦋n⦌) :
    (TopCat.toSSet.obj (TopCat.of (universalGSpace G × F))) _⦋n⦌ := g • τ

/-- The action on the simplices of `EG/C × X` and on their lifts. -/
theorem translate_coverProj (g : G) (n : ℕ)
    (τ : (TopCat.toSSet.obj (TopCat.of (universalGSpace G × F))) _⦋n⦌) :
    (TopCat.toSSet.map (TopCat.ofHom (translateTotal ι hc F g))).app (op ⦋n⦌)
        ((TopCat.toSSet.map (coverProj F)).app (op ⦋n⦌) τ) =
      (TopCat.toSSet.map (coverProj F)).app (op ⦋n⦌) (shiftSimplex g n τ) := rfl

include hι in
/-- Two simplices of `EG/C × X` with the same image in `EG ×_G X` differ by an element of `G`. -/
theorem exists_translate {n : ℕ}
    (σ σ' : (TopCat.toSSet.obj (TopCat.of (CentralBase ι × F))) _⦋n⦌)
    (h : (TopCat.toSSet.map (TopCat.ofHom (toBorel ι hF))).app (op ⦋n⦌) σ =
      (TopCat.toSSet.map (TopCat.ofHom (toBorel ι hF))).app (op ⦋n⦌) σ') :
    ∃ g, (TopCat.toSSet.map (TopCat.ofHom (translateTotal ι hc F g))).app (op ⦋n⦌) σ = σ' := by
  obtain ⟨τ, rfl⟩ := coverProj_surjective hι hF n σ
  obtain ⟨τ', rfl⟩ := coverProj_surjective hι hF n σ'
  have h₁ : (TopCat.toSSet.map (borelProj (G := G) F)).app (op ⦋n⦌) τ' =
      (TopCat.toSSet.map (borelProj F)).app (op ⦋n⦌) τ := h.symm
  obtain ⟨g, hg⟩ := (IsQuotientCoveringMap.toSSet_map_app_eq_iff (p := borelProj F)
    (isQuotientCoveringMap_borelMk G F) τ' τ).1 h₁
  exact ⟨g, congrArg ((TopCat.toSSet.map (coverProj (ι := ι) F)).app (op ⦋n⦌)) hg⟩

include hι in
/-- The isotropy groups of the simplices of `EG/C × X` are equal to `C`. -/
theorem mem_range_of_translate_eq {n : ℕ} (g : G)
    (σ : (TopCat.toSSet.obj (TopCat.of (CentralBase ι × F))) _⦋n⦌)
    (h : (TopCat.toSSet.map (TopCat.ofHom (translateTotal ι hc F g))).app (op ⦋n⦌) σ = σ)
    (hF : ∀ (a : Cg p) (x : F), ι a • x = x) : g ∈ ι.range := by
  obtain ⟨τ, rfl⟩ := coverProj_surjective hι hF n σ
  have hq := isQuotientCoveringMap_product hι F hF
  have := hq.toContinuousConstSMul
  obtain ⟨a, ha⟩ := (IsQuotientCoveringMap.toSSet_map_app_eq_iff
    (E := TopCat.of (Along ι (universalGSpace G) × Along ι F)) (p := coverProj F)
    hq (shiftSimplex (F := F) g n τ) τ).1 h
  have h₁ : shiftSimplex (ι a) n τ = shiftSimplex g n τ := ha
  let v (τ : (TopCat.toSSet.obj (TopCat.of (universalGSpace G × F))) _⦋n⦌) :
      universalGSpace G × F :=
    TauCeti.TopCat.simplexMap τ (SimplexCategory.toTopInitialVertex _)
  have hx : ι a • (v τ).1 = g • (v τ).1 := congrArg (fun τ ↦ (v τ).1) h₁
  exact ⟨a, IsCancelSMul.right_cancel (ι a) g _ hx⟩

/-- **The regular cover** `(EG/C × F, EG/C × B) → (EG ×_G F, EG ×_G B)` with group `G/C`, on
singular simplices. -/
def centralPairCover : PairCover G ι.range (TopPair.toSSetPair.obj (centralPair ι B))
    (TopPair.toSSetPair.obj (borelPair B)) where
  act g := TopPair.toSSetPair.map (translatePair hc B g)
  act_one := by
    refine Eq.trans (congrArg (TopPair.toSSetPair.map ·) ?_) (TopPair.toSSetPair.map_id _)
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ ?_)
    obtain ⟨z, x⟩ := z
    obtain ⟨e, rfl⟩ := centralBaseMk_surjective ι z
    exact Prod.ext (congrArg (centralBaseMk ι) (one_smul G e)) (one_smul G x)
  act_mul g h := by
    refine Eq.trans (congrArg (TopPair.toSSetPair.map ·) ?_) (TopPair.toSSetPair.map_comp _ _)
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ ?_)
    obtain ⟨z, x⟩ := z
    obtain ⟨e, rfl⟩ := centralBaseMk_surjective ι z
    exact Prod.ext (congrArg (centralBaseMk ι) (mul_smul g h e)) (mul_smul g h x)
  proj := TopPair.toSSetPair.map (toBorelPair hF B)
  act_proj g := by
    refine (TopPair.toSSetPair.map_comp _ _).symm.trans (congrArg (TopPair.toSSetPair.map ·) ?_)
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ ?_)
    obtain ⟨z, x⟩ := z
    obtain ⟨e, rfl⟩ := centralBaseMk_surjective ι z
    exact borelMk_smul_diag g e x
  surjective n σ := by
    obtain ⟨τ, rfl⟩ := IsQuotientCoveringMap.toSSet_map_app_surjective (p := borelProj F)
      (isQuotientCoveringMap_borelMk G F) _ σ
    exact ⟨(TopCat.toSSet.map (coverProj F)).app (op ⦋n⦌) τ, rfl⟩
  exists_act n σ σ' h := exists_translate hι hc hF σ σ' h
  mem_sub n σ h := by
    obtain ⟨ρ, hρ⟩ := mem_pairSub.1 h
    obtain ⟨τ, rfl⟩ := IsQuotientCoveringMap.toSSet_map_app_surjective (p := borelProj B)
      (isQuotientCoveringMap_borelMk G B) _ ρ
    let σ₁ := (TopCat.toSSet.map (coverProj (ι := ι) B)).app (op ⦋n⦌) τ
    have e : borelProj B ≫ (borelPair B).map =
        coverProj B ≫ (centralPair ι B).map ≫ TopCat.ofHom (toBorel ι hF) :=
      TopCat.ext fun z ↦ borelMap_mk (Volovikov.subMulActionIncl B) z.1 z.2
    have he := congrArg (fun f ↦ (TopCat.toSSet.map f).app (op ⦋n⦌) τ) e
    obtain ⟨g, hg⟩ := exists_translate hι hc hF
      ((TopCat.toSSet.map (centralPair ι B).map).app (op ⦋n⦌) σ₁) σ (he.symm.trans hρ)
    exact mem_pairSub.2 ⟨(TopCat.toSSet.map
      (TopCat.ofHom (translateTotal ι hc B g))).app (op ⦋n⦌) σ₁, hg⟩
  act_eq_id := by
    rintro _ ⟨a, rfl⟩
    refine Eq.trans (congrArg (TopPair.toSSetPair.map ·) ?_) (TopPair.toSSetPair.map_id _)
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ ?_)
    obtain ⟨z, x⟩ := z
    obtain ⟨e, rfl⟩ := centralBaseMk_surjective ι z
    exact Prod.ext ((centralBaseMk_eq_iff ι).2 ⟨a, rfl⟩) (hF a x)
  mem_of_fixed n g σ h := mem_range_of_translate_eq hι hc g σ h hF

end Pair

end TopComb.FixedPointModules

module

public import TopComb.Mackey.OrdinaryTheory.OrbitCohomology

/-!
# Invariants in the cohomology of `G`-spaces and the cohomology of the orbit space

Let `(X, A)` be a pair of `G`-spaces, `G` finite, for which the comparison of the chain complexes
`C_*(X, A; Abb(?/G, ℤ)) → C_*(X/G, A/G; ℤ)` is a quasi-isomorphism; this holds for relative
`G`-complexes. If multiplication by `|G|` is an isomorphism of the abelian group `K`, then the
projection `π : X → X/G` induces an isomorphism of `H^n(X/G, A/G; K)` with the group of
`G`-invariant elements of `H^n(X, A; K)`. This is the cohomological form of T. tom Dieck,
*Transformation Groups*, de Gruyter 1987, II (9.13), p. 166, for these pairs.

The proof uses the chain maps `C_*(X, A; ℤ) → C_*(X, A; Abb(?/G, ℤ))`, `[σ] ↦ [G σ]`, and
`C_*(X, A; Abb(?/G, ℤ)) → C_*(X, A; ℤ)`, `[G σ] ↦ Σ_g [g σ]`, whose compositions are the
multiplication with `|G|` and the norm `Σ_g g`.

* `GSpacePair.toTopPair P`, `GSpacePair.toTopPairMap`, `GSpacePair.translation g`,
  `GSpacePair.toOrbitPair`: the underlying pair of spaces, the action of the elements of `G`, and
  the projection onto the orbit pair;
* `simplexOrbitHom`, `orbitNormHom`: the two chain maps;
* `injective_toOrbitPair_int`, `mem_range_toOrbitPair_int`: the theorem.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite HomologicalComplex TopPair Simplicial

open scoped Classical

namespace TopComb

universe u w

variable {G : Type u} [Group G]

namespace GSpacePair

/-- The underlying pair of spaces of a pair of `G`-spaces. -/
abbrev toTopPair (P : GSpacePair G) : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of P.carrier) P.sub

/-- The map of pairs of spaces given by a `G`-map of pairs. -/
def toTopPairMap {P Q : GSpacePair G} (f : P ⟶ Q) : P.toTopPair ⟶ Q.toTopPair :=
  TopPair.ofHom (X := P.toTopPair) (Y := Q.toTopPair) (TopCat.ofHom f.toMap)
    (TopCat.ofHom ⟨fun x => ⟨f.toMap x.1, f.mapsTo x.2⟩,
      (f.toMap.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl

variable (P : GSpacePair G)

/-- The action of an element of the group on a pair of `G`-spaces. -/
def translation (g : G) : P.toTopPair ⟶ P.toTopPair :=
  TopPair.ofHom (X := P.toTopPair) (Y := P.toTopPair)
    (TopCat.ofHom ⟨fun x => g • x, continuous_const_smul g⟩)
    (TopCat.ofHom ⟨fun x => ⟨g • x.1, P.smul_mem g x.2⟩,
      ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩) rfl

/-- The projection `(X, A) → (X/G, A/G)`. -/
def toOrbitPair : P.toTopPair ⟶ (orbitPair G).obj P :=
  TopPair.ofHom (X := P.toTopPair) (Y := (orbitPair G).obj P)
    (TopCat.ofHom ⟨Quotient.mk (orbitRel G P.carrier), continuous_quot_mk⟩)
    (TopCat.ofHom ⟨Quotient.mk (orbitRel G P.sub), continuous_quot_mk⟩) rfl

/-- The integral singular chain complex of the underlying pair of spaces. -/
abbrev intChains : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  P.toTopPair.singularChainComplex (coeffModule IntLift.{u})

/-- The singular simplices of the underlying space. -/
def simplexEquiv (n : ℕ) : P.toTopPair.AmbientSimplex n ≃ P.Simplex n :=
  (TopCat.of P.carrier).toSSetObjEquiv (op ⦋n⦌)

variable {P} {n : ℕ}

theorem simplexEquiv_symm_mem_iff (σ : P.Simplex n) :
    (P.simplexEquiv n).symm σ ∈ P.toTopPair.subSimplices n ↔ σ ∈ P.simplexSub n := by
  rw [subSimplices, P.toTopPair.isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff]
  constructor
  · intro h z
    obtain ⟨y, hy⟩ := h ⟨z, rfl⟩
    exact Set.mem_of_eq_of_mem hy.symm y.2
  · rintro h _ ⟨z, rfl⟩
    exact ⟨⟨σ z, h z⟩, rfl⟩

end GSpacePair

open GSpacePair

variable [Finite G]

/-- The Mackey functor `S ↦ Abb(S/G, ℤ)`. -/
local notation "𝐙" => MackeyFunctor.orbitFunctions G IntLift

variable (P : GSpacePair G) (n : ℕ)

/-- The chain map `[σ] ↦ [G σ]` from singular chains to Bredon chains. -/
def simplexOrbitHom :
    (P.intChains).X n →+ ((𝐙).bredonChains.obj P).X n :=
  coeffLift (fun σ => orbitClass IntLift P n (Quotient.mk _ (P.simplexEquiv n σ))) fun σ hσ =>
    orbitClass_eq_zero ((simplexEquiv_symm_mem_iff _).1
      (by rwa [Equiv.symm_apply_apply]))

/-- The norm `Σ_g [g σ]` of an orbit of singular simplices. -/
def orbitNorm (C : orbitRel.Quotient G (P.Simplex n)) :
    IntLift →+ (P.intChains).X n :=
  letI := Fintype.ofFinite G
  Quotient.lift (fun σ : P.Simplex n =>
      ∑ g : G, P.toTopPair.coeffClass IntLift n ((P.simplexEquiv n).symm (g • σ)))
    (fun σ τ h => by
      obtain ⟨g, rfl⟩ := h
      exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => by
        rw [Equiv.coe_mulRight, mul_smul]) C

/-- The chain map `[G σ] ↦ Σ_g [g σ]` from Bredon chains to singular chains. -/
def orbitNormHom :
    ((𝐙).bredonChains.obj P).X n →+ (P.intChains).X n :=
  orbitClassLift (orbitNorm P n) fun σ hσ => by
    let _ := Fintype.ofFinite G
    change ∑ _, _ = _
    exact Finset.sum_eq_zero fun g _ => coeffClass_eq_zero
      ((simplexEquiv_symm_mem_iff _).2 fun z => P.smul_mem g (hσ z))

variable {P n}

theorem simplexOrbitHom_class (σ : P.Simplex n) (k : IntLift) :
    simplexOrbitHom P n (P.toTopPair.coeffClass IntLift n ((P.simplexEquiv n).symm σ) k) =
      orbitClass IntLift P n (Quotient.mk _ σ) k := by
  rw [simplexOrbitHom, coeffLift_class, Equiv.apply_symm_apply]

theorem orbitNormHom_class [Fintype G] (σ : P.Simplex n) (k : IntLift) :
    orbitNormHom P n (orbitClass IntLift P n (Quotient.mk _ σ) k) =
      ∑ g : G, P.toTopPair.coeffClass IntLift n ((P.simplexEquiv n).symm (g • σ)) k := by
  refine (orbitClassLift_class _ _ _ _).trans ?_
  refine (AddMonoidHom.finsetSum_apply _ _ _).trans ?_
  exact Finset.sum_congr (by congr!) fun _ _ => rfl

omit [Finite G] in
theorem simplexEquiv_symm_face (σ : P.Simplex (n + 1)) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj P.toTopPair.fst).δ i ((P.simplexEquiv (n + 1)).symm σ) =
      (P.simplexEquiv n).symm (P.face n i σ) :=
  rfl

omit [Finite G] in
/-- Homomorphisms on singular chains are determined by the values on simplices. -/
theorem simplex_hom_ext {B : Type*} [AddCommGroup B]
    {φ ψ : (P.intChains).X n →+ B}
    (h : ∀ (σ : P.Simplex n) k,
      φ (P.toTopPair.coeffClass IntLift n ((P.simplexEquiv n).symm σ) k) =
        ψ (P.toTopPair.coeffClass IntLift n ((P.simplexEquiv n).symm σ) k)) : φ = ψ :=
  coeff_hom_ext fun σ k => by
    have := h (P.simplexEquiv n σ) k
    rwa [Equiv.symm_apply_apply] at this

theorem simplexOrbitHom_d
    (x : (P.intChains).X (n + 1)) :
    simplexOrbitHom P n ((P.intChains).d (n + 1) n x) =
      ((𝐙).bredonChains.obj P).d (n + 1) n (simplexOrbitHom P (n + 1) x) := by
  refine DFunLike.congr_fun (simplex_hom_ext
    (φ := (simplexOrbitHom P n).comp
      ((P.intChains).d (n + 1) n).hom.toAddMonoidHom)
    (ψ := (((𝐙).bredonChains.obj P).d (n + 1) n).hom.toAddMonoidHom.comp
      (simplexOrbitHom P (n + 1))) fun σ k => ?_) x
  refine (congrArg (simplexOrbitHom P n) (coeffClass_d _ k)).trans ?_
  refine Eq.trans ?_ (congrArg (((𝐙).bredonChains.obj P).d (n + 1) n)
    (simplexOrbitHom_class σ k)).symm
  refine (map_sum _ _ _).trans (Eq.trans ?_ (orbitClass_d _ k).symm)
  exact Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).trans
    (congrArg _ (simplexOrbitHom_class (P.face n i σ) k))

theorem orbitNormHom_d (x : ((𝐙).bredonChains.obj P).X (n + 1)) :
    orbitNormHom P n (((𝐙).bredonChains.obj P).d (n + 1) n x) =
      (P.intChains).d (n + 1) n
        (orbitNormHom P (n + 1) x) := by
  have := Fintype.ofFinite G
  refine DFunLike.congr_fun (orbitClass_hom_ext
    (φ := (orbitNormHom P n).comp (((𝐙).bredonChains.obj P).d (n + 1) n).hom.toAddMonoidHom)
    (ψ := ((P.intChains).d (n + 1) n).hom.toAddMonoidHom.comp
      (orbitNormHom P (n + 1))) fun C k => ?_) x
  induction C using Quotient.inductionOn with
  | h σ =>
  refine (congrArg (orbitNormHom P n) (orbitClass_d _ k)).trans ?_
  refine Eq.trans ?_ (congrArg ((P.intChains).d (n + 1) n)
    (orbitNormHom_class σ k)).symm
  refine (map_sum _ _ _).trans (Eq.trans ?_ (map_sum _ _ _).symm)
  refine Eq.trans ?_ (Finset.sum_congr rfl fun g _ => (coeffClass_d _ k).symm)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).trans ?_
  refine (congrArg _ (orbitNormHom_class (P.face n i σ) k)).trans ?_
  exact map_sum (zsmulAddGroupHom ((-1 : ℤ) ^ (i : ℕ))) _ _

theorem simplexOrbitHom_orbitNormHom (x : ((𝐙).bredonChains.obj P).X n) :
    simplexOrbitHom P n (orbitNormHom P n x) = Nat.card G • x := by
  have := Fintype.ofFinite G
  refine DFunLike.congr_fun (orbitClass_hom_ext
    (φ := (simplexOrbitHom P n).comp (orbitNormHom P n))
    (ψ := nsmulAddMonoidHom (Nat.card G)) fun C k => ?_) x
  induction C using Quotient.inductionOn with
  | h σ =>
  refine (congrArg (simplexOrbitHom P n) (orbitNormHom_class σ k)).trans ((map_sum _ _ _).trans ?_)
  refine (Finset.sum_congr rfl fun g _ => (simplexOrbitHom_class (g • σ) k).trans
    (congrArg (fun C => orbitClass IntLift P n C k)
      (Quotient.sound (s := orbitRel G (P.Simplex n)) ⟨g, rfl⟩))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rfl

omit [Finite G] in
theorem translation_class (g : G) (σ : P.Simplex n) (k : IntLift) :
    (singularChainComplexMap (P.translation g) (coeffModule IntLift.{u})).f n
        (P.toTopPair.coeffClass IntLift n ((P.simplexEquiv n).symm σ) k) =
      P.toTopPair.coeffClass IntLift n ((P.simplexEquiv n).symm (g • σ)) k :=
  coeffClass_map _ _ _

theorem orbitNormHom_simplexOrbitHom [Fintype G]
    (x : (P.intChains).X n) :
    orbitNormHom P n (simplexOrbitHom P n x) =
      ∑ g : G, (singularChainComplexMap (P.translation g) (coeffModule IntLift.{u})).f n x := by
  refine (DFunLike.congr_fun (simplex_hom_ext
    (φ := (orbitNormHom P n).comp (simplexOrbitHom P n))
    (ψ := ∑ g : G, ((singularChainComplexMap (P.translation g)
      (coeffModule IntLift.{u})).f n).hom.toAddMonoidHom) fun σ k => ?_) x).trans
        (AddMonoidHom.finsetSum_apply _ _ _)
  refine (congrArg (orbitNormHom P n) (simplexOrbitHom_class σ k)).trans ?_
  refine (orbitNormHom_class σ k).trans (Eq.trans ?_ (AddMonoidHom.finsetSum_apply _ _ _).symm)
  exact Finset.sum_congr rfl fun g _ => (translation_class g σ k).symm

theorem orbitComparisonHom_simplexOrbitHom
    (x : (P.intChains).X n) :
    orbitComparisonHom IntLift P n (simplexOrbitHom P n x) =
      (singularChainComplexMap P.toOrbitPair (coeffModule IntLift.{u})).f n x := by
  refine DFunLike.congr_fun (simplex_hom_ext
    (φ := (orbitComparisonHom IntLift P n).comp (simplexOrbitHom P n))
    (ψ := ((singularChainComplexMap P.toOrbitPair
      (coeffModule IntLift.{u})).f n).hom.toAddMonoidHom) fun σ k => ?_) x
  refine (congrArg (orbitComparisonHom IntLift P n) (simplexOrbitHom_class σ k)).trans ?_
  refine (orbitComparisonHom_class IntLift _ k).trans ?_
  exact (coeffClass_map P.toOrbitPair ((P.simplexEquiv n).symm σ) k).symm

section Cohomology

variable (P) (K : Type u) [AddCommGroup K]

/-- The homomorphisms `Hom(C_n(X, A; Abb(?/G, ℤ)), K) → C^n(X, A; K)`: composition with
`[σ] ↦ [G σ]`. -/
def simplexOrbitCochainMap : AdditiveChainMap (homCochains ((𝐙).bredonChains.obj P) K)
    (P.toTopPair.singularCochainComplex (coeffModule IntLift.{u}) ℤ (ModuleCat.of ℤ K)) where
  f n :=
    { toFun := fun φ : ((𝐙).bredonChains.obj P).X n ⟶ ModuleCat.of ℤ (ULift.{u + 1} K) =>
        intHom (A := (P.intChains).X n)
          (B := ModuleCat.of ℤ K)
          ((AddEquiv.ulift.toAddMonoidHom.comp φ.hom.toAddMonoidHom).comp (simplexOrbitHom P n))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  comm i j φ := by
    let φ' : ((𝐙).bredonChains.obj P).X i ⟶ ModuleCat.of ℤ (ULift.{u + 1} K) := φ
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    by_cases hij : i + 1 = j
    · subst hij
      exact congrArg (fun y => (φ' y).down) (simplexOrbitHom_d x).symm
    · have h1 : ((𝐙).bredonChains.obj P).d j i = 0 := HomologicalComplex.shape _ _ _ hij
      have h2 : (P.intChains).d j i = 0 :=
        HomologicalComplex.shape _ _ _ hij
      change (φ' (((𝐙).bredonChains.obj P).d j i (simplexOrbitHom P j x))).down =
        (φ' (simplexOrbitHom P i ((P.intChains).d j i x))).down
      rw [h1, h2]
      exact congrArg (fun y => (φ' y).down) (map_zero (simplexOrbitHom P i)).symm

/-- The homomorphisms `C^n(X, A; K) → Hom(C_n(X, A; Abb(?/G, ℤ)), K)`: composition with
`[G σ] ↦ Σ_g [g σ]`. -/
def orbitNormCochainMap : AdditiveChainMap
    (P.toTopPair.singularCochainComplex (coeffModule IntLift.{u}) ℤ (ModuleCat.of ℤ K))
    (homCochains ((𝐙).bredonChains.obj P) K) where
  f n :=
    { toFun := fun φ : (P.intChains).X n ⟶
          ModuleCat.of ℤ K =>
        intHom (A := ((𝐙).bredonChains.obj P).X n) (B := ModuleCat.of ℤ (ULift.{u + 1} K))
          ((AddEquiv.ulift.symm.toAddMonoidHom.comp φ.hom.toAddMonoidHom).comp (orbitNormHom P n))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  comm i j φ := by
    let φ' : (P.intChains).X i ⟶ ModuleCat.of ℤ K := φ
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    by_cases hij : i + 1 = j
    · subst hij
      exact congrArg (fun y => ULift.up (φ' y)) (orbitNormHom_d x).symm
    · have h1 : ((𝐙).bredonChains.obj P).d j i = 0 := HomologicalComplex.shape _ _ _ hij
      have h2 : (P.intChains).d j i = 0 :=
        HomologicalComplex.shape _ _ _ hij
      change ULift.up (φ' ((P.intChains).d j i
          (orbitNormHom P j x))) =
        ULift.up (φ' (orbitNormHom P i (((𝐙).bredonChains.obj P).d j i x)))
      rw [h1, h2]
      exact congrArg (fun y => ULift.up (φ' y)) (map_zero (orbitNormHom P i)).symm

variable {P K} {n : ℕ}

/-- The chain map `C^*(X/G, A/G; K) → Hom(C_*(X, A; Abb(?/G, ℤ)), K)` induced by the comparison. -/
def orbitDualCochainMap (P : GSpacePair G) (K : Type u) [AddCommGroup K] : AdditiveChainMap
    (((orbitPair G).obj P).singularCochainComplex (coeffModule IntLift.{u}) ℤ (ModuleCat.of ℤ K))
    (homCochains ((𝐙).bredonChains.obj P) K) :=
  (AdditiveChainMap.ofHom ((TauCeti.ChainComplex.linearYonedaFunctor ℤ
    (ModuleCat.of ℤ (ULift.{u + 1} K))).map ((orbitComparison G IntLift).app P).op)).comp
      (uliftCochains K P)

theorem bijective_orbitDualCochainMap (h : QuasiIso ((orbitComparison G IntLift).app P)) :
    Function.Bijective ((orbitDualCochainMap P K).homologyHom n) := by
  have h1 := bijective_orbitCohomologyHom_of_quasiIso K P h n
  have h2 : ⇑(orbitCohomologyHom K n P) = ⇑(((𝐙).cochainsOfHom K P).homologyHom n) ∘
      ⇑((orbitDualCochainMap P K).homologyHom n) := by
    funext x
    exact AdditiveChainMap.homologyHom_comp ((𝐙).cochainsOfHom K P) (orbitDualCochainMap P K) n x
  rw [h2] at h1
  exact (Function.Bijective.of_comp_iff' (((𝐙).cochainsOfHom K P).bijective_homologyHom
    (MackeyFunctor.bijective_cochainsOfHom _ K) n) _).1 h1

/-- The composition of the two maps of cochains is the map induced by the projection. -/
theorem simplexOrbitCochainMap_dual (x : ((orbitPair G).obj P).singularCohomology
    (coeffModule IntLift.{u}) ℤ (ModuleCat.of ℤ K) n) :
    (simplexOrbitCochainMap P K).homologyHom n ((orbitDualCochainMap P K).homologyHom n x) =
      TopPair.singularCohomologyMap P.toOrbitPair n x := by
  rw [← AdditiveChainMap.homologyHom_comp, ← AdditiveChainMap.homologyHom_ofHom]
  refine AdditiveChainMap.homologyHom_congr _ _ (fun i φ => ?_) n x
  let φ' : ((orbitSingularChains G IntLift).obj P).X i ⟶ ModuleCat.of ℤ K := φ
  exact ModuleCat.hom_ext (LinearMap.ext fun y =>
    congrArg φ' (orbitComparisonHom_simplexOrbitHom y))

theorem orbitNormCochainMap_simplexOrbit (x : (homCochains ((𝐙).bredonChains.obj P) K).homology n) :
    (orbitNormCochainMap P K).homologyHom n ((simplexOrbitCochainMap P K).homologyHom n x) =
      Nat.card G • x := by
  rw [← AdditiveChainMap.homologyHom_comp]
  refine AdditiveChainMap.homologyHom_eq_nsmul _ _ (fun i φ => ?_) n x
  let φ' : ((𝐙).bredonChains.obj P).X i ⟶ ModuleCat.of ℤ (ULift.{u + 1} K) := φ
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  exact (congrArg φ' (simplexOrbitHom_orbitNormHom y)).trans (map_nsmul φ'.hom _ _)

theorem simplexOrbitCochainMap_orbitNorm [Fintype G] (x : P.toTopPair.singularCohomology
    (coeffModule IntLift.{u}) ℤ (ModuleCat.of ℤ K) n) :
    (simplexOrbitCochainMap P K).homologyHom n ((orbitNormCochainMap P K).homologyHom n x) =
      ∑ g : G, TopPair.singularCohomologyMap (P.translation g) n x := by
  rw [← AdditiveChainMap.homologyHom_comp]
  refine (AdditiveChainMap.homologyHom_eq_sum _ (fun g => TopPair.singularCochainComplexMap
    (P.translation g)) (fun i φ => ?_) n x)
  let φ' : P.intChains.X i ⟶ ModuleCat.of ℤ K := φ
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  refine (congrArg φ' (orbitNormHom_simplexOrbitHom y)).trans ((map_sum φ'.hom _ _).trans ?_)
  let ev : (P.intChains.X i ⟶ ModuleCat.of ℤ K) →+ K :=
    { toFun := fun χ => χ y, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact (map_sum ev (fun g => (singularChainComplexMap (P.translation g)
    (coeffModule IntLift.{u})).f i ≫ φ') Finset.univ).symm

omit [Finite G] in
/-- The multiplication by a natural number on `Hom(A, B)` is bijective if it is so on `B`. -/
theorem bijective_nsmul_hom (A B : ModuleCat.{w} ℤ) {m : ℕ}
    (hB : Function.Bijective fun b : B => m • b) :
    Function.Bijective fun φ : A ⟶ B => m • φ := by
  constructor
  · intro φ ψ h
    refine ModuleCat.hom_ext (LinearMap.ext fun x => hB.1 ?_)
    exact congrArg (fun χ : A ⟶ B => χ x) h
  · intro φ
    let e : B ≃+ B := AddEquiv.ofBijective (nsmulAddMonoidHom m) hB
    refine ⟨intHom (e.symm.toAddMonoidHom.comp φ.hom.toAddMonoidHom), ?_⟩
    exact ModuleCat.hom_ext (LinearMap.ext fun x => e.apply_symm_apply (φ x))

variable (P) in
omit [Finite G] in
theorem bijective_card_homCochains (hK : Function.Bijective fun k : K => Nat.card G • k) (n : ℕ) :
    Function.Bijective fun x : (homCochains ((𝐙).bredonChains.obj P) K).homology n =>
      Nat.card G • x := by
  refine AdditiveChainMap.bijective_nsmul_homology _ _ (fun i => bijective_nsmul_hom
    (((𝐙).bredonChains.obj P).X i) (ModuleCat.of ℤ (ULift.{u + 1} K)) ?_) n
  exact (Equiv.ulift.symm.bijective.comp hK).comp Equiv.ulift.bijective

/-- **Injectivity of `π^* : H^n(X/G, A/G; K) → H^n(X, A; K)`** if `|G|` acts bijectively on
`K`. -/
theorem injective_toOrbitPair_int (h : QuasiIso ((orbitComparison G IntLift).app P))
    (hK : Function.Bijective fun k : K => Nat.card G • k) :
    Function.Injective (TopPair.singularCohomologyMap (R := coeffModule IntLift.{u}) (k := ℤ)
      (M := ModuleCat.of ℤ K) P.toOrbitPair n) := by
  refine (injective_iff_map_eq_zero (TopPair.singularCohomologyMap (R := coeffModule IntLift.{u})
    (k := ℤ) (M := ModuleCat.of ℤ K) P.toOrbitPair n).hom.toAddMonoidHom).2 fun x hx => ?_
  have hx : TopPair.singularCohomologyMap P.toOrbitPair n x = 0 := hx
  have h1 := orbitNormCochainMap_simplexOrbit ((orbitDualCochainMap P K).homologyHom n x)
  rw [simplexOrbitCochainMap_dual, hx, map_zero] at h1
  have h2 := (bijective_card_homCochains P hK n).1 (h1.symm.trans (nsmul_zero _).symm)
  exact (bijective_orbitDualCochainMap h).1 (h2.trans (map_zero _).symm)

/-- **The image of `π^* : H^n(X/G, A/G; K) → H^n(X, A; K)` contains the invariant elements** if
`|G|` acts bijectively on `K`. -/
theorem mem_range_toOrbitPair_int (h : QuasiIso ((orbitComparison G IntLift).app P))
    (hK : Function.Bijective fun k : K => Nat.card G • k)
    (x : P.toTopPair.singularCohomology (coeffModule IntLift.{u}) ℤ (ModuleCat.of ℤ K) n)
    (hx : ∀ g : G, TopPair.singularCohomologyMap (P.translation g) n x = x) :
    ∃ y : ((orbitPair G).obj P).singularCohomology (coeffModule IntLift.{u}) ℤ (ModuleCat.of ℤ K) n,
      TopPair.singularCohomologyMap P.toOrbitPair n y = x := by
  have := Fintype.ofFinite G
  obtain ⟨w, hw⟩ := (bijective_card_homCochains P hK n).2
    ((orbitNormCochainMap P K).homologyHom n x)
  have hw : Nat.card G • w = (orbitNormCochainMap P K).homologyHom n x := hw
  obtain ⟨y, rfl⟩ := (bijective_orbitDualCochainMap h).2 w
  refine ⟨y, (AdditiveChainMap.bijective_nsmul_homology _ (Nat.card G)
    (fun i => bijective_nsmul_hom (P.intChains.X i) (ModuleCat.of ℤ K) hK) n).1 ?_⟩
  have h1 := congrArg ((simplexOrbitCochainMap P K).homologyHom n) hw
  rw [map_nsmul, simplexOrbitCochainMap_dual, simplexOrbitCochainMap_orbitNorm,
    Finset.sum_congr rfl fun g _ => hx g, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card] at h1
  exact h1

end Cohomology

end TopComb

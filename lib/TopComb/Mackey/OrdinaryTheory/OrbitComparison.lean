module

public import TopComb.Mackey.OrdinaryTheory.OrbitClasses
public import TopComb.Mackey.OrdinaryTheory.Uniqueness

/-!
# Bredon homology and the homology of orbit spaces

For the Mackey functor `M(S) = Abb(S/G, K)`, the projection `X → X/G` induces chain maps
`C_*(X, A; M) → C_*(X/G, A/G; K)`, `k · [C] ↦ k · [p C]`, natural in the pair `(X, A)` of
`G`-spaces. They are quasi-isomorphisms on finite-dimensional relative `G`-complexes, of any
number of cells (T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (9.9)).

* `GSpacePair.orbitSimplex`: the singular simplex of `X/G` given by an orbit of singular simplices
  of `X`;
* `orbitComparison K`: the natural transformation of chain complexes;
* `bijective_orbitComparison`: it is bijective on `n`-chains if every singular `n`-simplex of `X/G`
  comes from exactly one orbit of simplices of `X`, for example for discrete `X`;
* `quasiIso_orbitComparison_of_finiteDimensional`: finite-dimensional relative `G`-complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite Simplicial TopPair
open Convexity (StdSimplex)

namespace TopComb

universe u

variable {G : Type u} [Group G]

/-- An additive map as a morphism in the category of `ℤ`-modules. -/
def intHom {A B : ModuleCat.{u} ℤ} (f : A →+ B) : A ⟶ B :=
  ModuleCat.ofHom (functorIntLinear f)

@[simp]
theorem intHom_apply {A B : ModuleCat.{u} ℤ} (f : A →+ B) (x : A) : intHom f x = f x :=
  rfl

namespace GSpacePair

variable (P : GSpacePair G) {Q : GSpacePair G} (n : ℕ)

/-- The singular simplex of `X/G` given by an orbit of singular simplices of `X`. -/
def orbitSimplex : orbitRel.Quotient G (P.Simplex n) → ((orbitPair G).obj P).AmbientSimplex n :=
  Quotient.lift (fun σ : P.Simplex n => ((TopCat.of (orbitRel.Quotient G P.carrier)).toSSetObjEquiv
      (op ⦋n⦌)).symm ⟨fun z => Quotient.mk _ (σ z), continuous_quot_mk.comp σ.continuous⟩)
    fun σ τ h => by
      obtain ⟨g, hg⟩ := h
      refine congrArg _ (ContinuousMap.ext fun z => Quotient.sound ⟨g, ?_⟩)
      exact DFunLike.congr_fun hg z

variable {P n}

theorem orbitSimplex_mem_iff (σ : P.Simplex n) :
    P.orbitSimplex n (Quotient.mk _ σ) ∈ ((orbitPair G).obj P).subSimplices n ↔
      σ ∈ P.simplexSub n := by
  rw [subSimplices,
    ((orbitPair G).obj P).isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff]
  constructor
  · intro h z
    exact (mem_range_orbitPair_map (σ z)).1 (h ⟨z, rfl⟩)
  · rintro h _ ⟨z, rfl⟩
    exact (mem_range_orbitPair_map (σ z)).2 (h z)

theorem orbitSimplex_map (h : P ⟶ Q) (C : orbitRel.Quotient G (P.Simplex n)) :
    (TopCat.toSSet.map (TopPair.Hom.fst ((orbitPair G).map h))).app _ (P.orbitSimplex n C) =
      Q.orbitSimplex n (OrbitFunction.map (simplexMap h n) C) := by
  induction C using Quotient.inductionOn with
  | h σ => rfl

theorem orbitSimplex_face (C : orbitRel.Quotient G (P.Simplex (n + 1))) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopPair.fst (X := (orbitPair G).obj P))).δ i (P.orbitSimplex (n + 1) C) =
      P.orbitSimplex n (OrbitFunction.map (P.face n i) C) := by
  induction C using Quotient.inductionOn with
  | h σ => rfl

variable (P n) in
/-- For a discrete `G`-space every singular simplex of the orbit space comes from exactly one orbit
of singular simplices. -/
theorem bijective_orbitSimplex_of_discrete [DiscreteTopology P.carrier] :
    Function.Bijective (P.orbitSimplex n) := by
  let e := (TopCat.of (orbitRel.Quotient G P.carrier)).toSSetObjEquiv (op ⦋n⦌)
  constructor
  · intro C D h
    induction C using Quotient.inductionOn with
    | h σ =>
    induction D using Quotient.inductionOn with
    | h τ =>
      have h1 := DFunLike.congr_fun (e.symm.injective h) (Classical.arbitrary _)
      obtain ⟨g, hg⟩ := Quotient.exact h1
      refine Quotient.sound ⟨g, ?_⟩
      have hg : g • P.simplexValue n τ = P.simplexValue n σ := hg
      change g • τ = σ
      rw [← P.constSimplex_simplexValue n σ, ← hg, map_smul, constSimplex_simplexValue]
  · intro σ
    have hd : DiscreteTopology (orbitRel.Quotient G P.carrier) := discreteTopology_orbitPair P
    obtain ⟨x, hx⟩ := Quotient.exists_rep (e σ (Classical.arbitrary _))
    refine ⟨Quotient.mk _ (P.constSimplex n x), e.injective ?_⟩
    refine (e.apply_symm_apply _).trans (ContinuousMap.ext fun z => ?_)
    exact hx.trans ((e σ).continuous.isConst_of_preconnectedSpace _ _)

end GSpacePair

open GSpacePair

variable [Finite G] (K : Type u) [AddCommGroup K] (P : GSpacePair G) (n : ℕ)

/-- The Mackey functor `S ↦ Abb(S/G, K)`. -/
local notation "𝐌" => MackeyFunctor.orbitFunctions G K

/-- The homomorphism `C_n(X, A; M) → C_n(X/G, A/G; K)`, `k · [C] ↦ k · [p C]`. -/
def orbitComparisonHom : ((𝐌).bredonChains.obj P).X n →+ ((orbitSingularChains G K).obj P).X n :=
  orbitClassLift (fun C => ((orbitPair G).obj P).coeffClass K n (P.orbitSimplex n C))
    fun σ hσ => coeffClass_eq_zero ((orbitSimplex_mem_iff σ).2 hσ)

variable {P n}

@[simp]
theorem orbitComparisonHom_class (C : orbitRel.Quotient G (P.Simplex n)) (k : K) :
    orbitComparisonHom K P n (orbitClass K P n C k) =
      ((orbitPair G).obj P).coeffClass K n (P.orbitSimplex n C) k :=
  orbitClassLift_class _ _ C k

theorem orbitComparisonHom_d (x : ((𝐌).bredonChains.obj P).X (n + 1)) :
    orbitComparisonHom K P n (((𝐌).bredonChains.obj P).d (n + 1) n x) =
      ((orbitSingularChains G K).obj P).d (n + 1) n (orbitComparisonHom K P (n + 1) x) := by
  refine DFunLike.congr_fun (orbitClass_hom_ext
    (φ := (orbitComparisonHom K P n).comp (((𝐌).bredonChains.obj P).d (n + 1) n).hom.toAddMonoidHom)
    (ψ := (((orbitSingularChains G K).obj P).d (n + 1) n).hom.toAddMonoidHom.comp
      (orbitComparisonHom K P (n + 1))) fun C k => ?_) x
  refine (congrArg (orbitComparisonHom K P n) (orbitClass_d C k)).trans ?_
  refine Eq.trans ?_ (congrArg (((orbitSingularChains G K).obj P).d (n + 1) n)
    (orbitComparisonHom_class K C k)).symm
  refine (map_sum _ _ _).trans (Eq.trans ?_ (coeffClass_d (P.orbitSimplex (n + 1) C) k).symm)
  refine Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).trans (congrArg _ ?_)
  rw [orbitComparisonHom_class, orbitSimplex_face]

theorem orbitComparisonHom_map {Q : GSpacePair G} (h : P ⟶ Q)
    (x : ((𝐌).bredonChains.obj P).X n) :
    orbitComparisonHom K Q n (((𝐌).bredonChains.map h).f n x) =
      ((orbitSingularChains G K).map h).f n (orbitComparisonHom K P n x) := by
  refine DFunLike.congr_fun (orbitClass_hom_ext
    (φ := (orbitComparisonHom K Q n).comp (((𝐌).bredonChains.map h).f n).hom.toAddMonoidHom)
    (ψ := (((orbitSingularChains G K).map h).f n).hom.toAddMonoidHom.comp
      (orbitComparisonHom K P n)) fun C k => ?_) x
  refine (congrArg (orbitComparisonHom K Q n) (orbitClass_map h C k)).trans ?_
  refine Eq.trans ?_ (congrArg (((orbitSingularChains G K).map h).f n)
    (orbitComparisonHom_class K C k)).symm
  rw [orbitComparisonHom_class, ← orbitSimplex_map]
  exact (coeffClass_map ((orbitPair G).map h) _ k).symm

/-- **The comparison is bijective on `n`-chains** if every singular `n`-simplex of `X/G` comes from
exactly one orbit of singular `n`-simplices of `X`. -/
theorem bijective_orbitComparisonHom (h : Function.Bijective (P.orbitSimplex n)) :
    Function.Bijective (orbitComparisonHom K P n) := by
  let e := Equiv.ofBijective _ h
  let inv : ((orbitSingularChains G K).obj P).X n →+ ((𝐌).bredonChains.obj P).X n :=
    coeffLift (P := (orbitPair G).obj P) (fun σ => orbitClass K P n (e.symm σ)) fun σ hσ => by
      obtain ⟨C, rfl⟩ := e.surjective σ
      rw [e.symm_apply_apply]
      induction C using Quotient.inductionOn with
      | h τ => exact orbitClass_eq_zero ((orbitSimplex_mem_iff τ).1 hσ)
  have h1 : inv.comp (orbitComparisonHom K P n) = AddMonoidHom.id _ :=
    orbitClass_hom_ext fun C k => by
      refine (congrArg inv (orbitComparisonHom_class K C k)).trans ?_
      refine (coeffLift_class _ _ _ _).trans ?_
      exact congrArg (fun D => orbitClass K P n D k) (e.symm_apply_apply C)
  have h2 : (orbitComparisonHom K P n).comp inv = AddMonoidHom.id _ :=
    coeff_hom_ext fun σ k => by
      refine (congrArg (orbitComparisonHom K P n) (coeffLift_class _ _ _ _)).trans ?_
      refine (orbitComparisonHom_class K _ k).trans ?_
      exact congrArg (fun τ => ((orbitPair G).obj P).coeffClass K n τ k) (e.apply_symm_apply σ)
  exact ⟨Function.LeftInverse.injective (g := inv) (DFunLike.congr_fun h1),
    Function.RightInverse.surjective (g := inv) (DFunLike.congr_fun h2)⟩

variable (G) in
/-- The singular chain complexes of the orbit pairs, in the universe of the Bredon chains. -/
abbrev orbitSingularChainsUp : GSpacePair G ⥤ ChainComplex (ModuleCat.{u + 1} ℤ) ℕ :=
  orbitSingularChains G K ⋙
    (ModuleCat.uliftFunctor.{u + 1, u} ℤ).mapHomologicalComplex (ComplexShape.down ℕ)

variable (G) in
/-- **The natural chain maps `C_*(X, A; M) → C_*(X/G, A/G; K)`** for `M(S) = Abb(S/G, K)`. -/
def orbitComparison : (𝐌).bredonChains ⟶ orbitSingularChainsUp G K where
  app P :=
    { f := fun n => intHom (B := ((orbitSingularChainsUp G K).obj P).X n)
        (AddEquiv.ulift.symm.toAddMonoidHom.comp (orbitComparisonHom K P n))
      comm' := fun i j hij => by
        obtain rfl : j + 1 = i := hij
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        exact congrArg ULift.up (orbitComparisonHom_d K x).symm }
  naturality P Q h := HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => congrArg ULift.up (orbitComparisonHom_map K h x))

theorem orbitComparison_app_apply (x : ((𝐌).bredonChains.obj P).X n) :
    ((orbitComparison G K).app P).f n x = ULift.up (orbitComparisonHom K P n x) :=
  rfl

/-- **The class of pairs with `C_*(X, A; M) ≃ C_*(X/G, A/G; K)`** is closed under homotopy
equivalence, excision and exact sequences. -/
theorem excisiveClass_orbitComparison :
    ExcisiveClass fun P : GSpacePair G => QuasiIso ((orbitComparison G K).app P) :=
  (𝐌).homologicalFunctor_bredonChains.quasiIsoClass
    (homologicalFunctor_orbitSingularChains G K).ulift (orbitComparison G K)

/-- The comparison is an isomorphism for discrete `G`-spaces. -/
theorem quasiIso_orbitComparison_of_discrete (P : GSpacePair G) [DiscreteTopology P.carrier] :
    QuasiIso ((orbitComparison G K).app P) := by
  have (n : ℕ) : IsIso (((orbitComparison G K).app P).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (Function.Bijective.comp (g := ULift.up)
      ULift.up_bijective
      (bijective_orbitComparisonHom K (P.bijective_orbitSimplex_of_discrete n)))
  have := HomologicalComplex.Hom.isIso_of_components ((orbitComparison G K).app P)
  infer_instance

/-- **(9.9) at the level of chains**: `C_*(X, A; M) → C_*(X/G, A/G; K)` is a quasi-isomorphism for
finite-dimensional relative `G`-complexes. -/
theorem quasiIso_orbitComparison_of_finiteDimensional [TopologicalSpace G] [DiscreteTopology G]
    {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
    (L : RelGCWComplex G C D) {N : ℕ} (hN : L.skeletonLT N = C) :
    QuasiIso ((orbitComparison G K).app L.spacePair) :=
  (excisiveClass_orbitComparison K).finiteDimensional L hN fun _ _ =>
    quasiIso_orbitComparison_of_discrete K _

end TopComb

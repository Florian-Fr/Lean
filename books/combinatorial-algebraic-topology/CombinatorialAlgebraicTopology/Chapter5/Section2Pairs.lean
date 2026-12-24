module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import TauCeti.AlgebraicTopology.Cellular.Chains
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TopComb.Nerve.Gluing
public import TopComb.Algebra.ChainSubcomplex
public import TopComb.Homology.ReducedPairSequence
public import TopComb.Simplicial.WedgeComplex

/-!
# Chapter 5, Section 2: The long exact sequence of a pair

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 5.2.1, pp. 82–83: Definitions 5.8, 5.9
and 5.13, Theorem 5.10, Remarks 5.11 and 5.12 and Proposition 5.14.

A pair of spaces is an object of `TopPair` of Mathlib, and `TopPair.ofSubset A` is the pair `(X, A)`
of a space `X` and a subspace `A`. Homology is singular homology with coefficients in an object `R`
of an abelian category with coproducts, for example a commutative ring as a module over itself. The
map `H_*(A) → H_*(X)` is the map induced by the inclusion `P.map`, the map `H_*(X) → H_*(X, A)` is
`P.singularHomologyπ R _`, and the connecting homomorphism is `P.singularHomologyδ R _ _`.
-/

@[expose] public section

open CategoryTheory HomologicalComplex Limits Set Topology TopComb TopComb.Nerve AlgebraicTopology
  TauCeti

universe w v u

namespace CombinatorialAlgebraicTopology

/-- **Definition 5.8** (p. 82): a subset `A` of a space `X` with the subspace topology gives the
pair of spaces `(X, A)`. If `X` is a CW complex and `A` is a subcomplex, then `A` is closed and a CW
complex, and `(X, A)` is a CW pair. If `K` is a subcomplex of a simplicial complex `L`, then the
polyhedron of `K` is embedded in the polyhedron of `L` as a closed subspace, and this gives a
simplicial pair. -/
theorem definition_5_8 :
    (∀ (X : TopCat.{w}) (A : Set X), (TopPair.ofSubset A).fst = X ∧
      (TopPair.ofSubset A).snd = TopCat.of A ∧
      ∀ a : A, (TopPair.ofSubset A).map a = (a : X)) ∧
    (∀ (X : Type w) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
      (A : CWComplex.Subcomplex (univ : Set X)), IsClosed (A : Set X) ∧
        Nonempty (CWComplex (A : Set X))) ∧
    ∀ (V : Type w) (K L : PreAbstractSimplicialComplex V) (h : K ≤ L),
      IsClosedEmbedding (polyInclusion h) :=
  ⟨fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩, fun _ _ _ _ A => ⟨A.closed, ⟨inferInstance⟩⟩,
    fun _ _ _ h => isClosedEmbedding_polyInclusion h⟩

/-- **Definition 5.9** (p. 83): the relative homology of a pair of spaces `(X, A)` with coefficients
in a commutative ring `R` is the homology of the quotient of the singular chain complex of `X` by
the image of the singular chain complex of `A`, which is a subcomplex. The isomorphism is compatible
with the maps from the homology of `X`. -/
theorem definition_5_9 (R : Type w) [CommRing R] (P : TopPair.{w}) (n : ℕ) :
    let i := (P.singularChainComplexShortComplex (ModuleCat.of R R)).f
    (∀ m, Function.Injective (i.f m)) ∧
    ∃ e : (chainQuotient _ (fun m => LinearMap.range (i.f m).hom)
        (range_le_comap_d (P.singularChainComplexShortComplex (ModuleCat.of R R)))).homology n ≅
        P.singularHomology (ModuleCat.of R R) n,
      homologyMap (chainQuotientπ _ _ (range_le_comap_d
        (P.singularChainComplexShortComplex (ModuleCat.of R R)))) n ≫ e.hom =
        P.singularHomologyπ (ModuleCat.of R R) n := by
  have h := P.shortExact_singularChainComplexShortComplex (ModuleCat.of R R)
  refine ⟨fun m => ((shortExact_iff_degreewise_shortExact _).1 h m).moduleCat_injective_f,
    (homologyFunctor _ _ n).mapIso (chainQuotientIso h), ?_⟩
  exact (homologyMap_comp _ _ n).symm.trans
    (congrArg (homologyMap · n) (chainQuotientπ_comp_chainQuotientIso_hom h))

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- **Theorem 5.10** (p. 83), the long exact sequence of a pair (5.6): for every pair of spaces
`(X, A)` the sequence
`⋯ → Hₙ₊₁(X, A) → Hₙ(A) → Hₙ(X) → Hₙ(X, A) → ⋯ → H₀(X) → H₀(X, A) → 0` is exact. -/
theorem theorem_5_10 (P : TopPair.{w}) :
    (∀ n, (ShortComplex.mk _ _ (P.singularHomologyδ_comp R (n + 1) n)).Exact) ∧
    (∀ n, (ShortComplex.mk _ _ (P.homologyMap_comp_singularHomologyπ R n)).Exact) ∧
    (∀ n, (ShortComplex.mk _ _ (P.singularHomologyπ_comp_singularHomologyδ R (n + 1) n)).Exact) ∧
    Epi (P.singularHomologyπ R 0) :=
  ⟨fun n => P.singularHomology_exact_subspace R (n + 1) n, P.singularHomology_exact_space R,
    fun n => P.singularHomology_exact_relative R (n + 1) n, inferInstance⟩

/-- **Remark 5.11** (p. 83), the reduced long exact sequence of a pair (5.7): the sequence
`⋯ → Hₙ₊₁(X, A) → H̃ₙ(A) → H̃ₙ(X) → Hₙ(X, A) → ⋯ → H̃₀(X) → H₀(X, A)` is exact, and its last map is
surjective if `A` is nonempty. The maps to and from the relative homology are the ones of the
sequence (5.6): the connecting homomorphism of (5.6) is the composite of the reduced one and the
inclusion of the reduced homology of `A`, and the map from the reduced homology of `X` is the
composite of the inclusion and the map of (5.6). -/
theorem remark_5_11 (P : TopPair.{w}) :
    (∀ n, P.reducedSingularHomologyδ R n ≫ (reducedSingularHomologyι R n).app P.snd =
      P.singularHomologyδ R (n + 1) n) ∧
    (∀ n, ∃ h : P.reducedSingularHomologyδ R n ≫
      (reducedSingularHomologyFunctor R n).map P.map = 0, (ShortComplex.mk _ _ h).Exact) ∧
    (∀ n, ∃ h : (reducedSingularHomologyFunctor R n).map P.map ≫
      (reducedSingularHomologyι R n).app P.fst ≫ P.singularHomologyπ R n = 0,
        (ShortComplex.mk _ _ h).Exact) ∧
    (∀ n, ∃ h : ((reducedSingularHomologyι R (n + 1)).app P.fst ≫
      P.singularHomologyπ R (n + 1)) ≫ P.reducedSingularHomologyδ R n = 0,
        (ShortComplex.mk _ _ h).Exact) ∧
    (Nonempty P.snd → Epi ((reducedSingularHomologyι R 0).app P.fst ≫
      P.singularHomologyπ R 0)) :=
  ⟨P.reducedSingularHomologyδ_comp_ι R,
    fun n => ⟨_, reducedHomology_exact_subspace R P n⟩,
    fun n => ⟨_, reducedHomology_exact_space R P n⟩,
    fun n => ⟨_, reducedHomology_exact_relative R P n⟩, fun _ => epi_reducedToRelative_zero R P⟩

/-- **Remark 5.12** (p. 83): the relative cochains of a pair `(X, A)` with values in `M`, that is
the maps from the relative chains `Cₙ(X, A)` to `M`, are the cochains of `X` that have the value
zero on the singular simplices of `A`. The relative cohomology is the cohomology of the complex of
these cochains, and the sequence (5.8),
`0 → H⁰(X, A) → H⁰(X) → H⁰(A) → ⋯ → Hⁿ(X, A) → Hⁿ(X) → Hⁿ(A) → Hⁿ⁺¹(X, A) → ⋯`, is exact. -/
theorem remark_5_12 (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C] (M : C) :
    (∀ n, Function.Injective (fun φ : (P.singularChainComplex R).X n ⟶ M =>
        (P.singularChainComplexπ R).f n ≫ φ) ∧
      range (fun φ : (P.singularChainComplex R).X n ⟶ M => (P.singularChainComplexπ R).f n ≫ φ) =
        {ψ | ∀ σ, (TopCat.toSSet.obj P.fst).ιChainComplex
          ((TopCat.toSSet.map P.map).app (.op (.mk n)) σ) ≫ ψ = 0}) ∧
    (∀ n, P.singularCohomology R k M n =
      ((P.singularChainComplex R).linearYonedaObj k M).homology n) ∧
    Mono (P.singularCohomologyπ R k M 0) ∧
    (∀ n, (ShortComplex.mk _ _
      (P.singularCohomologyπ_comp_singularCohomologyMap R k M n)).Exact) ∧
    (∀ n, (ShortComplex.mk _ _
      (P.singularCohomologyMap_comp_singularCohomologyδ R k M n (n + 1))).Exact) ∧
    (∀ n, ∃ h : P.singularCohomologyδ R k M n (n + 1) ≫ P.singularCohomologyπ R k M (n + 1) = 0,
      (ShortComplex.mk _ _ h).Exact) := by
  refine ⟨fun n => ?_, fun _ => rfl, inferInstance, P.singularCohomology_exact_space R k M,
    fun n => P.singularCohomology_exact_subspace R k M n (n + 1),
    fun n => ⟨_, P.singularCohomology_exact_relative R k M n (n + 1)⟩⟩
  have hS := (shortExact_iff_degreewise_shortExact _).1
    (P.shortExact_singularChainComplexShortComplex R) n
  have hπ : Epi ((P.singularChainComplexπ R).f n) := hS.epi_g
  refine ⟨fun φ φ' h => (cancel_epi _).1 h, Set.ext fun ψ => ?_⟩
  have h0 : ∀ σ, (TopCat.toSSet.obj P.snd).ιChainComplex σ ≫
      (SSet.chainComplexMap (TopCat.toSSet.map P.map) R).f n =
      (TopCat.toSSet.obj P.fst).ιChainComplex
        ((TopCat.toSSet.map P.map).app (.op (.mk n)) σ) :=
    SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map P.map) R
  have h1 : (SSet.chainComplexMap (TopCat.toSSet.map P.map) R).f n ≫
      (P.singularChainComplexπ R).f n = 0 :=
    ((P.singularChainComplexShortComplex R).map (eval C (ComplexShape.down ℕ) n)).zero
  constructor
  · rintro ⟨φ, rfl⟩ σ
    refine (congrArg (· ≫ (P.singularChainComplexπ R).f n ≫ φ) (h0 σ)).symm.trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans comp_zero)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ) h1).trans zero_comp)
  · intro hψ
    have h : (SSet.chainComplexMap (TopCat.toSSet.map P.map) R).f n ≫ ψ = 0 := by
      refine SSet.chainComplex_hom_ext fun σ => ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ) (h0 σ)).trans ?_)
      exact (hψ σ).trans comp_zero.symm
    exact ⟨hS.gIsCokernel.desc (CokernelCofork.ofπ ψ h),
      hS.gIsCokernel.fac (CokernelCofork.ofπ ψ h) WalkingParallelPair.one⟩

/-- **Definition 5.13** (p. 83): the maps between pairs of spaces `(X, A)` and `(X', A')` are the
continuous maps `φ` from `X` to `X'` with `φ(A) ⊆ A'`. -/
theorem definition_5_13 {X X' : TopCat.{w}} (A : Set X) (A' : Set X') :
    ∃ e : (TopPair.ofSubset A ⟶ TopPair.ofSubset A') ≃ {φ : X ⟶ X' // MapsTo φ A A'},
      (∀ f, (e f).1 = TopPair.Hom.fst f) ∧
        ∀ φ, e.symm φ = TopPair.ofSubsetMap φ.1 φ.2 := by
  refine ⟨⟨fun f => ⟨TopPair.Hom.fst f, ?_⟩, fun φ => TopPair.ofSubsetMap φ.1 φ.2, fun f => ?_,
    fun φ => Subtype.ext (TopPair.ofSubsetMap_fst φ.1 φ.2)⟩, fun _ => rfl, fun _ => rfl⟩
  · have h := TopPair.mapsTo_range_map_of_hom f
    rwa [TopPair.range_ofSubset_map] at h
  · ext1
    · exact TopCat.hom_ext (ContinuousMap.ext fun a => Subtype.ext
        ((TopPair.ofSubsetMap_snd_apply _ _ a).trans (congrArg (fun g => g a) f.w.symm)))
    · exact TopPair.ofSubsetMap_fst _ _

/-- **Proposition 5.14** (p. 83): a map `φ` between pairs of spaces induces maps between the terms
of the long exact sequences (5.6) of the pairs, which commute with the maps of the sequences. -/
theorem proposition_5_14 {P P' : TopPair.{w}} (φ : P ⟶ P') (n : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map P.map) R n ≫
        SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst φ)) R n =
      SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd φ)) R n ≫
        SSet.homologyMap (TopCat.toSSet.map P'.map) R n ∧
    P.singularHomologyπ R n ≫ TopPair.singularHomologyMap φ R n =
      SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst φ)) R n ≫ P'.singularHomologyπ R n ∧
    P.singularHomologyδ R (n + 1) n ≫
        SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd φ)) R n =
      TopPair.singularHomologyMap φ R (n + 1) ≫ P'.singularHomologyδ R (n + 1) n := by
  refine ⟨?_, (TopPair.singularHomologyπ_naturality φ R n).symm,
    TopPair.singularHomologyδ_naturality R φ (n + 1) n⟩
  rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun g => SSet.homologyMap (TopCat.toSSet.map g) R n) φ.w.symm

/-- **The cellular chain groups in terms of pairs** (p. 84): for a CW complex the composites of the
connecting homomorphism `Hₖ₊₁(X⁽ᵏ⁺¹⁾, X⁽ᵏ⁾) → Hₖ(X⁽ᵏ⁾)` and the map `Hₖ(X⁽ᵏ⁾) → Hₖ(X⁽ᵏ⁾, X⁽ᵏ⁻¹⁾)`
are the cellular boundary operators, and two consecutive ones have the composite zero, because the
composite of the map `Hₖ₊₁(X⁽ᵏ⁺¹⁾) → Hₖ₊₁(X⁽ᵏ⁺¹⁾, X⁽ᵏ⁾)` and the connecting homomorphism is zero. -/
theorem section_5_2_cellular {X : Type w} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] (k : ℕ) :
    cellularChainGroup (univ : Set X) R k =
      (skeletonPair (univ : Set X) k).singularHomology R k ∧
    cellularDifferential (univ : Set X) R k =
      (skeletonPair (univ : Set X) (k + 1)).singularHomologyδ R (k + 1) k ≫
        (skeletonPair (univ : Set X) k).singularHomologyπ R k ∧
    (skeletonPair (univ : Set X) (k + 1)).singularHomologyπ R (k + 1) ≫
      (skeletonPair (univ : Set X) (k + 1)).singularHomologyδ R (k + 1) k = 0 ∧
    cellularDifferential (univ : Set X) R (k + 1) ≫ cellularDifferential (univ : Set X) R k = 0 :=
  ⟨rfl, cellularDifferential_eq_skeletonPairδ_comp_skeletonPairπ _ R k,
    TopPair.singularHomologyπ_comp_singularHomologyδ _ R (k + 1) k,
    cellularDifferential_comp_cellularDifferential _ R k⟩

end CombinatorialAlgebraicTopology

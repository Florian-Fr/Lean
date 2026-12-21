module

public import TopComb.Mackey.OrbitFunctions
public import TopComb.Smith.Transfer
public import TopComb.Smith.Cochains
public import TopComb.Smith.VertexOrder
public import TopComb.Cech.CircleRootsQuotient

/-!
# Chapter II, Section 9: Bredon homology and Mackey functors

T. tom Dieck, *Transformation Groups*, II §9, pp. 160–167, for a finite group `G`.

* Mackey functors (9.2), (9.3) on the category of finite `G`-sets, Mathlib's
  `Action FintypeCat G`: `TopComb.MackeyFunctor G`, with `f_* = M.push f` and `f^* = M.pull f`.
  For a pullback square `F : U → S`, `H : U → T`, `h : S → V`, `f : T → V` (`IsPullback F H h f`)
  the axiom (9.2) reads `F_* H^* = h^* f_*`, as on the page.
* Example (9.8): `TopComb.MackeyFunctor.orbitFunctions G K`, the functions on the orbits with
  values in an abelian group `K`; `|C|` is `TopComb.OrbitFunction.card C` and the map of orbit
  spaces induced by `f` is `TopComb.OrbitFunction.map`.
* (9.10)–(9.13): the transfer of a finite group for simplicial complexes. The `G`-complexes of
  the book are here regular simplicial `G`-complexes (`TopComb.Smith.IsRegularAction`, Bredon's
  condition (A′)) with an invariant subcomplex `L` (`hLK : L ≤ K`), with the simplicial chains of
  lib's `TopComb.Smith` (orbit-compatible vertex orders `TopComb.Smith.orbitLinearOrder`), and the
  coefficient group `K` is a commutative ring `R`. `p_* : H(K, L) → H(K/G, L/G)` is induced by
  `TopComb.Smith.quotientChainComplexMap`, the transfer `p^!` is `TopComb.Smith.transfer`, `l_g*`
  is induced by `TopComb.Smith.relChainComplexSmul R g`, and `H(K, L)^G` are the invariants of
  `TopComb.Smith.homologyRep`. The transfer here is Bredon's (*Introduction to Compact
  Transformation Groups*, III.2), the elementary construction the book recommends on p. 166.
* The remark after (9.15) (p. 167), first part: for a circle action with finitely many isotropy
  groups there is a finite subgroup `μ_N ⊂ S¹` such that `S¹ ≅ S¹/μ_N` acts semifreely on `X/μ_N`
  (`circle_exists_finite_subgroup_semifree`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction TopComb TopComb.Smith TauCeti AbstractSimplicialComplex

namespace TomDieck

section Mackey

universe u v w

variable {G : Type u} [Group G]

/-- **(9.2)** (p. 162), the Mackey axiom: for every pullback diagram of finite `G`-sets
`F : U → S`, `H : U → T`, `h : S → V`, `f : T → V`, a Mackey functor satisfies
`F_* H^* = h^* f_*`. -/
theorem definition_II_9_2 (M : MackeyFunctor.{u, v, w} G)
    {U S T V : Action FintypeCat.{w} G} {F : U ⟶ S} {H : U ⟶ T} {h : S ⟶ V} {f : T ⟶ V}
    (hpb : IsPullback F H h f) :
    (M.push F).comp (M.pull H) = (M.pull h).comp (M.push f) :=
  M.mackey hpb

/-- **(9.3)** (p. 162): the two embeddings `S → S + T ← T` into the disjoint union define an
isomorphism `M^*(S + T) ≅ M^*(S) ⊕ M^*(T)`. -/
theorem definition_II_9_3 (M : MackeyFunctor.{u, v, w} G) {S T : Action FintypeCat.{w} G}
    (c : BinaryCofan S T) (hc : IsColimit c) :
    Function.Bijective fun x : M.obj c.pt => (M.pull c.inl x, M.pull c.inr x) :=
  M.additive c hc

attribute [local instance] FintypeCat.fintype

open scoped Classical in
/-- **Example (9.8)** (p. 165) and Exercise (9.16.3). For an abelian group `K`, the groups
`M(S) = Abb(S/G, K)` with `f_* a (D) = Σ {a(C) | f C = D}` and
`f^* a (C) = (|C| / |f C|) a(f C)` form a Mackey functor
(`TopComb.MackeyFunctor.orbitFunctions G K`): the formulas, and the Mackey axiom (9.2) for it. -/
theorem example_II_9_8 (K : Type v) [AddCommGroup K] :
    (∀ {S T : Action FintypeCat.{w} G} (f : S ⟶ T) (a : orbitRel.Quotient G S.V → K)
        (D : orbitRel.Quotient G T.V),
      (MackeyFunctor.orbitFunctions G K).push f a D =
        ∑ C ∈ Finset.univ.filter
          (fun C => OrbitFunction.map (MackeyFunctor.toMulActionHom G f) C = D), a C) ∧
    (∀ {S T : Action FintypeCat.{w} G} (f : S ⟶ T) (b : orbitRel.Quotient G T.V → K)
        (C : orbitRel.Quotient G S.V),
      (MackeyFunctor.orbitFunctions G K).pull f b C =
        (OrbitFunction.card C /
            OrbitFunction.card (OrbitFunction.map (MackeyFunctor.toMulActionHom G f) C)) •
          b (OrbitFunction.map (MackeyFunctor.toMulActionHom G f) C)) ∧
    ∀ {U S T V : Action FintypeCat.{w} G} {F : U ⟶ S} {H : U ⟶ T} {h : S ⟶ V} {f : T ⟶ V},
      IsPullback F H h f →
        ((MackeyFunctor.orbitFunctions G K).push F).comp
            ((MackeyFunctor.orbitFunctions G K).pull H) =
          ((MackeyFunctor.orbitFunctions G K).pull h).comp
            ((MackeyFunctor.orbitFunctions G K).push f) :=
  ⟨fun _ a D => OrbitFunction.push_apply _ a D, fun _ _ _ => rfl,
    fun hpb => (MackeyFunctor.orbitFunctions G K).mackey hpb⟩

end Mackey

section Transfer

universe u v

variable {V : Type u} (K : AbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex V)
  (G : Type*) [Group G] [Fintype G] [MulAction G V] [IsRegularAction K G] [IsInvariant L G]

/-- **(9.10)** (p. 165): `p_* p^! = |G|` on `H_*(X/G, A/G)`, for a regular simplicial
`G`-complex `(K, L)` and any coefficient ring. -/
theorem display_II_9_10 (hLK : L ≤ K.toPreAbstractSimplicialComplex) (R : Type*) [CommRing R]
    (n : ℕ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    transfer G hLK R n ≫
        HomologicalComplex.homologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) R) n =
      Fintype.card G • 𝟙 _ :=
  letI := orbitLinearOrder G V
  letI := orbitQuotientLinearOrder G V
  haveI := isOrbitOrder_orbitLinearOrder G V
  transfer_comp_quotientHomologyMap hLK R n

/-- **(9.11)** (p. 166): `p^! p_* = Σ_{g ∈ G} l_g*` on `H_*(X, A)`, `l_g` the translation by
`g`. -/
theorem display_II_9_11 (hLK : L ≤ K.toPreAbstractSimplicialComplex) (R : Type*) [CommRing R]
    (n : ℕ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    HomologicalComplex.homologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) R) n ≫
        transfer G hLK R n =
      ∑ g : G, HomologicalComplex.homologyMap (relChainComplexSmul (K := K) (L := L) R g) n :=
  letI := orbitLinearOrder G V
  letI := orbitQuotientLinearOrder G V
  haveI := isOrbitOrder_orbitLinearOrder G V
  quotientHomologyMap_comp_transfer hLK R n

/-- **(9.12)** (p. 166): `Im p^! ⊆ H_*(X, A)^G`. -/
theorem display_II_9_12 (hLK : L ≤ K.toPreAbstractSimplicialComplex) (R : Type*) [CommRing R]
    (n : ℕ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    ∀ y, (transfer G hLK R n).hom y ∈ (homologyRep (K := K) (L := L) (G := G) R n).invariants :=
  letI := orbitLinearOrder G V
  letI := orbitQuotientLinearOrder G V
  haveI := isOrbitOrder_orbitLinearOrder G V
  transfer_mem_invariants hLK R

/-- **Proposition (9.13)** (p. 166). If `|G|` is invertible in the coefficients, then
`p_* : H_n(X, A)^G → H_n(X/G, A/G)` and `p^! : H_n(X/G, A/G) → H_n(X, A)^G` are isomorphisms,
inverse to each other up to the factor `|G|`: `p_* p^! = |G|` on `H_n(X/G, A/G)` and
`p^! p_* = |G|` on `H_n(X, A)^G`. -/
theorem proposition_II_9_13 (hLK : L ≤ K.toPreAbstractSimplicialComplex) (R : Type*) [CommRing R]
    (hG : IsUnit (Fintype.card G : R)) (n : ℕ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    Function.Bijective
        ((HomologicalComplex.homologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) R)
          n).hom ∘ₗ (homologyRep (K := K) (L := L) (G := G) R n).invariants.subtype) ∧
      Function.Bijective ((transfer G hLK R n).hom.codRestrict
        (homologyRep (K := K) (L := L) (G := G) R n).invariants (transfer_mem_invariants hLK R)) ∧
      (∀ y, (HomologicalComplex.homologyMap (quotientChainComplexMap (G := G) R) n).hom
          ((transfer G hLK R n).hom y) = Fintype.card G • y) ∧
      ∀ x ∈ (homologyRep (K := K) (L := L) (G := G) R n).invariants,
        (transfer G hLK R n).hom
            ((HomologicalComplex.homologyMap (quotientChainComplexMap (G := G) R) n).hom x) =
          Fintype.card G • x :=
  letI := orbitLinearOrder G V
  letI := orbitQuotientLinearOrder G V
  haveI := isOrbitOrder_orbitLinearOrder G V
  ⟨bijective_quotientHomologyMap_invariants hLK hG n, bijective_transfer_invariants hLK hG n,
    fun y => by
      rw [← ModuleCat.comp_apply, transfer_comp_quotientHomologyMap]
      rfl,
    fun _ hx => transfer_quotientHomologyMap_of_mem_invariants hLK R hx⟩

/-- **Proposition (9.13) in cohomology** (p. 166, "analogous dual results hold for
cohomology"). If `|G|` is invertible in the coefficient ring `R` and `A` is an `R`-module, then
`p^* : H^n(X/G, A/G) → H^n(X, A)^G` is an isomorphism, and so is the transfer
`H^n(X, A)^G → H^n(X/G, A/G)`. -/
theorem proposition_II_9_13_cohomology (hLK : L ≤ K.toPreAbstractSimplicialComplex)
    (R : Type v) [CommRing R] (hG : IsUnit (Fintype.card G : R)) (A : ModuleCat.{max u v} R)
    (n : ℕ) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    haveI := isOrbitOrder_orbitLinearOrder G V
    Function.Bijective
        ((cohomologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) R) A n).hom.codRestrict
          (cohomologyRep (K := K) (L := L) (G := G) R A n).invariants
          (quotientCohomologyMap_mem_invariants R A n)) ∧
      Function.Bijective ((transferCohomology G A hLK n).hom ∘ₗ
        (cohomologyRep (K := K) (L := L) (G := G) R A n).invariants.subtype) :=
  letI := orbitLinearOrder G V
  letI := orbitQuotientLinearOrder G V
  haveI := isOrbitOrder_orbitLinearOrder G V
  ⟨bijective_quotientCohomologyMap_invariants A hLK hG n,
    bijective_transferCohomology_invariants A hLK hG n⟩

end Transfer

section Circle

open TopComb.Cech

/-- **The remark after (9.15)** (p. 167), its first part. For a continuous action of the circle
on a Hausdorff space with finitely many isotropy groups (for example an `S¹`-complex of finite
orbit type) there is a finite subgroup `μ_N ⊂ S¹` such that the induced action of
`S¹/μ_N ≅ S¹` on `X/μ_N` is semifree: only the identity fixes a point outside the fixed set. -/
theorem circle_exists_finite_subgroup_semifree {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction Circle X] [ContinuousSMul Circle X]
    (hfin : (Set.range fun x : X => stabilizer Circle x).Finite) :
    ∃ (N : ℕ) (_ : NeZero N), Finite (circleRoots N) ∧
      ∀ (z : Circle) (ξ : RootsQuot X N), ξ ∉ fixedPoints Circle (RootsQuot X N) →
        z • ξ = ξ → z = 1 := by
  obtain ⟨N, hN, hH⟩ := exists_stabilizer_le_circleRoots hfin
  have : NeZero N := ⟨hN.ne'⟩
  exact ⟨N, inferInstance, finite_circleRoots hN, fun z ξ hξ hz => rootsQuot_semifree hH z ξ hξ hz⟩

end Circle

end TomDieck

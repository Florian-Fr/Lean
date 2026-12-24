module

public import TopComb.AcyclicCat.Product
public import TopComb.AcyclicCat.ProductJoin
public import TopComb.Nerve.CubeChains
public import TopComb.Trisp.OfComplex

/-!
# Chapter 10, Section 5: Subdivisions given by the product of two acyclic categories

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 10.5, pp. 169–172.

This file contains Theorem 10.21 for acyclic categories, Example 10.22 and Theorem 10.23. The
regular trisp `Δ(C)` of an acyclic category `C` is the nerve of `C`, and `|nerve C|` is its
realization. A homeomorphism `e : |X| ≃ₜ |Y|` makes `X` a **subdivision** of `Y`, in symbols
`X ⇝ Y`, if every closed simplex of `X` is mapped into a closed simplex of `Y` by a linear map
(`TopComb.IsSubdivision e`). The case of Theorem 10.21 for posets, in terms of order complexes, is
in `Section5Topology.lean`.

As in the other files of Chapter 10, `x ≤ y` means that there is a morphism `x ⟶ y`. So the category
`C_{> t}` of the book is the category `Below t` of the arrows into `t` other than the identity.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopComb TopComb.AcyclicCat TopComb.Nerve Convexity SSet
open AbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex (orderComplex)
open scoped Simplicial CategoryTheory.Join Nat

universe v u v' u'

namespace CombinatorialAlgebraicTopology

section Product

variable (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D]

/-- **Theorem 10.21** with display (10.13) (p. 169), for arbitrary categories `C` and `D`. The two
projections define a continuous bijection from `Δ(C × D)` to `Δ(C) × Δ(D)`: a point on the simplex
of a chain `F` goes to the pair of points with the same weights on the two projections of `F`. A
subset of the product has an open preimage if and only if its preimages under the products of the
characteristic maps of all pairs of simplices are open. So the bijection is a homeomorphism if
`Δ(C) × Δ(D)` has the topology of a cell complex with the products of simplices as cells. The
preimage of the product of two closed simplices is a union of closed simplices. -/
theorem theorem_10_21 :
    ∃ f : |nerve (C × D)| → |nerve C| × |nerve D|, Continuous f ∧ Function.Bijective f ∧
      (∀ (n : ℕ) (F : Fin (n + 1) ⥤ C × D) (t : StdSimplex ℝ (Fin (n + 1))),
        f (SSet.toTopObjMk (X := nerve (C × D)) (n := n) F t) =
          (SSet.toTopObjMk (X := nerve C) (n := n) (F ⋙ CategoryTheory.Prod.fst C D) t,
            SSet.toTopObjMk (X := nerve D) (n := n) (F ⋙ CategoryTheory.Prod.snd C D) t)) ∧
      (∀ S : Set (|nerve C| × |nerve D|), IsOpen (f ⁻¹' S) ↔
        ∀ (m n : ℕ) (x : (nerve C) _⦋m⦌) (y : (nerve D) _⦋n⦌),
          IsOpen (Prod.map (SSet.toTopObjMk x) (SSet.toTopObjMk y) ⁻¹' S)) ∧
      ∀ (m n : ℕ) (x : Fin (m + 1) ⥤ C) (y : Fin (n + 1) ⥤ D) (z : |nerve (C × D)|),
        f z ∈ Set.range (SSet.toTopObjMk (X := nerve C) (n := m) x) ×ˢ
            Set.range (SSet.toTopObjMk (X := nerve D) (n := n) y) ↔
          ∃ (k : ℕ) (θ : Fin (k + 1) →o Fin (m + 1)) (τ : Fin (k + 1) →o Fin (n + 1)),
            z ∈ Set.range (SSet.toTopObjMk (X := nerve (C × D)) (n := k)
              (Functor.prod' (θ.monotone.functor ⋙ x) (τ.monotone.functor ⋙ y))) :=
  ⟨nerveProdMap C D, continuous_nerveProdMap C D, nerveProdMap_bijective C D,
    fun _ F t => nerveProdMap_mk F t, isOpen_preimage_nerveProdMap C D,
    fun _ _ x y z => nerveProdMap_mem_prod_iff C D x y z⟩

/-- **Theorem 10.21** (p. 169) for the product topology: if one of the spaces `Δ(C)` and `Δ(D)` is
locally compact, then the bijection of `theorem_10_21` is a homeomorphism from `Δ(C × D)` to
`Δ(C) × Δ(D)`. -/
theorem theorem_10_21_locallyCompact
    (h : LocallyCompactSpace |nerve C| ∨ LocallyCompactSpace |nerve D|) :
    ∃ e : |nerve (C × D)| ≃ₜ |nerve C| × |nerve D|,
      ∀ (n : ℕ) (F : Fin (n + 1) ⥤ C × D) (t : StdSimplex ℝ (Fin (n + 1))),
        e (SSet.toTopObjMk (X := nerve (C × D)) (n := n) F t) =
          (SSet.toTopObjMk (X := nerve C) (n := n) (F ⋙ CategoryTheory.Prod.fst C D) t,
            SSet.toTopObjMk (X := nerve D) (n := n) (F ⋙ CategoryTheory.Prod.snd C D) t) :=
  ⟨nerveProdHomeomorph C D h, fun _ F t => nerveProdMap_mk F t⟩

/-- **Theorem 10.21** (p. 169) for the product topology, if `C` is a finite acyclic category and `D`
is an arbitrary category: the space `Δ(C × D)` is homeomorphic to `Δ(C) × Δ(D)`. -/
theorem theorem_10_21_finite [IsAcyclicCat C] [Finite C] [∀ x y : C, Finite (x ⟶ y)] :
    ∃ e : |nerve (C × D)| ≃ₜ |nerve C| × |nerve D|,
      ∀ (n : ℕ) (F : Fin (n + 1) ⥤ C × D) (t : StdSimplex ℝ (Fin (n + 1))),
        e (SSet.toTopObjMk (X := nerve (C × D)) (n := n) F t) =
          (SSet.toTopObjMk (X := nerve C) (n := n) (F ⋙ CategoryTheory.Prod.fst C D) t,
            SSet.toTopObjMk (X := nerve D) (n := n) (F ⋙ CategoryTheory.Prod.snd C D) t) :=
  theorem_10_21_locallyCompact C D (.inl (locallyCompactSpace_nerve C))

end Product

section Example1022

/-- **Example 10.22 (1)** (p. 170), the first display: the poset of the subsets of a set with `n`
elements is a product of `n` posets with two ordered elements, and its order complex is homeomorphic
to the product of the order complexes of the factors. The weight of a member `p` of the product goes
to `p i` for every `i`. -/
theorem example_10_22_1_product (n : ℕ) :
    (∃ f : Finset (Fin n) ≃o (Fin n → Bool), ∀ S i, f S i = true ↔ i ∈ S) ∧
    ∃ e : (orderComplex (Fin n → Bool)).Realization ≃ₜ
        (Fin n → (orderComplex Bool).Realization),
      ∀ z i, (e z i).1 = z.1.mapDomain fun p => p i :=
  ⟨⟨finsetOrderIsoPi (Fin n), finsetOrderIsoPi_apply _⟩,
    orderComplexPiHomeomorph fun _ : Fin n => Bool, orderComplexPiHomeomorph_val _⟩

/-- **Example 10.22 (1)** (p. 170): the order complex of the poset of the subsets of a set with `n`
elements is a triangulation of the unit cube `Iⁿ`. The coordinate `i` of the image of a point is the
sum of the weights of the subsets `S` with `i ∈ S`; so the homeomorphism is linear on every closed
simplex. No new vertices are introduced: the vertex `S` goes to the vertex of the cube whose
coordinate `i` is `1` for `i ∈ S` and `0` for `i ∉ S`. -/
theorem example_10_22_1_cube (n : ℕ) :
    ∃ e : (orderComplex (Finset (Fin n))).Realization ≃ₜ (Fin n → unitInterval),
      (∀ z i, (e z i : ℝ) = z.1.sum fun S r => if i ∈ S then r else 0) ∧
      ∀ z S, z.1 = Finsupp.single S 1 → ∀ i, (e z i : ℝ) = if i ∈ S then 1 else 0 :=
  ⟨cubeHomeomorph (Fin n), cubeHomeomorph_apply, cubeHomeomorph_vertex⟩

/-- **Example 10.22 (1)** (p. 170) in terms of the nerve: the realization of the nerve of the poset
of the subsets of a set with `n` elements is homeomorphic to the unit cube `Iⁿ`. -/
theorem example_10_22_1_nerve (n : ℕ) :
    Nonempty (|nerve (Finset (Fin n))| ≃ₜ (Fin n → unitInterval)) :=
  ⟨(posetNerveRealizationHomeomorph (Finset (Fin n))).trans (cubeHomeomorph (Fin n))⟩

/-- **Example 10.22 (1)** (p. 170): the maximal simplices of the triangulation of the cube, which
are the maximal chains of the poset of subsets, are indexed by the permutations `σ` of the `n`
elements. The chain of `σ` consists of the `n + 1` sets `{i | σ i < k}` for `k = 0, …, n`. Its
closed simplex consists of the points `x` of the cube with `x j ≤ x i` whenever `σ i ≤ σ j`. So
there are `n!` maximal simplices. -/
theorem example_10_22_1_permutations (n : ℕ) :
    (∃ e : Equiv.Perm (Fin n) ≃
        {c : Finset (Finset (Fin n)) // IsMaxChain (· ≤ ·) (c : Set (Finset (Fin n)))},
      ∀ σ, (e σ).1 = (Finset.univ.image fun k : Fin (n + 1) =>
          Finset.univ.filter fun i => (σ i).castSucc < k) ∧ (e σ).1.card = n + 1 ∧
        ∀ z : (orderComplex (Finset (Fin n))).Realization, z.1.support ⊆ (e σ).1 ↔
          ∀ i j, σ i ≤ σ j → cubeHomeomorph (Fin n) z j ≤ cubeHomeomorph (Fin n) z i) ∧
    Nat.card {c : Finset (Finset (Fin n)) // IsMaxChain (· ≤ ·) (c : Set (Finset (Fin n)))} =
      n ! :=
  ⟨⟨permChainEquiv n, fun σ => ⟨rfl, card_permChain σ, support_subset_permChain_iff σ⟩⟩,
    card_isMaxChain_finset n⟩

/-- **Example 10.22 (2)** (p. 170). Let `P` be a chain with `m` elements and let `Q` be a chain with
`n` elements. The order complex of `P × Q` is a subdivision of the product of the simplices with
vertex sets `P` and `Q`: the weight of a pair `(p, q)` goes to `p` and to `q`. No new vertices are
introduced: the vertex `(p, q)` goes to the pair of the vertices `p` and `q`. -/
theorem example_10_22_2 (m n : ℕ) :
    ∃ e : (orderComplex (Fin m × Fin n)).Realization ≃ₜ
        StdSimplex ℝ (Fin m) × StdSimplex ℝ (Fin n),
      (∀ z, (e z).1.weights = z.1.mapDomain Prod.fst ∧ (e z).2.weights = z.1.mapDomain Prod.snd) ∧
      ∀ z p q, z.1 = Finsupp.single (p, q) 1 → e z = (.single p, .single q) :=
  ⟨prodStdSimplexHomeomorph _ _,
    fun z => ⟨prodStdSimplexHomeomorph_fst z, prodStdSimplexHomeomorph_snd z⟩,
    prodStdSimplexHomeomorph_vertex⟩

end Example1022

section Theorem1023

/-- **Theorem 10.23 (1)** with display (10.14) (p. 171). Let `C` and `D` be acyclic categories with
terminal objects `t` and `t'`. The regular trisp of the category `(C × D)_{> (t, t')}` is a
subdivision of the join of the regular trisps of `C_{> t}` and `D_{> t'}`. -/
theorem theorem_10_23_1 {C D : Type u} [Category.{v} C] [Category.{v} D] [IsAcyclicCat C]
    [IsAcyclicCat D] {t : C} {t' : D} (ht : IsTerminal t) (ht' : IsTerminal t') :
    ∃ e : |nerve (Below ((t, t') : C × D))| ≃ₜ |join (nerve (Below t)) (nerve (Below t'))|,
      IsSubdivision e :=
  ⟨productBelowJoinHomeomorph ht ht', isSubdivision_productBelowJoinHomeomorph ht ht'⟩

section Stack

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [IsAcyclicCat C]
  [IsAcyclicCat D] {s t : C} {s' t' : D}

/-- **Theorem 10.23 (1)** (p. 171) in terms of the stack, for categories in arbitrary universes. For
a terminal object `t` the category `C_{> t}` is equivalent to the category `C` without `t`, and the
nerve of the stack is the join of the nerves (`display_10_1`). The homeomorphism sends an object
`(c, d)` to the midpoint of `c` and `d`, where `c` is omitted if `c = t` and `d` is omitted if
`d = t'`, and it is linear on every closed simplex. -/
theorem theorem_10_23_1_stack (ht : IsTerminal t) (ht' : IsTerminal t') :
    Nonempty (Below t ≌ Deletion C {t}) ∧
    ∃ e : |nerve (Deletion (C × D) {(t, t')})| ≃ₜ |nerve (Deletion C {t} ⋆ Deletion D {t'})|,
      IsSubdivision e ∧
      ∀ (k : ℕ) (F : Fin (k + 1) ⥤ Deletion (C × D) {(t, t')})
        (x : StdSimplex ℝ (Fin (k + 1))),
        e (SSet.toTopObjMk (X := nerve (Deletion (C × D) {(t, t')})) (n := k) F x) =
          nervePoint (joinChain (offChain {t} (fstChain F)) (offChain {t'} (sndChain F)))
            (StdSimplex.affineMapMk
              (fun i => partialMidpoint (offVertex {t} (fstChain F) Sum.inlₗ i)
                (offVertex {t'} (sndChain F) Sum.inrₗ i)
                ((fstChain_notMem_or F i).imp (offVertex_ne_none_iff _).2
                  (offVertex_ne_none_iff _).2)) x) :=
  ⟨⟨belowTerminalEquiv ht⟩, productLinkHomeomorph ht ht',
    isSubdivision_productLinkHomeomorph ht ht', fun _ => productLinkHomeomorph_mk ht ht'⟩

/-- **Theorem 10.23 (2)** (p. 171) in terms of the stack, for categories in arbitrary universes. The
nerve of the stack `(C₀ ⋆ D₀) ⋆ S⁰`, where `S⁰` is the discrete category with two objects, is the
suspension of the join of the nerves of `C₀` and `D₀`. The homeomorphism sends an object `(c, d)` to
the midpoint of `c` and `d`, where `c` is omitted if `c = t`, `d` is omitted if `d = t'`, and `s`
and `s'` stand for the two poles, and it is linear on every closed simplex. -/
theorem theorem_10_23_2_stack (hs : IsInitial s) (ht : IsTerminal t) (hs' : IsInitial s')
    (ht' : IsTerminal t') (hst : s ≠ t) (hst' : s' ≠ t') :
    ∃ e : |nerve (Deletion (C × D) {(s, s'), (t, t')})| ≃ₜ
        |nerve ((Deletion C {s, t} ⋆ Deletion D {s', t'}) ⋆ Discrete (Fin 2))|,
      IsSubdivision e ∧
      ∀ (k : ℕ) (F : Fin (k + 1) ⥤ ProductDeletion s t s' t') (x : StdSimplex ℝ (Fin (k + 1))),
        e (SSet.toTopObjMk (X := nerve (ProductDeletion s t s' t')) (n := k) F x) =
          nervePoint (suspChain hs hs' F) (StdSimplex.affineMapMk (fun i =>
            partialMidpoint (fstVertex F i) (sndVertex F i) (fstVertex_ne_none_or F i)) x) :=
  ⟨productSuspensionHomeomorph hs ht hs' ht' hst hst',
    isSubdivision_productSuspensionHomeomorph hs ht hs' ht' hst hst',
    fun _ => productSuspensionHomeomorph_mk hs ht hs' ht' hst hst'⟩

end Stack

/-- **Theorem 10.23 (2)** with display (10.15) (p. 171). Let `C` and `D` be acyclic categories with
initial objects `s` and `s'` and terminal objects `t` and `t'`, where `s ≠ t` and `s' ≠ t'`. The
regular trisp of the product `C × D` without its initial and its terminal object is a subdivision
of the suspension of the join of the regular trisps of `C₀` and `D₀`, the categories `C` and `D`
without their initial and terminal objects. The suspension is the join with a simplicial set that
has two points. -/
theorem theorem_10_23_2 {C D : Type u} [SmallCategory C] [SmallCategory D] [IsAcyclicCat C]
    [IsAcyclicCat D] {s t : C} {s' t' : D} (hs : IsInitial s) (ht : IsTerminal t)
    (hs' : IsInitial s') (ht' : IsTerminal t') (hst : s ≠ t) (hst' : s' ≠ t') :
    ∃ e : |nerve (Deletion (C × D) {(s, s'), (t, t')})| ≃ₜ
        |join (join (nerve (Deletion C {s, t})) (nerve (Deletion D {s', t'}))) twoPoints|,
      IsSubdivision e :=
  ⟨productSuspensionJoinHomeomorph hs ht hs' ht' hst hst',
    isSubdivision_productSuspensionJoinHomeomorph hs ht hs' ht' hst hst'⟩

/-- **Theorem 10.23 (2)** (p. 171): the hypotheses `s ≠ t` and `s' ≠ t'` cannot both be omitted. If
`C` and `D` have one object and one morphism, then the product without its only object is empty, and
the suspension of the join of two empty trisps is not empty. -/
theorem theorem_10_23_2_one_object (s t s' t' : Discrete PUnit.{u + 1}) :
    IsEmpty |nerve (Deletion (Discrete PUnit.{u + 1} × Discrete PUnit.{u + 1})
      {(s, s'), (t, t')})| ∧
    Nonempty |join (join (nerve (Deletion (Discrete PUnit.{u + 1}) {s, t}))
      (nerve (Deletion (Discrete PUnit.{u + 1}) {s', t'}))) twoPoints| := by
  constructor
  · refine ⟨fun z => ?_⟩
    obtain ⟨n, F, -, -, -⟩ := exists_toTopObjMk_nonDegenerate z
    exact (F.1.obj 0).2 (.inl (Subsingleton.elim _ _))
  · exact ⟨SSet.toTop.map (join.inr _ _) (SSet.toTopObjMk (X := twoPoints) (n := 0)
      ((Functor.const _).obj ⟨⟨0⟩⟩) (.single 0))⟩

end Theorem1023

end CombinatorialAlgebraicTopology

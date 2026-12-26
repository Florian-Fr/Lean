module

public import TopComb.Carriers.Crosscut
public import TopComb.Carriers.Lattices
public import TopComb.Nerve.Generalized

/-!
# The carrier lemma and homotopy theorems for infinite complexes and posets

Section 10 of A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995,
collects theorems on the homotopy type of complexes and posets. This folder contains them for
arbitrary simplicial complexes with the weak topology and for arbitrary posets: complexes may be
infinite, of infinite dimension, and not locally finite, and coverings may be infinite and not
locally finite. Everything follows from the carrier lemma.

## The carrier lemma

* `TopComb.Carriers.SimplicialCarrier`: carriers `Φ : Face K →o Set T` and carried maps `Carries`;
  `homotopic_skeleton_of_carries` and `exists_carries_skeleton` for `min (k, dim σ)`-connected
  values, `homotopic_of_carries_of_contractibleSpace` and `exists_carries_of_contractibleSpace` for
  contractible values, and the relative forms `exists_extension_carries`, `exists_homotopy_carries`
  and `exists_homotopyRel_carries`.
* `TopComb.Carriers.CellCarrier`: the same for relative CW complexes.
* `TopComb.Carriers.VertexCarrier`: carriers with values in induced subcomplexes, and the criterion
  `exists_homotopyEquiv_realizationMap_of_vertexSets` for simplicial homotopy equivalences.

## Posets

* `TopComb.Carriers.OrderHomotopy`: the order homotopy theorem `homotopic_of_forall_le`, maps that
  are comparable to the identity (`exists_homotopyEquiv_rangeFactorization`,
  `homotopicRel_retraction_of_comparable`), and directed posets
  (`contractibleSpace_orderComplex_of_isDirected`).
* `TopComb.Carriers.Fibers`: the fiber theorem
  `exists_homotopyEquiv_realizationMap_of_contractible_Ici` and its variants.
* `TopComb.Carriers.Crosscut`: the crosscut theorem `nonempty_homotopyEquiv_boundedSubsets`, and
  atoms in infinite lattices.
* `TopComb.Carriers.Lattices`: the homotopy complementation formula
  `nonempty_homotopyEquiv_wedge_of_isCompl`.

## Unions

* `TopComb.Carriers.NerveTheorem`: the nerve theorems `nonempty_homotopyEquiv_subcomplexNerve`,
  `nonempty_homotopyEquiv_nerve_of_cover` for simplicial complexes, and
  `exists_homotopyEquiv_nerve_of_subcomplexes` for CW complexes.
* `TopComb.Carriers.ConeReplacement`, `TopComb.Carriers.WedgeDecomposition`: contractible pieces of
  a union may be replaced by cones (`nonempty_homotopyEquiv_raiseCones`), and the union is a wedge
  of suspensions if the common part is contractible (`nonempty_homotopyEquiv_wedge_suspension`).

The examples treat the finite subsets of an infinite set, closure operators, the nonempty proper
subsets of an infinite set, and increasing unions of contractible subcomplexes.
-/

public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike TopComb.Nerve
open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Carriers

/-- The poset of the finite subsets of a set that contain at least `n` elements is contractible if
the set is infinite. -/
example (X : Type*) [Infinite X] (n : ℕ) :
    ContractibleSpace (orderComplex {s : Finset X // n ≤ s.card}).Realization := by
  classical
  have : Nonempty {s : Finset X // n ≤ s.card} :=
    let ⟨s, hs⟩ := Infinite.exists_subset_card_eq X n
    ⟨⟨s, hs.ge⟩⟩
  have : IsDirectedOrder {s : Finset X // n ≤ s.card} := ⟨fun s t =>
    ⟨⟨s.1 ∪ t.1, s.2.trans (Finset.card_le_card Finset.subset_union_left)⟩,
      (Finset.subset_union_left : s.1 ⊆ s.1 ∪ t.1), (Finset.subset_union_right : t.1 ⊆ s.1 ∪ t.1)⟩⟩
  exact contractibleSpace_orderComplex_of_isDirected

/-- Every closure operator on a poset induces a strong deformation retraction of the order complex
onto the order complex of the poset of closed elements. -/
example {P : Type*} [PartialOrder P] [DecidableEq P] (c : ClosureOperator P) :
    ((orderComplexMap (OrderHom.Subtype.val (· ∈ range c.toOrderHom))).realizationMap.comp
      (orderComplexMap (codRestrict c.toOrderHom (range c.toOrderHom)
        mem_range_self)).realizationMap).HomotopicRel (ContinuousMap.id _)
      (range (orderComplexMap (OrderHom.Subtype.val (· ∈ range c.toOrderHom))).realizationMap) :=
  (homotopicRel_retraction_of_comparable c.toOrderHom (fun x => Or.inl (c.le_closure x))
    c.idempotent).2

/-- A covering that is not locally finite: let a complex `K` be the union of an increasing sequence
of contractible subcomplexes `A 0 ≤ A 1 ≤ …`. A face of `A 0` lies in all members of the covering.
Every intersection of finitely many members is a member, and all nonempty finite sets of indices are
faces of the nerve. By the nerve theorem `K` is contractible. -/
example {V : Type*} (K : PreAbstractSimplicialComplex V) (A : ℕ → PreAbstractSimplicialComplex V)
    (hA : Monotone A) (hK : ∀ σ, σ ∈ K ↔ ∃ n, σ ∈ A n) (hc : ∀ n, ContractibleSpace (Poly (A n))) :
    ContractibleSpace (Poly K) := by
  have hinter : ∀ (J : Finset ℕ) (hJ : J.Nonempty), commonFaces A J = A (J.min' hJ) := fun J hJ =>
    SetLike.ext fun σ => mem_commonFaces.trans ⟨fun h => h.2 _ (J.min'_mem hJ), fun h =>
      ⟨((A _).isRelLowerSet_faces h).1, fun i hi => hA (J.min'_le i hi) h⟩⟩
  have hN : subcomplexNerve A = simplexOn univ := SetLike.ext fun J => by
    rw [mem_subcomplexNerve, mem_simplexOn]
    refine and_congr_right fun _ => ⟨fun _ => subset_univ _, fun _ => ?_⟩
    obtain ⟨x⟩ : Nonempty (Poly (A 0)) := inferInstance
    exact ⟨_, fun i _ => hA (Nat.zero_le i) ((mem_poly _).1 x.2)⟩
  obtain ⟨e⟩ := nonempty_homotopyEquiv_subcomplexNerve (K := K) A
    (fun n σ hσ => (hK σ).2 ⟨n, hσ⟩) (fun σ hσ => (hK σ).1 hσ) fun J hJ => by
      rw [hinter J hJ.1]
      exact hc _
  rw [hN] at e
  have := contractibleSpace_poly_simplexOn (univ_nonempty (α := ℕ))
  exact e.contractibleSpace

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

/-- The homotopy complementation formula for the lattice of all subsets of a set `X`, which may be
infinite, and a one-element set `{a}`. The only complement of `{a}` is the maximal proper subset
`{a}ᶜ`. So the wedge has one summand, the suspension of the order complex of the poset of the
nonempty proper subsets of `{a}ᶜ`. -/
example {X : Type*} [DecidableEq (Set X)] [Nontrivial X] (a : X) :
    Nonempty (Poly Δ[{y : Set X | y ≠ ⊥ ∧ y ≠ ⊤}] ≃ₕ Poly (onePointWedge.{0}
      (fun y : {y : Set X | IsCompl {a} y} => suspension ((Δ[Ioo ⊥ y.1]).join Δ[Ioo y.1 ⊤]))
        fun _ => Sum.inr true)) :=
  nonempty_homotopyEquiv_wedge_of_isCompl (singleton_ne_empty a)
    (fun h => (nontrivial_univ (α := X)).ne_singleton h.symm)
    fun _ hy _ hy' hne _ => hne (hy.compl_eq.symm.trans hy'.compl_eq)

end TopComb.Carriers

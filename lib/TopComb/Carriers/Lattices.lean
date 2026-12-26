module

public import TopComb.Carriers.WedgeDecomposition

/-!
# The homotopy complementation formula for infinite lattices

Let `L` be a bounded lattice, `z` an element different from `⊥` and `⊤`, and `Co(z)` the set of the
complements of `z`. The lattice may be infinite.

* `TopComb.Carriers.contractibleSpace_diff_isCompl`: the order complex of the poset of all elements
  that are different from `⊥` and `⊤` and are no complements of `z` is contractible.
* `TopComb.Carriers.contractibleSpace_of_forall_not_isCompl`: if `z` has no complement, then the
  order complex of the poset of all elements different from `⊥` and `⊤` is contractible.
* `TopComb.Carriers.nonempty_homotopyEquiv_wedge_of_isCompl`: **the homotopy complementation
  formula.** If `Co(z)` is an antichain, then the order complex of the poset of all elements
  different from `⊥` and `⊤` is homotopy equivalent to the wedge, over `y ∈ Co(z)`, of the
  suspensions of the joins `Δ(⊥, y) * Δ(y, ⊤)`.
* `TopComb.Carriers.contractibleSpace_orderComplex_of_forall_isLUB`: a poset with an element that
  has a join with every element is contractible.

For finite lattices the first three statements are in `TopComb.PosetFibers.Complementation`, where
the first one is proved by collapses. Here it follows from the carrier lemma: for a finite chain `σ`
of elements that are no complements of `z`, the poset of the elements above `z` or below the
largest element of `σ` is contractible, and the corresponding carrier carries the identity and the
constant map with value `z`.

## References

* A. Björner, J. W. Walker, *A homotopy complementation formula for partially ordered sets*,
  European J. Combin. 4 (1983), 11–19.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, Theorem 10.15.
-/

@[expose] public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike TopComb.Nerve
open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

universe u

namespace TopComb.Carriers

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

/-! ### Constant maps -/

section Constant

variable {P : Type*} [PartialOrder P] [DecidableEq P]

/-- A constant map of posets induces a constant map of realizations. -/
theorem realizationMap_const {Q : Type*} [PartialOrder Q] (p : P) :
    (orderComplexMap (OrderHom.const Q p)).realizationMap =
      ContinuousMap.const _ (vertex (orderComplex P) p) := by
  classical
  refine ContinuousMap.ext fun x => Realization.eq_vertex_of_support_eq _ _ ?_
  rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
    coe_orderComplexMap]
  exact Finset.image_const ((orderComplex Q).isRelLowerSet_faces (support_mem _ x)).1 p

omit [DecidableEq P] in
/-- **A carrier for the identity and a constant map.** Let `p` be an element of a poset `P`, and let
`S` assign to every nonempty finite chain `σ` a set of elements that contains `σ` and `p`, monotone
in `σ`. If the order complexes of the sets `S σ` are contractible, then the order complex of `P` is
contractible. -/
theorem contractibleSpace_orderComplex_of_carrier (p : P) (S : Face (orderComplex P) →o Set P)
    (hS : ∀ σ : Face (orderComplex P), ∀ x ∈ σ.1, x ∈ S σ) (hp : ∀ σ, p ∈ S σ)
    (hc : ∀ σ, ContractibleSpace (orderComplex (S σ)).Realization) :
    ContractibleSpace (orderComplex P).Realization := by
  classical
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨H, -⟩ := exists_homotopyRel_of_vertexCarrier S (orderComplexMap (OrderHom.id : P →o P))
    (orderComplexMap (OrderHom.const P p))
    (fun σ x hx => by rw [orderComplexMap_apply]; exact hS σ x hx)
    (fun σ x _ => by rw [orderComplexMap_apply]; exact hp σ)
    fun σ => contractibleSpace_poly_fullSub_iff.2 (hc σ)
  have h : ContinuousMap.Homotopic _ _ := ⟨H.toHomotopy⟩
  rw [orderComplexMap_id, SimplicialMap.realizationMap_id, realizationMap_const] at h
  exact ⟨_, h⟩

omit [DecidableEq P] in
/-- **Join-contractible posets are contractible** (D. Quillen, *Homotopy properties of the poset of
nontrivial p-subgroups of a group*, Adv. Math. 28 (1978); A. Björner, *Topological methods*,
Handbook of Combinatorics, 1995, Corollary 10.13). If some element `p` of a poset has a join with
every element, then the order complex is contractible. -/
theorem contractibleSpace_orderComplex_of_forall_isLUB (p : P) (h : ∀ x, ∃ y, IsLUB {p, x} y) :
    ContractibleSpace (orderComplex P).Realization := by
  choose f hf using h
  have hx : ∀ x, x ≤ f x := fun x => (hf x).1 (mem_insert_of_mem _ rfl)
  have hp : ∀ x, p ≤ f x := fun x => (hf x).1 (mem_insert _ _)
  refine contractibleSpace_realization_orderComplex_of_zigzag'
    ⟨f, fun x y hxy => (hf x).2 ?_⟩ (OrderHom.const P p) p hx hp le_rfl
  rintro _ (rfl | rfl)
  · exact hp y
  · exact hxy.trans (hx y)

omit [DecidableEq P] in
/-- If some element `p` of a poset has a meet with every element, then the order complex is
contractible. -/
theorem contractibleSpace_orderComplex_of_forall_isGLB (p : P) (h : ∀ x, ∃ y, IsGLB {p, x} y) :
    ContractibleSpace (orderComplex P).Realization :=
  contractibleSpace_orderComplex_orderDual_iff.1
    (contractibleSpace_orderComplex_of_forall_isLUB (P := Pᵒᵈ) p h)

end Constant

/-! ### Complements -/

section Lattice

variable {L : Type*} [Lattice L] [BoundedOrder L] {z : L}

/-- **Removing the complements of an element** (A. Björner, J. W. Walker, *A homotopy
complementation formula for partially ordered sets*, European J. Combin. 4 (1983); A. Björner,
*Topological methods*, Handbook of Combinatorics, 1995, Theorem 10.15 (i)). Let `z` be an element of
a bounded lattice, different from `⊥` and `⊤`. The order complex of the elements that are different
from `⊥` and `⊤` and are no complements of `z` is contractible. The lattice may be infinite; for
finite lattices this is `TopComb.contractibleSpace_fullSub_diff_isCompl`. -/
theorem contractibleSpace_diff_isCompl (hbot : z ≠ ⊥) (htop : z ≠ ⊤) :
    ContractibleSpace (Poly Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y}]) := by
  rw [contractibleSpace_poly_fullSub_iff]
  set P : Set L := {y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y} with hP
  have hinf : ∀ x : L, x ≠ ⊤ → z ⊓ x ≠ ⊥ → x ∈ P := fun x hx h =>
    ⟨⟨fun h' => h (by rw [h', inf_bot_eq]), hx⟩, fun h' => h h'.inf_eq_bot⟩
  have hge : ∀ x : L, x ≠ ⊤ → z ≤ x → x ∈ P := fun x hx h =>
    hinf x hx (by rwa [inf_eq_left.2 h])
  let S : Face (orderComplex P) →o Set P := ⟨fun σ => {x | z ≤ x.1} ∪ {y | ∃ m ∈ σ.1, y ≤ m},
    fun _ _ h => union_subset_union_right _ fun _ ⟨m, hm, hy⟩ => ⟨m, h hm, hy⟩⟩
  refine contractibleSpace_orderComplex_of_carrier ⟨z, hge z htop le_rfl⟩ S
    (fun σ x hx => Or.inr ⟨x, hx, le_rfl⟩) (fun σ => Or.inl le_rfl) fun σ => ?_
  -- the largest element `m` of the chain
  have hσ := mem_orderComplex_iff'.1 σ.2
  obtain ⟨m, hm, hmax⟩ := σ.1.exists_maximal hσ.1
  have hle : ∀ x ∈ S σ, z ≤ x.1 ∨ x ≤ m := fun x hx => hx.imp id fun ⟨t, ht, hxt⟩ =>
    hxt.trans ((hσ.2 t ht m hm).elim id fun h => hmax ht h)
  have hmS : ∀ x : P, x ≤ m → x ∈ S σ := fun x hx => Or.inr ⟨m, hm, hx⟩
  by_cases hw : z ⊔ m.1 = ⊤
  · -- all joins with `z ⊓ m` exist
    have hw' : z ⊓ m.1 ≠ ⊥ := fun h => m.2.2 (IsCompl.of_eq h hw)
    have hwm : ∀ x : P, z ⊓ (x.1 ⊔ z ⊓ m.1) ≠ ⊥ := fun x h =>
      hw' (bot_unique ((le_inf inf_le_left le_sup_right).trans h.le))
    have hnt : ∀ x ∈ S σ, x.1 ⊔ z ⊓ m.1 ≠ ⊤ := fun x hx => (hle x hx).elim
      (fun h => by rw [sup_eq_left.2 (inf_le_left.trans h)]; exact x.2.1.2)
      fun h h' => m.2.1.2 (top_unique (h'.ge.trans (sup_le h inf_le_right)))
    have hwP : z ⊓ m.1 ∈ P := hinf _ (fun h => htop (top_unique (h.ge.trans inf_le_left)))
      (by rwa [← inf_assoc, inf_idem])
    refine contractibleSpace_orderComplex_of_forall_isLUB
      (⟨⟨z ⊓ m.1, hwP⟩, hmS _ inf_le_right⟩ : S σ) fun x => ?_
    refine ⟨⟨⟨x.1.1 ⊔ z ⊓ m.1, hinf _ (hnt x.1 x.2) (hwm x.1)⟩, (hle x.1 x.2).elim
      (fun h => Or.inl (h.trans le_sup_left)) fun h => hmS _ (sup_le h inf_le_right)⟩, ?_, ?_⟩
    · rintro _ (rfl | rfl)
      · exact (le_sup_right : z ⊓ m.1 ≤ x.1.1 ⊔ z ⊓ m.1)
      · exact (le_sup_left : _ ≤ _ ⊔ z ⊓ m.1)
    · intro y hy
      exact (sup_le (hy (mem_insert_of_mem _ rfl)) (hy (mem_insert _ _)) :
        x.1.1 ⊔ z ⊓ m.1 ≤ y.1.1)
  · -- all meets with `z ⊔ m` exist
    have hnt : ∀ x : P, x.1 ⊓ (z ⊔ m.1) ≠ ⊤ := fun x h => hw (top_unique (h.ge.trans inf_le_right))
    have hwP : z ⊔ m.1 ∈ P := hge _ hw le_sup_left
    have hxP : ∀ x ∈ S σ, x.1 ⊓ (z ⊔ m.1) ∈ P := fun x hx => (hle x hx).elim
      (fun h => hge _ (hnt x) (le_inf h le_sup_left))
      fun h => by
        have hxm : x.1 ≤ z ⊔ m.1 := le_trans (show x.1 ≤ m.1 from h) le_sup_right
        rw [inf_eq_left.2 hxm]
        exact x.2
    refine contractibleSpace_orderComplex_of_forall_isGLB
      (⟨⟨z ⊔ m.1, hwP⟩, Or.inl le_sup_left⟩ : S σ) fun x => ?_
    refine ⟨⟨⟨x.1.1 ⊓ (z ⊔ m.1), hxP x.1 x.2⟩, (hle x.1 x.2).elim
      (fun h => Or.inl (le_inf h le_sup_left)) fun h => hmS _ (inf_le_left.trans h)⟩, ?_, ?_⟩
    · rintro _ (rfl | rfl)
      · exact (inf_le_right : x.1.1 ⊓ (z ⊔ m.1) ≤ z ⊔ m.1)
      · exact (inf_le_left : _ ⊓ (z ⊔ m.1) ≤ _)
    · intro y hy
      exact (le_inf (hy (mem_insert_of_mem _ rfl)) (hy (mem_insert _ _)) :
        y.1.1 ≤ x.1.1 ⊓ (z ⊔ m.1))

/-- **Lattices with an element without complements** (A. Björner, J. W. Walker, *A homotopy
complementation formula for partially ordered sets*, European J. Combin. 4 (1983)). If an element of
a bounded lattice, different from `⊥` and `⊤`, has no complement, then the order complex of the
elements different from `⊥` and `⊤` is contractible. The lattice may be infinite. -/
theorem contractibleSpace_of_forall_not_isCompl (hbot : z ≠ ⊥) (htop : z ≠ ⊤)
    (h : ∀ y, ¬ IsCompl z y) : ContractibleSpace (Poly Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤}]) := by
  have key := contractibleSpace_diff_isCompl hbot htop
  rwa [show {y | IsCompl z y} = ∅ from eq_empty_of_forall_notMem h, sdiff_empty] at key

/-- **The homotopy complementation formula** (A. Björner, J. W. Walker, *A homotopy complementation
formula for partially ordered sets*, European J. Combin. 4 (1983); A. Björner, *Topological
methods*, Handbook of Combinatorics, 1995, Theorem 10.15 (ii)). Let `z` be an element of a bounded
lattice, different from `⊥` and `⊤`, such that the complements of `z` form an antichain. The order
complex of the elements different from `⊥` and `⊤` is homotopy equivalent to the wedge, over all
complements `y` of `z`, of the suspensions of the joins of the order complexes of the open intervals
`(⊥, y)` and `(y, ⊤)`. The lattice and the set of complements may be infinite; for finite lattices
this is `TopComb.nonempty_homotopyEquiv_wedge_isCompl`. -/
theorem nonempty_homotopyEquiv_wedge_of_isCompl [DecidableEq L] (hbot : z ≠ ⊥) (htop : z ≠ ⊤)
    (hanti : IsAntichain (· ≤ ·) {y | IsCompl z y}) :
    Nonempty (Poly Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤}] ≃ₕ Poly (onePointWedge.{u}
      (fun y : {y | IsCompl z y} => suspension ((Δ[Ioo ⊥ y.1]).join Δ[Ioo y.1 ⊤]))
        fun _ => Sum.inr true)) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_wedge_of_isAntichain.{u}
    (S := {y : L | y ≠ ⊥ ∧ y ≠ ⊤}) (F := {y | IsCompl z y})
    (fun y hy => ⟨fun h => htop (eq_top_of_isCompl_bot (h ▸ hy)),
      fun h => hbot (eq_bot_of_isCompl_top (h ▸ hy))⟩) hanti
    (contractibleSpace_diff_isCompl hbot htop)
  have h : (fun y : {y | IsCompl z y} => suspension ((Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤} ∩ Iio y.1]).join
      Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤} ∩ Ioi y.1])) =
      fun y : {y | IsCompl z y} => suspension ((Δ[Ioo ⊥ y.1]).join Δ[Ioo y.1 ⊤]) := by
    funext y
    congr 2 <;> congr 1 <;> ext x
    · exact ⟨fun h => ⟨bot_lt_iff_ne_bot.2 h.1.1, h.2⟩,
        fun h => ⟨⟨bot_lt_iff_ne_bot.1 h.1, (h.2.trans_le le_top).ne⟩, h.2⟩⟩
    · exact ⟨fun h => ⟨h.2, lt_top_iff_ne_top.2 h.1.2⟩,
        fun h => ⟨⟨(bot_le.trans_lt h.1).ne', lt_top_iff_ne_top.1 h.2⟩, h.1⟩⟩
  rw [h] at e
  exact ⟨e⟩

end Lattice

end TopComb.Carriers

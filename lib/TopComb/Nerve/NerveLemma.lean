module

public import TopComb.Nerve.FiberLemma
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex

/-!
# The nerve lemma

* `TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_finite_cover`: **the nerve lemma** for finite
  covers by subcomplexes (Theorem 10.6 of Björner, *Topological methods*; Theorem 4.3 of
  arXiv:1005.0538): let `P` be a precomplex, possibly with infinitely many faces, covered by
  subcomplexes `U i`, `i ∈ ι` finite, such that every nonempty intersection `⋂ i ∈ τ, U i`
  (`τ` nonempty) has contractible polyhedron. Then the polyhedron of `P` is homotopy equivalent
  to the polyhedron of the nerve of the cover, the vendored `AbstractSimplicialComplex.nerve` of
  the face sets `(U i).faces`. `TopComb.Nerve.nonempty_homotopyEquiv_nerve` is the case of a
  finite precomplex.
* `TopComb.Nerve.nonempty_homotopyEquiv_realization_nerve`: the same for a finite simplicial
  complex `K`, as a homotopy equivalence `|K| ≃ₕ |N(U)|` of realizations.

The proof follows Barmak (arXiv:1005.0538, proof of Theorem 4.3): the map `σ ↦ {i | σ ∈ U i}`
from the face poset of `P` to the opposite of the face poset of the nerve is monotone, and its
fiber over a face `τ` of the nerve is the face poset of `⋂ i ∈ τ, U i`. The fiber lemma for posets
gives a homotopy equivalence between the order complexes, which are the barycentric subdivisions of
`P` and of the nerve (the order complex of the opposite poset has the same chains).
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.SetLike
open scoped ContinuousMap

namespace TopComb.Nerve

variable {α : Type*} [DecidableEq α]

/-! ### Order complexes of opposite posets -/

/-- The order complex of the opposite poset, relabeled along `ofDual`, is the order complex. -/
theorem map_orderComplex_orderDual (X : Type*) [PartialOrder X] [DecidableEq X] :
    (orderComplex Xᵒᵈ).toPreAbstractSimplicialComplex.map
        (OrderDual.ofDual.toEmbedding : Xᵒᵈ ↪ X) =
      (orderComplex X).toPreAbstractSimplicialComplex := by
  refine SetLike.ext fun τ => ?_
  rw [mem_map_iff, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_orderComplex_iff']
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff'] at hσ
    refine ⟨hσ.1.image _, fun p hp q hq => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hq
    exact (hσ.2 a ha b hb).symm
  · rintro ⟨hne, hch⟩
    refine ⟨τ.image OrderDual.toDual, ?_, ?_⟩
    · rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff']
      refine ⟨hne.image _, fun p hp q hq => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hq
      exact (hch a ha b hb).symm
    · rw [Finset.image_image]
      exact Finset.image_id'

/-- The order complexes of a poset and of its opposite have homeomorphic polyhedra. -/
def orderComplexOrderDualHomeomorph (X : Type*) [PartialOrder X] [DecidableEq X] :
    Poly (orderComplex Xᵒᵈ).toPreAbstractSimplicialComplex ≃ₜ
      Poly (orderComplex X).toPreAbstractSimplicialComplex :=
  (relabelHomeomorph _ _).trans (congrHomeomorph (map_orderComplex_orderDual X))

/-! ### Intersections of subcomplexes -/

omit [DecidableEq α] in
/-- A face of `⨅ i ∈ τ, U i` is a nonempty set that is a face of every `U i`, `i ∈ τ`. -/
theorem mem_iInf_finset {ι : Type*} {U : ι → PreAbstractSimplicialComplex α} {τ : Finset ι}
    {σ : Finset α} : σ ∈ ⨅ i ∈ τ, U i ↔ σ.Nonempty ∧ ∀ i ∈ τ, σ ∈ U i := by
  constructor
  · intro h
    exact ⟨((⨅ i ∈ τ, U i).isRelLowerSet_faces h).1, fun i hi => (iInf₂_le i hi : _ ≤ U i) h⟩
  · rintro ⟨hne, h⟩
    have hle : TauCeti.PreAbstractSimplicialComplex.ofGenerators {σ} ≤ ⨅ i ∈ τ, U i :=
      le_iInf₂ fun i hi =>
        (TauCeti.PreAbstractSimplicialComplex.ofGenerators_le_iff).2 fun t ht _ => by
          rw [Set.mem_singleton_iff] at ht
          exact ht ▸ h i hi
    exact hle (TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators.2
      ⟨hne, σ, rfl, subset_rfl⟩)

/-! ### The nerve lemma -/

section NerveLemma

variable {ι : Type*} {P : PreAbstractSimplicialComplex α} {U : ι → PreAbstractSimplicialComplex α}

open scoped Classical in
/-- The map `σ ↦ {i | σ ∈ U i}` from the face poset of `P` to the opposite of the face poset of
the nerve of a finite cover of `P` (arXiv:1005.0538, proof of Theorem 4.3). -/
def coverFaceOrderHom [Fintype ι] (hU : ∀ i, (U i).faces.Nonempty)
    (hcover : ∀ σ ∈ P, ∃ i, σ ∈ U i) :
    Face P →o (Face (nerve (fun i => (U i).faces) hU).toPreAbstractSimplicialComplex)ᵒᵈ where
  toFun σ := OrderDual.toDual ⟨Finset.univ.filter fun i => σ.1 ∈ U i, by
    obtain ⟨i, hi⟩ := hcover σ.1 σ.2
    refine ⟨⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩, σ.1, ?_⟩
    simp only [Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun j hj => hj⟩
  monotone' σ σ' h := by
    change (⟨_, _⟩ : Face _) ≤ ⟨_, _⟩
    refine face_le_iff.2 fun i hi => ?_
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, ((U i).isRelLowerSet_faces hi.2).2 (face_le_iff.1 h)
      (P.isRelLowerSet_faces σ.2).1⟩

omit [DecidableEq α] in
/-- `i` lies in the image of `σ` under `coverFaceOrderHom` iff `σ` is a face of `U i`. -/
theorem mem_coverFaceOrderHom_iff [Fintype ι] (hU : ∀ i, (U i).faces.Nonempty)
    (hcover : ∀ σ ∈ P, ∃ i, σ ∈ U i) (σ : Face P) (i : ι) :
    i ∈ (OrderDual.ofDual (coverFaceOrderHom hU hcover σ)).1 ↔ σ.1 ∈ U i := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

/-- The fiber of `coverFaceOrderHom` over a face `τ` of the nerve is the face poset of
`⋂ i ∈ τ, U i` (arXiv:1005.0538, proof of Theorem 4.3). -/
def coverFiberOrderIso [Fintype ι] (hUP : ∀ i, U i ≤ P) (hU : ∀ i, (U i).faces.Nonempty)
    (hcover : ∀ σ ∈ P, ∃ i, σ ∈ U i)
    (y : (Face (nerve (fun i => (U i).faces) hU).toPreAbstractSimplicialComplex)ᵒᵈ) :
    {σ : Face P // coverFaceOrderHom hU hcover σ ≤ y} ≃o
      Face (⨅ i ∈ (OrderDual.ofDual y).1, U i) where
  toFun σ := ⟨σ.1.1, mem_iInf_finset.2 ⟨(P.isRelLowerSet_faces σ.1.2).1, fun i hi =>
    (mem_coverFaceOrderHom_iff hU hcover σ.1 i).1 (face_le_iff.1 (show OrderDual.ofDual y ≤
      OrderDual.ofDual (coverFaceOrderHom hU hcover σ.1) from σ.2) hi)⟩⟩
  invFun σ := ⟨⟨σ.1, by
    obtain ⟨i, hi⟩ := (mem_nerve_iff.1 (OrderDual.ofDual y).2).1
    exact hUP i ((mem_iInf_finset.1 σ.2).2 i hi)⟩, by
    change OrderDual.ofDual y ≤ OrderDual.ofDual (coverFaceOrderHom hU hcover _)
    exact face_le_iff.2 fun i hi =>
      (mem_coverFaceOrderHom_iff hU hcover _ i).2 ((mem_iInf_finset.1 σ.2).2 i hi)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **The nerve lemma** for finite covers by subcomplexes (Theorem 10.6 of Björner, *Topological
methods*; Theorem 4.3 of arXiv:1005.0538): if a precomplex `P`, possibly with infinitely many
faces, is the union of finitely many subcomplexes `U i` and every nonempty intersection
`⋂ i ∈ τ, U i` (that is, every face `τ` of the nerve) has contractible polyhedron, then the
polyhedron of `P` is homotopy equivalent to the polyhedron of the nerve of the cover. -/
theorem nonempty_homotopyEquiv_nerve_of_finite_cover [Finite ι] (hUP : ∀ i, U i ≤ P)
    (hcover : ∀ σ ∈ P, ∃ i, σ ∈ U i) (hU : ∀ i, (U i).faces.Nonempty)
    (hcontr : ∀ τ ∈ nerve (fun i => (U i).faces) hU, ContractibleSpace (Poly (⨅ i ∈ τ, U i))) :
    Nonempty (Poly P ≃ₕ Poly (nerve (fun i => (U i).faces) hU).toPreAbstractSimplicialComplex) := by
  classical
  have := Fintype.ofFinite ι
  have : Finite (Face (nerve (fun i => (U i).faces) hU).toPreAbstractSimplicialComplex) :=
    finite_face (Set.toFinite _)
  obtain ⟨e, -⟩ := exists_homotopyEquiv_orderComplexMap (coverFaceOrderHom hU hcover) fun y =>
    have := hcontr _ (OrderDual.ofDual y).2
    ((orderComplexHomeomorphOfOrderIso (coverFiberOrderIso hUP hU hcover y)).trans
      (orderComplexFaceHomeomorph _)).contractibleSpace
  exact ⟨(orderComplexFaceHomeomorph P).symm.toHomotopyEquiv.trans (e.trans
    ((realizationHomeomorph _).trans ((orderComplexOrderDualHomeomorph _).trans
      ((realizationHomeomorph _).symm.trans (orderComplexFaceHomeomorph _)))).toHomotopyEquiv)⟩

/-- **The nerve lemma** for a finite precomplex covered by finitely many subcomplexes, the case of
`nonempty_homotopyEquiv_nerve_of_finite_cover` with finitely many faces. -/
theorem nonempty_homotopyEquiv_nerve [Finite ι] (_hP : P.faces.Finite) (hUP : ∀ i, U i ≤ P)
    (hcover : ∀ σ ∈ P, ∃ i, σ ∈ U i) (hU : ∀ i, (U i).faces.Nonempty)
    (hcontr : ∀ τ ∈ nerve (fun i => (U i).faces) hU, ContractibleSpace (Poly (⨅ i ∈ τ, U i))) :
    Nonempty (Poly P ≃ₕ Poly (nerve (fun i => (U i).faces) hU).toPreAbstractSimplicialComplex) :=
  nonempty_homotopyEquiv_nerve_of_finite_cover hUP hcover hU hcontr

/-- **The nerve lemma** (Theorem 10.6 of Björner, *Topological methods*) for a finite simplicial
complex `K` covered by subcomplexes, as a homotopy equivalence of realizations. -/
theorem nonempty_homotopyEquiv_realization_nerve [Finite ι] {K : AbstractSimplicialComplex α}
    (hK : K.faces.Finite) (hUK : ∀ i, U i ≤ K.toPreAbstractSimplicialComplex)
    (hcover : ∀ σ ∈ K, ∃ i, σ ∈ U i) (hU : ∀ i, (U i).faces.Nonempty)
    (hcontr : ∀ τ ∈ nerve (fun i => (U i).faces) hU, ContractibleSpace (Poly (⨅ i ∈ τ, U i))) :
    Nonempty (Realization K ≃ₕ Realization (nerve (fun i => (U i).faces) hU)) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_nerve (P := K.toPreAbstractSimplicialComplex) hK hUK
    hcover hU hcontr
  exact ⟨(realizationHomeomorph K).toHomotopyEquiv.trans
    (e.trans (realizationHomeomorph _).symm.toHomotopyEquiv)⟩

end NerveLemma

end TopComb.Nerve

module

public import TopComb.Nerve.FiberLemma
public import TopComb.Nerve.Polyhedron
public import TopComb.Nerve.NerveLemma
public import TopComb.Nerve.OrderComplex
public import TopComb.Connectivity.Join
public import TopComb.Combinatorics.RankSelected
public import TopComb.Index.Use
public import TopComb.Index.Relations
public import TopComb.Rips.Coindex
public import PaperLib.Combinatorics.SimpleGraph.Kneser

/-!
# Neighbourhood complexes and Lovász's bound

The neighbourhood complex `N(G)` of a graph `G` (`TopComb.neighborhoodPre G`) has the nonempty sets
of vertices with a common neighbour as its faces (L. Lovász, *Kneser's conjecture, chromatic number,
and homotopy*, J. Combin. Theory Ser. A 25 (1978); J. Matoušek, *Using the Borsuk–Ulam Theorem*,
p. 130). It is a precomplex on the vertex type, so isolated vertices are not faces of it.

* `TopComb.NeighborhoodComplex.natCast_le_chromaticNumber`: **Lovász's bound**: if `N(G)` is
  `(m - 1)`-connected (`m ≥ 0`), then `χ(G) ≥ m + 2`; that is, `χ(G) ≥ conn N(G) + 3`
  (Matoušek, Theorem 5.9.4);
* `TopComb.NeighborhoodComplex.connGE_points`: if `N(G)` is `(m - 1)`-connected, then the box
  complex `B₀(G)` is `m`-connected;
* `TopComb.NeighborhoodComplex.connGE_kneser`: the neighbourhood complex of the Kneser graph
  `KG(n, k)` is `(n - 2k - 1)`-connected (`k ≥ 1`);
* `TopComb.NeighborhoodComplex.chromaticNumber_kneser_ge`: together, `χ(KG(n, k)) ≥ n - 2k + 2`
  for `n ≥ 2k ≥ 2` (the exact value is `SimpleGraph.chromaticNumber_kneserGraph_fin`);
* `TopComb.FlagComplex.pointsHomeomorph`: the coordinate model of a reflexive flag complex is
  homeomorphic to its realization.

Lovász's bound goes through the box complex `B₀(G)` (`TopComb.BoxComplex.graph`): if `N(G)` is
`(m - 1)`-connected, then `B₀(G)` is `m`-connected, so its coindex is at least `m + 1`, and
`χ(G) ≥ coind B₀(G) + 1 ≥ m + 2`. For the connectivity, map the face poset of `B₀(G)` to the ordinal
sum `{L, R} ⊕ Q`, where `Q` is the poset of the faces with vertices on both shores and `{L, R}` is a
two-element antichain: a face on one shore goes to its shore, any other face to itself. The fibers
above every element are contractible (the faces with a vertex on the shore `L` contract to the full
simplex on that shore, and the faces above `q ∈ Q` form a cone with apex `q`), so the fiber lemma
(`TopComb.Nerve`) gives `B₀(G) ≃ {L, R} ∗ Δ(Q)`, the suspension of `Δ(Q)`. The map `Q → N(G)` that
keeps the left shore of a face has contractible fibers as well: the faces whose left shore lies in
`C` contract to the face `C ⊎ CN(C)`, through `A ⊎ B ↦ A ⊎ (B ∪ CN(C)) ↦ A ⊎ CN(C)`, where `CN(C)`
is the set of common neighbours of `C`. Hence `Δ(Q) ≃ N(G)`, and the connectivity of joins finishes
the proof. Matoušek proves Theorem 5.9.4 through a deformation retract `L(G)` of `N(G)` instead
(Lemma 5.9.5).

For the Kneser graph, the union of the sets of a face is a map from the face poset of `N(KG(n, k))`
to the subsets of `[n]` with `k` to `n - k` elements, whose fiber above `U` has the top element
`binom(U, k)`. The order complex of this rank-selected Boolean lattice is shellable of dimension
`n - 2k` (`TopComb.RankSelected.connGE_layer`).
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.SetLike Finset
open OrderDual (toDual ofDual)
open scoped ContinuousMap

namespace TopComb

/-! ### The neighbourhood complex -/

section Graph

variable {V : Type*} (G : SimpleGraph V)

/-- The **neighbourhood complex** `N(G)`: the nonempty sets of vertices with a common neighbour. -/
def neighborhoodPre : PreAbstractSimplicialComplex V where
  faces := {A | A.Nonempty ∧ ∃ v, ∀ a ∈ A, G.Adj a v}
  isRelLowerSet_faces := fun _ hA =>
    ⟨hA.1, fun _ hB hne => ⟨hne, hA.2.imp fun _ hv a ha => hv a (hB ha)⟩⟩

variable {G} in
theorem mem_neighborhoodPre {A : Finset V} :
    A ∈ neighborhoodPre G ↔ A.Nonempty ∧ ∃ v, ∀ a ∈ A, G.Adj a v := Iff.rfl

end Graph

/-! ### Flag complexes -/

namespace FlagComplex

variable {W : Type*} [Fintype W] (G : Data W) (hG : Refl G)

/-- The coordinate model `points G` of a reflexive flag complex is homeomorphic to the realization
of the flag complex. -/
def pointsHomeomorph : points G ≃ₜ (complex G hG).Realization :=
  (Homeomorph.setCongr (by
    ext p
    refine ⟨fun hp => points_mem_range hG ⟨p, hp⟩, ?_⟩
    rintro ⟨x, rfl⟩
    refine ⟨⟨fun j => AbstractSimplicialComplex.Realization.nonneg _ x j, ?_⟩, fun i j hi hj => ?_⟩
    · rw [← AbstractSimplicialComplex.Realization.sum_eq_one (complex G hG) x,
        Finsupp.sum_fintype _ _ (fun _ => rfl)]
    · have hs := support_mem (complex G hG) x
      exact hs.2 i (Finsupp.mem_support_iff.2 hi) j (Finsupp.mem_support_iff.2 hj))).trans
    ((complex G hG).realizationHomeomorphRange (Set.toFinite _)).symm

end FlagComplex

namespace NeighborhoodComplex

/-- The order complexes of a poset and of its dual have homeomorphic realizations. -/
private def dualHomeomorph (P : Type*) [PartialOrder P] [DecidableEq P] :
    (orderComplex Pᵒᵈ).Realization ≃ₜ (orderComplex P).Realization :=
  (Nerve.realizationHomeomorph _).trans
    ((Nerve.orderComplexOrderDualHomeomorph P).trans (Nerve.realizationHomeomorph _).symm)

/-! ### Kneser graphs -/

section Kneser

open RankSelected

variable {n k : ℕ}

/-- The union of the sets in a face of `N(KG(n, k))`. -/
private def kneserUnion (n k : ℕ) :
    Face (neighborhoodPre (SimpleGraph.kneserGraph (Fin n) k)) →o Layer n k (n - k) where
  toFun A := ⟨A.1.biUnion Subtype.val, by
      obtain ⟨s, hs⟩ := (mem_neighborhoodPre.1 A.2).1
      exact s.2.symm.trans_le (Finset.card_le_card (Finset.subset_biUnion_of_mem Subtype.val hs)),
      by
      obtain ⟨v, hv⟩ := (mem_neighborhoodPre.1 A.2).2
      have hsub : A.1.biUnion Subtype.val ⊆ v.1ᶜ := fun x hx => by
        obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.1 hx
        exact Finset.mem_compl.2 fun hxv => Finset.disjoint_left.1 (hv s hs).2 hxs hxv
      have := Finset.card_le_card hsub
      rwa [Finset.card_compl, Fintype.card_fin, v.2] at this⟩
  monotone' _ _ h := Finset.biUnion_subset_biUnion_of_subset_left _ h

private theorem contractibleSpace_kneserFiber (hk : 1 ≤ k) (S : Layer n k (n - k)) :
    ContractibleSpace
      (orderComplex {A // kneserUnion n k A ≤ S}).Realization := by
  classical
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq S.2.1
  have hcompl : k ≤ (S.1ᶜ).card := by
    rw [Finset.card_compl, Fintype.card_fin]
    have := S.2.2
    omega
  obtain ⟨w, hwS, hwc⟩ := Finset.exists_subset_card_eq hcompl
  let top : Finset {s : Finset (Fin n) // s.card = k} := Finset.univ.filter fun s => s.1 ⊆ S.1
  have htop : top ∈ neighborhoodPre (SimpleGraph.kneserGraph (Fin n) k) := by
    refine mem_neighborhoodPre.2 ⟨⟨⟨t, htc⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hts⟩⟩,
      ⟨w, hwc⟩, fun a ha => ?_⟩
    have hsub := (Finset.mem_filter.1 ha).2
    have hdis : Disjoint a.1 w := (disjoint_compl_right (a := S.1)).mono hsub hwS
    refine ⟨fun hae => ?_, hdis⟩
    have hne : a.1.Nonempty := Finset.card_pos.1 (by rw [a.2]; omega)
    obtain ⟨x, hx⟩ := hne
    have hxw : x ∈ w := by rw [hae] at hx; exact hx
    exact Finset.disjoint_left.1 hdis hx hxw
  refine Nerve.contractibleSpace_realization_orderComplex_of_forall_le
    ⟨⟨top, htop⟩, Finset.biUnion_subset.2 fun s hs => (Finset.mem_filter.1 hs).2⟩ ?_
  intro A s hs
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx => ?_⟩
  exact A.2 (Finset.mem_biUnion.2 ⟨s, hs, hx⟩)

/-- **The neighbourhood complex of the Kneser graph `KG(n, k)` is `(n - 2k - 1)`-connected**
(Lovász 1978), for `k ≥ 1`. -/
theorem connGE_kneser (hk : 1 ≤ k) :
    ConnGE (Nerve.Poly (neighborhoodPre (SimpleGraph.kneserGraph (Fin n) k)))
      ((n : ℤ) - 2 * k - 1) := by
  classical
  rcases lt_or_ge n (2 * k) with h | h
  · exact connGE_of_le_neg_two (by omega)
  obtain ⟨e, -⟩ := Nerve.exists_homotopyEquiv_orderComplexMap (kneserUnion n k)
    (contractibleSpace_kneserFiber hk)
  have hl := connGE_layer (n := n) (a := k) (b := n - k) (by omega) (by omega)
  have h2 : ((n - k : ℕ) : ℤ) - k - 1 = (n : ℤ) - 2 * k - 1 := by omega
  rw [h2] at hl
  exact (hl.of_homotopyEquiv e).of_homeomorph (Nerve.orderComplexFaceHomeomorph _).symm

end Kneser

/-! ### Lovász's bound -/

section Lovasz

open BoxComplex Signed

variable {V : Type} (G : SimpleGraph V)

private theorem refl_graph : FlagComplex.Refl (graph G) := by
  rintro (a | a) <;> exact trivial

/-- The box complex `B₀(G)` as an abstract simplicial complex. -/
private abbrev box : AbstractSimplicialComplex (V ⊕ V) :=
  FlagComplex.complex (graph G) (refl_graph G)

variable {G}

private theorem mem_box {σ : Finset (V ⊕ V)} :
    σ ∈ box G ↔ σ.Nonempty ∧ ∀ a ∈ σ.toLeft, ∀ b ∈ σ.toRight, G.Adj a b := by
  change (σ.Nonempty ∧ ∀ i ∈ σ, ∀ j ∈ σ, compatible G i j) ↔ _
  refine and_congr_right fun _ => ⟨fun h a ha b hb =>
    h _ (Finset.mem_toLeft.1 ha) _ (Finset.mem_toRight.1 hb), fun h => ?_⟩
  rintro (i | i) hi (j | j) hj
  · trivial
  · exact h i (Finset.mem_toLeft.2 hi) j (Finset.mem_toRight.2 hj)
  · exact (h j (Finset.mem_toLeft.2 hj) i (Finset.mem_toRight.2 hi)).symm
  · trivial

private theorem filter_mem_box {s : Finset (V ⊕ V)} (b : Bool)
    (hs : (s.filter fun x => x.isLeft = b).Nonempty) :
    s.filter (fun x => x.isLeft = b) ∈ box G := by
  refine mem_box.2 ⟨hs, fun a ha c hc => ?_⟩
  have h1 := (Finset.mem_filter.1 (Finset.mem_toLeft.1 ha)).2
  have h2 := (Finset.mem_filter.1 (Finset.mem_toRight.1 hc)).2
  simp only [Sum.isLeft_inl, Sum.isLeft_inr] at h1 h2
  exact absurd (h1.trans h2.symm) (by decide)

private theorem filter_nonempty_iff {s : Finset (V ⊕ V)} (b : Bool) :
    (s.filter fun x => x.isLeft = b).Nonempty ↔
      if b then s.toLeft.Nonempty else s.toRight.Nonempty := by
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    constructor
    · rintro ⟨(a | a), ha⟩
      · simp at ha
      · exact ⟨a, Finset.mem_toRight.2 (Finset.mem_filter.1 ha).1⟩
    · rintro ⟨a, ha⟩
      exact ⟨Sum.inr a, Finset.mem_filter.2 ⟨Finset.mem_toRight.1 ha, rfl⟩⟩
  · simp only [ite_true]
    constructor
    · rintro ⟨(a | a), ha⟩
      · exact ⟨a, Finset.mem_toLeft.2 (Finset.mem_filter.1 ha).1⟩
      · simp at ha
    · rintro ⟨a, ha⟩
      exact ⟨Sum.inl a, Finset.mem_filter.2 ⟨Finset.mem_toLeft.1 ha, rfl⟩⟩

private theorem toLeft_nonempty_or {s : Finset (V ⊕ V)} (hs : s.Nonempty) :
    s.toLeft.Nonempty ∨ s.toRight.Nonempty := by
  obtain ⟨(a | a), ha⟩ := hs
  · exact Or.inl ⟨a, Finset.mem_toLeft.2 ha⟩
  · exact Or.inr ⟨a, Finset.mem_toRight.2 ha⟩

variable (G)

/-- The faces of `B₀(G)` with vertices on both shores. -/
private abbrev Both := {σ : Face (box G).toPreAbstractSimplicialComplex //
  σ.1.toLeft.Nonempty ∧ σ.1.toRight.Nonempty}

/-- The two shores of `B₀(G)`, ordered as an antichain. -/
private def Shore : Type := Bool

private instance : PartialOrder Shore where
  le := Eq
  le_refl := Eq.refl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

private instance : Fintype Shore := inferInstanceAs (Fintype Bool)

private instance : DecidableEq Shore := inferInstanceAs (DecidableEq Bool)

/-- A face of `B₀(G)` on one shore goes to its shore (`true` for the left one), any other face to
itself. -/
private def shoreMap : Face (box G).toPreAbstractSimplicialComplex →o Shore ⊕ₗ Both G where
  toFun σ := if h : σ.1.toLeft.Nonempty ∧ σ.1.toRight.Nonempty then toLex (Sum.inr ⟨σ, h⟩)
    else toLex (Sum.inl (show Shore from decide σ.1.toLeft.Nonempty))
  monotone' σ τ hστ := by
    have hst : σ.1 ⊆ τ.1 := hστ
    have hl : σ.1.toLeft ⊆ τ.1.toLeft := Finset.toLeft_monotone hst
    have hr : σ.1.toRight ⊆ τ.1.toRight := Finset.toRight_monotone hst
    by_cases hσ : σ.1.toLeft.Nonempty ∧ σ.1.toRight.Nonempty
    · have hτ : τ.1.toLeft.Nonempty ∧ τ.1.toRight.Nonempty := ⟨hσ.1.mono hl, hσ.2.mono hr⟩
      simp only [dite_eq_left hσ, dite_eq_left hτ]
      exact Sum.Lex.inr_le_inr_iff.2 hστ
    · by_cases hτ : τ.1.toLeft.Nonempty ∧ τ.1.toRight.Nonempty
      · simp only [dite_eq_right hσ, dite_eq_left hτ]
        exact Sum.Lex.inl_le_inr _ _
      · simp only [dite_eq_right hσ, dite_eq_right hτ]
        refine Sum.Lex.inl_le_inl_iff.2 ?_
        change decide _ = decide _
        rw [decide_eq_decide]
        refine ⟨fun h => h.mono hl, fun h => ?_⟩
        rcases toLeft_nonempty_or (mem_box.1 σ.2).1 with h' | h'
        · exact h'
        · exact absurd ⟨h, h'.mono hr⟩ hτ

variable {G}

private theorem inr_le_shoreMap {q : Both G} {σ : Face (box G).toPreAbstractSimplicialComplex} :
    toLex (Sum.inr q) ≤ shoreMap G σ ↔ q.1 ≤ σ := by
  change _ ≤ dite _ _ _ ↔ _
  by_cases h : σ.1.toLeft.Nonempty ∧ σ.1.toRight.Nonempty
  · rw [dite_eq_left h, Sum.Lex.inr_le_inr_iff]
    rfl
  · rw [dite_eq_right h]
    refine ⟨fun h' => absurd h' (Sum.Lex.not_inr_le_inl), fun h' => ?_⟩
    have hst : q.1.1 ⊆ σ.1 := h'
    exact absurd ⟨q.2.1.mono (Finset.toLeft_monotone hst),
      q.2.2.mono (Finset.toRight_monotone hst)⟩ h

private theorem inl_le_shoreMap {b : Bool} {σ : Face (box G).toPreAbstractSimplicialComplex} :
    toLex (Sum.inl (show Shore from b)) ≤ shoreMap G σ ↔
      (σ.1.filter fun x => x.isLeft = b).Nonempty := by
  change _ ≤ dite _ _ _ ↔ _
  rw [filter_nonempty_iff]
  by_cases h : σ.1.toLeft.Nonempty ∧ σ.1.toRight.Nonempty
  · rw [dite_eq_left h]
    refine ⟨fun _ => ?_, fun _ => Sum.Lex.inl_le_inr _ _⟩
    cases b
    · exact h.2
    · exact h.1
  · rw [dite_eq_right h, Sum.Lex.inl_le_inl_iff]
    change b = decide _ ↔ _
    have := toLeft_nonempty_or (mem_box.1 σ.2).1
    cases b
    · simp only [Bool.false_eq, decide_eq_false_iff_not]
      constructor
      · intro h'
        exact this.resolve_left h'
      · intro h' h''
        exact h ⟨h'', h'⟩
    · simp

variable (G)

/-- The left shore of a face of `B₀(G)` with vertices on both shores, a face of `N(G)`. -/
private def leftMap : Both G →o Face (neighborhoodPre G) where
  toFun σ := ⟨σ.1.1.toLeft, mem_neighborhoodPre.2 ⟨σ.2.1, by
    obtain ⟨w, hw⟩ := σ.2.2
    exact ⟨w, fun a ha => (mem_box.1 σ.1.2).2 a ha w hw⟩⟩⟩
  monotone' σ τ h := Finset.toLeft_monotone (show σ.1.1 ⊆ τ.1.1 from h)

variable [Fintype V]

/-- The faces of `B₀(G)` with a vertex on the shore `b` contract to the full simplex on that
shore. -/
private theorem contractibleSpace_shoreFiber_inl [Nonempty V] (b : Bool) :
    ContractibleSpace (orderComplex {x : (Face (box G).toPreAbstractSimplicialComplex)ᵒᵈ //
      (shoreMap G).dual x ≤ toDual (toLex (Sum.inl (show Shore from b)))}).Realization := by
  classical
  have hmem (x : (Face (box G).toPreAbstractSimplicialComplex)ᵒᵈ) :
      (shoreMap G).dual x ≤ toDual (toLex (Sum.inl (show Shore from b))) ↔
        ((ofDual x).1.filter fun v => v.isLeft = b).Nonempty :=
    inl_le_shoreMap (b := b)
  have hff (s : Finset (V ⊕ V)) : ((s.filter fun v => v.isLeft = b).filter fun v => v.isLeft = b)
      = s.filter fun v => v.isLeft = b := by
    rw [Finset.filter_filter]
    simp
  let part : {x : (Face (box G).toPreAbstractSimplicialComplex)ᵒᵈ //
      (shoreMap G).dual x ≤ toDual (toLex (Sum.inl (show Shore from b)))} →o
      {x : (Face (box G).toPreAbstractSimplicialComplex)ᵒᵈ //
        (shoreMap G).dual x ≤ toDual (toLex (Sum.inl (show Shore from b)))} :=
    { toFun := fun x => ⟨toDual ⟨(ofDual x.1).1.filter fun v => v.isLeft = b,
          filter_mem_box b ((hmem x.1).1 x.2)⟩, (hmem _).2 (by
            change (((ofDual x.1).1.filter fun v => v.isLeft = b).filter
              fun v => v.isLeft = b).Nonempty
            rw [hff]
            exact (hmem x.1).1 x.2)⟩
      monotone' := fun _ _ h => Finset.filter_subset_filter _ h }
  obtain ⟨v⟩ := ‹Nonempty V›
  have hside : (Finset.univ.filter fun x : V ⊕ V => x.isLeft = b).Nonempty := by
    cases b
    · exact ⟨Sum.inr v, by simp⟩
    · exact ⟨Sum.inl v, by simp⟩
  let p₀ : {x : (Face (box G).toPreAbstractSimplicialComplex)ᵒᵈ //
      (shoreMap G).dual x ≤ toDual (toLex (Sum.inl (show Shore from b)))} :=
    ⟨toDual ⟨_, filter_mem_box b hside⟩, (hmem _).2 (by
      change ((Finset.univ.filter fun x : V ⊕ V => x.isLeft = b).filter
        fun v => v.isLeft = b).Nonempty
      rw [hff]
      exact hside)⟩
  exact PaperLib.AbstractSimplicialComplex.contractibleSpace_realization_orderComplex_of_zigzag
    OrderHom.id part p₀ le_rfl (fun _ => Finset.filter_subset _ _)
    (fun _ => Finset.filter_subset_filter _ (Finset.subset_univ _))

private theorem contractibleSpace_shoreFiber [Nonempty V] (y : (Shore ⊕ₗ Both G)ᵒᵈ) :
    ContractibleSpace (orderComplex {x : (Face (box G).toPreAbstractSimplicialComplex)ᵒᵈ //
      (shoreMap G).dual x ≤ y}).Realization := by
  classical
  obtain ⟨z, rfl⟩ : ∃ z : Shore ⊕ Both G, toDual (toLex z) = y := ⟨ofLex (ofDual y), rfl⟩
  rcases z with b | q
  · exact contractibleSpace_shoreFiber_inl G b
  · -- the faces containing `q` form a cone with apex `q`
    have hmem (x : (Face (box G).toPreAbstractSimplicialComplex)ᵒᵈ) :
        (shoreMap G).dual x ≤ toDual (toLex (Sum.inr q)) ↔ q.1 ≤ ofDual x :=
      inr_le_shoreMap
    exact Nerve.contractibleSpace_realization_orderComplex_of_forall_le
      ⟨toDual q.1, (hmem _).2 le_rfl⟩ fun x => (hmem x.1).1 x.2

private theorem contractibleSpace_leftFiber (C : Face (neighborhoodPre G)) :
    ContractibleSpace (orderComplex {σ : Both G // leftMap G σ ≤ C}).Realization := by
  classical
  let CN : Finset V := Finset.univ.filter fun w => ∀ a ∈ C.1, G.Adj a w
  have hCN : CN.Nonempty := by
    obtain ⟨w, hw⟩ := (mem_neighborhoodPre.1 C.2).2
    exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩⟩
  -- the face `A ⊎ B` of the fiber, for `∅ ≠ A ⊆ C`, `B ≠ ∅` and `A` complete to `B`
  let mk (A B : Finset V) (hA : A.Nonempty) (hB : B.Nonempty)
      (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hAC : A ⊆ C.1) : {σ : Both G // leftMap G σ ≤ C} :=
    ⟨⟨⟨A.disjSum B, mem_box.2 ⟨⟨Sum.inl hA.choose, Finset.inl_mem_disjSum.2 hA.choose_spec⟩,
        by simpa using hAB⟩⟩, by simpa using And.intro hA hB⟩, by
      change (A.disjSum B).toLeft ⊆ C.1
      rw [Finset.toLeft_disjSum]
      exact hAC⟩
  have hsub {σ : {σ : Both G // leftMap G σ ≤ C}} : σ.1.1.1.toLeft ⊆ C.1 := σ.2
  have hface {σ : {σ : Both G // leftMap G σ ≤ C}} :
      ∀ a ∈ σ.1.1.1.toLeft, ∀ b ∈ σ.1.1.1.toRight, G.Adj a b := (mem_box.1 σ.1.1.2).2
  have hCNadj {a b : V} (ha : a ∈ C.1) (hb : b ∈ CN) : G.Adj a b :=
    (Finset.mem_filter.1 hb).2 a ha
  -- `σ ↦ σ ∪ CN(C)` on the right shore
  let f₁ : {σ : Both G // leftMap G σ ≤ C} →o {σ : Both G // leftMap G σ ≤ C} :=
    { toFun := fun σ => mk σ.1.1.1.toLeft (σ.1.1.1.toRight ∪ CN) σ.1.2.1
        (σ.1.2.2.mono Finset.subset_union_left) (fun a ha b hb => by
          rcases Finset.mem_union.1 hb with hb | hb
          · exact hface a ha b hb
          · exact hCNadj (hsub ha) hb) hsub
      monotone' := fun σ τ h => by
        have h' : σ.1.1.1 ⊆ τ.1.1.1 := h
        exact Finset.disjSum_mono (Finset.toLeft_monotone h')
          (Finset.union_subset_union (Finset.toRight_monotone h') le_rfl) }
  -- `σ ↦ (left shore of σ) ∪ CN(C)`
  let f₂ : {σ : Both G // leftMap G σ ≤ C} →o {σ : Both G // leftMap G σ ≤ C} :=
    { toFun := fun σ => mk σ.1.1.1.toLeft CN σ.1.2.1 hCN
        (fun a ha b hb => hCNadj (hsub ha) hb) hsub
      monotone' := fun σ τ h => by
        have h' : σ.1.1.1 ⊆ τ.1.1.1 := h
        exact Finset.disjSum_mono (Finset.toLeft_monotone h') le_rfl }
  let p₀ := mk C.1 CN (mem_neighborhoodPre.1 C.2).1 hCN (fun a ha b hb => hCNadj ha hb) le_rfl
  refine Nerve.contractibleSpace_realization_orderComplex_of_zigzag' f₁ f₂ p₀ (fun σ => ?_)
    (fun σ => ?_) (fun σ => ?_)
  · change σ.1.1.1 ⊆ σ.1.1.1.toLeft.disjSum (σ.1.1.1.toRight ∪ CN)
    conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := σ.1.1.1)]
    exact Finset.disjSum_mono le_rfl Finset.subset_union_left
  · exact Finset.disjSum_mono le_rfl Finset.subset_union_right
  · exact Finset.disjSum_mono hsub le_rfl

/-- **The box complex is a suspension of the neighbourhood complex**, for connectivity: if `N(G)`
is `(m - 1)`-connected, then `B₀(G)` is `m`-connected. -/
theorem connGE_points {m : ℕ} (h : ConnGE (Nerve.Poly (neighborhoodPre G)) ((m : ℤ) - 1)) :
    ConnGE (FlagComplex.points (graph G)) m := by
  classical
  -- `N(G)`, hence `V`, is nonempty
  obtain ⟨p⟩ := h.nonempty (by omega)
  obtain ⟨v, -⟩ := ((⊤ : AbstractSimplicialComplex V).isRelLowerSet_faces
    (support_mem _ p.1)).1
  have : Nonempty V := ⟨v⟩
  -- `Δ(Q) ≃ N(G)` for the poset `Q` of faces with vertices on both shores
  obtain ⟨e₂, -⟩ := Nerve.exists_homotopyEquiv_orderComplexMap (leftMap G)
    (contractibleSpace_leftFiber G)
  have hQ : ConnGE (orderComplex (Both G)).Realization ((m : ℤ) - 1) :=
    (h.of_homeomorph (Nerve.orderComplexFaceHomeomorph (neighborhoodPre G))).of_homotopyEquiv e₂
  -- `Δ({L, R} ⊕ Q)` is the join of two points with `Δ(Q)`
  have hS : TopologicalSpace.IsConnBelow 0
      (orderComplex Shore).Realization := by
    refine connGE_sub_one_iff.1 ?_
    rw [Nat.cast_zero, zero_sub]
    exact connGE_neg_one_iff.2 ⟨AbstractSimplicialComplex.vertex _ (show Shore from true)⟩
  have hJ := isConnBelow_join hS (connGE_sub_one_iff.1 hQ)
  have hR : ConnGE (orderComplex (Shore ⊕ₗ Both G)).Realization m := by
    have h' := (connGE_sub_one_iff.2 hJ).mono (j := (m : ℤ)) (by push_cast; omega)
    rw [← Nerve.orderComplex_sumLex] at h'
    exact h'
  -- the fiber lemma for `shoreMap`, on the dual posets
  obtain ⟨e₁, -⟩ := Nerve.exists_homotopyEquiv_orderComplexMap (shoreMap G).dual
    (contractibleSpace_shoreFiber G)
  have hF : ConnGE (orderComplex (Face (box G).toPreAbstractSimplicialComplex)).Realization
      m :=
    ((hR.of_homeomorph (dualHomeomorph _)).of_homotopyEquiv e₁).of_homeomorph
      (dualHomeomorph _).symm
  exact ((hF.of_homeomorph (Nerve.orderComplexFaceHomeomorph _).symm).of_homeomorph
    (Nerve.realizationHomeomorph (box G))).of_homeomorph
    (FlagComplex.pointsHomeomorph (graph G) (refl_graph G))

/-- **Lovász's bound** (L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*, J.
Combin. Theory Ser. A 25 (1978); J. Matoušek, *Using the Borsuk–Ulam Theorem*, Theorem 5.9.4,
p. 130): if the neighbourhood complex `N(G)` is `(m - 1)`-connected, then `χ(G) ≥ m + 2`; that is,
`χ(G) ≥ conn N(G) + 3`. -/
theorem natCast_le_chromaticNumber {m : ℕ}
    (h : ConnGE (Nerve.Poly (neighborhoodPre G)) ((m : ℤ) - 1)) :
    ((m + 2 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  have hc := connGE_points G h
  let := Z2.ofInvolution (involution G) (involution_involutive G)
  have := Z2.continuousConstSMul_ofInvolution (involution_involutive G) (continuous_involution G)
  have h1 : Z2.CoindexGE (FlagComplex.points (graph G)) (m + 1) :=
    ConnGE.coindexGE (by simpa using hc)
  exact coindexGE_succ_le_chromaticNumber G
    ((Z2.coindexGE_ofInvolution_iff (involution_involutive G)).1 h1)

end Lovasz

/-- **Kneser's conjecture** (Lovász 1978): `χ(KG(n, k)) ≥ n - 2k + 2` for `n ≥ 2k ≥ 2`, from
`natCast_le_chromaticNumber` and `connGE_kneser`. The exact value is
`SimpleGraph.chromaticNumber_kneserGraph_fin`. -/
theorem chromaticNumber_kneser_ge {n k : ℕ} (hk : 1 ≤ k) (h : 2 * k ≤ n) :
    ((n - 2 * k + 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.kneserGraph (Fin n) k).chromaticNumber := by
  refine natCast_le_chromaticNumber _ (m := n - 2 * k) ?_
  have h2 : ((n - 2 * k : ℕ) : ℤ) - 1 = (n : ℤ) - 2 * k - 1 := by omega
  rw [h2]
  exact connGE_kneser hk

end NeighborhoodComplex

end TopComb

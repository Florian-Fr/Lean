module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TopComb.Evasive.Disconnected
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Presentations of complexes by minimal nonsimplices

A simplicial complex on the points of a set `ι` can be described by the finite nonempty sets that
are not simplices. Every such set contains a minimal one, `K.IsMinimalNonFace`.

* `TopComb.avoidingComplex 𝓕`: the complex of the nonempty finite sets that contain no member of a
  family `𝓕`. Every complex has this form, for its family of minimal nonsimplices
  (`TopComb.avoidingComplex_isMinimalNonFace`).
* `TopComb.complexEquivNonsimplices`: **complexes correspond to families of nonempty finite sets
  none of which contains another one**, the families of their minimal nonsimplices.
* `TopComb.isMinimalNonFace_cliqueComplex_iff`, `TopComb.isMinimalNonFace_orderComplex_iff`: the
  minimal nonsimplices of the clique complex of a graph are the pairs of different vertices that are
  not adjacent, and those of an order complex the pairs of incomparable elements.
* `TopComb.isMinimalNonFace_disconnectedGraphComplex_iff`: the minimal nonsimplices of the complex
  of disconnected graphs are the spanning trees.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Subsection 9.1.7, pp. 136–137.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb

variable {ι : Type*}

/-- **The complex that avoids a family `𝓕`**: its simplices are the nonempty finite sets that
contain no member of `𝓕`. -/
def avoidingComplex (𝓕 : Set (Finset ι)) : PreAbstractSimplicialComplex ι where
  faces := {σ | σ.Nonempty ∧ ∀ F ∈ 𝓕, ¬ F ⊆ σ}
  isRelLowerSet_faces := fun _ hσ =>
    ⟨hσ.1, fun _ hτσ hτ => ⟨hτ, fun F hF h => hσ.2 F hF (h.trans hτσ)⟩⟩

theorem mem_avoidingComplex {𝓕 : Set (Finset ι)} {σ : Finset ι} :
    σ ∈ avoidingComplex 𝓕 ↔ σ.Nonempty ∧ ∀ F ∈ 𝓕, ¬ F ⊆ σ := Iff.rfl

/-- **Every complex is described by its minimal nonsimplices**: a nonempty finite set is a simplex
if and only if it contains no minimal nonsimplex. -/
theorem avoidingComplex_isMinimalNonFace (K : PreAbstractSimplicialComplex ι) :
    avoidingComplex {S | K.IsMinimalNonFace S} = K := by
  refine SetLike.ext fun σ => mem_avoidingComplex.trans
    ⟨fun h => ?_, fun h => ⟨(K.isRelLowerSet_faces h).1, fun F hF hFσ => ?_⟩⟩
  · by_contra hσ
    obtain ⟨T, hTσ, hT⟩ := exists_subset_isMinimalNonFace h.1 hσ
    exact h.2 T hT hTσ
  · obtain ⟨hne, hFK, -⟩ := isMinimalNonFace_iff.1 hF
    exact hFK ((K.isRelLowerSet_faces h).2 hFσ hne)

/-- No minimal nonsimplex contains another one. -/
theorem IsMinimalNonFace.eq_of_subset {K : PreAbstractSimplicialComplex ι} {S T : Finset ι}
    (hS : K.IsMinimalNonFace S) (hT : K.IsMinimalNonFace T) (h : S ⊆ T) : S = T := by
  by_contra hne
  exact (isMinimalNonFace_iff.1 hS).2.1
    ((isMinimalNonFace_iff.1 hT).2.2 (isMinimalNonFace_iff.1 hS).1 (lt_of_le_of_ne h hne))

/-- If no member of `𝓕` contains another one and all members are nonempty, then `𝓕` is the family of
the minimal nonsimplices of `avoidingComplex 𝓕`. -/
theorem isMinimalNonFace_avoidingComplex_iff {𝓕 : Set (Finset ι)}
    (hne : ∀ F ∈ 𝓕, F.Nonempty) (h𝓕 : ∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, F ⊆ F' → F = F') {S : Finset ι} :
    (avoidingComplex 𝓕).IsMinimalNonFace S ↔ S ∈ 𝓕 := by
  rw [isMinimalNonFace_iff]
  constructor
  · rintro ⟨hS, hmem, hmin⟩
    rw [mem_avoidingComplex, not_and] at hmem
    have := hmem hS
    push Not at this
    obtain ⟨F, hF, hFS⟩ := this
    rcases eq_or_ne F S with rfl | hFS'
    · exact hF
    · exact ((hmin (hne F hF) (lt_of_le_of_ne hFS hFS')).2 F hF Finset.Subset.rfl).elim
  · refine fun hS => ⟨hne S hS, fun h => h.2 S hS Finset.Subset.rfl, fun T hT hTS =>
      ⟨hT, fun F hF hFT => ?_⟩⟩
    obtain rfl := h𝓕 F hF S hS (hFT.trans hTS.subset)
    exact hTS.not_subset hFT

/-- **The presentation of complexes by minimal nonsimplices.** The complexes on `ι` correspond to
the families of nonempty finite subsets of `ι` none of which contains another one. A complex
corresponds to the family of its minimal nonsimplices. -/
def complexEquivNonsimplices : PreAbstractSimplicialComplex ι ≃
    {𝓕 : Set (Finset ι) // (∀ F ∈ 𝓕, F.Nonempty) ∧ ∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, F ⊆ F' → F = F'} where
  toFun K := ⟨{S | K.IsMinimalNonFace S}, fun _ hF => (isMinimalNonFace_iff.1 hF).1,
    fun _ hF _ hF' h => IsMinimalNonFace.eq_of_subset hF hF' h⟩
  invFun 𝓕 := avoidingComplex 𝓕.1
  left_inv K := avoidingComplex_isMinimalNonFace K
  right_inv 𝓕 := Subtype.ext (Set.ext fun _ =>
    isMinimalNonFace_avoidingComplex_iff 𝓕.2.1 𝓕.2.2)

theorem mem_complexEquivNonsimplices {K : PreAbstractSimplicialComplex ι} {S : Finset ι} :
    S ∈ (complexEquivNonsimplices K).1 ↔ K.IsMinimalNonFace S := Iff.rfl

/-! ### Flag complexes and order complexes -/

/-- **The minimal nonsimplices of the clique complex** of a graph are the sets `{u, v}` of two
different vertices that are not adjacent. -/
theorem isMinimalNonFace_cliqueComplex_iff [DecidableEq ι] {G : SimpleGraph ι} {S : Finset ι} :
    G.cliqueComplex.IsMinimalNonFace S ↔ ∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ S = {u, v} := by
  constructor
  · intro hS
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1
      (AbstractSimplicialComplex.isFlag_iff_card_eq_two_of_isMinimalNonFace.1
        G.isFlag_cliqueComplex hS)
    refine ⟨u, v, huv, fun h => (AbstractSimplicialComplex.isMinimalNonFace_iff.1 hS).2.1 ?_, rfl⟩
    refine SimpleGraph.mem_cliqueComplex_iff.2 ⟨⟨u, Finset.mem_insert_self _ _⟩, ?_⟩
    rw [Finset.coe_pair, SimpleGraph.isClique_pair]
    exact fun _ => h
  · rintro ⟨u, v, huv, hadj, rfl⟩
    refine AbstractSimplicialComplex.isMinimalNonFace_iff.2
      ⟨⟨u, Finset.mem_insert_self _ _⟩, fun h => ?_, fun T hT hTS => ?_⟩
    · have := (SimpleGraph.mem_cliqueComplex_iff.1 h).2
      rw [Finset.coe_pair, SimpleGraph.isClique_pair] at this
      exact hadj (this huv)
    · have hcard := Finset.card_lt_card hTS
      rw [Finset.card_pair huv] at hcard
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 (by have := hT.card_pos; omega : T.card = 1)
      exact G.cliqueComplex.singleton_mem w

/-- The order complex of a poset is the clique complex of the graph of the comparable pairs. -/
theorem orderComplex_eq_cliqueComplex (P : Type*) [PartialOrder P] :
    orderComplex P = (SimpleGraph.fromRel fun a b : P => a ≤ b).cliqueComplex := by
  refine SetLike.ext fun σ => ?_
  rw [mem_orderComplex_iff, SimpleGraph.mem_cliqueComplex_iff]
  refine and_congr_right fun _ => ?_
  refine ⟨fun h a ha b hb hab => ?_, fun h a ha b hb hab => ?_⟩
  · exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hab, h ha hb hab⟩
  · exact ((SimpleGraph.fromRel_adj _ _ _).1 (h ha hb hab)).2

/-- **The minimal nonsimplices of an order complex** are the pairs of incomparable elements. -/
theorem isMinimalNonFace_orderComplex_iff {P : Type*} [PartialOrder P] [DecidableEq P]
    {S : Finset P} : (orderComplex P).IsMinimalNonFace S ↔
      ∃ a b, ¬ a ≤ b ∧ ¬ b ≤ a ∧ S = {a, b} := by
  rw [orderComplex_eq_cliqueComplex, isMinimalNonFace_cliqueComplex_iff]
  refine exists₂_congr fun a b => ?_
  rw [SimpleGraph.fromRel_adj, ← and_assoc, ← and_assoc]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ⟨fun e => h.1 e.le, fun h' => ?_⟩⟩
  · exact not_or.1 fun h' => h.2 ⟨h.1, h'⟩
  · exact h'.2.elim h.1 h.2

/-! ### Disconnected graphs -/

/-- **The minimal nonsimplices of the complex of disconnected graphs** among the sets of edges are
the edge sets of the spanning trees. The vertex set has at least two elements. -/
theorem isMinimalNonFace_disconnectedGraphComplex_iff {V : Type*} [Nontrivial V]
    {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    (disconnectedGraphComplex V).IsMinimalNonFace S ↔
      (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).IsTree := by
  classical
  have hne : ∀ T : Finset (Sym2 V),
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Preconnected → T.Nonempty := by
    intro T hT
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    obtain ⟨w⟩ := hT a b
    cases w with
    | nil => exact (hab rfl).elim
    | cons h _ => exact ⟨_, Finset.mem_coe.1 ((SimpleGraph.fromEdgeSet_adj _).1 h).1⟩
  have hmem : ∀ T ⊆ S, T ∉ disconnectedGraphComplex V ↔ T = ∅ ∨
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Preconnected := by
    intro T hT
    rw [mem_disconnectedGraphComplex, not_and, not_and, not_not,
      ← Finset.not_nonempty_iff_eq_empty, imp_iff_not_or]
    exact or_congr_right (imp_iff_right fun e he => hS e (hT he))
  rw [isMinimalNonFace_iff, SimpleGraph.isTree_iff_minimal_connected]
  constructor
  · rintro ⟨hS0, hSn, hmin⟩
    have hconn := ((hmem S Finset.Subset.rfl).1 hSn).resolve_left hS0.ne_empty
    refine ⟨⟨hconn⟩, fun G hG hle => ?_⟩
    let T := S.filter (· ∈ G.edgeSet)
    have hTG : SimpleGraph.fromEdgeSet (T : Set (Sym2 V)) = G := by
      ext a b
      rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeSet]
      exact ⟨fun h => h.1.2, fun h =>
        ⟨⟨Finset.mem_coe.1 ((SimpleGraph.fromEdgeSet_adj _).1 (hle h)).1, h⟩, h.ne⟩⟩
    have hTc : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Preconnected := hTG ▸ hG.preconnected
    have hTS : T = S := by
      by_contra hne'
      exact (hmin (hne T hTc) (lt_of_le_of_ne (Finset.filter_subset _ _) hne')).2.2 hTc
    exact (hTS ▸ hTG).le
  · rintro ⟨hconn, hmin⟩
    refine ⟨hne S hconn.preconnected, (hmem S Finset.Subset.rfl).2 (Or.inr hconn.preconnected),
      fun T hT hTS => ?_⟩
    by_contra hT'
    have hc := ((hmem T hTS.subset).1 hT').resolve_left hT.ne_empty
    have hle := hmin ⟨hc⟩ (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.2 hTS.subset))
    refine hTS.not_subset fun e he => ?_
    induction e with | h a b =>
    exact Finset.mem_coe.1 ((SimpleGraph.fromEdgeSet_adj _).1
      (hle ((SimpleGraph.fromEdgeSet_adj _).2 ⟨he, fun h => hS _ he (Sym2.mk_isDiag_iff.2 h)⟩))).1

end TopComb

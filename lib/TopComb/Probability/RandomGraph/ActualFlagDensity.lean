module

public import TopComb.Probability.RandomGraph.ActualCliqueComponents
public import TopComb.Probability.RandomGraph.NewmanDegreeDensity
public import TopComb.Probability.RandomGraph.NewmanFirstMoment
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The graph first moment supplies Newman's exact degree-density hypothesis

Raw induced clique face sets are flag. The actual graph degree sum on an
induced support is twice its edge count. Thus excluding dense edge
families up to a specified support size implies Newman's degree-density
condition on every induced flag complex in that size range.
-/

@[expose] public section
noncomputable section

open Set Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [DecidableEq V]

/-- All clique faces satisfy the flag closure condition. -/
theorem isFlagFaces_allCliqueFaces (G : SimpleGraph V) :
    IsFlagFaces (allCliqueFaces G) := by
  intro s hs x hx y hy hne
  have hsub : ({x,y} : Finset V) ⊆ s := Finset.insert_subset hx (singleton_subset_iff.mpr hy)
  have h := hs {x,y} hsub (by simp [hne])
  exact h (by simp) (by simp) hne

/-- The raw induced clique complex on any support remains flag. -/
theorem isFlagFaces_induced_allCliqueFaces (G : SimpleGraph V) (W : Set V) :
    IsFlagFaces (inducedFaces (allCliqueFaces G) W) := by
  intro s hs
  refine ⟨isFlagFaces_allCliqueFaces G (fun t ht hc => (hs t ht hc).1),?_⟩
  intro v hv
  have h := hs {v} (Finset.singleton_subset_iff.mpr hv) (by simp)
  exact h.2 (by simp)

variable [Fintype V]

/-- The graph retaining exactly those original edges with both endpoints
in a specified finite support, with isolated vertices outside it. -/
def graphOnSupport (G : SimpleGraph V) (W : Finset V) : SimpleGraph V where
  Adj v w := v ∈ W ∧ w ∈ W ∧ G.Adj v w
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.2.2⟩

/-- The neighbors defined directly from a raw induced clique complex are
the neighbors of the actual graph on that support. -/
theorem newmanNeighbors_induced_allCliqueFaces (G : SimpleGraph V)
    (W : Finset V) (v : V) :
    newmanNeighbors (inducedFaces (allCliqueFaces G) (W : Set V)) v =
      (graphOnSupport G W).neighborFinset v := by
  ext w
  rw [mem_newmanNeighbors,mem_neighborFinset]
  change (w ≠ v ∧ G.IsClique (({v,w} : Finset V) : Set V) ∧
    (({v,w} : Finset V) : Set V) ⊆ (W : Set V)) ↔ v ∈ W ∧ w ∈ W ∧ G.Adj v w
  constructor
  · rintro ⟨hne,hc,hs⟩
    exact ⟨hs (by simp),hs (by simp),hc (by simp) (by simp) hne.symm⟩
  · rintro ⟨hv,hw,h⟩
    refine ⟨h.ne.symm,?_,?_⟩
    · rw [Finset.coe_insert,Finset.coe_singleton,SimpleGraph.isClique_pair]
      exact fun _ => h
    · exact Finset.coe_subset.mpr (Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hw))

omit [DecidableEq V] in
/-- The edge-set of the graph on a support is a witness edge family in
the small-support density estimate. -/
theorem graphOnSupport_edges_subset_pairsIn (G : SimpleGraph V) (W : Finset V) :
    (graphOnSupport G W).edgeFinset ⊆ pairsIn W := by
  intro e he
  induction e using Sym2.ind with
  | _ v w =>
    have h : v ∈ W ∧ w ∈ W ∧ G.Adj v w := (mem_edgeSet _).mp (mem_edgeFinset.mp he)
    exact mk_mem_pairsIn.mpr ⟨h.1,h.2.1,h.2.2.ne⟩

omit [DecidableEq V] in
theorem graphOnSupport_edges_present (G : SimpleGraph V) (W : Finset V) :
    ∀ e ∈ (graphOnSupport G W).edgeFinset, e ∈ G.edgeSet := by
  intro e he
  induction e using Sym2.ind with
  | _ v w =>
    have h : v ∈ W ∧ w ∈ W ∧ G.Adj v w := (mem_edgeSet _).mp (mem_edgeFinset.mp he)
    exact (mem_edgeSet G).mpr h.2.2

/-- Exact degree-sum formula for the face-set graph of an induced clique
complex on a finite support. -/
theorem sum_newmanDegree_induced_allCliqueFaces (G : SimpleGraph V) (W : Finset V) :
    (∑ v ∈ W, newmanDegree (inducedFaces (allCliqueFaces G) (W : Set V)) v) =
      2*(graphOnSupport G W).edgeFinset.card := by
  simp only [newmanDegree,newmanNeighbors_induced_allCliqueFaces,card_neighborFinset_eq_degree]
  rw [← sum_degrees_eq_twice_card_edges]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  change (graphOnSupport G W).degree v = 0
  rw [SimpleGraph.degree,Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  rw [mem_neighborFinset] at hw
  exact hv hw.1

omit [DecidableEq V] [Fintype V] in
/-- Inducing a second time on a smaller support is the same as inducing
directly on that smaller support. -/
theorem inducedFaces_inducedFaces_of_subset (K : Set (Finset V)) {W U : Set V}
    (hUW : U ⊆ W) : inducedFaces (inducedFaces K W) U = inducedFaces K U := by
  ext s
  simp only [mem_inducedFaces]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hUW⟩,h.2⟩⟩

/-- The absence of rationally dense supports supplies Newman's precise
integer degree-density hypothesis for every smaller induced complex. -/
theorem newmanDegreeDensity_of_no_dense_support {d B : ℕ} (G : SimpleGraph V)
    (h : ¬ ∃ v m, 1 ≤ v ∧ v ≤ B ∧
      ((4*d+4)*d+1)*v ≤ (4*d+4)*m ∧ HasDense G v m)
    (W : Finset V) (hW : W.card ≤ B) :
    NewmanDegreeDensity d (inducedFaces (allCliqueFaces G) (W : Set V)) := by
  intro U hUne hUV
  have hUW : U ⊆ W := by
    intro u hu
    have hh := (mem_newmanVertices.mp (hUV hu)).2
    exact hh (by simp)
  rw [inducedFaces_inducedFaces_of_subset _ (Finset.coe_subset.mpr hUW),
    sum_newmanDegree_induced_allCliqueFaces]
  by_contra! hbad
  apply h
  refine ⟨U.card,(graphOnSupport G U).edgeFinset.card,Finset.card_pos.mpr hUne,
    (Finset.card_le_card hUW).trans hW,?_,?_⟩
  · nlinarith
  · exact ⟨U,rfl,(graphOnSupport G U).edgeFinset,graphOnSupport_edges_subset_pairsIn G U,
      rfl,graphOnSupport_edges_present G U⟩

/-- The checked small-support first-moment theorem gives Newman's
deterministic degree-density assumption with high probability. -/
theorem whp_newmanDegreeDensity_critical {a : ℝ} {d : ℕ} {B : ℕ → ℕ}
    (ha : 0 ≤ a) (hd : 0 < d) (hB : Subpower B) :
    WHP (criticalEdgeProb a d) (fun n G => ∀ W : Finset (Fin n), W.card ≤ B n →
      NewmanDegreeDensity d (inducedFaces (allCliqueFaces G) (W : Set (Fin n)))) := by
  apply (whp_no_dense_support_rational_critical (l := 4*d+4) ha hd (by omega) hB).mono
  intro n G h W hW
  exact newmanDegreeDensity_of_no_dense_support G h W hW

end TopComb.RandomGraph

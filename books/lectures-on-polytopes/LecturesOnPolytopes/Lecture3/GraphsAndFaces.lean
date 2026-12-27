module

public import LecturesOnPolytopes.Lecture3.BlindMani
public import TopComb.Polytopes.CompleteGraphs
public import TopComb.Polytopes.SimpleFaceCriterion

/-!
# Lecture 3: the faces of a simple polytope in its graph, and polytopes with the same graph

G. M. Ziegler, *Lectures on Polytopes*, Section 3.4, pp. 94–95.

Orientations of graphs are relations as in `LecturesOnPolytopes.IsAcyclicOrientation`: `O u v` means
that an edge is directed from `u` to `v`. An acyclic orientation of the graph of a polytope is good
if the graph of every nonempty face has exactly one sink.
-/

@[expose] public section

open Set Convex TopComb.Polytope TopComb.PolytopeTverberg TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

/-- **Good acyclic orientations** (Section 3.4, p. 93): the graph of every nonempty face of `P` has
exactly one sink. -/
structure IsGoodOrientation (P : Set E) (O : P.extremePoints ℝ → P.extremePoints ℝ → Prop) :
    Prop extends IsAcyclicOrientation (graph P) O where
  /-- Every nonempty face has exactly one sink. -/
  existsUnique_sink : ∀ F, IsFace P F → F.Nonempty →
    ∃! v : P.extremePoints ℝ, (v : E) ∈ F ∧ ∀ w : P.extremePoints ℝ, (w : E) ∈ F → ¬O v w

variable [FiniteDimensional ℝ E]

/-- **The faces of a simple polytope in its graph** (proof of Theorem 3.12, p. 94). Let `P` be a
simple polytope and `S` a nonempty set of vertices. The subgraph that is induced on `S` is the graph
of a face of dimension `k` if and only if it is connected and `k`-regular, and `S` is an initial set
for some good acyclic orientation: no directed edge leads into `S`. -/
theorem page_94_faces (hP : IsPolytope P) (hPs : IsSimple P) {S : Set (P.extremePoints ℝ)}
    (hS : S.Nonempty) (k : ℕ) :
    (∃ F, IsFace P F ∧ affineDim F = k ∧ S = {v : P.extremePoints ℝ | (v : E) ∈ F}) ↔
      ((graph P).induce S).Connected ∧ (∀ v ∈ S, {w ∈ S | (graph P).Adj v w}.ncard = k) ∧
        ∃ O, IsGoodOrientation P O ∧ ∀ u v, O u v → v ∈ S → u ∈ S := by
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have hne : ∀ F ∈ faceSystem P, F.Nonempty := fun F hF =>
    ((isSimpleFaceSystem hP hPs).exists_good F hF).1
  have hdeg : ∀ v, {w ∈ S | (graph P).Adj v w} = (graph P).neighborSet v ∩ S := fun v =>
    ext fun w => and_comm
  simp only [hdeg]
  refine (exists_isFace_iff_of_isSimple hP hPs hS k).trans
    (and_congr ?_ (and_congr_right fun _ => ?_))
  · have := hS.to_subtype
    exact ⟨fun h => ⟨h⟩, fun h => h.preconnected⟩
  constructor
  · rintro ⟨l, hl, hg, hini⟩
    refine ⟨fun u v => (graph P).Adj u v ∧ l u < l v,
      ⟨⟨fun u v => ⟨fun h => ?_, ?_⟩, fun v hv => ?_⟩,
      fun F hF hFne => ?_⟩, ?_⟩
    · exact (lt_or_gt_of_ne fun h' => h.ne (hl h')).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h.symm, h'⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1.symm
    · have h : ∀ {a b}, Relation.TransGen (fun u v => (graph P).Adj u v ∧ l u < l v) a b →
          l a < l b := by
        intro a b h
        induction h with
        | single h => exact h.2
        | tail _ h ih => exact ih.trans h.2
      exact (h hv).false
    · have h := (isGood_iff_existsUnique_sink hl hne).1 hg _ ⟨F, hF, hFne, rfl⟩
      simpa only [mem_preimage, not_and] using h
    · rintro u v ⟨h, huv⟩ hv
      by_contra hu
      exact (hini v hv u hu h.symm).not_gt huv
  · rintro ⟨O, hO, hini⟩
    obtain ⟨l, hl, hOl⟩ := hO.toIsAcyclicOrientation.exists_labeling
    have hOiff : ∀ u v, O u v ↔ (graph P).Adj u v ∧ l u < l v := fun u v =>
      ⟨fun h => ⟨(hO.adj_iff u v).2 (Or.inl h), hOl u v h⟩, fun ⟨h, h'⟩ =>
        ((hO.adj_iff u v).1 h).resolve_right fun h'' => (h'.trans (hOl v u h'')).false⟩
    refine ⟨l, hl, (isGood_iff_existsUnique_sink hl hne).2 ?_, fun v hv w hw h => ?_⟩
    · rintro _ ⟨F, hF, hFne, rfl⟩
      have h := hO.existsUnique_sink F hF hFne
      simp only [hOiff, not_and] at h
      exact h
    · rcases (hO.adj_iff v w).1 h with h | h
      · exact hOl v w h
      · exact (hw (hini w v h hv)).elim

omit [FiniteDimensional ℝ E] in
/-- **The graph of a `2`-neighborly polytope is complete** (Remark 3.13(2), p. 95). -/
theorem remark_3_13_neighborly (hP : IsNeighborly P 2) (u v : P.extremePoints ℝ) :
    (graph P).Adj u v ↔ u ≠ v := by
  rw [graph_eq_top_of_isNeighborly hP, SimpleGraph.top_adj]

/-- **Polytopes with the same graph** (Remark 3.13(2), p. 95): for `4 ≤ d < n - 1 = N` the graph of
the cyclic polytope `C_d(n)` is isomorphic to the graph of the simplex with `n` vertices, but the
face lattices are not isomorphic. -/
theorem remark_3_13_cyclic {N d : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (hd : 4 ≤ d)
    (hN : d < N) (hP : IsSimplex P) (hdim : affineDim P = N) :
    Nonempty (graph (cyclicPolytope d t) ≃g graph P) ∧
      IsEmpty (FaceLattice (cyclicPolytope d t) ≃o FaceLattice P) :=
  nonempty_graphIso_cyclicPolytope_isSimplex ht hd hN hP hdim

/-- **`C_4(6)` and the `5`-simplex**, the smallest instance of `remark_3_13_cyclic` (Remark 3.13(2),
p. 95, refers to neighborly polytopes in general): their graphs are isomorphic, but their face
lattices are not. So a polytope that is not simple need not be determined by its graph. -/
theorem remark_3_13_two {t : Fin 6 → ℝ} (ht : StrictMono t) (hP : IsSimplex P)
    (hdim : affineDim P = 5) :
    Nonempty (graph (cyclicPolytope 4 t) ≃g graph P) ∧
      IsEmpty (FaceLattice (cyclicPolytope 4 t) ≃o FaceLattice P) :=
  remark_3_13_cyclic (N := 5) ht le_rfl (by norm_num) hP hdim

end LecturesOnPolytopes

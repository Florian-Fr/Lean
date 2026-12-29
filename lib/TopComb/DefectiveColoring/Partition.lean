module

public import TopComb.DefectiveColoring.CompleteMinors
public import Mathlib.Tactic.Linarith

/-! # Partitions of graphs without a complete minor into sets of bounded degree

If the complete graph `K_{t+1}` is not a minor of a finite simple graph, then the vertices can be
partitioned into `t` sets such that every vertex has at most `4^t` neighbours in its own set
(`exists_coloring_ncard_le`). Thus the maximum degree of the graphs induced on the `t` sets is
bounded by a function of `t`. The partition is given by a map from the vertices to `Fin t`, and some
of the sets may be empty.

* `exists_coloring_ncard_lt`: the version with a bound in terms of a number `r` such that the graphs
  without the minor `K_{t+1}` have at most `r` times as many edges as vertices.
* `exists_ncard_neighborSet_lt`: such a graph has a vertex with fewer than `t` neighbours or an edge
  both ends of which have small degree.

## References

* K. Edwards, D. Y. Kang, J. Kim, S. Oum, P. Seymour, *A relative of Hadwiger's conjecture*,
  SIAM J. Discrete Math. 29 (2015), 2385–2388, arXiv:1407.5236.
-/

@[expose] public section

open Set

universe u

namespace TopComb

namespace DefectiveColoring

variable {V : Type u} {G : SimpleGraph V} {t : ℕ}

/-- **Vertices of small degree.** Let `r > t / 2` be a bound for the ratio of the numbers of edges
and vertices in graphs without the minor `K_{t+1}`, and let `s > r (2 r - t + 2)`. If `K_{t+1}` is
not a minor of the finite nonempty graph `G`, then some vertex of `G` has fewer than `t` neighbours,
or there are two adjacent vertices with fewer than `s` neighbours each. Theorem 2.3 of
arXiv:1407.5236 (K. Edwards, D. Y. Kang, J. Kim, S. Oum, P. Seymour). -/
theorem exists_ncard_neighborSet_lt [Finite V] [Nonempty V] {r : ℝ} {s : ℕ}
    (hr : HasEdgeBound.{u} t r) (hrt : (t : ℝ) / 2 < r) (hs : r * (2 * r - t + 2) < s)
    (hG : ¬ IsMinorOf (⊤ : SimpleGraph (Fin (t + 1))) G) :
    (∃ v, (G.neighborSet v).ncard < t) ∨
      ∃ u v, G.Adj u v ∧ (G.neighborSet u).ncard < s ∧ (G.neighborSet v).ncard < s := by
  classical
  have := Fintype.ofFinite V
  by_contra! hcon
  obtain ⟨h1, h2⟩ := hcon
  let A : Finset V := {v | (G.neighborSet v).ncard < s}
  have hA : G.IsIndepSet (A : Set V) := fun u hu v hv _ huv =>
    absurd (h2 u v huv (by simpa [A] using hu)) (not_le.mpr (by simpa [A] using hv))
  have h3 := ncard_edgeSet_induce_compl_add_ncard_le hr hG hA fun v _ => h1 v
  rw [← Finset.coe_compl, ncard_coe_finset, ncard_coe_finset] at h3
  have h4 := hr V G hG
  rw [Nat.card_eq_fintype_card, ← Finset.card_add_card_compl A] at h4
  push_cast at h4
  -- the sum of the degrees
  have h5 : t * A.card + s * Aᶜ.card ≤ 2 * G.edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges,
      ← Finset.sum_add_sum_compl A, mul_comm (t : ℕ), mul_comm s, ← smul_eq_mul, ← smul_eq_mul]
    refine Nat.add_le_add (Finset.card_nsmul_le_sum _ _ _ fun v _ => ?_)
      (Finset.card_nsmul_le_sum _ _ _ fun v hv => ?_)
    · exact (h1 v).trans_eq (G.ncard_neighborSet v)
    · rw [← G.ncard_neighborSet v]
      simpa [A] using hv
  have h5' : (t * A.card + s * Aᶜ.card : ℝ) ≤ 2 * G.edgeSet.ncard := by exact_mod_cast h5
  have h6 : (A.card : ℝ) ≤ r * Aᶜ.card := by
    have : (0 : ℝ) ≤ (G.induce ((Aᶜ : Finset V) : Set V)).edgeSet.ncard := Nat.cast_nonneg _
    linarith
  have h7 : (0 : ℝ) < Aᶜ.card := by
    by_contra! h
    have h8 : (Aᶜ.card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [h8, mul_zero] at h6
    have h9 := Finset.card_add_card_compl A
    have h10 : 0 < Fintype.card V := Fintype.card_pos
    have h11 : A.card = 0 := by exact_mod_cast le_antisymm h6 (Nat.cast_nonneg _)
    have h12 : Aᶜ.card = 0 := by exact_mod_cast h8
    lia
  have h8 : (2 * r - t) * A.card ≤ (2 * r - t) * (r * Aᶜ.card) :=
    mul_le_mul_of_nonneg_left h6 (by linarith)
  have h9 := mul_lt_mul_of_pos_right hs h7
  nlinarith

/-- **Defective colourings with a given edge bound.** Let `r > t / 2` be a bound for the ratio of
the numbers of edges and vertices in graphs without the minor `K_{t+1}`, and let
`s > r (2 r - t + 2)`. If `K_{t+1}` is not a minor of the finite simple graph `G`, then the vertices
can be partitioned into `t` sets such that every vertex has fewer than `s` neighbours in its own
set. Theorem 2.4 of arXiv:1407.5236 (K. Edwards, D. Y. Kang, J. Kim, S. Oum, P. Seymour). -/
theorem exists_coloring_ncard_lt {r : ℝ} {s : ℕ} (hr : HasEdgeBound.{u} t r)
    (hrt : (t : ℝ) / 2 < r) (hs : r * (2 * r - t + 2) < s) : ∀ {V : Type u} [Finite V]
    (G : SimpleGraph V), ¬ IsMinorOf (⊤ : SimpleGraph (Fin (t + 1))) G →
      ∃ c : V → Fin t, ∀ v, {w | G.Adj v w ∧ c w = c v}.ncard < s := by
  classical
  have hs0 : 0 < s := by
    have h1 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h2 : 0 < r * (2 * r - t + 2) := mul_pos (by linarith) (by linarith)
    exact_mod_cast h2.trans hs
  intro V _ G hG
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | _ n ihn =>
  induction hm : G.edgeSet.ncard using Nat.strong_induction_on generalizing G with
  | _ m ihm =>
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun v => hV.elim v, fun v => hV.elim v⟩
  rcases exists_ncard_neighborSet_lt hr hrt hs hG with ⟨v, hv⟩ | ⟨u, v, huv, hu, hv⟩
  · -- a vertex with fewer than `t` neighbours is deleted
    have h1 : Nat.card {x // x ≠ v} < n := hn ▸ Finite.card_subtype_lt (x := v) (by simp)
    obtain ⟨c, hc⟩ := ihn _ h1 (G.induce {x | x ≠ v})
      (fun h => hG (h.trans (isMinorOf_induce _))) rfl
    let c' : V → Option (Fin t) := fun x => if h : x ≠ v then some (c ⟨x, h⟩) else none
    obtain ⟨i, hi⟩ : ∃ i : Fin t, some i ∉ c' '' G.neighborSet v := by
      by_contra! h
      have h2 : (some '' (univ : Set (Fin t))).ncard ≤ (c' '' G.neighborSet v).ncard :=
        ncard_le_ncard (by rintro _ ⟨i, -, rfl⟩; exact h i) (toFinite _)
      rw [ncard_image_of_injective _ (Option.some_injective _), ncard_univ, Nat.card_fin] at h2
      exact absurd (h2.trans (ncard_image_le (toFinite _))) (not_le.mpr hv)
    let d : V → Fin t := fun x => if h : x ≠ v then c ⟨x, h⟩ else i
    have hdv : d v = i := by simp [d]
    have hd {x : V} (h : x ≠ v) : d x = c ⟨x, h⟩ := by simp [d, h]
    have hvd {x : V} (hx : G.Adj v x) : d x ≠ i := fun h =>
      hi ⟨x, hx, by simp only [c', dite_eq_left hx.ne', ← hd hx.ne', h]⟩
    refine ⟨d, fun x => ?_⟩
    by_cases hx : x = v
    · subst hx
      have h2 : {w | G.Adj x w ∧ d w = d x} = ∅ := by
        ext w
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun h3 h4 => hvd h3 (h4.trans hdv)
      rw [h2, ncard_empty]
      exact hs0
    · refine lt_of_le_of_lt ?_ (hc ⟨x, hx⟩)
      refine (ncard_le_ncard (t := Subtype.val '' {w : {x | x ≠ v} |
        (G.induce {x | x ≠ v}).Adj ⟨x, hx⟩ w ∧ c w = c ⟨x, hx⟩}) (fun w hw => ?_)
        (toFinite _)).trans (ncard_image_le (toFinite _))
      obtain ⟨h2, h3⟩ : G.Adj x w ∧ d w = d x := hw
      have hwv : w ≠ v := by
        rintro rfl
        exact hvd h2.symm (h3.symm.trans hdv)
      exact ⟨⟨w, hwv⟩, ⟨h2, by rw [← hd hwv, h3, hd hx]⟩, rfl⟩
  · -- an edge between vertices with fewer than `s` neighbours is deleted
    have hle := G.deleteEdges_le {s(u, v)}
    have h1 : (G.deleteEdges {s(u, v)}).edgeSet.ncard < m := by
      rw [← hm, SimpleGraph.edgeSet_deleteEdges]
      exact ncard_lt_ncard (sdiff_singleton_ssubset.mpr huv) (toFinite _)
    obtain ⟨c, hc⟩ := ihm _ h1 (G.deleteEdges {s(u, v)})
      (fun h => hG (h.trans (isMinorOf_of_le hle))) rfl
    refine ⟨c, fun x => ?_⟩
    have hdeg : {w | G.Adj x w ∧ c w = c x}.ncard ≤ (G.neighborSet x).ncard :=
      ncard_le_ncard (fun w hw => hw.1) (toFinite _)
    by_cases hx : x = u ∨ x = v
    · rcases hx with rfl | rfl
      · exact hdeg.trans_lt hu
      · exact hdeg.trans_lt hv
    · have hsub : {w | G.Adj x w ∧ c w = c x} ⊆
          {w | (G.deleteEdges {s(u, v)}).Adj x w ∧ c w = c x} := by
        rintro w ⟨h2, h3⟩
        refine ⟨?_, h3⟩
        rw [SimpleGraph.deleteEdges_adj, mem_singleton_iff, Sym2.eq_iff]
        exact ⟨h2, by tauto⟩
      exact (ncard_le_ncard hsub (toFinite _)).trans_lt (hc x)

/-- **A relative of Hadwiger's conjecture.** If the complete graph `K_{t+1}` is not a minor of the
finite simple graph `G`, then the vertices of `G` can be partitioned into `t` sets, given by a map
`c` to `Fin t`, such that every vertex has at most `4^t` neighbours in its own set. So the graphs
induced on these sets have maximum degree at most `4^t`. Theorem 1.2 of arXiv:1407.5236 (K. Edwards,
D. Y. Kang, J. Kim, S. Oum, P. Seymour), with an explicit bound. -/
theorem exists_coloring_ncard_le [Finite V]
    (hG : ¬ IsMinorOf (⊤ : SimpleGraph (Fin (t + 1))) G) :
    ∃ c : V → Fin t, ∀ v, {w | G.Adj v w ∧ c w = c v}.ncard ≤ 4 ^ t := by
  have h1 : (t : ℝ) < 2 ^ t := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (4 : ℝ) ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  obtain ⟨c, hc⟩ := exists_coloring_ncard_lt (s := 4 ^ t + 1) (hasEdgeBound_two_pow t)
    (by linarith) (by
      push_cast
      rw [h2]
      rcases Nat.eq_zero_or_pos t with rfl | h3
      · norm_num
      · have h4 : (1 : ℝ) ≤ t := by exact_mod_cast h3
        nlinarith) G hG
  exact ⟨c, fun v => Nat.lt_succ_iff.mp (hc v)⟩

end DefectiveColoring

end TopComb

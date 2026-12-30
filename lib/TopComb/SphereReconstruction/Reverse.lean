module

public import TopComb.SphereReconstruction.Pruning
public import TopComb.SphereReconstruction.Obstruction

/-!
# Reversing the shelling of the nine-vertex sphere

The original order is not `Prunable`. The reverse order admits a certificate that uses only
the graph, and so the graph determines this sphere, as in Theorem 1.2 of arXiv:2401.04220.
-/

@[expose] public section

namespace TopComb.SphereReconstruction.Example

/-- Reversal of the order on the tetrahedra. -/
def reverseRank (i : Fin 24) : ℕ := 23 - i.val

/-- A candidate table of restriction stars in the reversed order. -/
def table : Fin 24 → Finset (Fin 24)
  | 0 => {0}
  | 1 => {0, 1}
  | 2 => {0, 2}
  | 3 => {1, 3}
  | 4 => {3, 4}
  | 5 => {3, 4, 5}
  | 6 => {2, 6}
  | 7 => {0, 1, 3, 7}
  | 8 => {0, 7, 8}
  | 9 => {0, 2, 6, 8, 9}
  | 10 => {8, 9, 10}
  | 11 => {0, 2, 7, 11}
  | 12 => {3, 5, 7, 11, 12}
  | 13 => {2, 11, 12, 13}
  | 14 => {2, 6, 13, 14}
  | 15 => {0, 2, 6, 7, 8, 9, 11, 15}
  | 16 => {0, 1, 8, 10, 16}
  | 17 => {1, 16, 17}
  | 18 => {9, 10, 15, 18}
  | 19 => {0, 1, 2, 6, 8, 9, 10, 13, 14, 16, 17, 19}
  | 20 => {3, 4, 5, 7, 8, 9, 10, 11, 12, 15, 18, 20}
  | 21 => {2, 6, 11, 12, 13, 14, 15, 18, 20, 21}
  | 22 => {0, 1, 2, 3, 5, 7, 11, 12, 13, 17, 19, 22}
  | _ => Finset.univ

theorem reverse_shells : Shells graph (stars facet) reverseRank := by
  have ht : ∀ v w : Fin 24, v < w → ∃ u : Fin 24,
      Adj v u ∧ v < u ∧ facet v ∩ facet w ⊆ facet u := by decide +kernel
  refine ⟨fun v w hv => Fin.ext (by unfold reverseRank at hv; omega), ?_⟩
  rintro _ ⟨-, σ, rfl⟩ v hv w hw hwv
  unfold reverseRank at hwv
  obtain ⟨u, h, hu, hsub⟩ := ht v w (by omega)
  exact ⟨u, mem_star.mpr ((Finset.subset_inter (mem_star.mp hv) (mem_star.mp hw)).trans hsub),
    h, by unfold reverseRank; omega⟩

/-- Each entry outside the proposed row gives the round of removal and the
index of a later row witnessing the removal. Round zero marks unused entries. -/
def schedule : Fin 24 → Fin 24 → ℕ × Fin 24
  | 2, 1 => (1, 1)
  | 3, 0 => (2, 1)
  | 3, 2 => (1, 2)
  | 4, 0 => (2, 1)
  | 4, 1 => (3, 3)
  | 4, 2 => (1, 2)
  | 5, 0 => (2, 1)
  | 5, 1 => (3, 3)
  | 5, 2 => (1, 2)
  | 6, 0 => (4, 2)
  | 6, 1 => (3, 1)
  | 6, 3 => (2, 3)
  | 6, 4 => (1, 5)
  | 6, 5 => (1, 5)
  | 7, 2 => (2, 2)
  | 7, 4 => (1, 5)
  | 7, 5 => (1, 5)
  | 7, 6 => (1, 6)
  | 8, 1 => (1, 7)
  | 8, 2 => (2, 2)
  | 8, 3 => (2, 7)
  | 8, 4 => (1, 5)
  | 8, 5 => (1, 5)
  | 8, 6 => (1, 6)
  | 9, 1 => (1, 7)
  | 9, 3 => (2, 7)
  | 9, 4 => (1, 5)
  | 9, 5 => (1, 5)
  | 9, 7 => (3, 8)
  | 10, 0 => (2, 8)
  | 10, 1 => (1, 7)
  | 10, 2 => (1, 9)
  | 10, 3 => (2, 7)
  | 10, 4 => (1, 5)
  | 10, 5 => (1, 5)
  | 10, 6 => (1, 9)
  | 10, 7 => (3, 8)
  | 11, 1 => (1, 7)
  | 11, 3 => (2, 7)
  | 11, 4 => (1, 5)
  | 11, 5 => (1, 5)
  | 11, 6 => (1, 9)
  | 11, 8 => (3, 8)
  | 11, 9 => (2, 9)
  | 11, 10 => (1, 10)
  | 12, 0 => (3, 8)
  | 12, 1 => (1, 7)
  | 12, 2 => (2, 11)
  | 12, 4 => (1, 5)
  | 12, 6 => (1, 9)
  | 12, 8 => (3, 8)
  | 12, 9 => (2, 9)
  | 12, 10 => (1, 10)
  | 13, 0 => (4, 11)
  | 13, 1 => (1, 7)
  | 13, 3 => (2, 12)
  | 13, 4 => (1, 5)
  | 13, 5 => (2, 12)
  | 13, 6 => (1, 9)
  | 13, 7 => (4, 11)
  | 13, 8 => (3, 8)
  | 13, 9 => (2, 9)
  | 13, 10 => (1, 10)
  | 14, 0 => (4, 11)
  | 14, 1 => (1, 7)
  | 14, 3 => (2, 12)
  | 14, 4 => (1, 5)
  | 14, 5 => (2, 12)
  | 14, 7 => (4, 11)
  | 14, 8 => (3, 8)
  | 14, 9 => (2, 9)
  | 14, 10 => (1, 10)
  | 14, 11 => (4, 11)
  | 14, 12 => (3, 13)
  | 15, 1 => (1, 7)
  | 15, 3 => (2, 12)
  | 15, 4 => (1, 5)
  | 15, 5 => (2, 12)
  | 15, 10 => (1, 10)
  | 15, 12 => (3, 12)
  | 15, 13 => (2, 13)
  | 15, 14 => (1, 14)
  | 16, 2 => (3, 11)
  | 16, 3 => (3, 7)
  | 16, 4 => (1, 5)
  | 16, 5 => (2, 12)
  | 16, 6 => (2, 9)
  | 16, 7 => (4, 15)
  | 16, 9 => (3, 10)
  | 16, 11 => (4, 11)
  | 16, 12 => (3, 12)
  | 16, 13 => (2, 13)
  | 16, 14 => (1, 14)
  | 16, 15 => (1, 15)
  | 17, 0 => (5, 16)
  | 17, 2 => (3, 11)
  | 17, 3 => (3, 7)
  | 17, 4 => (1, 5)
  | 17, 5 => (2, 12)
  | 17, 6 => (2, 9)
  | 17, 7 => (4, 15)
  | 17, 8 => (5, 8)
  | 17, 9 => (3, 10)
  | 17, 10 => (4, 16)
  | 17, 11 => (4, 11)
  | 17, 12 => (3, 12)
  | 17, 13 => (2, 13)
  | 17, 14 => (1, 14)
  | 17, 15 => (1, 15)
  | 18, 0 => (4, 8)
  | 18, 1 => (3, 7)
  | 18, 2 => (3, 11)
  | 18, 3 => (3, 7)
  | 18, 4 => (1, 5)
  | 18, 5 => (2, 12)
  | 18, 6 => (2, 15)
  | 18, 7 => (4, 15)
  | 18, 8 => (5, 10)
  | 18, 11 => (4, 15)
  | 18, 12 => (3, 12)
  | 18, 13 => (2, 13)
  | 18, 14 => (1, 14)
  | 18, 16 => (2, 16)
  | 18, 17 => (1, 17)
  | 19, 3 => (3, 7)
  | 19, 4 => (1, 5)
  | 19, 5 => (2, 12)
  | 19, 7 => (4, 15)
  | 19, 11 => (4, 11)
  | 19, 12 => (3, 13)
  | 19, 15 => (2, 15)
  | 19, 18 => (1, 18)
  | 20, 0 => (3, 15)
  | 20, 1 => (2, 7)
  | 20, 2 => (3, 11)
  | 20, 6 => (2, 15)
  | 20, 13 => (2, 13)
  | 20, 14 => (1, 19)
  | 20, 16 => (1, 19)
  | 20, 17 => (1, 19)
  | 20, 19 => (1, 19)
  | 21, 0 => (3, 15)
  | 21, 1 => (2, 7)
  | 21, 3 => (2, 7)
  | 21, 4 => (1, 20)
  | 21, 5 => (1, 20)
  | 21, 7 => (3, 15)
  | 21, 8 => (3, 15)
  | 21, 9 => (3, 15)
  | 21, 10 => (2, 20)
  | 21, 16 => (1, 19)
  | 21, 17 => (1, 19)
  | 21, 19 => (1, 19)
  | 22, 4 => (1, 20)
  | 22, 6 => (3, 15)
  | 22, 8 => (3, 15)
  | 22, 9 => (3, 15)
  | 22, 10 => (2, 20)
  | 22, 14 => (2, 19)
  | 22, 15 => (3, 15)
  | 22, 16 => (1, 19)
  | 22, 18 => (2, 20)
  | 22, 20 => (2, 20)
  | 22, 21 => (1, 21)
  | _, _ => (0, 0)

theorem schedule_correct (t v : Fin 24) (ht : reverseRank t ≤ reverseRank v)
    (hv : v ∉ table t) :
    let d := schedule t v
    0 < d.1 ∧ d.1 ≤ 5 ∧ reverseRank t < reverseRank d.2 ∧ v ∈ table d.2 ∧
      ∀ w : Fin 24, graph.Adj v w → reverseRank t ≤ reverseRank w → w ∉ table d.2 →
        w ∉ table t ∧ (schedule t w).1 < d.1 := by
  revert hv ht v t
  decide +kernel

private theorem witness_mem {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : V → ℕ} {F : V → Finset V} {t v : V} {n : ℕ}
    (hv : v ∈ strip G r F t (n + 1)) (j : V) (hj : r t < r j) (hmem : v ∈ F j) :
    ∃ w ∈ strip G r F t n, G.Adj v w ∧ w ∉ F j := by
  rw [strip] at hv
  exact (Finset.mem_filter.mp hv).2 j hj hmem

theorem survivors (t : Fin 24) (n : ℕ) (v : Fin 24)
    (hv : v ∈ strip graph reverseRank table t n) (hn : v ∉ table t) :
    n < (schedule t v).1 := by
  induction n generalizing v with
  | zero => exact (schedule_correct t v (strip_tail hv) hn).1
  | succ n ih =>
    obtain ⟨-, -, hlt, hmem, hstep⟩ := schedule_correct t v (strip_tail hv) hn
    obtain ⟨w, hw, hadj, hw'⟩ := witness_mem hv (schedule t v).2 hlt hmem
    obtain ⟨hw₀, hw₁⟩ := hstep w hadj (strip_tail hw) hw'
    exact Nat.lt_of_le_of_lt (ih w hw hw₀) hw₁

theorem verified_table : Verified graph reverseRank table := by
  intro t
  constructor
  · intro v hv
    by_contra hn
    have hl := survivors t _ v hv hn
    have hu := (schedule_correct t v (strip_tail hv) hn).2.1
    rw [Fintype.card_fin] at hl
    omega
  · revert t
    decide +kernel

end TopComb.SphereReconstruction.Example

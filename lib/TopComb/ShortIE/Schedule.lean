module

public import TopComb.ShortIE.Rate

/-! # Scheduling the stages of the inclusion-exclusion algorithm

The cost in degree of a list of blocks is the sum of their maximum
intersections with the surviving regions, plus the maximum remaining
size. For Theorem 1.1 of arXiv:1207.2591, each step reduces this last
size by a factor of at least `e` until the remaining sets are small.
-/

@[expose] public section
namespace TopComb.ShortIE

open Finset Real

variable {n m b : ℕ} {V : Diagram n}

/-- Regions not hit by a block. -/
def rest (V : Diagram n) (H : Finset (Fin n)) : Diagram n :=
  V.filter fun A => Disjoint A H

/-- Maximum number of indices contributed by one block. -/
def charge (V : Diagram n) (H : Finset (Fin n)) :=
  V.sup fun A => #(A ∩ H)

/-- Degree bound for a list of blocks. -/
def score : Diagram n → List (Finset (Fin n)) → ℕ
  | W, [] => W.sup card
  | W, H :: L => charge W H + score (rest W H) L

/-- Generate blocks with parameter `b`, using at most the supplied number of stages. -/
def run (m b : ℕ) : ℕ → Diagram n → List (Finset (Fin n))
  | 0, _ => []
  | j+1, W =>
    if W.sup card ≤ b then [] else
      let H := block W m b (rate b (W.sup card))
      H :: run m b j (rest W H)

theorem run_length (V : Diagram n) (m b j : ℕ) : (run m b j V).length ≤ j := by
  induction j generalizing V with
  | zero => simp [run]
  | succ j ih =>
    rw [run]
    split
    · simp
    simpa using ih (rest V (block V m b (rate b (V.sup card))))

private theorem decreases (hm : 2 ≤ m)
    (hn : ∀ A ∈ V, A.Nonempty) (hk : width m < V.sup card) :
    exp 1 * (((rest V (block V m (width m) (rate (width m) (V.sup card)))).sup card : ℕ) : ℝ)
      ≤ ((V.sup card : ℕ) : ℝ) := by
  let H := block V m (width m) (rate (width m) (V.sup card))
  change exp 1 * (((rest V H).sup card : ℕ) : ℝ) ≤ _
  rcases (rest V H).eq_empty_or_nonempty with h|h
  · rw [h]; simp
  obtain ⟨A,ha,he⟩ := sup_mem_of_nonempty (f := card) h
  rw [← he]
  obtain ⟨ha,hd⟩ := mem_filter.mp ha
  exact le_of_not_gt fun h => block_hits _ _ _ ha (hn A ha) (hit_bound hm hk A h.le) hd

theorem score_run (hm : 2 ≤ m) (hv : #V ≤ m)
    (hn : ∀ A ∈ V, A.Nonempty) {r j : ℕ} (hj : r ≤ j)
    (hk : ((V.sup card : ℕ) : ℝ) ≤ width m * exp r) :
    score V (run m (width m) j V) ≤ width m * (r+1) := by
  induction r generalizing j V with
  | zero =>
    have hs : V.sup card ≤ width m := by simpa using hk
    cases j <;> simp [run,hs,score]
  | succ r ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [run]
    split
    next h =>
      rw [score]
      exact h.trans (Nat.le_mul_of_pos_right _ (by omega))
    next h =>
      let H := block V m (width m) (rate (width m) (V.sup card))
      have h' := lt_of_not_ge h
      obtain ⟨hp,hp'⟩ := rate_bounds h'
      have he : charge V H ≤ width m := by
        apply Finset.sup_le
        intro A ha
        exact block_le (by omega) hv hp hp' (start_bound hm h') (fun _ h => le_sup h) ha
      have hr : (((rest V H).sup card : ℕ) : ℝ) ≤ (width m : ℝ) * exp r := by
        have hs := (decreases hm hn h').trans hk
        rw [Nat.cast_succ,exp_add] at hs
        apply le_of_mul_le_mul_left _ (exp_pos 1)
        refine hs.trans_eq ?_
        ring
      have hx := ih ((card_filter_le _ _).trans hv)
        (fun A ha => hn A (mem_filter.mp ha).1) (show r ≤ j by omega) hr
      change charge V H + score (rest V H) (run m _ j (rest V H)) ≤ _
      rw [Nat.mul_succ _ (r+1),add_comm]
      exact Nat.add_le_add hx he

end TopComb.ShortIE

module

public import TopComb.ShortIE.Schedule
public import Mathlib.Data.Finset.Powerset

/-! # Selecting a schedule by degree

For Theorem 1.1 of arXiv:1207.2591 it suffices to compare the scores
for the integer parameters from one through `n`. The logarithms in
the bound are used only in the proof of the guarantee.
-/

@[expose] public section
namespace TopComb.ShortIE

open Finset Real

variable {n m : ℕ} (V : Diagram n)

/-- Compare all schedules up to the given integer parameter, starting
with the empty schedule (ordinary inclusion-exclusion). -/
def best : ℕ → List (Finset (Fin n))
  | 0 => []
  | b+1 =>
    let L := best b
    let M := run #V (b+1) (2*n+2) V
    if score V L ≤ score V M then L else M

theorem best_length (b : ℕ) : (best V b).length ≤ 2*n+2 := by
  induction b with
  | zero => simp [best]
  | succ b ih =>
    rw [best]
    split
    · exact ih
    exact run_length _ _ _ _

theorem best_le (b : ℕ) : score V (best V b) ≤ V.sup card ∧
    ∀ j, 0 < j → j ≤ b → score V (best V b) ≤ score V (run #V j (2*n+2) V) := by
  induction b with
  | zero => exact ⟨le_rfl,by intros; omega⟩
  | succ b ih =>
    have h : score V (best V (b+1)) ≤ score V (best V b) ∧
        score V (best V (b+1)) ≤ score V (run #V (b+1) (2*n+2) V) := by
      rw [best]
      split <;> omega
    refine ⟨h.1.trans ih.1,fun j hj hb => ?_⟩
    rcases hb.eq_or_lt with rfl|hh
    · exact h.2
    exact h.1.trans (ih.2 j hj (by omega))

theorem max_size_le : V.sup card ≤ n :=
  Finset.sup_le fun _ _ => by simpa using card_le_univ (α := Fin n) _

theorem size_log (hm : 2 ≤ m) (hv : m ≤ 2^n) :
    1/2 < log m ∧ log m ≤ n := by
  have h₂ : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h : (m:ℝ) ≤ 2^n := by exact_mod_cast hv
  refine ⟨lt_of_lt_of_le (by linarith [log_two_gt_d9]) (log_le_log (by norm_num) h₂),?_⟩
  have h' := log_le_log (by linarith) h
  rw [log_pow] at h'
  exact h'.trans (by nlinarith [log_two_lt_d9])

theorem region_count_le : #V ≤ 2^n := by
  simpa using card_le_univ V

theorem stage_bounds (hm : 2 ≤ m) (hv : m ≤ 2^n) :
    1 ≤ stages n m ∧ stages n m ≤ 2*n+2 ∧
    (n : ℝ) ≤ width m * exp ((stages n m : ℝ)-1) := by
  obtain ⟨h₁,h₂⟩ := size_log hm hv
  have hpos := log_pos_of_two hm
  have ht : 1 ≤ n / log m := (one_le_div hpos).mpr h₂
  have hl := log_nonneg ht
  have hr : 2 + log (n / log m) ≤ (stages n m : ℝ) := Nat.le_ceil _
  refine ⟨Nat.ceil_pos.mpr (by linarith),Nat.ceil_le.mpr ?_,?_⟩
  · push_cast
    have h : n / log m ≤ 2*(n : ℝ) := (div_le_iff₀ hpos).mpr (by nlinarith)
    linarith [log_le_sub_one_of_pos (by linarith : 0 < n / log m)]
  have hw : log m ≤ (width m : ℝ) := by
    nlinarith [width_le m,exp_one_gt_two]
  have he : n / log m ≤ exp ((stages n m : ℝ)-1) := by
    rw [← log_le_iff_le_exp (by linarith : 0 < n / log m)]; linarith
  exact (div_le_iff₀ hpos).mp he |>.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hw (exp_pos _).le)

theorem best_bound (hm : 2 ≤ #V) (hn : ∀ A ∈ V, A.Nonempty) :
    score V (best V n) ≤ bound n #V := by
  obtain ⟨hl,hu,he⟩ := stage_bounds hm (region_count_le V)
  by_cases hb : width #V ≤ n
  · refine ((best_le V n).2 _ (width_pos hm) hb).trans ?_
    have h' : ((V.sup card : ℕ) : ℝ) ≤ width #V * exp ((stages n #V - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hl,Nat.cast_one]
      exact (Nat.cast_le.mpr (max_size_le V)).trans he
    have h := score_run hm le_rfl hn (show stages n #V - 1 ≤ 2*n+2 by omega) h'
    rwa [Nat.sub_add_cancel hl] at h
  exact (best_le V n).1.trans ((max_size_le V).trans
    ((le_of_not_ge hb).trans (Nat.le_mul_of_pos_right _ hl)))

end TopComb.ShortIE

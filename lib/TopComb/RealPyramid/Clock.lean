module

public import TopComb.Pyramid.Graphs
public import TopComb.ThinBands.Labels
public import TopComb.PersistenceModules.Uniqueness

/-!
# Critical heights and reflected times

The two copies of the turning point have the same time. No bar
changes at the second copy. All other transitions are indexed by
the critical values and their reflections in the turning point.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TopComb.PersistenceModules TopComb.ZigzagDistance
open TopComb.Pyramid TopComb.ThinBands
open scoped Classical

universe u

namespace TopComb.RealPyramid

variable {C : Set ℝ} {n i j : ℕ} (S : Sampling C n)

/-- Indices of possible changes. -/
def Valid (n j : ℕ) := 0 < j ∧ j ≤ 2*n+1 ∧ j ≠ n+1

/-- Critical values with one-based indexing. -/
def level (j : ℕ) := if h : 0 < j ∧ j ≤ n then S.levels ⟨j-1,by omega⟩ else S.s n

/-- A threshold in the forward or reflected part. -/
def tick (j : ℕ) :=
  if j ≤ n then level S j else 2*S.s n - level S (2*n+2-j)

theorem level_at (j : Fin n) : level S (j.val+1) = S.levels j := by
  rw [level,dite_eq_left (by have := j.isLt; omega)]
  rfl

theorem level_lt (hj : 0 < j) (hg : j ≤ n) : level S j < S.s n := by
  rw [level,dite_eq_left ⟨hj,hg⟩]
  exact S.after (S.exhaust.subset ⟨_,rfl⟩)

theorem level_cut (hj : 0 < j) (hg : j ≤ n) (hi : i ≤ n) :
    level S j ≤ S.s i ↔ j ≤ i := by
  let b : Fin n := ⟨j-1,by omega⟩
  rw [level,dite_eq_left ⟨hj,hg⟩]
  constructor
  · intro h
    exact by_contra fun e => ((S.gap i hi b).2 (by dsimp [b]; omega)).not_ge h
  intro h
  exact ((S.gap i hi b).1 (by dsimp [b]; omega)).le

theorem cut_level (hj : 0 < j) (hg : j ≤ n) (hi : i ≤ n) :
    S.s i ≤ level S j ↔ i < j := by
  let b : Fin n := ⟨j-1,by omega⟩
  rw [level,dite_eq_left ⟨hj,hg⟩]
  constructor
  · intro h
    exact by_contra fun e => ((S.gap i hi b).1 (by dsimp [b]; omega)).not_ge h
  intro h
  exact ((S.gap i hi b).2 (by dsimp [b]; omega)).le

theorem tick_le (h : Valid n j) (x : Sample n) :
    tick S j ≤ Sample.time S.s x ↔ j ≤ x.pos := by
  unfold Valid at h
  unfold tick
  split
  · rename_i hj
    cases x with
    | lower i hi => exact level_cut S h.1 hj hi
    | pair i hi =>
      change _ ≤ 2*S.s n - S.s i ↔ j ≤ 2*n+1-i
      exact iff_of_true (by linarith [level_lt S h.1 hj,S.mono.monotone hi]) (by omega)
  have hu : 0 < 2*n+2-j := by omega
  have hv : 2*n+2-j ≤ n := by omega
  cases x with
  | lower i hi =>
    change _ ≤ S.s i ↔ j ≤ i
    exact iff_of_false (by linarith [level_lt S hu hv,S.mono.monotone hi]) (by omega)
  | pair i hi =>
    change _ ≤ 2*S.s n - S.s i ↔ j ≤ 2*n+1-i
    rw [sub_le_sub_iff_left,cut_level S hu hv hi]
    omega

theorem tick_lt (hi : Valid n i) (hj : Valid n j) (h : i < j) : tick S i < tick S j := by
  obtain ⟨x,hx⟩ := Sample.exists_pos hi.2.1
  have hs := (tick_le S hi x).mpr hx.ge
  exact hs.trans_lt (lt_of_not_ge fun e => h.not_ge (((tick_le S hj x).mp e).trans hx.le))

end TopComb.RealPyramid

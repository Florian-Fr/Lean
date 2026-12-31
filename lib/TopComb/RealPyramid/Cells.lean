module

public import TopComb.RealPyramid.Clock

/-!
# Choosing a sample in each cell of the real filtration

A time is classified by the thresholds already reached, including
any threshold equal to the time. The initial and final unbounded
cells also contain samples.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TopComb.PersistenceModules TopComb.ZigzagDistance
open TopComb.Pyramid TopComb.ThinBands
open scoped Classical

universe u

namespace TopComb.RealPyramid

variable {C : Set ℝ} {n i j : ℕ} (S : Sampling C n)

/-- Real transition heights in both halves. -/
def changes (S : Sampling C n) := C ∪ (fun r => 2*S.s n-r) '' C

theorem cover {y : ℝ} (h : y ∈ changes S) : ∃ j, Valid n j ∧ tick S j = y := by
  rcases h with h|⟨z,h,rfl⟩
  · obtain ⟨i,rfl⟩ := S.exhaust.symm.subset h
    refine ⟨i.val+1,by unfold Valid; omega,?_⟩
    rw [tick,ite_eq_left (show i.val+1 ≤ n from i.isLt),level_at]
  obtain ⟨i,rfl⟩ := S.exhaust.symm.subset h
  refine ⟨2*n+1-i.val,by unfold Valid; omega,?_⟩
  rw [tick,ite_eq_right (by omega),show 2*n+2-(2*n+1-i.val) = i.val+1 by omega,level_at]

/-- Times with the same comparisons to each possible transition. -/
def Agree (r t : ℝ) := ∀ j, Valid n j → (tick S j ≤ r ↔ tick S j ≤ t)

theorem cell (r : ℝ) : ∃ x : Sample n, Agree S r (Sample.time S.s x) := by
  let F := (Finset.range (2*n+2)).filter (fun j => j = 0 ∨ Valid n j ∧ tick S j ≤ r)
  have hn : F.Nonempty := ⟨0,by simp [F]⟩
  have hm := Finset.mem_filter.mp (F.max'_mem hn)
  obtain ⟨x,hx⟩ := Sample.exists_pos
    (Nat.le_of_lt_succ (Finset.mem_range.mp hm.1) : F.max' hn ≤ 2*n+1)
  refine ⟨x,fun j hj => ?_⟩
  rw [tick_le S hj,hx]
  constructor
  · exact fun h => Finset.le_max' F j (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2.1),.inr ⟨hj,h⟩⟩)
  intro h
  rcases hm.2 with hz|⟨hv,hr⟩
  · exact (hj.1.not_ge (h.trans hz.le)).elim
  rcases h.eq_or_lt with he|hl
  · rwa [he]
  exact (tick_lt S hj hv hl).le.trans hr

theorem Agree.gap {r t : ℝ} (h : Agree S r t) : Disjoint (Ioc r t) (changes S) := by
  apply Set.disjoint_left.mpr
  intro x hx hc
  obtain ⟨i,hi,rfl⟩ := cover S hc
  exact hx.1.not_ge ((h i hi).mpr hx.2)

theorem valid_ends {x : Bar} (h : x.Interior n) :
    Valid n (x.start n) ∧ Valid n (x.stop n) := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := x.ordered h
  refine ⟨⟨hd,he.le.trans hf,?_⟩,⟨hd.trans he,hf,?_⟩⟩
  · unfold Bar.start
    split_ifs <;> omega
  unfold Bar.stop
  split_ifs <;> omega

/-- Decorations of the real interval corresponding to a sweep occurrence. -/
def lifetime (x : Bar) := Ico (tick S (x.start n)) (tick S (x.stop n))

theorem lifetime_at {x : Bar} (h : x.Interior n) (t : Sample n) :
    Sample.time S.s t ∈ lifetime S x ↔ t ∈ support x n := by
  obtain ⟨ha,hb⟩ := valid_ends h
  rw [lifetime,mem_Ico,tick_le S ha,lt_iff_not_ge,tick_le S hb,not_le]
  rfl

end TopComb.RealPyramid

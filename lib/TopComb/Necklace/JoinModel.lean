module

public import TopComb.Basic.Rep
public import TopComb.Necklace.Splitting

/-!
# Necklace partitions from the deleted join

The deleted-join parametrization and test map for Theorem 2.2 of arXiv:1806.02484. Partial sums
of coordinate weights determine the cuts; disjoint supports determine the labels. The test
map is continuous and equivariant under permutations of the classes.
-/

@[expose] public section

noncomputable section
open Set Finset

namespace TopComb.Necklace

variable {r n m : ℕ}

/-- The total length assigned to one vertex of the deleted join. -/
def joinWeights (z : Fin r → Fin (n + 1) → ℝ) (v : Fin (n + 1)) : ℝ := ∑ i, z i v

/-- Partial sums of the lengths give the necklace cuts. -/
def joinCuts (z : Fin r → Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ :=
  Fin.partialSum (joinWeights z)

@[simp] theorem joinCuts_zero (z : Fin r → Fin (n + 1) → ℝ) : joinCuts z 0 = 0 := by
  simp [joinCuts]

theorem joinCuts_succ (z : Fin r → Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    joinCuts z j.succ = joinCuts z j.castSucc + joinWeights z j :=
  Fin.partialSum_succ _ _

/-- The deleted-join weights give the cut sequence in the proof of Theorem 2.2 of
arXiv:1806.02484. -/
theorem joinCuts_isCutSeq {z : Fin r → Fin (n + 1) → ℝ} (hz : z ∈ J r n) :
    IsCutSeq (joinCuts z) := by
  refine ⟨?_, joinCuts_zero z, ?_⟩
  · apply Fin.monotone_iff_le_succ.mpr
    intro j
    rw [joinCuts_succ]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ ↦ hz.1 i j))
  · unfold joinCuts Fin.partialSum
    rw [Fin.val_last, List.take_of_length_le (by simp), List.sum_ofFn]
    unfold joinWeights
    rw [Finset.sum_comm]
    exact hz.2.1

theorem continuous_joinCuts (j : Fin (n + 2)) :
    Continuous (fun z : Fin r → Fin (n + 1) → ℝ ↦ joinCuts z j) := by
  refine Fin.inductionOn j ?_ ?_
  · simpa only [joinCuts_zero] using (continuous_const : Continuous (fun _ :
      Fin r → Fin (n + 1) → ℝ ↦ (0 : ℝ)))
  · intro v hv
    have hw : Continuous (fun z : Fin r → Fin (n + 1) → ℝ ↦ joinWeights z v) := by
      unfold joinWeights
      fun_prop
    exact (hv.add hw).congr (fun z ↦ (joinCuts_succ z v).symm)

theorem join_endpoint_mem {z : Fin r → Fin (n + 1) → ℝ} (hz : z ∈ J r n)
    (i : Fin r) (v : Fin (n + 1)) : joinCuts z v.castSucc + z i v ∈ Icc (0 : ℝ) 1 := by
  have ht := joinCuts_isCutSeq hz
  have hw : z i v ≤ joinWeights z v :=
    Finset.single_le_sum (fun j _ ↦ hz.1 j v) (Finset.mem_univ i)
  refine ⟨add_nonneg (ht.mem_Icc v.castSucc).1 (hz.1 i v), ?_⟩
  calc
    joinCuts z v.castSucc + z i v ≤ joinCuts z v.castSucc + joinWeights z v :=
      add_le_add le_rfl hw
    _ = joinCuts z v.succ := (joinCuts_succ z v).symm
    _ ≤ 1 := (ht.mem_Icc v.succ).2

theorem join_support_unique {z : Fin r → Fin (n + 1) → ℝ} (hz : z ∈ J r n)
    {i j : Fin r} {v : Fin (n + 1)} (hi : z i v ≠ 0) (hj : z j v ≠ 0) : i = j := by
  by_contra hij
  exact Finset.disjoint_left.mp (hz.2.2 i j hij) (mem_supp.mpr hi) (mem_supp.mpr hj)

/-- Each interval is assigned to its unique active join component; empty intervals may
be assigned to the first component. -/
def joinLabel (hr : 1 ≤ r) (z : Fin r → Fin (n + 1) → ℝ) (v : Fin (n + 1)) : Fin r :=
  if h : ∃ i, z i v ≠ 0 then Classical.choose h else ⟨0, hr⟩

theorem joinLabel_eq_of_ne (hr : 1 ≤ r) {z : Fin r → Fin (n + 1) → ℝ}
    (hz : z ∈ J r n) {i : Fin r} {v : Fin (n + 1)} (hi : z i v ≠ 0) :
    joinLabel hr z v = i := by
  have he : ∃ j, z j v ≠ 0 := ⟨i, hi⟩
  simp only [joinLabel, dite_eq_left he]
  exact join_support_unique hz (Classical.choose_spec he) hi

theorem join_coord_eq (hr : 1 ≤ r) {z : Fin r → Fin (n + 1) → ℝ}
    (hz : z ∈ J r n) (i : Fin r) (v : Fin (n + 1)) :
    z i v = if joinLabel hr z v = i then joinWeights z v else 0 := by
  split_ifs with h
  · symm
    apply Finset.sum_eq_single i
    · intro j _ hji
      by_contra hj
      exact hji ((joinLabel_eq_of_ne hr hz hj).symm.trans h)
    · simp
  · by_contra hi
    exact h (joinLabel_eq_of_ne hr hz hi)

/-- The continuous deleted-join test map. The formula has no support-dependent cases. -/
def joinTestMap (f : Fin m → ℝ → ℝ) (z : Fin r → Fin (n + 1) → ℝ)
    (i : Fin r) (k : Fin m) : ℝ :=
  ∑ v, (f k (joinCuts z v.castSucc + z i v) - f k (joinCuts z v.castSucc))

/-- Continuity of the deleted-join test map for Theorem 2.2 of arXiv:1806.02484. -/
theorem continuousOn_joinTestMap {f : Fin m → ℝ → ℝ}
    (hf : ∀ k, ContinuousOn (f k) (Icc 0 1)) :
    ContinuousOn (joinTestMap (r := r) (n := n) f) (J r n) := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro k
  apply continuousOn_finsetSum
  intro v _
  have hc : Continuous (fun z : Fin r → Fin (n + 1) → ℝ ↦
      joinCuts z v.castSucc + z i v) :=
    (continuous_joinCuts v.castSucc).add ((continuous_apply v).comp (continuous_apply i))
  exact ((hf k).comp hc.continuousOn (fun z hz ↦ join_endpoint_mem hz i v)).sub
    ((hf k).comp (continuous_joinCuts v.castSucc).continuousOn
      (fun z hz ↦ (joinCuts_isCutSeq hz).mem_Icc v.castSucc))

theorem joinWeights_tupAct (π : Equiv.Perm (Fin r)) (z : Fin r → Fin (n + 1) → ℝ) :
    joinWeights (tupAct π z) = joinWeights z := by
  funext v
  exact Equiv.sum_comp π.symm (fun i ↦ z i v)

theorem joinCuts_tupAct (π : Equiv.Perm (Fin r)) (z : Fin r → Fin (n + 1) → ℝ) :
    joinCuts (tupAct π z) = joinCuts z := by
  unfold joinCuts
  rw [joinWeights_tupAct]

/-- Equivariance of the deleted-join test map for Theorem 2.2 of arXiv:1806.02484. -/
theorem joinTestMap_tupAct (π : Equiv.Perm (Fin r)) (f : Fin m → ℝ → ℝ)
    (z : Fin r → Fin (n + 1) → ℝ) :
    joinTestMap f (tupAct π z) = tupAct π (joinTestMap f z) := by
  ext i k
  simp only [joinTestMap, joinCuts_tupAct, tupAct_apply]

/-- The labels from the deleted join identify the test-map coordinates with the class
increments in the proof of Theorem 2.2 of arXiv:1806.02484. -/
theorem classIncr_join_eq (hr : 1 ≤ r) {z : Fin r → Fin (n + 1) → ℝ}
    (hz : z ∈ J r n) (f : Fin m → ℝ → ℝ) (k : Fin m) (i : Fin r) :
    classIncr (f k) (joinCuts z) (joinLabel hr z) i = joinTestMap f z i k := by
  classical
  rw [classIncr, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  rw [join_coord_eq hr hz i v]
  split_ifs with h
  · rw [← joinCuts_succ]
  · simp

end TopComb.Necklace

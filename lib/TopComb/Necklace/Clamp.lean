module

public import TopComb.Necklace.Splitting
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-!
# Cumulative increments of necklace classes

Clamping defines a continuous cumulative increment for each class of a partition. Its
increment on a subinterval belongs to that class or vanishes, as needed for the composite
case of Theorem 2.2 of arXiv:1806.02484.
-/

@[expose] public section

noncomputable section
open Set Finset
namespace TopComb.Necklace

/-- Projection to a closed interval, viewed as a real-valued function. -/
def clamp (a b x : ℝ) : ℝ := max a (min b x)

theorem clamp_of_le {a b x : ℝ} (h : x ≤ a) : clamp a b x = a := by
  exact max_eq_left ((min_le_right b x).trans h)

theorem clamp_of_ge {a b x : ℝ} (hab : a ≤ b) (h : b ≤ x) :
    clamp a b x = b := by
  simp [clamp, min_eq_left h, max_eq_right hab]

theorem clamp_of_mem {a b x : ℝ} (h : x ∈ Icc a b) : clamp a b x = x := by
  simp [clamp, min_eq_right h.2, max_eq_right h.1]

theorem clamp_mem {a b x : ℝ} (hab : a ≤ b) : clamp a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

theorem continuous_clamp (a b : ℝ) : Continuous (clamp a b) := by
  unfold clamp
  fun_prop

/-- The cumulative increment contributed by a fixed class, extended constantly across
the intervals assigned to the other classes. -/
def classPrimitive {n r : ℕ} (g : ℝ → ℝ) (t : Fin (n + 2) → ℝ)
    (T : Fin (n + 1) → Fin r) (i : Fin r) (x : ℝ) : ℝ :=
  ∑ j ∈ univ.filter (fun j ↦ T j = i),
    (g (clamp (t j.castSucc) (t j.succ) x) - g (t j.castSucc))

theorem continuous_classPrimitive {n r : ℕ} {g : ℝ → ℝ}
    {t : Fin (n + 2) → ℝ} (ht : IsCutSeq t) (hg : ContinuousOn g (Icc 0 1))
    (T : Fin (n + 1) → Fin r) (i : Fin r) :
    Continuous (classPrimitive g t T i) := by
  classical
  apply continuous_finsetSum
  intro j hj
  apply Continuous.sub _ continuous_const
  apply hg.comp_continuous (continuous_clamp _ _)
  intro x
  have h := clamp_mem (x := x) (ht.1 (Fin.castSucc_le_succ j))
  exact ⟨(ht.mem_Icc j.castSucc).1.trans h.1, h.2.trans (ht.mem_Icc j.succ).2⟩

@[simp] theorem classPrimitive_zero {n r : ℕ} (g : ℝ → ℝ)
    {t : Fin (n + 2) → ℝ} (ht : IsCutSeq t)
    (T : Fin (n + 1) → Fin r) (i : Fin r) :
    classPrimitive g t T i 0 = 0 := by
  classical
  unfold classPrimitive
  apply Finset.sum_eq_zero
  intro j hj
  rw [clamp_of_le (ht.mem_Icc j.castSucc).1, sub_self]

@[simp] theorem classPrimitive_one {n r : ℕ} (g : ℝ → ℝ)
    {t : Fin (n + 2) → ℝ} (ht : IsCutSeq t)
    (T : Fin (n + 1) → Fin r) (i : Fin r) :
    classPrimitive g t T i 1 = classIncr g t T i := by
  classical
  apply Finset.sum_congr rfl
  intro j hj
  rw [clamp_of_ge (ht.1 (Fin.castSucc_le_succ j)) (ht.mem_Icc j.succ).2]

/-- On a subinterval of the `j`th piece, the class primitive has the increment of `g` if
the piece belongs to the class and zero increment otherwise. This is the local identity
used for the composite case of Theorem 2.2 of arXiv:1806.02484. -/
theorem classPrimitive_sub_of_cell {n r : ℕ} (g : ℝ → ℝ)
    {t : Fin (n + 2) → ℝ} (ht : IsCutSeq t)
    (T : Fin (n + 1) → Fin r) (i : Fin r) (j : Fin (n + 1))
    {u v : ℝ} (huv : u ≤ v) (hu : t j.castSucc ≤ u) (hv : v ≤ t j.succ) :
    classPrimitive g t T i v - classPrimitive g t T i u =
      if T j = i then g v - g u else 0 := by
  classical
  unfold classPrimitive
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · have hu' : u ∈ Icc (t j.castSucc) (t j.succ) := ⟨hu, huv.trans hv⟩
    have hv' : v ∈ Icc (t j.castSucc) (t j.succ) := ⟨hu.trans huv, hv⟩
    rw [clamp_of_mem hu', clamp_of_mem hv']
    split_ifs <;> ring
  · intro l hl hlj
    have hclamp : clamp (t l.castSucc) (t l.succ) v =
        clamp (t l.castSucc) (t l.succ) u := by
      rcases lt_or_gt_of_ne hlj with hlt | hgt
      · have hle : t l.succ ≤ t j.castSucc := ht.1 (by exact_mod_cast hlt)
        rw [clamp_of_ge (ht.1 (Fin.castSucc_le_succ l)) (hle.trans (hu.trans huv)),
          clamp_of_ge (ht.1 (Fin.castSucc_le_succ l)) (hle.trans hu)]
      · have hle : t j.succ ≤ t l.castSucc := ht.1 (by exact_mod_cast hgt)
        rw [clamp_of_le (hv.trans hle), clamp_of_le (huv.trans (hv.trans hle))]
    rw [hclamp, sub_self]
  · simp

/-- A cut sequence telescopes arbitrary real-valued increments. -/
theorem sum_increments {n : ℕ} (g : ℝ → ℝ) {t : Fin (n + 2) → ℝ}
    (ht : IsCutSeq t) :
    ∑ j : Fin (n + 1), (g (t j.succ) - g (t j.castSucc)) = g 1 - g 0 := by
  rw [Finset.sum_sub_distrib]
  have h₀ := Fin.sum_univ_succ (fun i ↦ g (t i))
  have h₁ := Fin.sum_univ_castSucc (fun i ↦ g (t i))
  rw [ht.2.1] at h₀
  rw [ht.2.2] at h₁
  linarith

end TopComb.Necklace

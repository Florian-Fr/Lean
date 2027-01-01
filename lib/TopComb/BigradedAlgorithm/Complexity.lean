module

public import TopComb.BigradedAlgorithm.KernelCost

/-! # Multiplication-time bound for the presentation and resolution -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

namespace Work

variable [Fintype I] [Fintype J] [Fintype L] {ω : ℝ} {n : ℕ}

/-- Trace of the inverse used after reducing the equal-grade blocks. -/
def complementCost (ω : ℝ) (P : Boundary K I J) : ℝ := by
  letI := (byGrade P.row).ord
  let W := complement P.row P.rel P.mat
  have hp (i : I) : Pivot W i i := by
    by_cases h : ∃ j, Match P.row P.rel P.mat i j
    · simpa only [Pivot, W, complement, of_apply, dite_eq_left h] using h.choose_spec.1
    simp only [W, Pivot, complement, of_apply, dite_eq_right h, Pi.single_apply]
    exact ⟨by simp, fun k hk => ite_eq_right hk.ne'⟩
  exact inversion ω W ⟨fun i => (hp i).1, fun i j => (hp j).2 i⟩

theorem complement_le (h : 2 < ω) (hn : 0 < n) (P : Boundary K I J)
    (hi : Fintype.card I ≤ n) : complementCost ω P ≤ 4 * 2 ^ ω * n ^ ω := by
  let _ := (byGrade P.row).ord
  exact inversion_le h hn _ _ hi

/-- Work for the smaller presentation after redundant columns are gone.
The two products are for the source and target changes, respectively.
The last kernel call constructs the second differential. -/
def tailCost (ω : ℝ) (n : ℕ) (P : Boundary K I J) :=
  let D := adjusted P (preprocess P (algorithm K)).val
  let Q := Cancellation.trim D
  blockCost ω P + 2 * product ω n + complementCost ω D + kernelCost ω n Q.mat Q.rel

theorem tail_le (h : 2 < ω) (hn : 0 < n) (P : Boundary K I J)
    (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) :
    tailCost ω n P ≤ (6 * constant ω + 18 * 2 ^ ω) * n ^ ω := by
  let D := adjusted P (preprocess P (algorithm K)).val
  let Q := Cancellation.trim D
  have hrow := (Fintype.card_subtype_le (Cancellation.rows D)).trans hi
  have hcol := (Fintype.card_subtype_le (Cancellation.cols D)).trans hj
  have hk := kernel_le h hn Q.mat Q.rel hrow hcol
  have ht := add_le_add (add_le_add (add_le_add (block_le h hn P hi hj)
    (mul_le_mul_of_nonneg_left (product_le h hn) (by norm_num : (0 : ℝ) ≤ 2)))
    (complement_le h hn D hi)) hk
  exact ht.trans_eq (by ring)

/-- Work starting at an arbitrary presentation. Only surviving relation
indices are passed to the diagonal reductions. -/
def minCost (ω : ℝ) (n : ℕ) (P : Boundary K I J) :=
  let H := (kernel (algorithm K) P.mat P.rel).2
  kernelCost ω n P.mat P.rel + tailCost ω n (FirstStage.matrix H)

theorem min_le (h : 2 < ω) (hn : 0 < n) (P : Boundary K I J)
    (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) :
    minCost ω n P ≤ (10 * constant ω + 28 * 2 ^ ω) * n ^ ω := by
  let H := (kernel (algorithm K) P.mat P.rel).2
  have ht := tail_le h hn (FirstStage.matrix H) hi ((Fintype.card_subtype_le H.keep).trans hj)
  exact (add_le_add (kernel_le h hn P.mat P.rel hi hj) ht).trans_eq (by ring)

/-- The full reduction, inversion and multiplication charges, plus a quadratic
allowance for grade comparisons, copying, pivot scans and output tables.
The grade lists are stored with their original labels. -/
def solveCost (ω : ℝ) (n : ℕ) (A : Matrix I J K) (P : Boundary K J L)
    (chain : A * P.mat = 0) :=
  let H := (kernel (algorithm K) A P.row).2
  kernelCost ω n A P.row + product ω n + minCost ω n (homPres A P chain H) +
    128 * (n : ℝ)^2

/-- Constant in the bound, independent of the field and of the input. -/
def multiplier (ω : ℝ) := 14 * constant ω + 40 * 2 ^ ω + 128

theorem multiplier_pos (h : 2 < ω) : 0 < multiplier ω := by
  have := constant_pos h
  unfold multiplier
  positivity

/-- Theorem 15. The time bound uses only the lower restriction on the exponent. -/
theorem solve_le (h : 2 < ω) (hn : 0 < n) (A : Matrix I J K)
    (P : Boundary K J L) (chain : A * P.mat = 0)
    (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) (hl : Fintype.card L ≤ n) :
    solveCost ω n A P chain ≤ multiplier ω * n ^ ω := by
  let H := (kernel (algorithm K) A P.row).2
  have hm := min_le h hn (homPres A P chain H)
    ((Fintype.card_subtype_le _).trans hj) hl
  have hq : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ ω := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) h.le
  refine (add_le_add (add_le_add (add_le_add (kernel_le h hn A P.row hi hj)
    (product_le h hn)) hm) (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 128))).trans_eq ?_
  unfold multiplier
  ring

end Work

end TopComb.BigradedAlgorithm

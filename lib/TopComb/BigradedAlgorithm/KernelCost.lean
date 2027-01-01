module

public import TopComb.BigradedAlgorithm.Charges
public import TopComb.BigradedAlgorithm.Resolution

/-! # Counting kernel calls and grade-block reductions -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

namespace Work

variable [Fintype I] [Fintype J] {ω : ℝ} {n : ℕ}

/-- A reduction and inversion of its triangular output. -/
def pass [LinearOrder I] [LinearOrder J] (ω : ℝ) (A : Matrix I J K) :=
  let r := PresentationReduction.reduce A
  column ω A + inversion ω r.V ⟨fun i => (reduction_pivot r i).1, r.upper⟩

theorem pass_le [LinearOrder I] [LinearOrder J] (h : 2 < ω) (hn : 0 < n)
    (A : Matrix I J K) (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) :
    pass ω A ≤ 2 * constant ω * n ^ ω + 4 * 2 ^ ω * n ^ ω :=
  add_le_add (column_le h hn A hi hj) (inversion_le h hn _ _ hj)

/-- Both ordered passes, with a product for extracting the coordinate matrix.
The second pass already multiplies the nullspace columns by its triangular output. -/
def kernelCost (ω : ℝ) (n : ℕ) (A : Matrix I J K) (b : J → Grade) : ℝ := by
  letI := (byGrade (fun _ : I => (0, 0))).ord
  letI := (byGrade b).ord
  let Z := First.Z (PresentationReduction.reduce A)
  exact pass ω A +
    @pass K _ _ _ _ _ (byGrade (Prod.swap ∘ b)).ord _ ω Z + product ω n

theorem kernel_le (h : 2 < ω) (hn : 0 < n) (A : Matrix I J K) (b : J → Grade)
    (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) :
    kernelCost ω n A b ≤ (4 * constant ω + 10 * 2 ^ ω) * n ^ ω := by
  let _ := (byGrade (fun _ : I => (0, 0))).ord
  let _ := (byGrade b).ord
  let Z := First.Z (PresentationReduction.reduce A)
  have u := pass_le h hn A hi hj
  have v := @pass_le K _ _ _ _ _ _ _ (byGrade (Prod.swap ∘ b)).ord _ h hn Z hj
    ((Fintype.card_subtype_le _).trans hj)
  exact (add_le_add (add_le_add u v) (product_le h hn)).trans_eq (by ring)

omit [Fintype J] in
theorem total_size (S : Finset Grade) (a : I → Grade) (hi : Fintype.card I ≤ n) :
    ∑ g ∈ S, (Fintype.card (AtGrade a g) : ℝ) ≤ n := by
  have hx : ∑ g ∈ S, Fintype.card (AtGrade a g) ≤ n := by
    simp only [AtGrade, Fintype.card_subtype, sum_card_fiberwise_eq_card_filter]
    exact (card_le_card (filter_subset _ _)).trans hi
  exact_mod_cast hx

/-- The cancellation preprocessing calls one reduction per grade with a
nonempty column set. Empty row sets are allowed. -/
def blockCost (ω : ℝ) (P : Boundary K I J) : ℝ := by
  letI := (byGrade P.row).ord
  letI := (byGrade P.rel).ord
  exact ∑ g ∈ univ.image P.rel, column ω (matrixAt P.row P.rel P.mat g)

theorem block_le (h : 2 < ω) (hn : 0 < n) (P : Boundary K I J)
    (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) :
    blockCost ω P ≤ 2 * constant ω * n ^ ω := by
  let _ := (byGrade P.row).ord
  let _ := (byGrade P.rel).ord
  let S := univ.image P.rel
  let r (g) := (Fintype.card (AtGrade P.row g) : ℝ)
  let c (g) := (Fintype.card (AtGrade P.rel g) : ℝ)
  have hc := constant_pos h
  have hall : blockCost ω P ≤
      ∑ g ∈ S, constant ω * (r g + c g) * n ^ (ω - 1) := by
    apply sum_le_sum
    intro g hg
    have hpos : 0 < Fintype.card (AtGrade P.rel g) := by
      obtain ⟨j, _, he⟩ := mem_image.mp hg
      exact Fintype.card_pos_iff.mpr ⟨j, he⟩
    have hcard := (Fintype.card_subtype_le (fun j => P.rel j = g)).trans hj
    have hle : c g ≤ n := by unfold c AtGrade; exact_mod_cast hcard
    apply (oneParam_tall _ true h hpos le_rfl le_rfl).trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle
      (by linarith)) (by positivity)
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_add_distrib] at hall
  have hsum := add_le_add (total_size S P.row hi) (total_size S P.rel hj)
  refine hall.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hc.le)
    (by positivity)).trans_eq ?_)
  rw [← expand hn ω]
  ring

end Work

end TopComb.BigradedAlgorithm

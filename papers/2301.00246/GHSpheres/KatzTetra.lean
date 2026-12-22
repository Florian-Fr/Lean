module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-!
# Tetrahedra in the zero fibre of the barycentric map

For Remark 5.7 of arXiv:2301.00246, the simplices whose convex hull contains the origin
have angular diameter less than `2π/3` in the interval of interest. Each weight at a
vertex of a convex representation of zero is strictly below `1/3`. Thus a minimal
support consists of exactly four vertices by Carathéodory's theorem.
-/

noncomputable section
namespace GHSpheres.Katz

open Finset
open scoped RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {A : Finset E}

/-- A diameter bound gives a strict upper bound on each barycentric weight of zero. -/
theorem weight_mul_lt {q : ℝ} (hu : ∀ x ∈ A, ‖x‖ = 1)
    (hp : ∀ x ∈ A, ∀ y ∈ A, -q < ⟪x, y⟫) {w : E → ℝ} (hw : ∀ y ∈ A, 0 ≤ w y)
    (hs : ∑ y ∈ A, w y = 1) (hz : ∑ y ∈ A, w y • y = 0) (x : E) (hx : x ∈ A) :
    w x * (1 + q) < q := by
  classical
  have he : ∑ y ∈ A, w y * ⟪x, y⟫ = 0 := by
    simpa [inner_sum, inner_smul_right] using congrArg (fun z : E => ⟪x, z⟫) hz
  have hsum : ∑ y ∈ A, w y * (⟪x, y⟫ + q) = q := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, he, hs, zero_add, one_mul]
  rw [← add_sum_erase _ _ hx, real_inner_self_eq_norm_sq, hu x hx, one_pow] at hsum
  have hpos (y : E) (hy : y ∈ A.erase x) : 0 < ⟪x, y⟫ + q :=
    neg_lt_iff_pos_add.mp (hp x hx y (mem_of_mem_erase hy))
  have hnonneg (y : E) (hy : y ∈ A.erase x) : 0 ≤ w y * (⟪x, y⟫ + q) :=
    mul_nonneg (hw y (mem_of_mem_erase hy)) (hpos y hy).le
  by_contra! h
  have hzero : ∑ y ∈ A.erase x, w y * (⟪x, y⟫ + q) = 0 :=
    le_antisymm (by linarith) (sum_nonneg hnonneg)
  have hrest : ∑ y ∈ A.erase x, w y = 0 := by
    apply sum_eq_zero
    intro y hy
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hnonneg).mp hzero y hy)).resolve_right
      (hpos y hy).ne'
  rw [← add_sum_erase _ _ hx, hrest, add_zero] at hs
  rw [hs] at hsum
  linarith

variable (hu : ∀ x ∈ A, ‖x‖ = 1) (hp : ∀ x ∈ A, ∀ y ∈ A, -1 / 2 < ⟪x, y⟫)
  (hz : (0 : E) ∈ convexHull ℝ (A : Set E))

include hu hp hz

/-- Two or three vertices of such a face cannot span zero by convex combinations. -/
theorem four_le_card : 4 ≤ A.card := by
  obtain ⟨w, hw, hs, he⟩ := Finset.mem_convexHull'.mp hz
  have hne : A.Nonempty := by
    by_contra hn
    simp [not_nonempty_iff_eq_empty.mp hn] at hs
  have hlt (x : E) (hx : x ∈ A) : w x < 1 / 3 := by
    have h := weight_mul_lt (q := 1 / 2) hu (by simpa only [neg_div] using hp) hw hs he x hx
    linarith
  have hc := sum_lt_sum_of_nonempty hne hlt
  rw [hs, sum_const, nsmul_eq_mul] at hc
  have : (3 : ℝ) < A.card := by linarith
  exact_mod_cast this

/-- Every face whose convex hull contains zero has a tetrahedral subface containing zero. -/
theorem exists_tetra :
    ∃ T ⊆ A, T.card = 4 ∧ (0 : E) ∈ convexHull ℝ (T : Set E) := by
  rw [convexHull_eq_union] at hz
  simp only [Set.mem_iUnion, exists_prop] at hz
  obtain ⟨T, hsub, hi, ht⟩ := hz
  have he : T ⊆ A := Finset.coe_subset.mp hsub
  refine ⟨T, he, le_antisymm ?_ (four_le_card (fun x hx => hu x (he hx))
    (fun x hx y hy => hp x (he hx) y (he hy)) ht), ht⟩
  have h := hi.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  simpa using h

omit hz in
private theorem zero_notMem_erase [DecidableEq E] (hc : A.card = 4) {x : E} (hx : x ∈ A) :
    (0 : E) ∉ convexHull ℝ (↑(A.erase x) : Set E) := by
  intro hm
  have h := four_le_card (fun y hy => hu y (mem_of_mem_erase hy))
    (fun y hy z hz => hp y (mem_of_mem_erase hy) z (mem_of_mem_erase hz)) hm
  rw [card_erase_of_mem hx, hc] at h
  omega

/-- A tetrahedral subface containing zero is affinely independent. -/
theorem tetra_independent (hc : A.card = 4) : AffineIndependent ℝ ((↑) : A → E) := by
  classical
  by_contra h
  obtain ⟨x, hx⟩ := Caratheodory.mem_convexHull_erase h hz
  exact zero_notMem_erase hu hp hc x.property hx

/-- The origin has strictly positive barycentric coordinates in each such tetrahedron. -/
theorem tetra_weights (hc : A.card = 4) :
    ∃ w : E → ℝ, (∀ x ∈ A, 0 < w x) ∧ ∑ x ∈ A, w x = 1 ∧ ∑ x ∈ A, w x • x = 0 := by
  classical
  obtain ⟨w, hw, hs, he⟩ := Finset.mem_convexHull'.mp hz
  refine ⟨w, fun x hx => (hw x hx).lt_of_ne ?_, hs, he⟩
  intro h
  apply zero_notMem_erase hu hp hc hx
  exact Finset.mem_convexHull'.mpr ⟨w, fun y hy => hw y (mem_of_mem_erase hy),
    (sum_erase _ h.symm).trans hs, (sum_erase _ (by rw [← h, zero_smul])).trans he⟩

end GHSpheres.Katz

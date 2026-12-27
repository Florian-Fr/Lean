module

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.FourierMotzkin
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Fourier–Motzkin elimination of one coordinate

The names below are in the namespace `TopComb.FourierMotzkin`. For a set `P` of vectors with
coordinates indexed by `n` and for a coordinate `k`:

* `coordElimination k P` is the union of the lines in the direction of the unit vector `e_k` that
  meet `P`; `coordProjection k P` is the projection of `P` to the hyperplane `x_k = 0` along `e_k`.
  The first set is the product of the second one with the coordinate line
  (`bijOn_coordElimination`).
* For a matrix `A`, the rows of `eliminationMatrix A k` are the rows of `A` with `A i k = 0` and the
  sums `A i k • A j + (-A j k) • A i` for `A i k > 0` and `A j k < 0`; `eliminationVector A k z` is
  formed in the same way from a vector `z`.
* **Fourier–Motzkin elimination**, `coordElimination_halfspacePolyhedron`: the elimination of `x_k`
  from the polyhedron `{x | A x ≤ z}` is the polyhedron given by the eliminated system.
* `natCard_row_le`: a system of `m ≥ 4` inequalities turns into at most `⌊m² / 4⌋` inequalities, and
  this number is attained (`exists_natCard_row_eq`).

The solvability criterion behind the theorem is `Matrix.FourierMotzkin.exists_smul_add_le_iff`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Sections 1.2 and 1.3.
-/

@[expose] public section

open Set Matrix Matrix.FourierMotzkin

namespace TopComb.FourierMotzkin

section Coordinates

variable {n : Type*} [DecidableEq n]

/-- The **elimination** of the coordinate `x_k` from `P`: all points `x` such that `x + y e_k` lies
in `P` for some real number `y` (G. M. Ziegler, *Lectures on Polytopes*, p. 32). -/
def coordElimination (k : n) (P : Set (n → ℝ)) : Set (n → ℝ) :=
  {x | ∃ y : ℝ, x + y • Pi.single k 1 ∈ P}

/-- The **projection** of `P` along the `k`-th coordinate axis: the points `x - x_k e_k` for `x ∈ P`
(G. M. Ziegler, *Lectures on Polytopes*, p. 32). -/
def coordProjection (k : n) (P : Set (n → ℝ)) : Set (n → ℝ) :=
  (fun x => x - x k • Pi.single k 1) '' P

theorem mem_coordElimination {k : n} {P : Set (n → ℝ)} {x : n → ℝ} :
    x ∈ coordElimination k P ↔ ∃ y : ℝ, x + y • Pi.single k 1 ∈ P :=
  Iff.rfl

theorem coordElimination_eq_setOf_sub (k : n) (P : Set (n → ℝ)) :
    coordElimination k P = {x | ∃ p ∈ P, ∃ t : ℝ, x = p - t • Pi.single k 1} := by
  ext x
  constructor
  · exact fun ⟨y, hy⟩ => ⟨_, hy, y, by simp⟩
  · rintro ⟨p, hp, t, rfl⟩
    exact ⟨t, by simpa using hp⟩

theorem mem_coordProjection {k : n} {P : Set (n → ℝ)} {x : n → ℝ} :
    x ∈ coordProjection k P ↔ x k = 0 ∧ x ∈ coordElimination k P := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨by simp, p k, by simpa using hp⟩
  · rintro ⟨h0, y, hy⟩
    exact ⟨_, hy, by simp [h0]⟩

theorem coordProjection_eq_inter (k : n) (P : Set (n → ℝ)) :
    coordProjection k P = coordElimination k P ∩ {x | x k = 0} := by
  ext x
  rw [mem_coordProjection, and_comm]
  rfl

theorem mem_coordElimination_iff_sub_mem {k : n} {P : Set (n → ℝ)} {x : n → ℝ} :
    x ∈ coordElimination k P ↔ x - x k • Pi.single k 1 ∈ coordProjection k P := by
  rw [mem_coordProjection]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨by simp, y + x k, ?_⟩
    convert hy using 1
    module
  · rintro ⟨-, y, hy⟩
    refine ⟨y - x k, ?_⟩
    convert hy using 1
    module

/-- The elimination of `x_k` from `P` is the product of the projection of `P` with a line: the
linear map `x ↦ (x - x_k e_k, x_k)` maps it bijectively onto the product. -/
theorem bijOn_coordElimination (k : n) (P : Set (n → ℝ)) :
    BijOn (fun x => (x - x k • Pi.single k 1, x k)) (coordElimination k P)
      (coordProjection k P ×ˢ univ) := by
  refine ⟨fun x hx => ⟨mem_coordElimination_iff_sub_mem.1 hx, trivial⟩, fun x _ x' _ h => ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    simp only at h₁ h₂
    rw [h₂] at h₁
    exact sub_left_injective h₁
  · rintro ⟨w, t⟩ ⟨hw, -⟩
    have hk : w k = 0 := (mem_coordProjection.1 hw).1
    refine ⟨w + t • Pi.single k 1, ?_, by simp [hk]⟩
    rw [mem_coordElimination_iff_sub_mem]
    simpa [hk] using hw

end Coordinates

section Elimination

variable {m n : Type*}

/-- The matrix of the system obtained from `A x ≤ z` by eliminating `x_k`. Its rows are the rows
`A i` with `A i k = 0` and the sums `A i k • A j + (-A j k) • A i` for `A i k > 0` and
`A j k < 0`. -/
def eliminationMatrix (A : Matrix m n ℝ) (k : n) : Matrix (Row fun i => A i k) n ℝ
  | .inl i => A i
  | .inr (i, j) => A i k • A j + (-A j k) • A i

/-- The right-hand side of the system obtained from `A x ≤ z` by eliminating `x_k`. Its entries are
`z i` for `A i k = 0` and `A i k * z j + (-A j k) * z i` for `A i k > 0` and `A j k < 0`. -/
def eliminationVector (A : Matrix m n ℝ) (k : n) (z : m → ℝ) : (Row fun i => A i k) → ℝ
  | .inl i => z i
  | .inr (i, j) => A i k * z j + (-A j k) * z i

@[simp]
theorem eliminationMatrix_apply_self (A : Matrix m n ℝ) (k : n) (r : Row fun i => A i k) :
    eliminationMatrix A k r k = 0 := by
  rcases r with ⟨i, hi⟩ | ⟨i, j⟩
  · exact hi
  · simp only [eliminationMatrix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

@[simp]
theorem eliminationVector_zero (A : Matrix m n ℝ) (k : n) : eliminationVector A k 0 = 0 := by
  ext r
  rcases r with i | ⟨i, j⟩ <;> simp [eliminationVector]

variable [Fintype n]

theorem eliminationMatrix_mulVec_le_iff {A : Matrix m n ℝ} {k : n} {z : m → ℝ} {x : n → ℝ} :
    eliminationMatrix A k *ᵥ x ≤ eliminationVector A k z ↔
      (∀ i, A i k = 0 → A i ⬝ᵥ x ≤ z i) ∧
        ∀ i j, 0 < A i k → A j k < 0 →
          (A i k • A j + (-A j k) • A i) ⬝ᵥ x ≤ A i k * z j + (-A j k) * z i := by
  constructor
  · exact fun h => ⟨fun i hi => h (.inl ⟨i, hi⟩), fun i j hi hj => h (.inr (⟨i, hi⟩, ⟨j, hj⟩))⟩
  · rintro ⟨h, h'⟩ (⟨i, hi⟩ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
    · exact h i hi
    · exact h' i j hi hj

/-- **Fourier–Motzkin elimination** (G. M. Ziegler, *Lectures on Polytopes*, Theorem 1.4). The
elimination of `x_k` from the polyhedron `{x | A x ≤ z}` is the set of solutions of the eliminated
system. -/
theorem coordElimination_halfspacePolyhedron [DecidableEq n] [Finite m] (A : Matrix m n ℝ)
    (z : m → ℝ) (k : n) :
    coordElimination k (A.halfspacePolyhedron z) =
      (eliminationMatrix A k).halfspacePolyhedron (eliminationVector A k z) := by
  classical
  cases nonempty_fintype m
  ext x
  have h := exists_smul_add_le_iff (fun i => A i k) (A *ᵥ x) z
  have h₁ : ∀ y : ℝ, y • (fun i => A i k) + A *ᵥ x = A *ᵥ (x + y • Pi.single k 1) := fun y => by
    rw [mulVec_add, mulVec_smul, mulVec_single_one, add_comm]
    rfl
  simp only [h₁] at h
  refine h.trans ?_
  refine forall_congr' fun r => ?_
  rcases r with i | ⟨i, j⟩
  · rw [combination_mulVec_inl, combination_mulVec_inl]
    rfl
  · rw [combination_mulVec_inr, combination_mulVec_inr]
    simp only [mulVec, eliminationMatrix, eliminationVector, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    rw [add_comm, add_comm (-_ * z _)]

/-- Fourier–Motzkin elimination for the projection along a coordinate axis (G. M. Ziegler,
*Lectures on Polytopes*, Theorem 1.4). -/
theorem coordProjection_halfspacePolyhedron [DecidableEq n] [Finite m] (A : Matrix m n ℝ)
    (z : m → ℝ) (k : n) :
    coordProjection k (A.halfspacePolyhedron z) =
      (eliminationMatrix A k).halfspacePolyhedron (eliminationVector A k z) ∩ {x | x k = 0} := by
  rw [coordProjection_eq_inter, coordElimination_halfspacePolyhedron]

end Elimination

section Count

variable {ι : Type*} [Finite ι]

theorem natCard_row (a : ι → ℝ) :
    Nat.card (Row a) =
      Nat.card {i // a i = 0} + Nat.card {i // 0 < a i} * Nat.card {i // a i < 0} := by
  rw [Nat.card_sum, Nat.card_prod]

theorem natCard_eq_add_add (a : ι → ℝ) :
    Nat.card ι =
      Nat.card {i // a i = 0} + Nat.card {i // 0 < a i} + Nat.card {i // a i < 0} := by
  classical
  cases nonempty_fintype ι
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_univ, ← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    rcases lt_trichotomy (a i) 0 with h | h | h <;> simp [h]
  · rw [Finset.disjoint_left]
    intro i
    simp only [Finset.mem_union, Finset.mem_filter_univ]
    rintro (h | h) h' <;> linarith
  · rw [Finset.disjoint_left]
    intro i
    simp only [Finset.mem_filter_univ]
    intro h h'
    linarith

/-- If all coefficients of the eliminated variable are nonzero, then `m` inequalities turn into at
most `⌊m² / 4⌋` inequalities. -/
theorem natCard_row_le_of_ne_zero (a : ι → ℝ) (ha : ∀ i, a i ≠ 0) :
    Nat.card (Row a) ≤ Nat.card ι ^ 2 / 4 := by
  have h0 : Nat.card {i // a i = 0} = 0 := by
    have : IsEmpty {i // a i = 0} := ⟨fun i => ha i i.2⟩
    exact Nat.card_of_isEmpty
  rw [natCard_row, natCard_eq_add_add a, h0, Nat.le_div_iff_mul_le (by norm_num)]
  zify
  nlinarith [sq_nonneg ((Nat.card {i // 0 < a i} : ℤ) - Nat.card {i // a i < 0})]

/-- One step of Fourier–Motzkin elimination turns a system of `m ≥ 4` inequalities into at most
`⌊m² / 4⌋` inequalities (G. M. Ziegler, *Lectures on Polytopes*, p. 39). -/
theorem natCard_row_le (a : ι → ℝ) (hm : 4 ≤ Nat.card ι) :
    Nat.card (Row a) ≤ Nat.card ι ^ 2 / 4 := by
  have h := natCard_eq_add_add a
  rw [natCard_row, Nat.le_div_iff_mul_le (by norm_num)]
  generalize Nat.card {i // a i = 0} = r at *
  generalize Nat.card {i // 0 < a i} = p at *
  generalize Nat.card {i // a i < 0} = q at *
  generalize Nat.card ι = m at *
  subst h
  have hr : r * 4 ≤ r * (r + 2 * (p + q)) := by
    rcases r.eq_zero_or_pos with rfl | hr
    · simp
    · exact Nat.mul_le_mul_left r (by omega)
  zify at *
  nlinarith [sq_nonneg ((p : ℤ) - q)]

/-- One step of Fourier–Motzkin elimination turns `m` inequalities into at most
`max m ⌊m² / 4⌋` inequalities. -/
theorem natCard_row_le_max (a : ι → ℝ) :
    Nat.card (Row a) ≤ max (Nat.card ι) (Nat.card ι ^ 2 / 4) := by
  rcases le_or_gt 4 (Nat.card ι) with hm | hm
  · exact (natCard_row_le a hm).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    have h := natCard_eq_add_add a
    rw [natCard_row]
    generalize Nat.card {i // 0 < a i} = p at *
    generalize Nat.card {i // a i < 0} = q at *
    have hp : p ≤ 3 := by omega
    have hq : q ≤ 3 := by omega
    have hpq : p * q ≤ p + q := by
      interval_cases p <;> interval_cases q <;> omega
    omega

/-- The bound `⌊m² / 4⌋` for the number of the inequalities after one step of the elimination is
attained for every `m`: half of the coefficients are positive and the others are negative. -/
theorem exists_natCard_row_eq (m : ℕ) :
    ∃ a : Fin m → ℝ, (∀ i, a i ≠ 0) ∧ Nat.card (Row a) = m ^ 2 / 4 := by
  classical
  refine ⟨fun i => if (i : ℕ) < m / 2 then 1 else -1, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · have h := natCard_eq_add_add fun i : Fin m => if (i : ℕ) < m / 2 then (1 : ℝ) else -1
    have h0 : Nat.card {i : Fin m // (if (i : ℕ) < m / 2 then (1 : ℝ) else -1) = 0} = 0 := by
      have : IsEmpty {i : Fin m // (if (i : ℕ) < m / 2 then (1 : ℝ) else -1) = 0} :=
        ⟨fun ⟨i, hi⟩ => by split_ifs at hi <;> norm_num at hi⟩
      exact Nat.card_of_isEmpty
    have hp : Nat.card {i : Fin m // 0 < (if (i : ℕ) < m / 2 then (1 : ℝ) else -1)} = m / 2 := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun i : Fin m => (i : ℕ) < m / 2)
        fun i => by split_ifs with hi <;> simp [hi]), Nat.card_eq_fintype_card,
        Fintype.card_subtype, Fin.card_filter_val_lt, min_eq_right (Nat.div_le_self m 2)]
    rw [natCard_row, h0, hp, zero_add]
    rw [h0, hp, Nat.card_fin, zero_add] at h
    generalize Nat.card _ = q at *
    obtain ⟨c, hc | hc⟩ := m.even_or_odd'
    · have h2 : m / 2 = c := by omega
      have hq : q = c := by omega
      rw [h2, hq, hc, show (2 * c) ^ 2 = c * c * 4 by ring, Nat.mul_div_cancel _ (by norm_num)]
    · have h2 : m / 2 = c := by omega
      have hq : q = c + 1 := by omega
      rw [h2, hq, hc, show (2 * c + 1) ^ 2 = c * (c + 1) * 4 + 1 by ring]
      omega

end Count

end TopComb.FourierMotzkin

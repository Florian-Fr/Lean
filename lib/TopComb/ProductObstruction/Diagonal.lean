module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Data.Finset.Range

/-!
# An obstruction to an abstract product decomposition of persistence modules

At the initial scale one side is a space of matrices and the other an algebraic
tensor product. A descending sequence of images detects the difference even
without specifying a candidate isomorphism.
-/

@[expose] public section

noncomputable section

open Finset
open scoped TensorProduct Classical

namespace TopComb.ProductObstruction

/-- Collapse the first `n+1` indices. -/
def collapse (n i : ℕ) : ℕ := if i ≤ n then 0 else i

variable (k : Type) [Field k]

/-- Pullback along a map of sets. -/
def pre {X Y : Type} (f : X → Y) : (Y → k) →ₗ[k] (X → k) where
  toFun a := a ∘ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Algebraic tensors on the two countable sets. -/
abbrev Tensors := (ℕ → k) ⊗[k] (ℕ → k)

/-- The projection on the tensor side at level `n`. -/
def tensorProj (n : ℕ) : Tensors k →ₗ[k] Tensors k :=
  TensorProduct.map (pre k (collapse n)) LinearMap.id

/-- The projection on functions on the product at level `n`. -/
def matrixProj (n : ℕ) : (ℕ × ℕ → k) →ₗ[k] (ℕ × ℕ → k) :=
  pre k (Prod.map (collapse n) id)

/-- Rows of the matrix represented by an algebraic tensor. -/
def row (i : ℕ) : Tensors k →ₗ[k] (ℕ → k) :=
  (TensorProduct.lid k (ℕ → k)).toLinearMap.comp
    (TensorProduct.map (LinearMap.proj i) LinearMap.id)

@[simp] theorem row_tmul (i : ℕ) (a b : ℕ → k) :
    row k i (a ⊗ₜ[k] b) = a i • b := by simp [row]

theorem row_proj (i n : ℕ) (x : Tensors k) :
    row k i (tensorProj k n x) = row k (collapse n i) x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [tensorProj, pre]
  | add x y hx hy => simp [hx, hy]

variable {k} in
theorem finite_rows [Finite k] (x : Tensors k) :
    (Set.range fun i => row k i x).Finite := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    exact (Set.finite_range fun c : k => c • b).subset (by
      rintro _ ⟨i, rfl⟩; exact ⟨a i, (row_tmul k i a b).symm⟩)
  | add x y hx hy =>
    refine ((hx.prod hy).image (fun z => z.1 + z.2)).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨(row k i x, row k i y), ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, (map_add _ _ _).symm⟩

/-- Finite diagonal tensors avoiding the zeroth row. -/
def diagonal (n : ℕ) : Tensors k :=
  ∑ i ∈ range n, (Pi.single (i+1) 1 : ℕ → k) ⊗ₜ[k] (Pi.single (i+1) 1 : ℕ → k)

theorem diagonal_step {n m : ℕ} (h : n ≤ m) :
    tensorProj k n (diagonal k m - diagonal k n) = diagonal k m - diagonal k n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have he : pre k (collapse n) (Pi.single (m+1) 1) = Pi.single (m+1) 1 := by
      ext i
      change (Pi.single (m+1) 1 : ℕ → k) (collapse n i) = _
      by_cases hi : i ≤ n
      · simp [collapse, hi, show i ≠ m + 1 by omega]
      simp [collapse, hi]
    rw [show diagonal k (m + 1) = diagonal k m +
      (Pi.single (m+1) 1 : ℕ → k) ⊗ₜ[k] (Pi.single (m+1) 1 : ℕ → k) by
      unfold diagonal; rw [sum_range_succ], add_sub_right_comm, map_add, ih]
    simp [tensorProj, he]

theorem row_zero (n : ℕ) : row k 0 (diagonal k n) = 0 := by
  rw [diagonal, map_sum]
  exact sum_eq_zero fun i _ => by simp

theorem row_diag {n i : ℕ} (hi : i < n) :
    row k (i+1) (diagonal k n) = Pi.single (i+1) 1 := by
  rw [diagonal, map_sum, sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp
  intro j _ hj
  simp [Ne.symm hj]

theorem diagonal_incomplete [Finite k] :
    ¬ ∃ x : Tensors k, ∀ n,
      tensorProj k n (x - diagonal k n) = x - diagonal k n := by
  rintro ⟨x, hx⟩
  have hr (i : ℕ) : row k (i+1) x - Pi.single (i+1) 1 = row k 0 x := by
    have h := congrArg (row k (i+1)) (hx (i+1)).symm
    rwa [row_proj, map_sub, row_diag k (Nat.lt_succ_self i),
      show collapse (i+1) (i+1) = 0 by simp [collapse], map_sub, row_zero, sub_zero] at h
  let U := Set.range fun i => row k i x
  have hfin : U.Finite := finite_rows x
  let f : ℕ → U := fun i => ⟨_, i+1, rfl⟩
  have hf : Function.Injective f := by
    intro i j h
    have he : row k (i+1) x = row k (j+1) x := congrArg Subtype.val h
    have h' := hr i
    rw [he, ← hr j] at h'
    have he' := congrFun (sub_right_injective h') (i+1)
    by_contra hn
    simp [hn] at he'
  have _ : Finite U := hfin
  have _ := Finite.of_injective f hf
  exact not_finite ℕ

theorem matrix_complete (a : ℕ → ℕ × ℕ → k)
    (ha : ∀ n m, n ≤ m → matrixProj k n (a m - a n) = a m - a n) :
    ∃ x, ∀ n, matrixProj k n (x - a n) = x - a n := by
  let x : ℕ × ℕ → k := fun p => a p.1 p - a p.1 (0, p.2)
  refine ⟨x, fun n => ?_⟩
  ext ⟨i, j⟩
  change x (collapse n i, j) - a n (collapse n i, j) = x (i,j) - a n (i,j)
  by_cases hi : i ≤ n
  · have hh := congrFun (ha i n hi) (i, j)
    change a n (collapse i i, j) - a i (collapse i i, j) = a n (i,j) - a i (i,j) at hh
    simp only [collapse, ite_eq_left hi, ite_eq_left le_rfl, x] at hh ⊢
    linear_combination -hh
  · simp [collapse, hi]

/-- Even a noncanonical family of isomorphisms cannot respect the image flags. -/
theorem no_equiv [Finite k] (e : Tensors k ≃ₗ[k] (ℕ × ℕ → k))
    (he : ∀ n x, tensorProj k n x = x ↔ matrixProj k n (e x) = e x) : False := by
  obtain ⟨z, hz⟩ := matrix_complete k (fun n => e (diagonal k n)) (by
    intro n m h
    rw [← map_sub]
    exact (he n _).mp (diagonal_step k h))
  exact diagonal_incomplete k ⟨e.symm z, fun n => (he n _).mpr
    (by rw [map_sub, LinearEquiv.apply_symm_apply]; exact hz n)⟩

end TopComb.ProductObstruction

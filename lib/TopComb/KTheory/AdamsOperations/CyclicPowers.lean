/-
Copyright (c) 2026 The TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Topology.Instances.Matrix

/-!
# Tensor powers of matrices and the isotypic parts of cyclic groups

For a finite set `α` and matrices `A_a`, `a ∈ α`, let `⊗_a A_a` be the tensor product, a matrix
indexed by functions on `α`. The permutations of `α` act on the tensor power by permutation
matrices. For the cyclic group `ℤ/p` and a unitary representation `U` by matrices, the isotypic
projections are `e_a = p⁻¹ ∑ₖ ζ^{-ak} U(k)`, `ζ = exp(2πi/p)`. This file contains the matrix
identities behind the construction of the Adams operations by cyclic powers.

* `TopComb.KTheory.tmul`, `TopComb.KTheory.permMat`: tensor products and permutation matrices;
* `TopComb.KTheory.IsCyclicRep`, `TopComb.KTheory.isotypic`: unitary representations of `ℤ/p` and
  their isotypic projections;
* `TopComb.KTheory.isotypic_eq_sum`: the isotypic projections of a diagonalized representation;
* `TopComb.KTheory.exists_phase`: a map from the nonconstant functions on `ℤ/p`, `p` prime, to
  `ℤ/p` which is equivariant for the translations.

## References

* M. F. Atiyah, *Power operations in K-theory*, Quart. J. Math. Oxford 17 (1966), 165–193.
-/

@[expose] public section

noncomputable section

namespace TopComb.KTheory

open Matrix Finset

/-! ### Tensor products of matrices -/

section Tensor

variable {α β ι κ μ : Type*} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ]

/-- The tensor product `⊗_a A_a` of a finite family of matrices, indexed by functions on `α`. -/
def tmul (A : α → Matrix κ ι ℂ) : Matrix (α → κ) (α → ι) ℂ := of fun i j ↦ ∏ a, A a (i a) (j a)

omit [Fintype ι] [Fintype κ] in
theorem tmul_apply (A : α → Matrix κ ι ℂ) (i j) : tmul A i j = ∏ a, A a (i a) (j a) := rfl

omit [Fintype ι] [Fintype κ] in
theorem tmul_mul_tmul [DecidableEq α] [Fintype μ] (A : α → Matrix κ μ ℂ) (B : α → Matrix μ ι ℂ) :
    tmul A * tmul B = tmul fun a ↦ A a * B a := by
  ext i j
  simp only [Matrix.mul_apply, tmul_apply, ← prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [Fintype ι] [Fintype κ] in
theorem conjTranspose_tmul (A : α → Matrix κ ι ℂ) : (tmul A)ᴴ = tmul fun a ↦ (A a)ᴴ := by
  ext i j
  simp [tmul_apply, conjTranspose_apply]

omit [Fintype ι] in
theorem tmul_one [DecidableEq ι] : tmul (fun _ : α ↦ (1 : Matrix ι ι ℂ)) = 1 := by
  classical
  ext i j
  simp only [tmul_apply, Matrix.one_apply, funext_iff]
  split_ifs with h
  · exact prod_eq_one fun a _ ↦ by rw [h a, ite_eq_left rfl]
  · push Not at h
    obtain ⟨a, ha⟩ := h
    exact prod_eq_zero (mem_univ a) (ite_eq_right ha)

omit [Fintype ι] [Fintype κ] in
theorem tmul_smul (r : α → ℂ) (A : α → Matrix κ ι ℂ) :
    tmul (fun a ↦ r a • A a) = (∏ a, r a) • tmul A := by
  ext i j
  simp [tmul_apply, prod_mul_distrib]

omit [Fintype ι] [Fintype κ] in
theorem tmul_eq_zero {A : α → Matrix κ ι ℂ} {a : α} (h : A a = 0) : tmul A = 0 := by
  ext i j
  exact prod_eq_zero (mem_univ a) (by rw [h]; rfl)

omit [Fintype ι] [Fintype κ] in
/-- The multinomial expansion of a tensor power. -/
theorem tmul_sum [DecidableEq α] {T : Type*} [Fintype T] (B : T → Matrix κ ι ℂ) :
    tmul (fun _ : α ↦ ∑ t, B t) = ∑ s : α → T, tmul fun a ↦ B (s a) := by
  ext i j
  simp only [tmul_apply, Matrix.sum_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [Fintype ι] [Fintype κ] in
theorem continuous_tmul {X : Type*} [TopologicalSpace X] {A : α → X → Matrix κ ι ℂ}
    (h : ∀ a, Continuous (A a)) : Continuous fun x ↦ tmul fun a ↦ A a x :=
  continuous_matrix fun _ _ ↦ continuous_finsetProd _ fun a _ ↦ (h a).matrix_elem _ _

/-! ### Permutation matrices -/

variable [DecidableEq ι]

/-- The matrix by which a permutation of `α` acts on the tensor power. -/
def permMat (ι : Type*) [DecidableEq ι] (σ : Equiv.Perm α) : Matrix (α → ι) (α → ι) ℂ :=
  of fun i j ↦ if i ∘ σ = j then 1 else 0

omit [Fintype ι] in
theorem permMat_apply (σ : Equiv.Perm α) (i j : α → ι) :
    permMat ι σ i j = if i ∘ σ = j then 1 else 0 := rfl

omit [Fintype ι] in
theorem permMat_one : permMat ι (1 : Equiv.Perm α) = 1 := by
  ext i j
  simp [permMat_apply, Matrix.one_apply]

theorem permMat_mul_apply [DecidableEq α] (σ : Equiv.Perm α) (M : Matrix (α → ι) μ ℂ) (i j) :
    (permMat ι σ * M) i j = M (i ∘ σ) j := by
  simp [Matrix.mul_apply, permMat_apply]

theorem mul_permMat_apply [DecidableEq α] (σ : Equiv.Perm α) (M : Matrix μ (α → ι) ℂ) (i j) :
    (M * permMat ι σ) i j = M i (j ∘ σ.symm) := by
  have h (k : α → ι) : k ∘ σ = j ↔ k = j ∘ σ.symm := by
    rw [Equiv.eq_comp_symm]
  simp [Matrix.mul_apply, permMat_apply, h]

theorem permMat_mul [DecidableEq α] (σ τ : Equiv.Perm α) :
    permMat ι σ * permMat ι τ = permMat ι (σ * τ) := by
  ext i j
  rw [permMat_mul_apply]
  rfl

omit [Fintype ι] in
theorem conjTranspose_permMat (σ : Equiv.Perm α) : (permMat ι σ)ᴴ = permMat ι σ⁻¹ := by
  ext i j
  have h : j ∘ σ = i ↔ i ∘ (σ⁻¹ : Equiv.Perm α) = j :=
    (Equiv.eq_comp_symm σ j i).symm.trans eq_comm
  simp only [conjTranspose_apply, permMat_apply, h]
  split_ifs <;> simp

theorem permMat_mul_tmul [DecidableEq α] [DecidableEq κ] (σ : Equiv.Perm α)
    (A : α → Matrix κ ι ℂ) :
    permMat κ σ * tmul A = tmul (fun a ↦ A (σ.symm a)) * permMat ι σ := by
  ext i j
  rw [permMat_mul_apply, mul_permMat_apply, tmul_apply, tmul_apply]
  exact (Fintype.prod_equiv σ _ _ fun a ↦ by simp)

end Tensor

/-! ### Isotypic projections -/

section Isotypic

variable {p : ℕ} [NeZero p] {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- The character `k ↦ exp(2πik/p)` of `ℤ/p`. -/
abbrev rootChar (p : ℕ) [NeZero p] : AddChar (ZMod p) ℂ := ZMod.stdAddChar

theorem star_rootChar (k : ZMod p) : star (rootChar p k) = rootChar p (-k) := by
  rw [rootChar, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

theorem sum_rootChar (b : ZMod p) : ∑ k, rootChar p (k * b) = if b = 0 then (p : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split_ifs <;> simp

/-- A unitary representation of `ℤ/p` by matrices. -/
structure IsCyclicRep (U : ZMod p → Matrix κ κ ℂ) : Prop where
  map_zero : U 0 = 1
  map_add k l : U (k + l) = U k * U l
  conjTranspose k : (U k)ᴴ = U (-k)

/-- The projection `e_a = p⁻¹ ∑ₖ ζ^{-ak} U(k)` onto the part of a representation of `ℤ/p` on which
the generator acts by `ζ^a`. -/
def isotypic (U : ZMod p → Matrix κ κ ℂ) (a : ZMod p) : Matrix κ κ ℂ :=
  (p : ℂ)⁻¹ • ∑ k, rootChar p (-(a * k)) • U k

variable {U : ZMod p → Matrix κ κ ℂ}

theorem IsCyclicRep.mul_isotypic (h : IsCyclicRep U) (l a : ZMod p) :
    U l * isotypic U a = rootChar p (a * l) • isotypic U a := by
  rw [isotypic, Matrix.mul_smul, smul_comm, Matrix.mul_sum, smul_sum (r := rootChar p (a * l))]
  refine congrArg ((p : ℂ)⁻¹ • ·) ?_
  refine Fintype.sum_equiv (Equiv.addLeft l) _ _ fun k ↦ ?_
  rw [Equiv.coe_addLeft, Matrix.mul_smul, ← h.map_add, smul_smul, ← AddChar.map_add_eq_mul]
  congr 2
  ring

theorem IsCyclicRep.isotypic_mul_isotypic (h : IsCyclicRep U) (a b : ZMod p) :
    isotypic U a * isotypic U b = if a = b then isotypic U a else 0 := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have h1 (k : ZMod p) : rootChar p (-(a * k)) • U k * isotypic U b =
      rootChar p (k * (b - a)) • isotypic U b := by
    rw [Matrix.smul_mul, h.mul_isotypic, smul_smul, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [isotypic, Matrix.smul_mul, Matrix.sum_mul, sum_congr rfl fun k _ ↦ h1 k, ← sum_smul,
    sum_rootChar, smul_smul]
  by_cases hab : a = b
  · rw [ite_eq_left (by rw [hab, sub_self]), ite_eq_left hab, inv_mul_cancel₀ hp, one_smul, hab,
      isotypic]
  · rw [ite_eq_right (sub_ne_zero.2 (Ne.symm hab)), ite_eq_right hab, mul_zero, zero_smul]

theorem IsCyclicRep.sum_isotypic (h : IsCyclicRep U) : ∑ a, isotypic U a = 1 := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  simp only [isotypic]
  rw [← smul_sum, sum_comm]
  have h1 (k : ZMod p) : ∑ a, rootChar p (-(a * k)) • U k =
      if k = 0 then (p : ℂ) • (1 : Matrix κ κ ℂ) else 0 := by
    rw [← sum_smul]
    have h2 := sum_rootChar (p := p) (-k)
    simp only [mul_neg, neg_eq_zero] at h2
    rw [h2]
    split_ifs with hk
    · rw [hk, h.map_zero]
    · rw [zero_smul]
  rw [sum_congr rfl fun k _ ↦ h1 k, sum_ite_eq' univ, ite_eq_left (mem_univ _), smul_smul,
    inv_mul_cancel₀ hp, one_smul]

theorem IsCyclicRep.conjTranspose_isotypic (h : IsCyclicRep U) (a : ZMod p) :
    (isotypic U a)ᴴ = isotypic U a := by
  rw [isotypic, conjTranspose_smul, conjTranspose_sum, star_inv₀, star_natCast]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun k ↦ ?_
  rw [conjTranspose_smul, h.conjTranspose, star_rootChar, Equiv.neg_apply, mul_neg]

/-- A representation is the sum of its isotypic parts. -/
theorem IsCyclicRep.eq_sum (h : IsCyclicRep U) (k : ZMod p) :
    U k = ∑ a, rootChar p (a * k) • isotypic U a := by
  rw [← sum_congr rfl fun a _ ↦ h.mul_isotypic k a, ← Matrix.mul_sum, h.sum_isotypic,
    Matrix.mul_one]

omit [Fintype κ] [DecidableEq κ] in
/-- **The isotypic projections of a diagonalized representation.** -/
theorem isotypic_eq_sum {S : Type*} [Fintype S] (u : S → Matrix κ κ ℂ) (f : S → ZMod p)
    (h : ∀ k, U k = ∑ s, rootChar p (f s * k) • u s) (a : ZMod p) :
    isotypic U a = ∑ s with f s = a, u s := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have h1 : ∑ k, rootChar p (-(a * k)) • U k = ∑ s, if f s = a then (p : ℂ) • u s else 0 := by
    simp only [h, smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← sum_smul]
    have h2 (k : ZMod p) : rootChar p (-(a * k)) * rootChar p (f s * k) =
        rootChar p (k * (f s - a)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [sum_congr rfl fun k _ ↦ h2 k, sum_rootChar]
    simp only [sub_eq_zero]
    split_ifs <;> simp
  rw [isotypic, h1, ← sum_filter, ← smul_sum, smul_smul, inv_mul_cancel₀ hp, one_smul]

omit [DecidableEq κ] [DecidableEq μ] in
/-- A map which intertwines two representations up to the character `ζ^{jk}` shifts the isotypic
parts by `j`. -/
theorem mul_isotypic_of_twist {U' : ZMod p → Matrix μ μ ℂ} {D : Matrix μ κ ℂ} {j : ZMod p}
    (h : ∀ k, D * U k = rootChar p (j * k) • (U' k * D)) (a : ZMod p) :
    D * isotypic U a = isotypic U' (a - j) * D := by
  rw [isotypic, isotypic, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine congrArg _ (sum_congr rfl fun k _ ↦ ?_)
  rw [Matrix.mul_smul, h, smul_smul, ← AddChar.map_add_eq_mul, Matrix.smul_mul]
  congr 2
  ring

omit [DecidableEq κ] [DecidableEq μ] in
theorem mul_isotypic_of_comm {U' : ZMod p → Matrix μ μ ℂ} {D : Matrix μ κ ℂ}
    (h : ∀ k, D * U k = U' k * D) (a : ZMod p) : D * isotypic U a = isotypic U' a * D := by
  simpa using mul_isotypic_of_twist (j := 0) (fun k ↦ by simp [h k]) a

end Isotypic

/-! ### The cyclic permutation of a tensor power -/

section Cyclic

variable (p : ℕ) [NeZero p] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The action of `ℤ/p` on a tensor power indexed by `ℤ/p` by translations. -/
def cyc (k : ZMod p) : Matrix (ZMod p → ι) (ZMod p → ι) ℂ := permMat ι (Equiv.addRight k)

theorem isCyclicRep_cyc : IsCyclicRep (cyc p ι) where
  map_zero := by
    rw [cyc, Equiv.addRight_zero]
    exact permMat_one
  map_add k l := by
    rw [cyc, cyc, cyc, permMat_mul]
    congr 1
    ext x
    simp [add_assoc, add_comm k l]
  conjTranspose k := by
    rw [cyc, cyc, conjTranspose_permMat]
    congr 1
    ext x
    simp [Equiv.Perm.inv_def]

variable {p ι} {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem cyc_mul_tmul (k : ZMod p) (A : ZMod p → Matrix κ ι ℂ) :
    cyc p κ k * tmul A = tmul (fun a ↦ A (a - k)) * cyc p ι k := by
  rw [cyc, permMat_mul_tmul]
  simp [cyc, sub_eq_add_neg]

/-- **The phase of a nonconstant function.** For a prime `p` there is a function `d` on the maps
`s : ℤ/p → T` with `d(s(· + k)) = d(s) - k` for nonconstant `s`. -/
theorem exists_phase [Fact p.Prime] (T : Type*) [DecidableEq T] : ∃ d : (ZMod p → T) → ZMod p,
    ∀ s, (¬ ∃ t, s = fun _ ↦ t) → ∀ k, d (fun a ↦ s (a + k)) = d s - k := by
  have hc {R R' : Set T} (e : R = R') (h : R.Nonempty) (h' : R'.Nonempty) : h.some = h'.some := by
    subst e
    rfl
  let F (s : ZMod p → T) : Finset (ZMod p) := {a | s a = (Set.range_nonempty s).some}
  refine ⟨fun s ↦ (∑ a ∈ F s, a) * (#(F s) : ZMod p)⁻¹, fun s hs k ↦ ?_⟩
  have h1 : F s = (F fun a ↦ s (a + k)).map (Equiv.addRight k).toEmbedding := by
    have h2 := hc ((Equiv.addRight k).surjective.range_comp s) (Set.range_nonempty _)
      (Set.range_nonempty _)
    ext a
    simp only [F, mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.addRight_symm,
      Equiv.coe_addRight, neg_add_cancel_right]
    rw [← h2]
    rfl
  have h3 : #(F fun a ↦ s (a + k)) = #(F s) := by rw [h1, card_map]
  have h4 : (#(F s) : ZMod p) ≠ 0 := by
    intro h
    have h5 := (ZMod.natCast_eq_zero_iff _ _).1 h
    rcases (Nat.eq_zero_or_pos #(F s)).imp_right (Nat.le_of_dvd · h5) with h6 | h6
    · obtain ⟨a, ha⟩ := (Set.range_nonempty s).some_mem
      have : a ∈ F s := by simpa [F] using ha
      rw [card_eq_zero.1 h6] at this
      exact absurd this (notMem_empty a)
    · refine hs ⟨(Set.range_nonempty s).some, funext fun a ↦ ?_⟩
      have h7 : F s = univ := (card_eq_iff_eq_univ _).1
        (le_antisymm (card_le_univ _) (by rwa [ZMod.card]))
      have h8 : a ∈ F s := h7 ▸ mem_univ a
      simpa [F] using h8
  have h9 : ∑ a ∈ F s, a = ∑ a ∈ F fun a ↦ s (a + k), a + #(F s) * k := by
    rw [h1, sum_map, card_map]
    simp [sum_add_distrib]
  simp only []
  rw [h3, h9, add_mul, mul_right_comm, mul_inv_cancel₀ h4, one_mul, add_sub_cancel_right]

end Cyclic

end TopComb.KTheory

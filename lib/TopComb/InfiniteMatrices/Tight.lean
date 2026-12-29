module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.SetTheory.Cardinal.Order
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Tight infinite matrices

A matrix over a division ring `K` with index sets `I` and `J` of any cardinality, all of whose rows
have finite support, is given by its rows `A : I → J →₀ K`. The product `A x` with a vector
`x : J → K` of any support is then defined. The matrix is *tight* if the system `A x = 0` of
homogeneous linear equations has only the trivial solution.

A vector `x : J → K` is the same as a linear functional on the space `J →₀ K` of vectors of finite
support, and `A x = 0` says that the functional vanishes on the rows. Tightness is therefore
equivalent to the statement that the rows of `A` span `J →₀ K`, and to left invertibility.

## Main definitions

* `TopComb.InfiniteMatrices.mulVec`, `TopComb.InfiniteMatrices.IsTight`,
  `TopComb.InfiniteMatrices.IsStubborn`, `TopComb.InfiniteMatrices.IsLoaded`.

## Main results

* `TopComb.InfiniteMatrices.isStubborn_iff`: the variable `x j` cannot be `1` in a solution of
  `A x = 0` if and only if the unit vector `e j` is a linear combination of rows.
* `TopComb.InfiniteMatrices.isTight_tfae`: tightness, `span (rows A) = J →₀ K` and left
  invertibility are equivalent.
* `TopComb.InfiniteMatrices.mk_le_mk_of_span_eq_top`: a linearly independent set in `J →₀ K` has at
  most the cardinality of a spanning set.
* `TopComb.InfiniteMatrices.exists_solution_of_forall_finset`: a system of linear equations is
  solvable if every finite subsystem is solvable (R. Cowen, W. Emerson).

## References

* R. Aharoni, H. Guo, *Tight infinite matrices*,
  [arXiv:2301.10312](https://arxiv.org/abs/2301.10312)
* R. Cowen, W. Emerson, *A compactness theorem for linear equations*, Studia Logica 57 (1996),
  355–357
-/

@[expose] public section

namespace TopComb.InfiniteMatrices

open Set Submodule

universe u v w

variable {I : Type u} {J : Type v} {K : Type w} [DivisionRing K]

/-- The product `A x` of a matrix `A` with rows of finite support and a vector `x`: its entry at `i`
is `∑ j, A i j * x j`. -/
def mulVec (A : I → J →₀ K) (x : J → K) (i : I) : K :=
  (A i).sum fun j a ↦ a * x j

/-- A matrix `A` with rows of finite support is *tight* if the system `A x = 0` has only the trivial
solution (arXiv:2301.10312, Definition 1.1). -/
def IsTight (A : I → J →₀ K) : Prop :=
  ∀ x : J → K, mulVec A x = 0 → x = 0

/-- A matrix `A` is *loaded* if there is an injection `φ` from the columns to the rows such that
`A (φ j) j ≠ 0` for all `j` (arXiv:2301.10312, Definition 1.3). -/
def IsLoaded (A : I → J →₀ K) : Prop :=
  ∃ φ : J → I, Function.Injective φ ∧ ∀ j, A (φ j) j ≠ 0

/-- The variable `x j` is *stubborn* if the system `A x = 0` has no solution with `x j = 1`
(arXiv:2301.10312, Section 2). -/
def IsStubborn (A : I → J →₀ K) (j : J) : Prop :=
  ¬ ∃ x : J → K, mulVec A x = 0 ∧ x j = 1

theorem mulVec_apply (A : I → J →₀ K) (x : J → K) (i : I) :
    mulVec A x i = Finsupp.linearCombination K x (A i) := by
  simp [mulVec, Finsupp.linearCombination_apply]

theorem mulVec_eq_zero_iff {A : I → J →₀ K} {x : J → K} :
    mulVec A x = 0 ↔ ∀ i, Finsupp.linearCombination K x (A i) = 0 := by
  simp [funext_iff, mulVec_apply]

/-- If `A x = 0`, then the functional given by `x` vanishes on the span of the rows. -/
theorem linearCombination_eq_zero_of_mem_span {A : I → J →₀ K} {x : J → K} (hx : mulVec A x = 0)
    {v : J →₀ K} (hv : v ∈ span K (range A)) : Finsupp.linearCombination K x v = 0 := by
  have : span K (range A) ≤ LinearMap.ker (Finsupp.linearCombination K x) := by
    rw [span_le]
    rintro _ ⟨i, rfl⟩
    exact mulVec_eq_zero_iff.1 hx i
  exact this hv

/-- A vector outside a subspace of `J →₀ K` is separated from it by a functional, which is given by
a vector `x : J → K`. -/
theorem exists_linearCombination_eq_one {U : Submodule K (J →₀ K)} {v : J →₀ K} (hv : v ∉ U) :
    ∃ x : J → K, Finsupp.linearCombination K x v = 1 ∧
      ∀ u ∈ U, Finsupp.linearCombination K x u = 0 := by
  obtain ⟨f, hf, hU⟩ := exists_le_ker_of_notMem hv
  have key : ∀ u, Finsupp.linearCombination K
      (fun j ↦ f (Finsupp.single j 1) * (f v)⁻¹) u = f u * (f v)⁻¹ := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_mul]
    | single j a =>
      rw [Finsupp.linearCombination_single, smul_eq_mul, ← mul_assoc, ← smul_eq_mul a, ← map_smul,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨_, by rw [key, mul_inv_cancel₀ hf], fun u hu ↦ ?_⟩
  rw [key, LinearMap.mem_ker.1 (hU hu), zero_mul]

/-- **Stubborn variables.** The system `A x = 0` has no solution with `x j = 1` if and only if the
unit vector `e j` is a finite linear combination of rows of `A`. This is Lemma 2.1 of
arXiv:2301.10312. -/
theorem isStubborn_iff (A : I → J →₀ K) (j : J) :
    IsStubborn A j ↔ Finsupp.single j 1 ∈ span K (range A) := by
  constructor
  · intro h
    by_contra hj
    obtain ⟨x, hx, hx'⟩ := exists_linearCombination_eq_one hj
    exact h ⟨x, mulVec_eq_zero_iff.2 fun i ↦ hx' _ (subset_span ⟨i, rfl⟩), by simpa using hx⟩
  · rintro h ⟨x, hx, hxj⟩
    have := linearCombination_eq_zero_of_mem_span hx h
    simp [hxj] at this

/-- Tightness is equivalent to all variables being stubborn. -/
theorem isTight_iff_forall_isStubborn (A : I → J →₀ K) :
    IsTight A ↔ ∀ j, IsStubborn A j := by
  refine ⟨fun h j ⟨x, hx, hxj⟩ ↦ by simp [h x hx] at hxj, fun h x hx ↦ funext fun j ↦ ?_⟩
  simpa using linearCombination_eq_zero_of_mem_span hx ((isStubborn_iff A j).1 (h j))

/-- A matrix with rows of finite support is tight if and only if its rows span the space of vectors
of finite support (arXiv:2301.10312, Theorem 2.2). -/
theorem isTight_iff_span_eq_top (A : I → J →₀ K) :
    IsTight A ↔ span K (range A) = ⊤ := by
  rw [isTight_iff_forall_isStubborn]
  simp_rw [isStubborn_iff]
  refine ⟨fun h ↦ ?_, fun h j ↦ h ▸ mem_top⟩
  rw [eq_top_iff, ← Finsupp.basisSingleOne.span_eq (R := K), span_le]
  rintro _ ⟨j, rfl⟩
  simpa using h j

/-- **Conditions equivalent to tightness.** For a matrix `A` with rows of finite support the
following are equivalent: `A` is tight; the rows of `A` span the space of vectors of finite support;
`A` has a left inverse `Z` with rows of finite support. This is Theorem 2.2 of arXiv:2301.10312. -/
theorem isTight_tfae [DecidableEq J] (A : I → J →₀ K) :
    [IsTight A,
      span K (range A) = ⊤,
      ∃ Z : J → I →₀ K, ∀ l k, ((Z l).sum fun i z ↦ z * A i k) = if l = k then 1 else 0].TFAE := by
  have hsum : ∀ (c : I →₀ K) (k : J),
      (c.sum fun i z ↦ z * A i k) = Finsupp.linearCombination K A c k := by
    intro c k
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  tfae_have 1 ↔ 2 := isTight_iff_span_eq_top A
  tfae_have 2 → 3 := by
    intro h
    have : ∀ j : J, ∃ c : I →₀ K, Finsupp.linearCombination K A c = Finsupp.single j 1 :=
      fun j ↦ Finsupp.mem_span_range_iff_exists_finsupp.1 (h ▸ mem_top)
    choose Z hZ using this
    exact ⟨Z, fun l k ↦ by rw [hsum, hZ, Finsupp.single_apply]⟩
  tfae_have 3 → 1 := by
    rintro ⟨Z, hZ⟩
    rw [isTight_iff_forall_isStubborn]
    intro j
    rw [isStubborn_iff]
    refine Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨Z j, ?_⟩
    ext k
    rw [Finsupp.single_apply, ← hZ, hsum]
    rfl
  tfae_finish

/-- If `S` spans the space of vectors of finite support and `L` is linearly independent, then
`|L| ≤ |S|`. This is Lemma 2.4 of arXiv:2301.10312. -/
theorem mk_le_mk_of_span_eq_top {S L : Set (J →₀ K)} (hS : span K S = ⊤)
    (hL : LinearIndepOn K id L) : Cardinal.mk L ≤ Cardinal.mk S := by
  refine hL.cardinal_le_rank.trans ?_
  rw [← rank_top, ← hS]
  exact rank_span_le S

/-- **Compactness for linear equations** (R. Cowen, W. Emerson). A system of linear equations
`∑ j, A i j * x j = b i`, each in finitely many variables, is solvable if every finite subsystem is
solvable. This is Theorem 1.7 of arXiv:2301.10312. -/
theorem exists_solution_of_forall_finset (A : I → J →₀ K) (b : I → K)
    (h : ∀ s : Finset I, ∃ x : J → K, ∀ i ∈ s, mulVec A x i = b i) :
    ∃ x : J → K, mulVec A x = b := by
  by_cases hmem : ((0, 1) : (J →₀ K) × K) ∈ span K (range fun i ↦ (A i, b i))
  · obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
    obtain ⟨x, hx⟩ := h c.support
    have h1 := congrArg ((Finsupp.linearCombination K x).coprod (-LinearMap.id)) hc
    simp only [Finsupp.sum, map_sum, map_smul, LinearMap.coprod_apply] at h1
    rw [Finset.sum_eq_zero fun i hi ↦ ?_] at h1
    · simp at h1
    · simp [← mulVec_apply, hx i hi]
  · obtain ⟨f, hf, hU⟩ := exists_le_ker_of_notMem hmem
    have key : ∀ u, Finsupp.linearCombination K
        (fun j ↦ -(f (Finsupp.single j 1, 0) * (f (0, 1))⁻¹)) u = -(f (u, 0) * (f (0, 1))⁻¹) := by
      intro u
      induction u using Finsupp.induction_linear with
      | zero => simp [show ((0, 0) : (J →₀ K) × K) = 0 from rfl]
      | add a b ha hb =>
        rw [map_add, ha, hb, ← neg_add, ← add_mul, ← map_add, Prod.mk_add_mk, add_zero]
      | single j a =>
        rw [Finsupp.linearCombination_single, smul_eq_mul, mul_neg, ← mul_assoc, ← smul_eq_mul a,
          ← map_smul, Prod.smul_mk, Finsupp.smul_single, smul_eq_mul, mul_one, smul_zero]
    refine ⟨fun j ↦ -(f (Finsupp.single j 1, 0) * (f (0, 1))⁻¹), funext fun i ↦ ?_⟩
    rw [mulVec_apply, key]
    have h0 : f (A i, b i) = 0 := hU (subset_span ⟨i, rfl⟩)
    have h1 : (A i, b i) = (A i, 0) + b i • ((0, 1) : (J →₀ K) × K) := by simp
    rw [h1, map_add, map_smul, smul_eq_mul, add_eq_zero_iff_eq_neg] at h0
    rw [h0, neg_mul, neg_neg, mul_assoc, mul_inv_cancel₀ hf, mul_one]

end TopComb.InfiniteMatrices

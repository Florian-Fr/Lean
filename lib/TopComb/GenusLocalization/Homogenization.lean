module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.CharZero.Defs

/-!
# Homogeneous polynomials over a graded algebra

Let `A` be a commutative graded algebra over a field of characteristic zero, for example the even
cohomology of a component `F` of the fixed set of a circle action. In `A[U]` let `U` have degree
one. A homogeneous polynomial is determined by its value at `U = 2`, and every element of `A`
without components above the degree `d` is the value of a homogeneous polynomial of degree `d`.

* `TopComb.GenusLocalization.IsHomogeneousPoly`: homogeneous polynomials of a total degree;
* `TopComb.GenusLocalization.IsHomogeneousPoly.eq_of_eval_two_eq`: the value at `2` determines a
  homogeneous polynomial;
* `TopComb.GenusLocalization.exists_quotient`: if the degrees of `A` are at most `f`, then a
  homogeneous quotient `G / E` times a power of `U / 2` is a polynomial `B` as soon as its degree is
  `f`, and the coefficient of `U⁰` in `B` is the component of degree `f` of `E(2)⁻¹ G(2)`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace TopComb.GenusLocalization

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] (𝒜 : ℕ → Submodule K A)

/-- The polynomial `P ∈ A[U]` is homogeneous of total degree `d`, where `U` has degree one: the
coefficient of `Uⁱ` has degree `d - i`, and it vanishes for `i > d`. -/
structure IsHomogeneousPoly (d : ℕ) (P : A[X]) : Prop where
  coeff_mem : ∀ i ≤ d, P.coeff i ∈ 𝒜 (d - i)
  coeff_eq_zero : ∀ i, d < i → P.coeff i = 0

namespace IsHomogeneousPoly

variable {𝒜} {d e : ℕ} {P Q : A[X]}

theorem natDegree_le (h : IsHomogeneousPoly 𝒜 d P) : P.natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦ h.coeff_eq_zero i hi

theorem sub (h : IsHomogeneousPoly 𝒜 d P) (h' : IsHomogeneousPoly 𝒜 d Q) :
    IsHomogeneousPoly 𝒜 d (P - Q) :=
  ⟨fun i hi ↦ by rw [coeff_sub]; exact (𝒜 _).sub_mem (h.coeff_mem i hi) (h'.coeff_mem i hi),
    fun i hi ↦ by rw [coeff_sub, h.coeff_eq_zero i hi, h'.coeff_eq_zero i hi, sub_zero]⟩

theorem sum {ι : Type*} (s : Finset ι) {P : ι → A[X]}
    (h : ∀ i ∈ s, IsHomogeneousPoly 𝒜 d (P i)) : IsHomogeneousPoly 𝒜 d (∑ i ∈ s, P i) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;> rw [finsetSum_coeff]
  · exact Submodule.sum_mem _ fun j hj ↦ (h j hj).coeff_mem i hi
  · exact Finset.sum_eq_zero fun j hj ↦ (h j hj).coeff_eq_zero i hi

variable [GradedAlgebra 𝒜]

theorem mul (h : IsHomogeneousPoly 𝒜 d P) (h' : IsHomogeneousPoly 𝒜 e Q) :
    IsHomogeneousPoly 𝒜 (d + e) (P * Q) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;> rw [coeff_mul]
  · refine Submodule.sum_mem _ fun x hx ↦ ?_
    have hx := Finset.mem_antidiagonal.1 hx
    by_cases h1 : x.1 ≤ d
    · by_cases h2 : x.2 ≤ e
      · rw [show d + e - i = (d - x.1) + (e - x.2) by omega]
        exact SetLike.mul_mem_graded (h.coeff_mem _ h1) (h'.coeff_mem _ h2)
      · rw [h'.coeff_eq_zero _ (not_le.1 h2), mul_zero]
        exact zero_mem _
    · rw [h.coeff_eq_zero _ (not_le.1 h1), zero_mul]
      exact zero_mem _
  · refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx := Finset.mem_antidiagonal.1 hx
    by_cases h1 : x.1 ≤ d
    · rw [h'.coeff_eq_zero _ (by omega), mul_zero]
    · rw [h.coeff_eq_zero _ (not_le.1 h1), zero_mul]

theorem one : IsHomogeneousPoly 𝒜 0 (1 : A[X]) :=
  ⟨fun i hi ↦ by
    obtain rfl := Nat.le_zero.1 hi
    rw [coeff_one, ite_eq_left rfl]
    exact SetLike.one_mem_graded 𝒜, fun i hi ↦ by rw [coeff_one, ite_eq_right hi.ne']⟩

theorem prod {ι : Type*} (s : Finset ι) {d : ι → ℕ} {P : ι → A[X]}
    (h : ∀ i ∈ s, IsHomogeneousPoly 𝒜 (d i) (P i)) :
    IsHomogeneousPoly 𝒜 (∑ i ∈ s, d i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact one
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

omit [GradedAlgebra 𝒜] in
/-- The polynomial `a (c U)ⁿ` for `a` of degree `i` and a scalar `c`. -/
theorem C_mul_X_pow {i : ℕ} {a : A} (ha : a ∈ 𝒜 i) (c : K) (n : ℕ) :
    IsHomogeneousPoly 𝒜 (i + n) (C a * (C (algebraMap K A c) * X) ^ n) := by
  have h : C a * (C (algebraMap K A c) * X) ^ n = C (c ^ n • a) * X ^ n := by
    rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, ← map_pow, Algebra.smul_def, mul_comm a]
  rw [h]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩ <;> rw [coeff_C_mul_X_pow]
  · split_ifs with hn
    · rw [hn, Nat.add_sub_cancel]
      exact (𝒜 i).smul_mem _ ha
    · exact zero_mem _
  · rw [ite_eq_right (by omega)]

variable [CharZero K]

/-- A homogeneous polynomial with the value `0` at `U = 2` is zero. -/
theorem eq_zero_of_eval_two (h : IsHomogeneousPoly 𝒜 d P) (h0 : P.eval 2 = 0) : P = 0 := by
  ext i
  rw [coeff_zero]
  by_cases hi : i ≤ d
  · have h1 (j : ℕ) : P.coeff j * 2 ^ j = (2 ^ j : K) • P.coeff j := by
      rw [Algebra.smul_def, map_pow, map_ofNat, mul_comm]
    have h2 (j : ℕ) (hj : j ≤ d) : P.coeff j * 2 ^ j ∈ 𝒜 (d - j) := by
      rw [h1]
      exact (𝒜 _).smul_mem _ (h.coeff_mem j hj)
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le h.natDegree_le)] at h0
    have h3 := congrArg (GradedRing.proj 𝒜 (d - i)) h0
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))] at h3
    · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 (h2 i hi), h1] at h3
      rw [← one_smul K (P.coeff i), ← inv_mul_cancel₀ (pow_ne_zero i (two_ne_zero (α := K))),
        mul_smul, h3, smul_zero]
    · intro j hj hij
      have hj : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_ne 𝒜 (h2 j hj) (by omega)
  · exact h.coeff_eq_zero i (not_le.1 hi)

/-- **A homogeneous polynomial is determined by its value at** `U = 2`. -/
theorem eq_of_eval_two_eq (h : IsHomogeneousPoly 𝒜 d P) (h' : IsHomogeneousPoly 𝒜 d Q)
    (h2 : P.eval 2 = Q.eval 2) : P = Q :=
  sub_eq_zero.1 ((h.sub h').eq_zero_of_eval_two (by rw [eval_sub, h2, sub_self]))

end IsHomogeneousPoly

variable [CharZero K]

variable (K A) in
theorem algebraMap_half_mul_two : algebraMap K A 2⁻¹ * 2 = 1 := by
  rw [← map_ofNat (algebraMap K A) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]

variable [GradedAlgebra 𝒜]

/-- **Homogenization.** If the degrees of `A` are at most `f`, then every element `x` of `A` is the
value at `U = 2` of a homogeneous polynomial of total degree `f`, whose coefficient of `U⁰` is the
component of `x` of degree `f`. -/
theorem exists_homogenization {f : ℕ} (hA : ∀ i, f < i → ∀ a ∈ 𝒜 i, a = 0) (x : A) :
    ∃ B : A[X], IsHomogeneousPoly 𝒜 f B ∧ B.eval 2 = x ∧ B.coeff 0 = GradedRing.proj 𝒜 f x := by
  have hy (i : ℕ) : GradedRing.proj 𝒜 i x ∈ 𝒜 i := by
    rw [GradedRing.proj_apply]
    exact SetLike.coe_mem _
  refine ⟨∑ i ∈ Finset.range (f + 1),
    C (GradedRing.proj 𝒜 i x) * (C (algebraMap K A 2⁻¹) * X) ^ (f - i),
    .sum _ fun i hi ↦ ?_, ?_, ?_⟩
  · have h := IsHomogeneousPoly.C_mul_X_pow (hy i) (2⁻¹ : K) (f - i)
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))] at h
  · rw [eval_finsetSum]
    trans ∑ i ∈ Finset.range (f + 1), GradedRing.proj 𝒜 i x
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eval_mul, eval_pow, eval_mul, eval_C, eval_C, eval_X, algebraMap_half_mul_two, one_pow,
        mul_one]
    · classical
      conv_rhs => rw [← DirectSum.sum_support_decompose 𝒜 x]
      symm
      refine Finset.sum_subset (fun i hi ↦ ?_) fun i _ hi ↦ ?_
      · refine Finset.mem_range.2 (Nat.lt_succ_iff.2 (not_lt.1 fun h ↦ ?_))
        exact DFinsupp.mem_support_iff.1 hi (Subtype.ext (hA i h _ (SetLike.coe_mem _)))
      · by_contra h
        exact hi (DFinsupp.mem_support_iff.2 fun h' ↦ h (congrArg Subtype.val h'))
  · rw [finsetSum_coeff, Finset.sum_eq_single_of_mem f (Finset.self_mem_range_succ f)]
    · rw [Nat.sub_self, pow_zero, mul_one, coeff_C_zero]
    · intro i hi hif
      have hi : i < f + 1 := Finset.mem_range.1 hi
      rw [coeff_C_mul, mul_pow, ← C_pow, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega),
        mul_zero, mul_zero]

/-- **Quotients of homogeneous polynomials.** Suppose that the degrees of `A` are at most `f`, let
`E` and `G` be homogeneous polynomials of degrees `r` and `j` with `f + r = j + q`, and let `E(2)`
be invertible. Then there is a homogeneous polynomial `B` of degree `f` with
`B E = G (U / 2)^q`, whose coefficient of `U⁰` is the component of degree `f` of `E(2)⁻¹ G(2)`. -/
theorem exists_quotient {f r j q : ℕ} (hA : ∀ i, f < i → ∀ a ∈ 𝒜 i, a = 0) {E G : A[X]}
    (hE : IsHomogeneousPoly 𝒜 r E) (hG : IsHomogeneousPoly 𝒜 j G) (hq : f + r = j + q)
    (hu : IsUnit (E.eval 2)) :
    ∃ B : A[X], IsHomogeneousPoly 𝒜 f B ∧ B * E = G * (C (algebraMap K A 2⁻¹) * X) ^ q ∧
      B.coeff 0 = GradedRing.proj 𝒜 f (Ring.inverse (E.eval 2) * G.eval 2) := by
  obtain ⟨B, hB, h1, h2⟩ := exists_homogenization 𝒜 hA (Ring.inverse (E.eval 2) * G.eval 2)
  refine ⟨B, hB, (hB.mul hE).eq_of_eval_two_eq ?_ ?_, h2⟩
  · have h3 := IsHomogeneousPoly.C_mul_X_pow (SetLike.one_mem_graded 𝒜) (2⁻¹ : K) q
    rw [map_one, one_mul, zero_add] at h3
    rw [hq]
    exact hG.mul h3
  · rw [eval_mul, h1, eval_mul, eval_pow, eval_mul, eval_C, eval_X, algebraMap_half_mul_two,
      one_pow, mul_one, mul_right_comm, Ring.inverse_mul_cancel _ hu, one_mul]

end TopComb.GenusLocalization

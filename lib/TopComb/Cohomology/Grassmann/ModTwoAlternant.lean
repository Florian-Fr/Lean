module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public section

/-!
# Cup-power calculations in the mod-two alternant quotient

This is the polynomial calculation with the staircase alternant and the truncation
`Xᵢ^n = 0`. The first elementary symmetric polynomial vanishes to the next power of
two in every rank. In two variables its exact height in this quotient is two less
than that power of two. The same exact height holds in the quotient by the two
complete homogeneous relations.
-/

noncomputable section

namespace TopComb.Geometry.ModTwoAlternant

open MvPolynomial Finset TauCeti

abbrev Roots (k : ℕ) := MvPolynomial (Fin k) (ZMod 2)

/-- Truncate each variable at exponent `n`. -/
@[expose] def truncation (k n : ℕ) : Ideal (Roots k) :=
  Ideal.span (Set.range fun i : Fin k => X i ^ n)

theorem mem_truncation {k n : ℕ} {f : Roots k} :
    f ∈ truncation k n ↔ ∀ d ∈ f.support, ∃ i, n ≤ d i := by
  rw [truncation, show (Set.range fun i : Fin k => (X i : Roots k) ^ n) =
    (fun d => monomial d (1 : ZMod 2)) '' Set.range (fun i : Fin k => Finsupp.single i n) by
      simp only [X_pow_eq_monomial, ← Set.range_comp]; rfl]
  rw [mem_ideal_span_monomial_image]
  simp only [Set.mem_range, exists_exists_eq_and, Finsupp.single_le_iff]

/-- The truncation after multiplication by the staircase alternant. -/
@[expose] def annihilator (k n : ℕ) : Ideal (Roots k) :=
  (truncation k n).colon {alternant (Fin k) (ZMod 2) (fun i => k - 1 - i)}

theorem mem_annihilator {k n : ℕ} {f : Roots k} :
    f ∈ annihilator k n ↔
      f * alternant (Fin k) (ZMod 2) (fun i => k - 1 - i) ∈ truncation k n :=
  Submodule.mem_colon_singleton

theorem sum_X_pow_mem_truncation (k n s : ℕ) (hn : n ≤ 2 ^ s) :
    (∑ i, (X i : Roots k)) ^ (2 ^ s) ∈ truncation k n := by
  rw [sum_pow_char_pow (p := 2)]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [← Nat.sub_add_cancel hn, pow_add]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- The next power of two gives a vanishing bound in any rank. -/
theorem sum_X_pow_mem_annihilator (k n s : ℕ) (hn : n ≤ 2 ^ s) :
    (∑ i, (X i : Roots k)) ^ (2 ^ s) ∈ annihilator k n :=
  Submodule.mem_colon_singleton.mpr
    (Ideal.mul_mem_right _ _ (sum_X_pow_mem_truncation k n s hn))

private theorem choose_pow_two_sub_one (s j : ℕ) (hj : j < 2 ^ s) :
    (((2 ^ s - 1 : ℕ).choose j : ℕ) : ZMod 2) = 1 := by
  induction s generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [this]
  | succ s ih =>
    have hpos : 0 < 2 ^ s := pow_pos (by decide) _
    have hpow : 2 ^ (s + 1) - 1 = 2 * (2 ^ s - 1) + 1 := by
      rw [pow_succ]
      omega
    have hdiv : j / 2 < 2 ^ s := by rw [pow_succ] at hj; omega
    have hmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rw [hpow]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    refine (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)).trans ?_
    rw [show (2 * (2 ^ s - 1) + 1) % 2 = 1 by omega,
      show (2 * (2 ^ s - 1) + 1) / 2 = 2 ^ s - 1 by omega]
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp (ih (j / 2) hdiv)
    rcases hmod with h0 | h1
    · simpa [h0] using h
    · simpa [h1] using h

private theorem staircase_two :
    alternant (Fin 2) (ZMod 2) (fun i => 2 - 1 - i) = X 0 + X 1 := by
  rw [alternant_def, Matrix.det_fin_two]
  simpa using (sub_eq_add_neg (X 0 : Roots 2) (X 1)).trans
    (congrArg (fun z : Roots 2 => X 0 + z) (CharTwo.neg_eq _))

private theorem sum_X_two_pow_mul_staircase (m : ℕ) :
    (∑ i, (X i : Roots 2)) ^ m * alternant (Fin 2) (ZMod 2) (fun i => 2 - 1 - i) =
      (X 0 + X 1) ^ (m + 1) := by
  rw [staircase_two, Fin.sum_univ_two, pow_succ]

/-- For two variables the power one below the general bound already vanishes. -/
theorem sum_X_pow_mem_annihilator_two (n s : ℕ) (hn : n ≤ 2 ^ (s + 1)) :
    (∑ i, (X i : Roots 2)) ^ (2 ^ (s + 1) - 1) ∈ annihilator 2 n := by
  apply Submodule.mem_colon_singleton.mpr
  simp only [smul_eq_mul]
  rw [sum_X_two_pow_mul_staircase, Nat.sub_add_cancel (Nat.one_le_two_pow)]
  simpa only [Fin.sum_univ_two] using sum_X_pow_mem_truncation 2 n (s + 1) hn

/-- In two variables the preceding power has a surviving coefficient at exponents
`(2^s, 2^s - 1)`. -/
theorem sum_X_pow_notMem_annihilator_two (n s : ℕ) (hn : 2 ^ s < n) :
    (∑ i, (X i : Roots 2)) ^ (2 ^ (s + 1) - 2) ∉ annihilator 2 n := by
  intro h
  have hm := Submodule.mem_colon_singleton.mp h
  simp only [smul_eq_mul] at hm
  rw [sum_X_two_pow_mul_staircase,
    show 2 ^ (s + 1) - 2 + 1 = 2 ^ (s + 1) - 1 by
      have hp : 0 < 2 ^ s := pow_pos (by decide) _
      rw [pow_succ]
      omega] at hm
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 (2 ^ s) + Finsupp.single 1 (2 ^ s - 1)
  have hi : 2 ^ s < 2 ^ (s + 1) := by
    rw [pow_succ]
    have hp : 0 < 2 ^ s := pow_pos (by decide) _
    omega
  have hi' : 2 ^ s ≤ 2 ^ (s + 1) - 1 := by omega
  have hc : (((X 0 + X 1) : Roots 2) ^ (2 ^ (s + 1) - 1)).coeff d = 1 := by
    rw [add_pow, coeff_sum, Finset.sum_eq_single (2 ^ s)]
    · have he : 2 ^ (s + 1) - 1 - 2 ^ s = 2 ^ s - 1 := by rw [pow_succ]; omega
      simp only [X_pow_eq_monomial, monomial_mul_monomial, mul_one, he]
      rw [← C_eq_natCast, mul_comm, coeff_C_mul, coeff_monomial,
        ite_eq_left (show _ = d from rfl), mul_one]
      exact choose_pow_two_sub_one _ _ hi
    · intro j _ hj
      have hne : Finsupp.single (0 : Fin 2) j +
          Finsupp.single 1 (2 ^ (s + 1) - 1 - j) ≠ d := by
        intro hd
        exact hj (by simpa [d, Finsupp.single_apply] using DFunLike.congr_fun hd 0)
      simp only [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
      rw [← C_eq_natCast, mul_comm, coeff_C_mul, coeff_monomial, ite_eq_right hne, mul_zero]
    · exact fun h => (h (Finset.mem_range.mpr (by omega))).elim
  obtain ⟨i, hi⟩ := mem_truncation.mp hm d (mem_support_iff.mpr (by rw [hc]; exact one_ne_zero))
  fin_cases i <;> simp [d] at hi <;> omega

/-- For `2^s < n ≤ 2^(s+1)`, the sum of the two variables survives through degree
`2^(s+1) - 2` in the mod-two alternant quotient. -/
theorem sum_X_pow_ne_zero_iff_two {n s : ℕ} (hlo : 2 ^ s < n) (hhi : n ≤ 2 ^ (s + 1))
    (m : ℕ) :
    (Ideal.Quotient.mk (annihilator 2 n) (∑ i, (X i : Roots 2))) ^ m ≠ 0 ↔
      m ≤ 2 ^ (s + 1) - 2 := by
  rw [← map_pow, ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  have hp : 0 < 2 ^ s := pow_pos (by decide) _
  have hstep : 2 ^ (s + 1) - 2 + 1 = 2 ^ (s + 1) - 1 := by
    rw [pow_succ]
    omega
  constructor
  · intro h
    by_contra! hm
    apply h
    have hle : 2 ^ (s + 1) - 1 ≤ m := by omega
    rw [← Nat.sub_add_cancel hle, pow_add]
    exact Ideal.mul_mem_left _ _ (sum_X_pow_mem_annihilator_two n s hhi)
  · intro hm h
    apply sum_X_pow_notMem_annihilator_two n s hlo
    rw [← Nat.sub_add_cancel hm, pow_add]
    exact Ideal.mul_mem_left _ _ h

/-! ### The complete homogeneous relations in rank two -/

local notation "x" => (X 0 : Roots 2)
local notation "y" => (X 1 : Roots 2)
local notation "H" => hsymm (Fin 2) (ZMod 2)

private theorem X_add_X_ne_zero : x + y ≠ 0 := by
  intro h
  have hc := congrArg (fun p : Roots 2 => p.coeff (Finsupp.single 0 1)) h
  have hd : Finsupp.single (1 : Fin 2) (1 : ℕ) ≠ Finsupp.single 0 1 := by
    intro h
    have hv := DFunLike.congr_fun h 0
    simp at hv
  simp [AddMonoidAlgebra.coeff_add, coeff_X, hd] at hc

private theorem add_mul_hsymm (d : ℕ) : (x + y) * H d = x ^ (d + 1) + y ^ (d + 1) := by
  have he : H d = ∑ i ∈ range (d + 1), x ^ i * y ^ (d - i) := by
    have hh := eval_hsymm_fin_two (R := Roots 2) X d
    rwa [← map_hsymm (Fin 2) (ZMod 2) d (C : ZMod 2 →+* Roots 2), ← eval₂_eq_eval_map, eval₂_eta] at hh
  rw [he, mul_comm]
  simpa only [Nat.add_sub_cancel, sub_eq_add_neg, CharTwo.neg_eq] using geom_sum₂_mul x y (d + 1)

private theorem hsymm_two_step (d : ℕ) : H (d + 2) = (x + y) * H (d + 1) - x * y * H d := by
  apply mul_left_cancel₀ X_add_X_ne_zero
  rw [add_mul_hsymm, mul_sub, mul_left_comm (x + y) (x + y), add_mul_hsymm,
    mul_left_comm (x + y) (x * y), add_mul_hsymm]
  ring

/-- Complete homogeneous relations in the two-root presentation for ambient dimension `n`.
The geometric comparison with real Grassmannian cohomology is a separate step. -/
@[expose] def completeRelationsTwo (n : ℕ) : Ideal (Roots 2) :=
  Ideal.span {H (n - 1), H n}

theorem completeRelationsTwo_le_annihilator (n : ℕ) (hn : 0 < n) :
    completeRelationsTwo n ≤ annihilator 2 n := by
  rw [completeRelationsTwo, Ideal.span_le]
  intro f hf
  have hs (i : Fin 2) (a : ℕ) (ha : n ≤ a) : (X i : Roots 2) ^ a ∈ truncation 2 n := by
    rw [← Nat.sub_add_cancel ha, pow_add]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  rcases hf with h | h
  · change f = H (n - 1) at h
    subst f
    apply Submodule.mem_colon_singleton.mpr
    change H (n - 1) * _ ∈ _
    rw [staircase_two, mul_comm, add_mul_hsymm, Nat.sub_add_cancel hn]
    exact Ideal.add_mem _ (hs 0 _ le_rfl) (hs 1 _ le_rfl)
  · obtain rfl : f = H n := h
    apply Submodule.mem_colon_singleton.mpr
    change H n * _ ∈ _
    rw [staircase_two, mul_comm, add_mul_hsymm]
    exact Ideal.add_mem _ (hs 0 _ (Nat.le_succ _)) (hs 1 _ (Nat.le_succ _))

private theorem hsymm_mem_completeRelationsTwo (n : ℕ) (hn : 0 < n) (d : ℕ) :
    H (n - 1 + d) ∈ completeRelationsTwo n := by
  induction d using Nat.twoStepInduction with
  | zero =>
    simp only [add_zero, completeRelationsTwo]
    exact Ideal.subset_span (Set.mem_insert _ _)
  | one =>
    rw [Nat.sub_add_cancel hn]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  | more d ih ih' =>
    rw [show n - 1 + (d + 2) = n - 1 + d + 2 by omega, hsymm_two_step]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (by simpa only [Nat.add_assoc] using ih'))
      (Ideal.mul_mem_left _ _ ih)

/-- In the quotient by the complete homogeneous relations `hₙ₋₁` and `hₙ`, the sum of the
two roots has exact height `2^(s+1) - 2` for `2^s < n ≤ 2^(s+1)`. -/
theorem sum_X_pow_ne_zero_iff_completeRelationsTwo {n s : ℕ}
    (hlo : 2 ^ s < n) (hhi : n ≤ 2 ^ (s + 1)) (m : ℕ) :
    (Ideal.Quotient.mk (completeRelationsTwo n) (∑ i, (X i : Roots 2))) ^ m ≠ 0 ↔
      m ≤ 2 ^ (s + 1) - 2 := by
  have hp : 0 < 2 ^ s := pow_pos (by decide) _
  have hn : 0 < n := by omega
  have hv : (x + y) ^ (2 ^ (s + 1) - 1) = H (2 ^ (s + 1) - 1) := by
    apply mul_left_cancel₀ X_add_X_ne_zero
    rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow, add_pow_char_pow (p := 2),
      add_mul_hsymm, Nat.sub_add_cancel Nat.one_le_two_pow]
  constructor
  · intro hm
    by_contra! h
    have he : 2 ^ (s + 1) - 1 ≤ m := by rw [pow_succ] at *; omega
    rw [← map_pow, ne_eq, Ideal.Quotient.eq_zero_iff_mem, Fin.sum_univ_two] at hm
    apply hm
    rw [← Nat.sub_add_cancel he, pow_add, hv]
    have hle : n - 1 ≤ 2 ^ (s + 1) - 1 := by omega
    refine Ideal.mul_mem_left _ _ ?_
    simpa only [Nat.add_sub_of_le hle] using
      hsymm_mem_completeRelationsTwo n hn (2 ^ (s + 1) - 1 - (n - 1))
  · intro hm hz
    have ha : (Ideal.Quotient.mk (annihilator 2 n) (∑ i, (X i : Roots 2))) ^ m = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hz ⊢
      exact completeRelationsTwo_le_annihilator n hn hz
    exact (sum_X_pow_ne_zero_iff_two hlo hhi m).mpr hm ha

end TopComb.Geometry.ModTwoAlternant

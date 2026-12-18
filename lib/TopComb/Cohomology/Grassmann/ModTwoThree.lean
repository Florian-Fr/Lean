module

public import TopComb.Cohomology.Grassmann.ModTwoAlternant

public section

/-!
# The three-root calculation at ambient dimension one above a power of two

Write `q = 2^s`. Multiplication by `x^q` in the truncated polynomial ring sets `x` to zero in
the other factors, so the staircase alternant becomes `yz(y+z)`. Applying this to each term
of the Frobenius expansion reduces the calculation to three binomial powers.
-/

noncomputable section

namespace TopComb.Geometry.ModTwoAlternant

open MvPolynomial Finset TauCeti

local notation "x" => (X 0 : Roots 3)
local notation "y" => (X 1 : Roots 3)
local notation "z" => (X 2 : Roots 3)

private theorem staircase_three :
    alternant (Fin 3) (ZMod 2) (fun i => 3 - 1 - i) = (x + y) * (x + z) * (y + z) := by
  rw [alternant_def, Matrix.det_fin_three]
  simp [CharTwo.sub_eq_add]
  ring_nf
  simp [show (2 : Roots 3) = 0 by exact CharP.cast_eq_zero _ 2]

private theorem mul_pow_add {A : Type*} [CommRing A] {a u : A} (h : a * u = 0)
    (v : A) (m : ℕ) : a * (u + v) ^ m = a * v ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_add, mul_right_comm a (v ^ m) u, h,
      zero_mul, zero_add, mul_assoc]

private theorem reduce_root {A : Type*} [CommRing A] {u : A} (v w : A) {q : ℕ} (m : ℕ)
    (h : u ^ (q + 1) = 0) :
    u ^ q * (u + v + w) ^ m * ((u + v) * (u + w) * (v + w)) =
      u ^ q * ((v + w) ^ (m + 1) * (v * w)) := by
  have hz : u ^ q * u = 0 := (pow_succ u q).symm.trans h
  rw [add_assoc u v w, mul_pow_add hz, pow_succ]
  have e : u ^ q * ((u + v) * (u + w)) = u ^ q * (v * w) := by
    rw [← mul_assoc, mul_add (u ^ q) u v, hz, zero_add, mul_add, mul_right_comm (u ^ q) v u,
      hz, zero_mul, zero_add, mul_assoc]
  calc
    _ = u ^ q * ((u + v) * (u + w)) * ((v + w) ^ m * (v + w)) := by ring
    _ = _ := by rw [e]; ring

private theorem reduced_staircase (s m : ℕ) :
    (∑ i, (X i : Roots 3)) ^ (2 ^ s + m) ∈ annihilator 3 (2 ^ s + 1) ↔
    x ^ (2 ^ s) * ((y + z) ^ (m + 1) * (y * z)) +
      y ^ (2 ^ s) * ((z + x) ^ (m + 1) * (z * x)) +
      z ^ (2 ^ s) * ((x + y) ^ (m + 1) * (x * y)) ∈ truncation 3 (2 ^ s + 1) := by
  rw [mem_annihilator, staircase_three, pow_add,
    sum_pow_char_pow (p := 2), Fin.sum_univ_three, Fin.sum_univ_three,
    ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  let φ := Ideal.Quotient.mk (truncation 3 (2 ^ s + 1))
  have h (i : Fin 3) : φ (X i) ^ (2 ^ s + 1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  simp only [map_add, map_mul, map_pow]
  rw [← reduce_root (φ y) (φ z) m (h 0), ← reduce_root (φ z) (φ x) m (h 1),
    ← reduce_root (φ x) (φ y) m (h 2)]
  dsimp only [φ]
  apply iff_of_eq
  congr 1
  ring

private theorem pair_vanishes (s : ℕ) (i j : Fin 3) :
    ((X i : Roots 3) + X j) ^ (2 ^ s) * (X i * X j) ∈ truncation 3 (2 ^ s + 1) := by
  rw [add_pow_char_pow (p := 2), add_mul, ← mul_assoc, ← pow_succ,
    mul_comm (X i) (X j), ← mul_assoc, ← pow_succ]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩))

/-- In rank three and ambient dimension `2^s + 1`, the power immediately below the general
Frobenius bound already vanishes in the alternant quotient. -/
theorem sum_X_pow_mem_annihilator_three (s : ℕ) :
    (∑ i, (X i : Roots 3)) ^ (2 ^ (s + 1) - 1) ∈ annihilator 3 (2 ^ s + 1) := by
  have hq : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  rw [show 2 ^ (s + 1) - 1 = 2 ^ s + (2 ^ s - 1) by rw [pow_succ]; omega,
    reduced_staircase, Nat.sub_add_cancel hq]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (pair_vanishes s 1 2))
    (Ideal.mul_mem_left _ _ (pair_vanishes s 2 0))) (Ideal.mul_mem_left _ _ (pair_vanishes s 0 1))

private theorem coeff_pair (s : ℕ) (hs : 2 ≤ s) :
    ((y + z) ^ (2 ^ s - 1)).coeff
      (Finsupp.single 1 1 + Finsupp.single 2 (2 ^ s - 2)) = 1 := by
  have hq : 4 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  rw [add_pow, coeff_sum, Finset.sum_eq_single 1]
  · simp only [X_pow_eq_monomial, monomial_mul_monomial, mul_one, Nat.choose_one_right,
      show (2 ^ s - 1) - 1 = 2 ^ s - 2 by omega]
    rw [← C_eq_natCast, mul_comm, coeff_C_mul, coeff_monomial, ite_eq_left rfl, mul_one]
    apply (ZMod.natCast_eq_natCast_iff _ 1 2).mpr
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    rw [Nat.ModEq, pow_succ] at *
    omega
  · intro j _ hj
    have hne : Finsupp.single (1 : Fin 3) j + Finsupp.single 2 (2 ^ s - 1 - j) ≠
        Finsupp.single 1 1 + Finsupp.single 2 (2 ^ s - 2) := by
      intro hd
      exact hj (by simpa [Finsupp.single_apply] using DFunLike.congr_fun hd 1)
    simp only [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    rw [← C_eq_natCast, mul_comm, coeff_C_mul, coeff_monomial, ite_eq_right hne, mul_zero]
  · exact fun h => (h (Finset.mem_range.mpr (by omega))).elim

/-- In rank three the preceding power survives at ambient dimension `2^s + 1` when `s ≥ 2`.
The first summand of the reduced polynomial has coefficient one at `(2^s, 2, 2^s − 1)`,
and the last two summands have coefficient zero there. -/
theorem sum_X_pow_notMem_annihilator_three (s : ℕ) (hs : 2 ≤ s) :
    (∑ i, (X i : Roots 3)) ^ (2 ^ (s + 1) - 2) ∉ annihilator 3 (2 ^ s + 1) := by
  have hq : 4 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  intro hm
  rw [show 2 ^ (s + 1) - 2 = 2 ^ s + (2 ^ s - 2) by rw [pow_succ]; omega,
    reduced_staircase, show 2 ^ s - 2 + 1 = 2 ^ s - 1 by omega] at hm
  let d : Fin 3 →₀ ℕ := Finsupp.single 0 (2 ^ s) +
    (Finsupp.single 1 1 + Finsupp.single 2 (2 ^ s - 2) + Finsupp.single 1 1 + Finsupp.single 2 1)
  have h1 : ¬ Finsupp.single 1 (2 ^ s) ≤ d := by
    rw [Finsupp.single_le_iff]
    simp [d]
    omega
  have h2 : ¬ Finsupp.single 2 (2 ^ s) ≤ d := by
    rw [Finsupp.single_le_iff]
    simp [d]
    omega
  have hc : (x ^ (2 ^ s) * ((y + z) ^ (2 ^ s - 1) * (y * z)) +
      y ^ (2 ^ s) * ((z + x) ^ (2 ^ s - 1) * (z * x)) +
      z ^ (2 ^ s) * ((x + y) ^ (2 ^ s - 1) * (x * y))).coeff d = 1 := by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [X_pow_eq_monomial (n := (2 : Fin 3)), coeff_monomial_mul', ite_eq_right h2,
      X_pow_eq_monomial (n := (1 : Fin 3)), coeff_monomial_mul', ite_eq_right h1, add_zero, add_zero]
    unfold d
    rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul, ← mul_assoc, coeff_mul_X, coeff_mul_X,
      coeff_pair s hs]
  obtain ⟨i, hi⟩ := mem_truncation.mp hm d (mem_support_iff.mpr (by rw [hc]; exact one_ne_zero))
  fin_cases i <;> simp [d] at hi <;> omega

end TopComb.Geometry.ModTwoAlternant

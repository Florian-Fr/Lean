module

public import SymRestr.TheoremECharacteristic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-!
# The coefficient of Theorem E for one cubic form and `k = 4`

`SymRestr.complexCountCoeff_four_three`: `N_ℂ(3; 4) = 321489 = 160839 + 160650`. This is the rank of
the count of the 3-planes on a cubic sevenfold with values in quadratic forms, which the manuscript
quotes from Bachmann and Wickelgren.

The coefficient is that of a homogeneous polynomial `p` of degree 32 in 4 variables with integral
coefficients. It is one of the digits of the integer `p(1, b, b³³, b¹⁰⁸⁹)` in the base `b = 2⁶⁴`
(`SymRestr.coeff_eq_of_eval`), because the sum of the absolute values of the coefficients is less
than `b/2`.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace SymRestr

/-! ### Bounds for the coefficients -/

/-- The coefficients of `q` are bounds for the absolute values of the coefficients of `p`. -/
def Dominated {σ : Type*} (p q : MvPolynomial σ ℤ) : Prop := ∀ e, |p.coeff e| ≤ q.coeff e

namespace Dominated

variable {σ : Type*} {p q p' q' : MvPolynomial σ ℤ}

theorem mul (h : Dominated p q) (h' : Dominated p' q') : Dominated (p * p') (q * q') := by
  classical
  intro e
  rw [coeff_mul, coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h _) (h' _) (abs_nonneg _) ((abs_nonneg _).trans (h _))

theorem one : Dominated (1 : MvPolynomial σ ℤ) 1 := by
  classical
  intro e
  rw [coeff_one]
  split_ifs <;> simp

theorem prod {ι : Type*} (t : Finset ι) {p q : ι → MvPolynomial σ ℤ}
    (h : ∀ i ∈ t, Dominated (p i) (q i)) : Dominated (∏ i ∈ t, p i) (∏ i ∈ t, q i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact one
  | insert i t hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self i t)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem add (h : Dominated p q) (h' : Dominated p' q') : Dominated (p + p') (q + q') := by
  intro e
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    Finsupp.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (h e) (h' e))

theorem sub (h : Dominated p q) (h' : Dominated p' q') : Dominated (p - p') (q + q') := by
  intro e
  rw [coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact (abs_sub _ _).trans (add_le_add (h e) (h' e))

theorem X (i : σ) : Dominated (X i : MvPolynomial σ ℤ) (MvPolynomial.X i) := by
  classical
  intro e
  rw [coeff_X]
  split_ifs <;> simp

theorem refl_natCast_smul (n : ℕ) (h : Dominated p q) :
    Dominated ((n : ℤ) • p) ((n : ℤ) • q) := by
  intro e
  rw [coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (h e) (Nat.cast_nonneg n)

theorem sum {ι : Type*} (t : Finset ι) {p q : ι → MvPolynomial σ ℤ}
    (h : ∀ i ∈ t, Dominated (p i) (q i)) : Dominated (∑ i ∈ t, p i) (∑ i ∈ t, q i) := by
  intro e
  rw [coeff_sum, coeff_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => h i hi e)

/-- The sum of the absolute values of the coefficients of `p` is at most `q(1, …, 1)`. -/
theorem sum_abs_le (h : Dominated p q) : ∑ e ∈ p.support, |p.coeff e| ≤ eval (fun _ => 1) q := by
  classical
  have h1 : eval (fun _ => (1 : ℤ)) q = ∑ e ∈ q.support, q.coeff e := by
    rw [eval_eq]
    simp
  have h0 (e : σ →₀ ℕ) : 0 ≤ q.coeff e := (abs_nonneg _).trans (h e)
  rw [h1]
  refine (sum_le_sum fun e _ => h e).trans (sum_le_sum_of_subset_of_nonneg (fun e he => ?_)
    fun e _ _ => h0 e)
  rw [mem_support_iff] at he ⊢
  intro h2
  have := h e
  rw [h2] at this
  exact he (abs_nonpos_iff.1 this)

end Dominated

/-! ### Coefficients as digits -/

/-- The number `e₁ + E e₂ + E² e₃`. -/
def digitPos (E : ℕ) (e : Fin 4 →₀ ℕ) : ℕ := e 1 + E * e 2 + E ^ 2 * e 3

/-- A coefficient of a homogeneous polynomial `p` of degree `D` in 4 variables as a digit of
`p(1, b, b^E, b^{E²})`, for `E = D + 1`. -/
theorem coeff_eq_of_eval {p q : MvPolynomial (Fin 4) ℤ} {D : ℕ} (hp : p.IsHomogeneous D)
    (hq : Dominated p q) {b : ℤ} (hb : 2 * eval (fun _ => 1) q < b) {m : Fin 4 →₀ ℕ}
    (hm : ∑ j, m j = D) {x : Fin 4 → ℤ} (hx0 : x 0 = 1) (hx1 : x 1 = b) (hx2 : x 2 = b ^ (D + 1))
    (hx3 : x 3 = b ^ (D + 1) ^ 2) {K : ℕ} (hK : digitPos (D + 1) m = K) {v : ℤ} (hv : 2 * v < b)
    (h : (2 * eval x p + b ^ K) / (2 * b ^ K) % b = v) : p.coeff m = v := by
  classical
  have hsum := hq.sum_abs_le
  have hC0 : 0 ≤ ∑ e ∈ p.support, |p.coeff e| := sum_nonneg fun _ _ => abs_nonneg _
  have hb0 : 0 < b := by linarith
  have hbK : 0 < b ^ K := pow_pos hb0 K
  have hdeg (e : Fin 4 →₀ ℕ) (he : e ∈ p.support) : e 0 + e 1 + e 2 + e 3 = D := by
    have h1 := hp (mem_support_iff.1 he)
    rw [← Fin.sum_univ_four, ← h1, ← Finsupp.degree_eq_sum]
    exact DFunLike.congr_fun Finsupp.degree_eq_weight_one e
  rw [Fin.sum_univ_four] at hm
  have hinj (e : Fin 4 →₀ ℕ) (he : e ∈ p.support) (h1 : digitPos (D + 1) e = K) : e = m := by
    have h2 := hdeg e he
    rw [← hK] at h1
    have h3 (f : Fin 4 →₀ ℕ) : digitPos (D + 1) f = f 1 + (D + 1) * (f 2 + (D + 1) * f 3) := by
      rw [digitPos]
      ring
    rw [h3, h3] at h1
    have h4 := congrArg (· % (D + 1)) h1
    simp only [Nat.add_mul_mod_self_left] at h4
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h4
    rw [h4] at h1
    have h5 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos D) (Nat.add_left_cancel h1)
    have h6 := congrArg (· % (D + 1)) h5
    simp only [Nat.add_mul_mod_self_left] at h6
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h6
    rw [h6] at h5
    have h7 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos D) (Nat.add_left_cancel h5)
    ext j
    fin_cases j
    · simp only [Fin.zero_eta]
      omega
    · exact h4
    · exact h6
    · exact h7
  have heval : eval x p = ∑ e ∈ p.support, p.coeff e * b ^ digitPos (D + 1) e := by
    rw [eval_eq']
    refine sum_congr rfl fun e _ => ?_
    rw [Fin.prod_univ_four, hx0, hx1, hx2, hx3, one_pow, one_mul, ← pow_mul, ← pow_mul, ← pow_add,
      ← pow_add, digitPos]
  -- the parts of the sum below and above the position `K`
  let lo (e : Fin 4 →₀ ℕ) : ℤ :=
    if digitPos (D + 1) e < K then p.coeff e * b ^ digitPos (D + 1) e else 0
  let hi (e : Fin 4 →₀ ℕ) : ℤ :=
    if digitPos (D + 1) e < K then 0 else p.coeff e * b ^ (digitPos (D + 1) e - (K + 1))
  have hterm (e : Fin 4 →₀ ℕ) (he : e ∈ p.support) (hne : e ≠ m) :
      p.coeff e * b ^ digitPos (D + 1) e = lo e + b ^ K * (b * hi e) := by
    simp only [lo, hi]
    split_ifs with h1
    · ring
    · have h2 : K + 1 ≤ digitPos (D + 1) e := by
        have : digitPos (D + 1) e ≠ K := fun h' => hne (hinj e he h')
        omega
      rw [← Nat.sub_add_cancel h2, Nat.add_sub_cancel]
      ring
  set Lo := ∑ e ∈ p.support.erase m, lo e with hLo
  set Hi := ∑ e ∈ p.support.erase m, hi e with hHi
  have hsplit : eval x p = p.coeff m * b ^ K + (Lo + b ^ K * (b * Hi)) := by
    have h1 : ∑ e ∈ p.support.erase m, p.coeff e * b ^ digitPos (D + 1) e =
        Lo + b ^ K * (b * Hi) := by
      rw [hLo, hHi, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun e he => hterm e (mem_of_mem_erase he) (ne_of_mem_erase he)
    rw [heval, ← h1]
    by_cases hm' : m ∈ p.support
    · rw [← add_sum_erase _ _ hm', hK]
    · rw [erase_eq_of_notMem hm', notMem_support_iff.1 hm', zero_mul, zero_add]
  have hLo1 : |Lo| * b ≤ (∑ e ∈ p.support, |p.coeff e|) * b ^ K := by
    calc |Lo| * b ≤ (∑ e ∈ p.support.erase m, |lo e|) * b := by
          gcongr
          exact abs_sum_le_sum_abs _ _
      _ ≤ (∑ e ∈ p.support, |lo e|) * b := by
          refine mul_le_mul_of_nonneg_right ?_ hb0.le
          exact sum_le_sum_of_subset_of_nonneg (f := fun e => |lo e|) (erase_subset _ _)
            fun _ _ _ => abs_nonneg _
      _ ≤ _ := by
          rw [sum_mul, sum_mul]
          refine sum_le_sum fun e _ => ?_
          simp only [lo]
          split_ifs with h1
          · rw [abs_mul, abs_of_pos (pow_pos hb0 _), mul_assoc, ← pow_succ]
            gcongr
            linarith
          · simp only [abs_zero, zero_mul]
            positivity
  have hLo2 : 2 * |Lo| < b ^ K := by
    refine lt_of_mul_lt_mul_right (a := b) ?_ hb0.le
    calc 2 * |Lo| * b = 2 * (|Lo| * b) := by ring
      _ ≤ 2 * ((∑ e ∈ p.support, |p.coeff e|) * b ^ K) := by gcongr
      _ = 2 * (∑ e ∈ p.support, |p.coeff e|) * b ^ K := by ring
      _ < b * b ^ K := by
          gcongr
          linarith
      _ = b ^ K * b := mul_comm _ _
  have hLo3 := abs_lt.1 (show |Lo| < b ^ K by linarith [abs_nonneg Lo])
  have hLo4 := (abs_le.1 (le_refl |Lo|))
  have h1 : (2 * eval x p + b ^ K) / (2 * b ^ K) = p.coeff m + b * Hi := by
    rw [hsplit, show 2 * (p.coeff m * b ^ K + (Lo + b ^ K * (b * Hi))) + b ^ K =
      (2 * Lo + b ^ K) + 2 * b ^ K * (p.coeff m + b * Hi) by ring,
      Int.add_mul_ediv_left _ _ (by positivity), Int.ediv_eq_zero_of_lt (by linarith)
        (by linarith), zero_add]
  rw [h1, Int.add_mul_emod_self_left] at h
  have hcm : 2 * |p.coeff m| < b := by
    by_cases hm' : m ∈ p.support
    · have := single_le_sum (f := fun e => |p.coeff e|) (fun e _ => abs_nonneg _) hm'
      linarith
    · rw [notMem_support_iff.1 hm', abs_zero, mul_zero]
      exact hb0
  have h2 := Int.emod_add_mul_ediv (p.coeff m) b
  have h3 := abs_lt.1 (show |p.coeff m| < b by linarith [abs_nonneg (p.coeff m)])
  have h4 := abs_le.1 (le_refl |p.coeff m|)
  have h5 := Int.emod_nonneg (p.coeff m) hb0.ne'
  rcases le_or_gt 0 (p.coeff m) with h6 | h6
  · rwa [Int.emod_eq_of_lt h6 h3.2] at h
  · have h7 : (p.coeff m + b) % b = p.coeff m + b := Int.emod_eq_of_lt (by linarith) (by linarith)
    rw [Int.add_emod_right, h] at h7
    linarith

/-! ### The polynomial for one cubic form -/

/-- The product `∏ ⟨ℓ, y⟩ ∏_{i≠j} (y_i - y_j)` for `k = 4`, `d = 3`, with integral coefficients. -/
def cubicProd : MvPolynomial (Fin 4) ℤ :=
  (∏ ℓ ∈ Nat.antidiagonalTuple 4 3, ∑ j, (ℓ j : ℤ) • X j) * offDiagProd 4 ℤ

/-- The product `∏ ⟨ℓ, y⟩ ∏_{i≠j} (y_i + y_j)`, which bounds the coefficients of
`SymRestr.cubicProd`. -/
def cubicBound : MvPolynomial (Fin 4) ℤ :=
  (∏ ℓ ∈ Nat.antidiagonalTuple 4 3, ∑ j, (ℓ j : ℤ) • X j) *
    ∏ i, ∏ j ∈ univ.erase i, (X i + X j)

theorem dominated_cubicProd : Dominated cubicProd cubicBound :=
  (Dominated.prod _ fun _ _ => .sum _ fun j _ => .refl_natCast_smul _ (.X j)).mul
    (.prod _ fun i _ => .prod _ fun j _ => (Dominated.X i).sub (.X j))

theorem map_cubicProd : cubicProd.map (algebraMap ℤ ℚ) = weightProd 4 3 * offDiagProd 4 ℚ := by
  rw [cubicProd, weightProd, piAntidiag_univ_fin_eq_antidiagonalTuple]
  simp [offDiagProd, map_prod, smul_eq_C_mul]

theorem monomialCount_four_three : monomialCount 4 3 = 20 := by decide

theorem isHomogeneous_cubicProd : cubicProd.IsHomogeneous 32 := by
  have h := (isHomogeneous_weightProd 4 3 (by norm_num)).mul (isHomogeneous_offDiagProd 4 ℚ)
  rw [← map_cubicProd, monomialCount_four_three] at h
  exact h.of_map (algebraMap ℤ ℚ).injective_int

/-- The point `(1, b, b³³, b¹⁰⁸⁹)` for `b = 2⁶⁴`. -/
def digitPoint (j : Fin 4) : ℤ := ((2 ^ ![0, 64, 2112, 69696] j : ℕ) : ℤ)

theorem coeff_cubicProd : cubicProd.coeff (constExp 4 8) = 7715736 := by
  refine coeff_eq_of_eval (x := digitPoint) (b := 2 ^ 64) (K := 8984) isHomogeneous_cubicProd
    dominated_cubicProd ?_ (by simp [constExp]) rfl ?_ ?_ ?_ rfl (by norm_num) ?_
  · simp only [cubicBound, map_mul, map_prod, map_sum, smul_eq_C_mul, eval_C, eval_X, map_add]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [cubicProd, offDiagProd, map_mul, map_prod, map_sum, smul_eq_C_mul, eval_C, eval_X,
      map_sub]
    decide +kernel

/-- **The value for one cubic form and `k = 4`.** `N_ℂ(3; 4) = 321489 = 160839 + 160650`. -/
theorem complexCountCoeff_four_three : complexCountCoeff 4 (fun _ : Fin 1 => 3) = 321489 ∧
    (321489 : ℚ) = 160839 + 160650 := by
  refine ⟨?_, by norm_num⟩
  have h := congrArg (algebraMap ℤ ℚ) coeff_cubicProd
  rw [← coeff_map, map_cubicProd] at h
  rw [complexCountCoeff]
  simp only [univ_unique, prod_singleton, sum_singleton, monomialCount_four_three, Nat.reduceDiv,
    Nat.reduceAdd, Nat.reduceSub]
  rw [h]
  norm_num [Nat.factorial]

end SymRestr

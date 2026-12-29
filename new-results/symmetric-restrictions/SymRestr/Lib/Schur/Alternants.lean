module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Alternants

For an exponent vector `v` in `r` variables let
`a_v = ∑_σ sgn(σ) x^{σ v} = det (x_i^{v_j})`.
Exponent vectors are functions `v : ℕ → ℕ`, of which only the values at `0, …, r - 1` are used.

* `SymRestr.Schur.alternant`: the polynomial `a_v`;
* `SymRestr.Schur.alternant_swap`: exchanging two entries of `v` changes the sign;
* `SymRestr.Schur.mul_alternant`: the product with a symmetric polynomial;
* `SymRestr.Schur.coeff_alternant`: for strictly decreasing `v` and `w`, the coefficient of `x^w` in
  `a_v` is `1` if `v = w`, and `0` otherwise;
* `SymRestr.Schur.alternant_staircase`, `SymRestr.Schur.alternant_two_mul_staircase`: the products
  for the exponents `(r - 1, …, 1, 0)` and `(2r - 2, …, 2, 0)`.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial Equiv

namespace SymRestr.Schur

variable {r : ℕ} {v w : ℕ → ℕ}

/-- The exponent vector `(v 0, …, v (r - 1))`. -/
def expo (r : ℕ) (v : ℕ → ℕ) : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => v i

@[simp] theorem expo_apply (v : ℕ → ℕ) (i : Fin r) : expo r v i = v i := rfl

/-- The monomial `x^v`. -/
def mono (r : ℕ) (v : ℕ → ℕ) : MvPolynomial (Fin r) ℚ := ∏ i : Fin r, X i ^ v i

theorem mono_eq (v : ℕ → ℕ) : mono r v = monomial (expo r v) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

theorem mono_congr (h : ∀ i < r, v i = w i) : mono r v = mono r w :=
  prod_congr rfl fun i _ => by rw [h i i.2]

theorem mono_add (v w : ℕ → ℕ) : mono r (v + w) = mono r v * mono r w := by
  simp only [mono, Pi.add_apply, pow_add, prod_mul_distrib]

theorem rename_mono (σ : Perm (Fin r)) (v : ℕ → ℕ) :
    rename σ (mono r v) = ∏ i : Fin r, X (σ i) ^ v i := by
  simp [mono]

/-- The transposition of the variables `k` and `k + 1`. -/
theorem rename_swap_mono {k : ℕ} (hk : k + 1 < r) (h1 : w k = v (k + 1)) (h2 : w (k + 1) = v k)
    (h3 : ∀ l, l ≠ k → l ≠ k + 1 → w l = v l) :
    rename (swap (⟨k, by omega⟩ : Fin r) ⟨k + 1, hk⟩) (mono r v) = mono r w := by
  rw [rename_mono, mono, ← Equiv.prod_comp (swap (⟨k, by omega⟩ : Fin r) ⟨k + 1, hk⟩)]
  refine prod_congr rfl fun i _ => ?_
  rw [swap_apply_self]
  congr 1
  by_cases e1 : i = ⟨k, by omega⟩
  · subst e1
    rw [swap_apply_left]
    exact h1.symm
  · by_cases e2 : i = ⟨k + 1, hk⟩
    · subst e2
      rw [swap_apply_right]
      exact h2.symm
    · rw [swap_apply_of_ne_of_ne e1 e2]
      exact (h3 i (fun h => e1 (Fin.ext h)) fun h => e2 (Fin.ext h)).symm

/-- The alternant `a_v = ∑_σ sgn(σ) x^{σ v}`. -/
def alternant (r : ℕ) (v : ℕ → ℕ) : MvPolynomial (Fin r) ℚ :=
  ∑ σ : Perm (Fin r), (Perm.sign σ : ℤ) • rename σ (mono r v)

theorem alternant_congr (h : ∀ i < r, v i = w i) : alternant r v = alternant r w := by
  rw [alternant, alternant, mono_congr h]

theorem alternant_eq_det (v : ℕ → ℕ) :
    alternant r v =
      Matrix.det (Matrix.of fun i j : Fin r => (X i : MvPolynomial (Fin r) ℚ) ^ v j) := by
  rw [Matrix.det_apply, alternant]
  refine sum_congr rfl fun σ _ => ?_
  rw [rename_mono]
  rfl

/-- Exchanging two neighbouring entries of `v` changes the sign of `a_v`. -/
theorem alternant_swap {k : ℕ} (hk : k + 1 < r) (h1 : w k = v (k + 1)) (h2 : w (k + 1) = v k)
    (h3 : ∀ l, l ≠ k → l ≠ k + 1 → w l = v l) : alternant r w = -alternant r v := by
  rw [alternant, ← rename_swap_mono hk h1 h2 h3, alternant, ← sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.mulRight (swap (⟨k, by omega⟩ : Fin r) ⟨k + 1, hk⟩)) _ _
    fun σ => ?_
  rw [Equiv.coe_mulRight, Perm.sign_mul, Perm.sign_swap (by simp), rename_rename, ← Perm.coe_mul]
  simp

/-- The product of an alternant with a symmetric polynomial. -/
theorem mul_alternant {S : MvPolynomial (Fin r) ℚ} (hS : ∀ σ : Perm (Fin r), rename σ S = S)
    (v : ℕ → ℕ) : S * alternant r v =
      ∑ σ : Perm (Fin r), (Perm.sign σ : ℤ) • rename σ (S * mono r v) := by
  rw [alternant, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm, map_mul, hS]

/-! ### Coefficients -/

/-- The entries `v 0, …, v (r - 1)` are strictly decreasing. -/
def IsStrict (r : ℕ) (v : ℕ → ℕ) : Prop := ∀ k, k + 1 < r → v (k + 1) < v k

theorem IsStrict.lt (hv : IsStrict r v) {i j : ℕ} (hij : i < j) (hj : j < r) : v j < v i := by
  induction j, hij using Nat.le_induction with
  | base => exact hv i hj
  | succ j _ ih => exact (hv j hj).trans (ih (by omega))

theorem perm_eq_one (hv : IsStrict r v) (hw : IsStrict r w) {σ : Perm (Fin r)}
    (h : ∀ i : Fin r, v i = w (σ i)) : σ = 1 := by
  have hm : StrictMono σ := fun i j hij => by
    have h1 := hv.lt (i := i) (j := j) hij j.2
    rw [h, h] at h1
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with hc | hc
    · exact absurd (hw.lt (i := σ j) (j := σ i) hc (σ i).2) (by omega)
    · rw [hc] at h1
      exact h1.false
  ext i
  exact congrArg Fin.val (DFunLike.congr_fun (Subsingleton.elim
    (hm.orderIsoOfSurjective σ σ.surjective) (OrderIso.refl _)) i)

/-- For strictly decreasing `v` and `w`, the coefficient of `x^w` in `a_v` is `1` if `v = w`, and
`0` otherwise. -/
theorem coeff_alternant (hv : IsStrict r v) (hw : IsStrict r w) :
    (alternant r v).coeff (expo r w) = if expo r v = expo r w then 1 else 0 := by
  classical
  have hc (σ : Perm (Fin r)) : ((Perm.sign σ : ℤ) • rename σ (mono r v)).coeff (expo r w) =
      if σ = 1 then (if expo r v = expo r w then 1 else 0) else 0 := by
    rw [coeff_smul, mono_eq, rename_monomial, coeff_monomial]
    by_cases h2 : σ = 1
    · subst h2
      have h : Finsupp.mapDomain (1 : Perm (Fin r)) (expo r v) = expo r v :=
        Finsupp.mapDomain_id
      rw [h, ite_eq_left rfl, Perm.sign_one, Units.val_one, one_smul]
    · rw [ite_eq_right h2, ite_eq_right, smul_zero]
      refine fun h1 => h2 (perm_eq_one hv hw fun i => ?_)
      rw [← expo_apply w, ← h1, Finsupp.mapDomain_apply_of_injective σ.injective, expo_apply]
  rw [alternant, coeff_sum, sum_congr rfl fun σ _ => hc σ, sum_ite_eq' univ (1 : Perm (Fin r))]
  simp

/-! ### The staircase -/

/-- The exponents `(r - 1, …, 1, 0)`. -/
def staircase (r : ℕ) (k : ℕ) : ℕ := r - 1 - k

theorem isStrict_staircase (r : ℕ) : IsStrict r (staircase r) := fun k hk => by
  simp only [staircase]
  omega

theorem alternant_mul_staircase (c : ℕ) :
    alternant r (fun k => c * staircase r k) = (Perm.sign (Fin.revPerm : Perm (Fin r)) : ℤ) •
      ∏ i, ∏ j ∈ Ioi i, ((X j : MvPolynomial (Fin r) ℚ) ^ c - X i ^ c) := by
  rw [← Matrix.det_vandermonde fun i : Fin r => (X i : MvPolynomial (Fin r) ℚ) ^ c,
    alternant_eq_det, zsmul_eq_mul, ← Matrix.det_permute']
  congr 1
  ext i j : 1
  simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.vandermonde_apply, id,
    Fin.revPerm_apply, Fin.val_rev, staircase, ← pow_mul]
  congr 2
  omega

theorem alternant_staircase : alternant r (staircase r) =
    (Perm.sign (Fin.revPerm : Perm (Fin r)) : ℤ) •
      ∏ i, ∏ j ∈ Ioi i, ((X j : MvPolynomial (Fin r) ℚ) - X i) := by
  have h := alternant_mul_staircase (r := r) 1
  simpa only [one_mul, pow_one] using h

theorem alternant_staircase_ne_zero : alternant r (staircase r) ≠ 0 := fun h => by
  have h1 := coeff_alternant (isStrict_staircase r) (isStrict_staircase r)
  rw [h] at h1
  simp at h1

/-- The product `s = ∏_{i<j} (x_i + x_j)`. -/
def pairProd (r : ℕ) : MvPolynomial (Fin r) ℚ := ∏ i, ∏ j ∈ Ioi i, (X i + X j)

theorem alternant_two_mul_staircase :
    alternant r (fun k => 2 * staircase r k) = pairProd r * alternant r (staircase r) := by
  rw [alternant_mul_staircase, alternant_staircase, mul_smul_comm, pairProd]
  simp only [← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring

end SymRestr.Schur

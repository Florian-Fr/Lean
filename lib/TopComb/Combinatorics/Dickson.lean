module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The product of all nonzero linear forms over `𝔽₂`

Over `𝔽₂`, the product of all nonzero linear forms in `u₀, …, u_{k-1}` is the top Dickson
invariant `D_k = ∏_{∅ ≠ S ⊆ {0, …, k-1}} ∑_{i ∈ S} uᵢ` (`nonzeroForms k`). It is the
Fadell–Husseini index generator of the sphere of the reduced regular representation of
`(ℤ/2)^k` (P. Mani-Levitska, S. Vrećica, R. Živaljević, *Topology and Combinatorics of Partitions
of Masses by Hyperplanes*, arXiv:math/0310377). It is not Mathlib's one-variable
`Polynomial.dickson`.

Splitting off the variable `u₀` (through `MvPolynomial.finSuccEquiv`) gives
`D_{k+1} = D_k(u₁, …, u_k) · L_k(u₀)` (`finSuccEquiv_nonzeroForms`), where
`L_m(x) = ∏_{S ⊆ {0, …, m-1}} (x + ∑_{l ∈ S} uₗ)` (`linForms m`) is the product of `x` and its
translates by the subspace spanned by the `uₗ`. It is additive in `x`
(`linForms_eval_add`), so its coefficients vanish off the powers of two
(`coeff_linForms_eq_zero`), its leading term is `x^{2^m}` (`coeff_linForms_two_pow_self`)
and its linear coefficient is `D_m` (`coeff_linForms_one`). Squaring doubles exponents and `1` is
the only odd exponent of `L_m`; by induction over the binary digits of `r < 2^t`, the coefficient
of `x^{2^{t+m}+r}` in `L_m^{2^t+r}` is `D_m^r` (`coeff_linForms_pow`). This is the step of the
parity lemma of arXiv:math/0310377 (`Combinatorics/MLVZ.lean`).

The general forms: `linPoly v = ∏_{S} (X + C (∑_{l ∈ S} vₗ))` and
`nzProd v = ∏_{S ≠ ∅} ∑_{l ∈ S} vₗ` for a family `v : Fin m → A` in a commutative ring of
characteristic two. The recursion `L_{m+1} = L_m² + L_m(a) · L_m` for
`L_m = linPoly v`, `L_{m+1} = linPoly (Fin.cons a v)` (`linPoly_cons`) gives the structure of the
coefficients.
-/

noncomputable section

open Finset Polynomial

namespace TopComb.Dickson

/-! ### Subsets of `Fin (m+1)` -/

/-- Subsets of `Fin (m+1)` split by whether they contain `0`: a product over all subsets is the
product over the subsets `S.map succ` and over the subsets `insert 0 (S.map succ)`. -/
theorem prod_finset_fin_succ {M : Type*} [CommMonoid M] {m : ℕ} (f : Finset (Fin (m+1)) → M) :
    ∏ T, f T = (∏ S : Finset (Fin m), f (S.map (Fin.succEmb m))) *
      ∏ S : Finset (Fin m), f (insert 0 (S.map (Fin.succEmb m))) := by
  have h0 : (0 : Fin (m+1)) ∉ (univ : Finset (Fin m)).map (Fin.succEmb m) := by simp
  -- Subsets of `univ.map succ` are the images of subsets of `Fin m`.
  have hmap (g : Finset (Fin (m+1)) → M) :
      ∏ t ∈ ((univ : Finset (Fin m)).map (Fin.succEmb m)).powerset, g t =
        ∏ S : Finset (Fin m), g (S.map (Fin.succEmb m)) := by
    symm
    refine prod_nbij' (fun S => S.map (Fin.succEmb m)) (fun T => univ.filter (fun i => i.succ ∈ T))
      (by simp) (by simp) (fun S _ => ?_) (fun T hT => ?_) (fun _ _ => rfl)
    · ext i
      simp
    · ext x
      replace hT : T ⊆ (univ : Finset (Fin m)).map (Fin.succEmb m) := by simpa using hT
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.coe_succEmb]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hx
        obtain ⟨i, rfl⟩ : ∃ i : Fin m, i.succ = x := by
          have := hT hx
          simp only [mem_map, mem_univ, true_and, Fin.coe_succEmb] at this
          exact this
        exact ⟨i, hx, rfl⟩
  have hu : (univ : Finset (Finset (Fin (m+1)))) =
      (insert 0 ((univ : Finset (Fin m)).map (Fin.succEmb m))).powerset := by
    ext T
    simp only [mem_univ, true_iff, mem_powerset]
    intro x _
    rcases Fin.eq_zero_or_eq_succ x with h | ⟨i, rfl⟩ <;> simp [*]
  rw [hu, prod_powerset_insert h0, hmap, hmap (fun t => f (insert 0 t))]

/-! ### Products of linear forms in a ring of characteristic two -/

variable {A : Type*} [CommRing A]

/-- The product of the nonzero sums `∑_{l ∈ S} vₗ`, `S ≠ ∅`, of a family `v`. -/
def nzProd {m : ℕ} (v : Fin m → A) : A :=
  ∏ S ∈ univ.filter (fun S : Finset (Fin m) => S.Nonempty), ∑ l ∈ S, v l

/-- The polynomial `∏_{S ⊆ Fin m} (X + ∑_{l ∈ S} vₗ)`: the product of `X` and its translates by
the sums of the `vₗ`. -/
def linPoly {m : ℕ} (v : Fin m → A) : A[X] :=
  ∏ S : Finset (Fin m), (X + C (∑ l ∈ S, v l))

theorem nzProd_cons {m : ℕ} (a : A) (v : Fin m → A) :
    nzProd (Fin.cons a v : Fin (m+1) → A) =
      nzProd v * ∏ S : Finset (Fin m), (a + ∑ l ∈ S, v l) := by
  classical
  have h0 (S : Finset (Fin m)) : (0 : Fin (m+1)) ∉ S.map (Fin.succEmb m) := by simp
  simp only [nzProd, prod_filter]
  rw [prod_finset_fin_succ]
  congr 1
  · refine prod_congr rfl fun S _ => ?_
    simp [sum_map]
  · refine prod_congr rfl fun S _ => ?_
    simp only [insert_nonempty, ↓reduceIte]
    rw [sum_insert (h0 S)]
    simp [sum_map]

theorem linPoly_cons_mul {m : ℕ} (a : A) (v : Fin m → A) :
    linPoly (Fin.cons a v : Fin (m+1) → A) = linPoly v * (linPoly v).comp (X + C a) := by
  classical
  have h0 (S : Finset (Fin m)) : (0 : Fin (m+1)) ∉ S.map (Fin.succEmb m) := by simp
  simp only [linPoly]
  rw [prod_finset_fin_succ, Polynomial.prod_comp]
  congr 1
  · refine prod_congr rfl fun S _ => ?_
    simp [sum_map]
  · refine prod_congr rfl fun S _ => ?_
    rw [sum_insert (h0 S)]
    simp only [sum_map, Fin.coe_succEmb, Fin.cons_succ, Fin.cons_zero, map_add, add_comp, X_comp,
      C_comp]
    ring

theorem linPoly_zero (v : Fin 0 → A) : linPoly v = X := by
  rw [linPoly, Fintype.prod_subsingleton _ ∅]
  simp

theorem nzProd_zero (v : Fin 0 → A) : nzProd v = 1 := by
  rw [nzProd, prod_filter, Fintype.prod_subsingleton _ ∅]
  simp

/-- `linPoly v = X · ∏_{S ≠ ∅} (X + ∑_{l ∈ S} vₗ)`. -/
theorem linPoly_eq_X_mul {m : ℕ} (v : Fin m → A) :
    linPoly v = X * ∏ S ∈ univ.filter (fun S : Finset (Fin m) => S.Nonempty),
      (X + C (∑ l ∈ S, v l)) := by
  classical
  rw [linPoly, ← prod_filter_mul_prod_filter_not univ (fun S : Finset (Fin m) => S.Nonempty),
    mul_comm]
  congr 1
  simp [not_nonempty_iff_eq_empty, filter_eq']

/-- The coefficient of `X^r` in `(linPoly v)^r` is `(nzProd v)^r`. -/
theorem coeff_linPoly_pow_self {m : ℕ} (v : Fin m → A) (r : ℕ) :
    ((linPoly v) ^ r).coeff r = nzProd v ^ r := by
  rw [linPoly_eq_X_mul, mul_pow, coeff_X_pow_mul']
  simp only [le_refl, ↓reduceIte, Nat.sub_self]
  rw [coeff_zero_eq_eval_zero, eval_pow, eval_prod, nzProd]
  simp [eval_finsetSum]

theorem coeff_linPoly_one {m : ℕ} (v : Fin m → A) : (linPoly v).coeff 1 = nzProd v := by
  simpa using coeff_linPoly_pow_self v 1

variable [CharP A 2]

/-- `linPoly v` is additive: `L(X + a) = L(X) + L(a)`. -/
theorem linPoly_comp_add {m : ℕ} (v : Fin m → A) (a : A) :
    (linPoly v).comp (X + C a) = linPoly v + C ((linPoly v).eval a) := by
  induction m generalizing a with
  | zero => simp [linPoly_zero]
  | succ m ih =>
    rw [← Fin.cons_self_tail v, linPoly_cons_mul, ih (Fin.tail v) (v 0), mul_comp, add_comp,
      C_comp, ih]
    set P := linPoly (Fin.tail v)
    have h2 : (2 : A[X]) = 0 := CharP.cast_eq_zero A[X] 2
    simp only [eval_mul, eval_add, eval_C, map_mul, map_add]
    linear_combination (P * C (P.eval a)) * h2

/-- `linPoly v` is additive under evaluation. -/
theorem linPoly_eval_add {m : ℕ} (v : Fin m → A) (a b : A) :
    (linPoly v).eval (a + b) = (linPoly v).eval a + (linPoly v).eval b := by
  have := congrArg (eval b) (linPoly_comp_add v a)
  simpa [eval_comp, add_comm] using this

/-- The recursion `L_{m+1} = L_m² + L_m(a) · L_m`. -/
theorem linPoly_cons {m : ℕ} (a : A) (v : Fin m → A) :
    linPoly (Fin.cons a v : Fin (m+1) → A) =
      linPoly v ^ 2 + C ((linPoly v).eval a) * linPoly v := by
  rw [linPoly_cons_mul, linPoly_comp_add]
  ring

theorem sq_add_charTwo {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  linear_combination (a * b) * h2

/-- `linPoly v = X^{2^m} + R` with `2 · deg R ≤ 2^m`. -/
theorem linPoly_eq_add {m : ℕ} (v : Fin m → A) :
    ∃ R : A[X], linPoly v = X ^ 2 ^ m + R ∧ 2 * R.natDegree ≤ 2 ^ m := by
  induction m with
  | zero => exact ⟨0, by simp [linPoly_zero], by simp⟩
  | succ m ih =>
    obtain ⟨R, hR, hdeg⟩ := ih (Fin.tail v)
    rw [← Fin.cons_self_tail v, linPoly_cons, hR, sq_add_charTwo]
    set c := (X ^ 2 ^ m + R).eval (v 0)
    refine ⟨R ^ 2 + C c * (X ^ 2 ^ m + R), ?_, ?_⟩
    · rw [show (X : A[X]) ^ 2 ^ (m+1) = (X ^ 2 ^ m) ^ 2 by rw [← pow_mul, pow_succ]]
      ring
    have h1 : (R ^ 2).natDegree ≤ 2 * R.natDegree := natDegree_pow_le
    have h2 : (C c * (X ^ 2 ^ m + R)).natDegree ≤ 2 ^ m := by
      refine natDegree_C_mul_le _ _ |>.trans (natDegree_add_le _ _ |>.trans ?_)
      exact max_le (natDegree_X_pow_le _) (by omega)
    have := natDegree_add_le (R ^ 2) (C c * (X ^ 2 ^ m + R))
    have : 2 ^ (m+1) = 2 ^ m * 2 := pow_succ 2 m
    omega

theorem natDegree_linPoly_le {m : ℕ} (v : Fin m → A) : (linPoly v).natDegree ≤ 2 ^ m := by
  obtain ⟨R, hR, hdeg⟩ := linPoly_eq_add v
  rw [hR]
  refine natDegree_add_le _ _ |>.trans (max_le (natDegree_X_pow_le _) (by omega))

theorem coeff_linPoly_two_pow_self {m : ℕ} (v : Fin m → A) : (linPoly v).coeff (2 ^ m) = 1 := by
  obtain ⟨R, hR, hdeg⟩ := linPoly_eq_add v
  have : R.natDegree < 2 ^ m := by have := Nat.one_le_two_pow (n := m); omega
  rw [hR, coeff_add, coeff_X_pow_self, coeff_eq_zero_of_natDegree_lt this, add_zero]

/-- The coefficients of `linPoly v` vanish off the powers `2^i`, `i ≤ m`. -/
theorem coeff_linPoly_eq_zero {m n : ℕ} (v : Fin m → A) (hn : ∀ i ≤ m, n ≠ 2 ^ i) :
    (linPoly v).coeff n = 0 := by
  induction m generalizing n with
  | zero =>
    rw [linPoly_zero, coeff_X]
    split_ifs with h
    · exact absurd (by simp [← h]) (hn 0 le_rfl)
    · rfl
  | succ m ih =>
    rw [← Fin.cons_self_tail v, linPoly_cons, coeff_add, coeff_C_mul,
      ih (Fin.tail v) fun i hi => hn i (by omega), mul_zero, add_zero]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [← map_frobenius_expand 2, coeff_map, coeff_expand two_pos]
    split_ifs with h
    · obtain ⟨n', rfl⟩ := h
      rw [ih (Fin.tail v) fun i hi he => hn (i+1) (by omega) (by rw [pow_succ, ← he]; omega),
        map_zero]
    · exact map_zero _

theorem coeff_sq_two_mul (f : A[X]) (n : ℕ) : (f ^ 2).coeff (2 * n) = f.coeff n ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← map_frobenius_expand 2, coeff_map, coeff_expand two_pos]
  simp only [dvd_mul_right, ↓reduceIte]
  rw [Nat.mul_div_cancel_left n two_pos, frobenius_def]

theorem coeff_sq_of_odd (f : A[X]) {n : ℕ} (hn : Odd n) : (f ^ 2).coeff n = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : ¬2 ∣ n := Nat.not_even_iff_odd.mpr hn ∘ even_iff_two_dvd.mpr
  rw [← map_frobenius_expand 2, coeff_map, coeff_expand two_pos]
  simp only [h2, ↓reduceIte, map_zero]

/-- The only odd exponent of `linPoly v` is `1`, and squares have only even exponents: at an odd
exponent `2n + 1`, the product `f² · linPoly v` has the coefficient `f_n² · (linPoly v)₁`. -/
theorem coeff_sq_mul_linPoly {m : ℕ} (v : Fin m → A) (f : A[X]) (n : ℕ) :
    (f ^ 2 * linPoly v).coeff (2 * n + 1) = f.coeff n ^ 2 * nzProd v := by
  rw [coeff_mul, sum_eq_single (2 * n, 1), coeff_sq_two_mul, coeff_linPoly_one]
  · rintro ⟨a, c⟩ hac hne
    rw [mem_antidiagonal] at hac
    rcases Nat.even_or_odd a with ⟨a', rfl⟩ | ha
    · have hc : c ≠ 1 := fun h => hne (by subst h; ext <;> simp; omega)
      rw [coeff_linPoly_eq_zero v fun i _ hi => ?_, mul_zero]
      rcases i with _ | i
      · exact hc (by simpa using hi)
      · rw [pow_succ] at hi
        omega
    · rw [coeff_sq_of_odd f ha, zero_mul]
  · intro h
    simp at h

/-- **The coefficient behind the parity lemma.** For `r < 2^t`, the coefficient of
`X^{2^{t+m}+r}` in `(linPoly v)^{2^t+r}` is `(nzProd v)^r`. By induction on `t`: write
`r = 2r' + b`; the square of `(linPoly v)^{2^{t-1}+r'}` has the coefficient
`(nzProd v)^{2r'}` at `2^{t+m} + 2r'` and no odd exponents, and the only odd exponent of
`linPoly v` is `1`, with coefficient `nzProd v`. -/
theorem coeff_linPoly_pow {m t r : ℕ} (v : Fin m → A) (hr : r < 2 ^ t) :
    ((linPoly v) ^ (2 ^ t + r)).coeff (2 ^ (t + m) + r) = nzProd v ^ r := by
  induction t generalizing r with
  | zero =>
    obtain rfl : r = 0 := by simpa using hr
    simp [coeff_linPoly_two_pow_self]
  | succ t ih =>
    obtain ⟨r', b, hb, rfl⟩ : ∃ r' b, b < 2 ∧ r = 2 * r' + b :=
      ⟨r / 2, r % 2, Nat.mod_lt _ two_pos, (Nat.div_add_mod r 2).symm⟩
    have hr' : r' < 2 ^ t := by rw [pow_succ] at hr; omega
    have hexp : 2 ^ (t + 1) + (2 * r' + b) = 2 * (2 ^ t + r') + b := by rw [pow_succ]; ring
    have hdeg : 2 ^ (t + 1 + m) + (2 * r' + b) = 2 * (2 ^ (t + m) + r') + b := by
      rw [show t + 1 + m = t + m + 1 by ring, pow_succ]; ring
    rw [hexp, hdeg, pow_add, pow_mul']
    interval_cases b
    · rw [pow_zero, mul_one, add_zero, add_zero, coeff_sq_two_mul, ih hr', ← pow_mul, mul_comm]
    · rw [pow_one, coeff_sq_mul_linPoly, ih hr', ← pow_mul, ← pow_succ, mul_comm]

/-! ### The product of the nonzero linear forms over `𝔽₂` -/

open MvPolynomial in
/-- The product of all nonzero linear forms `∑_{i ∈ S} uᵢ`, `∅ ≠ S ⊆ Fin k`, over `𝔽₂`: the top
Dickson invariant `D_k`. -/
def nonzeroForms (k : ℕ) : MvPolynomial (Fin k) (ZMod 2) :=
  nzProd (fun i => MvPolynomial.X i)

/-- `L_m(x) = ∏_{S ⊆ Fin m} (x + ∑_{l ∈ S} uₗ)`, a polynomial in `x` with coefficients in
`𝔽₂[u₀, …, u_{m-1}]`. -/
def linForms (m : ℕ) : (MvPolynomial (Fin m) (ZMod 2))[X] :=
  linPoly (fun l => MvPolynomial.X l)

theorem nonzeroForms_eq_prod (k : ℕ) :
    nonzeroForms k = ∏ S ∈ univ.filter (fun S : Finset (Fin k) => S.Nonempty),
      ∑ i ∈ S, MvPolynomial.X i :=
  rfl

theorem linForms_eq_prod (m : ℕ) :
    linForms m = ∏ S : Finset (Fin m), (X + C (∑ l ∈ S, MvPolynomial.X l)) :=
  rfl

theorem linForms_eval_add (m : ℕ) (a b : MvPolynomial (Fin m) (ZMod 2)) :
    (linForms m).eval (a + b) = (linForms m).eval a + (linForms m).eval b :=
  linPoly_eval_add _ a b

theorem coeff_linForms_eq_zero {m n : ℕ} (hn : ∀ i ≤ m, n ≠ 2 ^ i) : (linForms m).coeff n = 0 :=
  coeff_linPoly_eq_zero _ hn

theorem coeff_linForms_two_pow_self (m : ℕ) : (linForms m).coeff (2 ^ m) = 1 :=
  coeff_linPoly_two_pow_self _

theorem coeff_linForms_one (m : ℕ) : (linForms m).coeff 1 = nonzeroForms m :=
  coeff_linPoly_one _

/-- For `r < 2^t`, the coefficient of `x^{2^{t+m}+r}` in `L_m^{2^t+r}` is `D_m^r`. -/
theorem coeff_linForms_pow {m t r : ℕ} (hr : r < 2 ^ t) :
    ((linForms m) ^ (2 ^ t + r)).coeff (2 ^ (t + m) + r) = nonzeroForms m ^ r :=
  coeff_linPoly_pow _ hr

theorem nonzeroForms_zero : nonzeroForms 0 = 1 :=
  nzProd_zero _

/-- **Splitting off a variable.** `D_{k+1} = D_k(u₁, …, u_k) · L_k(u₀)`, with `u₀` the variable
of the polynomial ring `finSuccEquiv` produces. -/
theorem finSuccEquiv_nonzeroForms (k : ℕ) :
    MvPolynomial.finSuccEquiv (ZMod 2) k (nonzeroForms (k+1)) =
      C (nonzeroForms k) * linForms k := by
  have hv : (fun i => MvPolynomial.finSuccEquiv (ZMod 2) k (MvPolynomial.X i)) =
      (Fin.cons X fun i => C (MvPolynomial.X i) : Fin (k+1) → _) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]
  simp only [nonzeroForms, nzProd, map_prod, map_sum]
  rw [← nzProd, hv, nzProd_cons, linForms, linPoly, nzProd]
  simp [map_sum]

end TopComb.Dickson

module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-!
# Generalized `g`-vectors of symmetric polynomials

For `n = q i + r` with `1 ≤ r ≤ i` let `P_n = (1 + t + ⋯ + t^i)^q (1 + t + ⋯ + t^r)`, and `P_0 = 1`.
The polynomials `t^j P_{n - 2j}` for `0 ≤ j ≤ n / 2` form a basis of the space of the polynomials
of degree at most `n` that are symmetric with center of symmetry `n / 2`. The coefficients of a
symmetric polynomial `h` in this basis are the `g`-vector `g^{(d, i)}(h)`, where `n = d + 1`,
of E. Nevo, *Remarks on missing faces and generalized lower bounds on face numbers*
(arXiv:0810.5487). For large `i` it is the classical `g`-vector, and for `i = 1` it is the
`γ`-vector.

* `TopComb.MissingFaces.IsSymmetric n h`: the space of symmetric polynomials;
* `TopComb.MissingFaces.basisPoly R i n`: the polynomial `P_n`;
* `TopComb.MissingFaces.gVector i n h`: the coefficients, with `IsSymmetric.sum_gVector` (the
  expansion) and `gVector_sum` (the uniqueness);
* `TopComb.MissingFaces.IsSymmetric.gVector_succ_nonneg`: if `g^{(d, i)}(h) ≥ 0`, then
  `g^{(d, i + 1)}(h) ≥ 0`;
* `TopComb.MissingFaces.IsSymmetric.gVector_mul_nonneg`: if `h` and `h'` have nonnegative
  `g`-vectors for the same `i`, then so has `h h'`.

Both theorems use the identity `[b] [a] = [b - 1] [a + 1] + t^b [a - b]` for `1 ≤ b ≤ a`, where
`[m] = 1 + t + ⋯ + t^m`.
-/

@[expose] public section

open Finset Polynomial

namespace TopComb.MissingFaces

/-! ### Symmetric polynomials -/

section Semiring

variable {R : Type*} [CommSemiring R] {n m : ℕ} {h h' : R[X]}

/-- The polynomial `h` has degree at most `n` and is symmetric: the coefficients of `t^k` and
`t^(n - k)` are equal. -/
def IsSymmetric (n : ℕ) (h : R[X]) : Prop := h.natDegree ≤ n ∧ h.reflect n = h

theorem IsSymmetric.coeff_eq (hh : IsSymmetric n h) {k : ℕ} (hk : k ≤ n) :
    h.coeff k = h.coeff (n - k) := by
  conv_lhs => rw [← hh.2]
  rw [coeff_reflect, revAt_le hk]

theorem IsSymmetric.mul (hh : IsSymmetric n h) (hh' : IsSymmetric m h') :
    IsSymmetric (n + m) (h * h') :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hh.1 hh'.1), by
    rw [reflect_mul h h' hh.1 hh'.1, hh.2, hh'.2]⟩

theorem IsSymmetric.add (hh : IsSymmetric n h) (hh' : IsSymmetric n h') :
    IsSymmetric n (h + h') :=
  ⟨natDegree_add_le_of_degree_le hh.1 hh'.1, by rw [reflect_add, hh.2, hh'.2]⟩

theorem IsSymmetric.C_mul (hh : IsSymmetric n h) (a : R) : IsSymmetric n (C a * h) :=
  ⟨natDegree_C_mul_le _ _ |>.trans hh.1, by rw [reflect_C_mul, hh.2]⟩

theorem isSymmetric_one : IsSymmetric 0 (1 : R[X]) := ⟨by simp, by simp⟩

theorem IsSymmetric.pow (hh : IsSymmetric n h) (k : ℕ) : IsSymmetric (k * n) (h ^ k) := by
  induction k with
  | zero => simpa using isSymmetric_one
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact ih.mul hh

theorem isSymmetric_X_pow (j : ℕ) : IsSymmetric (2 * j) (X ^ j : R[X]) := by
  refine ⟨(natDegree_X_pow_le j).trans (by omega), ?_⟩
  rw [← one_mul (X ^ j), ← C_1, reflect_C_mul_X_pow, revAt_le (by omega)]
  congr 2
  omega

/-- The polynomial `1 + t + ⋯ + t^m`. -/
noncomputable def geom (R : Type*) [CommSemiring R] (m : ℕ) : R[X] := ∑ k ∈ range (m + 1), X ^ k

theorem coeff_geom (m k : ℕ) : (geom R m).coeff k = if k ≤ m then 1 else 0 := by
  simp only [geom, finsetSum_coeff, coeff_X_pow, Finset.sum_ite_eq, mem_range, Nat.lt_succ_iff]

@[simp] theorem geom_zero : geom R 0 = 1 := by simp [geom]

theorem geom_succ (m : ℕ) : geom R (m + 1) = geom R m + X ^ (m + 1) := sum_range_succ _ _

theorem isSymmetric_geom (m : ℕ) : IsSymmetric m (geom R m) := by
  have hdeg : (geom R m).natDegree ≤ m := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_geom, ite_eq_right (by omega)]
  refine ⟨hdeg, ?_⟩
  ext k
  rw [coeff_reflect]
  rcases le_or_gt k m with hk | hk
  · rw [revAt_le hk, coeff_geom, coeff_geom, ite_eq_left (Nat.sub_le m k), ite_eq_left hk]
  · rw [revAt_eq_self_of_lt hk]

theorem X_pow_mul_geom_add (b c : ℕ) : geom R (b + c + 1) = geom R b + X ^ (b + 1) * geom R c := by
  rw [geom, show b + c + 1 + 1 = (b + 1) + (c + 1) by ring, sum_range_add, geom, geom, mul_sum]
  simp only [pow_add]

variable (R) in
/-- The polynomial `P_n = (1 + t + ⋯ + t^i)^q (1 + t + ⋯ + t^r)` for `n = q i + r`; see
`basisPoly_eq`. In the notation of arXiv:0810.5487 it is `P_{d, i}` for `n = d + 1`. -/
noncomputable def basisPoly (i n : ℕ) : R[X] := geom R i ^ (n / i) * geom R (n % i)

/-- The polynomial `P_n` for `n = q i + r` with `r ≤ i`. -/
theorem basisPoly_eq {i : ℕ} (hi : 1 ≤ i) (q : ℕ) {r : ℕ} (hr : r ≤ i) :
    basisPoly R i (q * i + r) = geom R i ^ q * geom R r := by
  rcases hr.lt_or_eq with h | rfl
  · rw [basisPoly, add_comm, Nat.add_mul_div_right _ _ hi, Nat.div_eq_of_lt h, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  · rw [basisPoly, show q * r + r = (q + 1) * r by ring, Nat.mul_div_cancel _ hi, Nat.mul_mod_left,
      geom_zero, mul_one, pow_succ]

theorem isSymmetric_basisPoly (i n : ℕ) : IsSymmetric n (basisPoly R i n) := by
  have h := ((isSymmetric_geom (R := R) i).pow (n / i)).mul (isSymmetric_geom (n % i))
  rwa [mul_comm (n / i), Nat.div_add_mod] at h

theorem isSymmetric_X_pow_mul_basisPoly (i : ℕ) {j : ℕ} (hj : 2 * j ≤ n) :
    IsSymmetric n (X ^ j * basisPoly R i (n - 2 * j)) := by
  have h := (isSymmetric_X_pow (R := R) j).mul (isSymmetric_basisPoly i (n - 2 * j))
  rwa [Nat.add_sub_cancel' hj] at h

theorem coeff_zero_basisPoly (i n : ℕ) : (basisPoly R i n).coeff 0 = 1 := by
  have h : ∀ m, (geom R m).coeff 0 = 1 := fun m => by simp [coeff_geom]
  rw [basisPoly, coeff_zero_eq_eval_zero, eval_mul, eval_pow, ← coeff_zero_eq_eval_zero,
    ← coeff_zero_eq_eval_zero, h, h, one_pow, one_mul]

theorem coeff_X_pow_mul_basisPoly_self (i j m : ℕ) :
    (X ^ j * basisPoly R i m).coeff j = 1 := by
  rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_basisPoly]

theorem coeff_X_pow_mul_basisPoly_of_lt (i m : ℕ) {j k : ℕ} (h : k < j) :
    (X ^ j * basisPoly R i m).coeff k = 0 := by
  rw [coeff_X_pow_mul', ite_eq_right (by omega)]

end Semiring

/-! ### The `g`-vector -/

section Ring

variable {R : Type*} [CommRing R] {i n m : ℕ} {h h' : R[X]}

/-- The remainder of `h` after the subtraction of the first `j` multiples of the basis
polynomials. -/
noncomputable def remainder (i n : ℕ) (h : R[X]) : ℕ → R[X]
  | 0 => h
  | j + 1 => remainder i n h j -
      C ((remainder i n h j).coeff j) * (X ^ j * basisPoly R i (n - 2 * j))

/-- The `g`-vector of a symmetric polynomial `h` of degree at most `n`: its coefficients in the
basis of the polynomials `t^j P_{n - 2j}` for `j ≤ n / 2`. In the notation of arXiv:0810.5487 it is
`g^{(d, i)}(h)` for `n = d + 1`. The entries for `j > n / 2` have no meaning. -/
noncomputable def gVector (i n : ℕ) (h : R[X]) (j : ℕ) : R := (remainder i n h j).coeff j

theorem sum_gVector_add_remainder (i n : ℕ) (h : R[X]) (j : ℕ) :
    ∑ k ∈ range j, C (gVector i n h k) * (X ^ k * basisPoly R i (n - 2 * k)) +
      remainder i n h j = h := by
  induction j with
  | zero => simp [remainder]
  | succ j ih =>
    rw [sum_range_succ, remainder, gVector]
    linear_combination ih

theorem coeff_remainder_of_lt (i n : ℕ) (h : R[X]) {j k : ℕ} (hk : k < j) :
    (remainder i n h j).coeff k = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [remainder, coeff_sub, coeff_C_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | rfl
    · rw [ih h1, coeff_X_pow_mul_basisPoly_of_lt i _ h1, mul_zero, sub_zero]
    · rw [coeff_X_pow_mul_basisPoly_self, mul_one, sub_self]

theorem IsSymmetric.remainder (hh : IsSymmetric n h) {j : ℕ} (hj : 2 * j ≤ n + 2) :
    IsSymmetric n (remainder i n h j) := by
  induction j with
  | zero => exact hh
  | succ j ih =>
    rw [MissingFaces.remainder, sub_eq_add_neg, ← neg_mul, ← C_neg]
    exact (ih (by omega)).add ((isSymmetric_X_pow_mul_basisPoly i (by omega)).C_mul _)

/-- **The expansion of a symmetric polynomial in the basis of the `t^j P_{n - 2j}`.** -/
theorem IsSymmetric.sum_gVector (hh : IsSymmetric n h) (i : ℕ) :
    ∑ j ∈ range (n / 2 + 1), C (gVector i n h j) * (X ^ j * basisPoly R i (n - 2 * j)) = h := by
  have h0 : MissingFaces.remainder i n h (n / 2 + 1) = 0 := by
    have hs := hh.remainder (i := i) (j := n / 2 + 1) (by omega)
    ext k
    rw [coeff_zero]
    rcases lt_or_ge k (n / 2 + 1) with hk | hk
    · exact coeff_remainder_of_lt i n h hk
    · rcases le_or_gt k n with hkn | hkn
      · rw [hs.coeff_eq hkn]
        exact coeff_remainder_of_lt i n h (by omega)
      · exact coeff_eq_zero_of_natDegree_lt (hs.1.trans_lt hkn)
  have h1 := sum_gVector_add_remainder i n h (n / 2 + 1)
  rwa [h0, add_zero] at h1

/-- **Uniqueness of the expansion**: the `g`-vector of `∑ c_j t^j P_{n - 2j}` is `c`. -/
theorem gVector_sum (i n : ℕ) (c : ℕ → R) {j : ℕ} (hj : j ≤ n / 2) :
    gVector i n (∑ j ∈ range (n / 2 + 1), C (c j) * (X ^ j * basisPoly R i (n - 2 * j))) j =
      c j := by
  set h := ∑ j ∈ range (n / 2 + 1), C (c j) * (X ^ j * basisPoly R i (n - 2 * j)) with hh
  have hcoeff : ∀ l ≤ n / 2, (∀ k < l, gVector i n h k = c k) → gVector i n h l = c l := by
    intro l hl hlt
    have h1 := sum_gVector_add_remainder i n h l
    rw [Finset.sum_congr rfl fun k hk => by rw [hlt k (mem_range.mp hk)]] at h1
    have h2 : h = ∑ k ∈ range l, C (c k) * (X ^ k * basisPoly R i (n - 2 * k)) +
        ∑ k ∈ Ico l (n / 2 + 1), C (c k) * (X ^ k * basisPoly R i (n - 2 * k)) := by
      rw [sum_range_add_sum_Ico _ (by omega)]
    have h3 : MissingFaces.remainder i n h l =
        ∑ k ∈ Ico l (n / 2 + 1), C (c k) * (X ^ k * basisPoly R i (n - 2 * k)) :=
      add_left_cancel (h1.trans h2)
    rw [gVector, h3, finsetSum_coeff, Finset.sum_eq_single l]
    · rw [coeff_C_mul, coeff_X_pow_mul_basisPoly_self, mul_one]
    · intro k hk hne
      rw [coeff_C_mul, coeff_X_pow_mul_basisPoly_of_lt i _ (by have := mem_Ico.mp hk; omega),
        mul_zero]
    · intro hl'
      exact absurd (mem_Ico.mpr ⟨le_rfl, by omega⟩) hl'
  induction j using Nat.strong_induction_on with
  | _ j ih => exact hcoeff j hj fun k hk => ih k hk (by omega)

/-- `[b + 1] [a] = [b] [a + 1] + t^(b + 1) [a - b - 1]` for `b + 1 ≤ a`, where
`[m] = 1 + t + ⋯ + t^m`. -/
theorem geom_mul_geom (b c : ℕ) : geom R (b + 1) * geom R (b + 1 + c) =
    geom R b * geom R (b + 1 + c + 1) + X ^ (b + 1) * geom R c := by
  have h1 := X_pow_mul_geom_add (R := R) b c
  rw [show b + c + 1 = b + 1 + c by ring] at h1
  rw [geom_succ (b + 1 + c), geom_succ b]
  have h2 : (X ^ (b + 1) : R[X]) * geom R (b + 1 + c) =
      X ^ (b + 1) * geom R b + X ^ (b + 1) * X ^ (b + 1) * geom R c := by
    rw [h1]
    ring
  have h3 : geom R b * X ^ (b + 1 + c + 1) + X ^ (b + 1) * geom R c =
      X ^ (b + 1) * geom R b + X ^ (b + 1) * X ^ (b + 1) * geom R c := by
    have h4 := X_pow_mul_geom_add (R := R) c b
    have h5 := X_pow_mul_geom_add (R := R) b c
    rw [show c + b + 1 = b + c + 1 by ring] at h4
    have h6 : geom R c + X ^ (c + 1) * geom R b = geom R b + X ^ (b + 1) * geom R c :=
      h4.symm.trans h5
    rw [show b + 1 + c + 1 = (b + 1) + (c + 1) by ring, pow_add]
    linear_combination X ^ (b + 1) * h6
  linear_combination h2 - h3

end Ring

/-! ### Nonnegative `g`-vectors -/

section Order

variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R] {i n m : ℕ} {h h' : R[X]}

/-- `h` is a combination of the `t^j P_{n - 2j}` with nonnegative coefficients. -/
def IsNonnegCombination (i n : ℕ) (h : R[X]) : Prop :=
  ∃ c : ℕ → R, (∀ j, 0 ≤ c j) ∧
    h = ∑ j ∈ range (n / 2 + 1), C (c j) * (X ^ j * basisPoly R i (n - 2 * j))

omit [IsOrderedRing R] in
theorem IsNonnegCombination.gVector_nonneg (hh : IsNonnegCombination i n h) {j : ℕ}
    (hj : j ≤ n / 2) : 0 ≤ gVector i n h j := by
  obtain ⟨c, hc, rfl⟩ := hh
  rw [gVector_sum i n c hj]
  exact hc j

omit [IsOrderedRing R] in
theorem IsSymmetric.isNonnegCombination (hh : IsSymmetric n h)
    (hg : ∀ j ≤ n / 2, 0 ≤ gVector i n h j) : IsNonnegCombination i n h := by
  refine ⟨fun j => if j ≤ n / 2 then gVector i n h j else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs with hj
    exacts [hg j hj, le_rfl]
  · conv_lhs => rw [← hh.sum_gVector i]
    exact Finset.sum_congr rfl fun j hj => by
      dsimp only
      rw [ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hj))]

omit [IsOrderedRing R] in
theorem isNonnegCombination_zero : IsNonnegCombination i n (0 : R[X]) :=
  ⟨0, fun _ => le_rfl, by simp⟩

theorem IsNonnegCombination.add (hh : IsNonnegCombination i n h)
    (hh' : IsNonnegCombination i n h') : IsNonnegCombination i n (h + h') := by
  obtain ⟨c, hc, rfl⟩ := hh
  obtain ⟨c', hc', rfl⟩ := hh'
  refine ⟨c + c', fun j => add_nonneg (hc j) (hc' j), ?_⟩
  rw [← sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, C_add, add_mul]

theorem IsNonnegCombination.C_mul (hh : IsNonnegCombination i n h) {a : R} (ha : 0 ≤ a) :
    IsNonnegCombination i n (C a * h) := by
  obtain ⟨c, hc, rfl⟩ := hh
  refine ⟨fun j => a * c j, fun j => mul_nonneg ha (hc j), ?_⟩
  rw [mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [C_mul, mul_assoc]

theorem IsNonnegCombination.sum {ι : Type*} {s : Finset ι} {f : ι → R[X]}
    (hf : ∀ a ∈ s, IsNonnegCombination i n (f a)) : IsNonnegCombination i n (∑ a ∈ s, f a) :=
  Finset.sum_induction f _ (fun _ _ => IsNonnegCombination.add) isNonnegCombination_zero hf

theorem isNonnegCombination_basisPoly (i : ℕ) {j : ℕ} (hj : 2 * j + m = n) :
    IsNonnegCombination i n (X ^ j * basisPoly R i m) := by
  refine ⟨Pi.single j 1, fun k => ?_, ?_⟩
  · rcases eq_or_ne k j with rfl | hk
    · simp
    · simp [hk]
  · rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, C_1, one_mul, show n - 2 * j = m by omega]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk, C_0, zero_mul]
    · intro hj'
      exact absurd (mem_range.mpr (by omega)) hj'

theorem IsNonnegCombination.X_pow_mul (hh : IsNonnegCombination i m h) {j : ℕ}
    (hj : 2 * j + m = n) : IsNonnegCombination i n (X ^ j * h) := by
  obtain ⟨c, hc, rfl⟩ := hh
  rw [mul_sum]
  refine IsNonnegCombination.sum fun k hk => ?_
  rw [mul_left_comm, ← mul_assoc (X ^ j), ← pow_add]
  have := mem_range.mp hk
  exact (isNonnegCombination_basisPoly i (by omega)).C_mul (hc k)

/-- The products of polynomials `1 + t + ⋯ + t^(i + 1)`, `1 + t + ⋯ + t^i` and one
`1 + t + ⋯ + t^r` with `r ≤ i` are nonnegative combinations for `i + 1`. -/
theorem isNonnegCombination_geom_mul (hi : 1 ≤ i) (p q : ℕ) {r : ℕ} (hr : r ≤ i)
    (hn : n = p * (i + 1) + (q * i + r)) :
    IsNonnegCombination (i + 1) n (geom R (i + 1) ^ p * (geom R i ^ q * geom R r)) := by
  induction q generalizing p r n with
  | zero =>
    rw [pow_zero, one_mul, ← basisPoly_eq (by omega) p (by omega : r ≤ i + 1)]
    have := isNonnegCombination_basisPoly (R := R) (i + 1) (j := 0) (n := n)
      (m := p * (i + 1) + r) (by rw [hn]; ring)
    rwa [pow_zero, one_mul] at this
  | succ q ih =>
    rcases r with _ | b
    · rw [geom_zero, mul_one, pow_succ]
      exact ih p le_rfl (by rw [hn]; ring)
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hr
      have h1 := ih (n := n) (p + 1) (r := b) (by omega) (by rw [hn]; ring)
      have h2 := (ih (n := p * (b + 1 + c + 1) + (q * (b + 1 + c) + c)) p (r := c) (by omega)
        rfl).X_pow_mul (j := b + 1) (n := n) (by rw [hn]; ring)
      convert h1.add h2 using 1
      have := geom_mul_geom (R := R) b c
      linear_combination geom R (b + 1 + c + 1) ^ p * geom R (b + 1 + c) ^ q * this

/-- **The hierarchy of the nonnegativity conditions** (E. Nevo, *Remarks on missing faces and
generalized lower bounds on face numbers*, arXiv:0810.5487, Proposition 1.6). Let `h` be a symmetric
polynomial of degree at most `n = d + 1` with center of symmetry `n / 2`. If `g^{(d, i)}(h) ≥ 0`,
then `g^{(d, i + 1)}(h) ≥ 0`. -/
theorem IsSymmetric.gVector_succ_nonneg (hh : IsSymmetric n h) (hi : 1 ≤ i)
    (hg : ∀ j ≤ n / 2, 0 ≤ gVector i n h j) : ∀ j ≤ n / 2, 0 ≤ gVector (i + 1) n h j := by
  intro j hj
  refine IsNonnegCombination.gVector_nonneg ?_ hj
  obtain ⟨c, hc, rfl⟩ := hh.isNonnegCombination hg
  refine IsNonnegCombination.sum fun k hk => IsNonnegCombination.C_mul ?_ (hc k)
  have hk' := mem_range.mp hk
  have := isNonnegCombination_geom_mul (R := R) (n := n - 2 * k) hi 0 ((n - 2 * k) / i)
    (r := (n - 2 * k) % i) (Nat.mod_lt _ hi).le
    (by rw [zero_mul, zero_add, Nat.div_add_mod'])
  rw [pow_zero, one_mul] at this
  exact this.X_pow_mul (by omega)

/-- The products of a power of `1 + t + ⋯ + t^i` and two further polynomials `1 + t + ⋯ + t^r` with
`r ≤ i` are nonnegative combinations. -/
theorem isNonnegCombination_geom_mul_geom (hi : 1 ≤ i) (q : ℕ) {b a : ℕ} (hba : b ≤ a) (ha : a ≤ i)
    (hn : n = q * i + (b + a)) :
    IsNonnegCombination i n (geom R i ^ q * (geom R b * geom R a)) := by
  have key : ∀ (p r j : ℕ), r ≤ i → 2 * j + (p * i + r) = n →
      IsNonnegCombination i n (X ^ j * (geom R i ^ p * geom R r)) := fun p r j hr hj => by
    rw [← basisPoly_eq hi p hr]
    exact isNonnegCombination_basisPoly i hj
  induction b generalizing a with
  | zero =>
    have := key q a 0 ha (by omega)
    rwa [pow_zero, one_mul, ← one_mul (geom R a), ← geom_zero] at this
  | succ b ih =>
    rcases ha.eq_or_lt with rfl | ha'
    · have := key (q + 1) (b + 1) 0 hba (by rw [hn]; ring)
      rw [pow_zero, one_mul] at this
      convert this using 1
      ring
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hba
      have h1 := ih (a := b + 1 + c + 1) (by omega) (by omega) (by omega)
      have h2 := key q c (b + 1) (by omega) (by omega)
      convert h1.add h2 using 1
      have := geom_mul_geom (R := R) b c
      linear_combination geom R i ^ q * this

/-- **Products** (E. Nevo, *Remarks on missing faces and generalized lower bounds on face numbers*,
arXiv:0810.5487, Proposition 4.1). Let `h` and `h'` be symmetric polynomials of degree at most
`n = m₁ + 1` and `m = m₂ + 1` with centers of symmetry `n / 2` and `m / 2`. If `g^{(m₁, i)}(h)` and
`g^{(m₂, i)}(h')` are nonnegative, then so is `g^{(m₁ + m₂ + 1, i)}(h h')`. -/
theorem IsSymmetric.gVector_mul_nonneg (hh : IsSymmetric n h) (hh' : IsSymmetric m h')
    (hi : 1 ≤ i) (hg : ∀ j ≤ n / 2, 0 ≤ gVector i n h j)
    (hg' : ∀ j ≤ m / 2, 0 ≤ gVector i m h' j) :
    ∀ j ≤ (n + m) / 2, 0 ≤ gVector i (n + m) (h * h') j := by
  intro j hj
  refine IsNonnegCombination.gVector_nonneg ?_ hj
  obtain ⟨c, hc, rfl⟩ := hh.isNonnegCombination hg
  obtain ⟨c', hc', rfl⟩ := hh'.isNonnegCombination hg'
  rw [sum_mul_sum]
  refine IsNonnegCombination.sum fun k hk => IsNonnegCombination.sum fun l hl => ?_
  have hk' := mem_range.mp hk
  have hl' := mem_range.mp hl
  set n' := n - 2 * k with hn'
  set m' := m - 2 * l with hm'
  have hn1 := Nat.div_add_mod n' i
  have hm1 := Nat.div_add_mod m' i
  have h1 : IsNonnegCombination i (n' + m') (geom R i ^ (n' / i + m' / i) *
      (geom R (n' % i) * geom R (m' % i))) := by
    rcases le_total (n' % i) (m' % i) with hle | hle
    · exact isNonnegCombination_geom_mul_geom hi _ hle (Nat.mod_lt _ hi).le
        (by rw [add_mul, mul_comm (n' / i), mul_comm (m' / i)]; omega)
    · rw [mul_comm (geom R (n' % i))]
      exact isNonnegCombination_geom_mul_geom hi _ hle (Nat.mod_lt _ hi).le
        (by rw [add_mul, mul_comm (n' / i), mul_comm (m' / i)]; omega)
  have h2 := ((h1.X_pow_mul (j := k + l) (n := n + m) (by omega)).C_mul
    (mul_nonneg (hc k) (hc' l)))
  convert h2 using 1
  rw [Polynomial.C_mul, basisPoly, basisPoly]
  ring

end Order

end TopComb.MissingFaces

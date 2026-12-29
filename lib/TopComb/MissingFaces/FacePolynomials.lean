module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.LinearCombination

/-!
# Face polynomials of joins of boundaries of simplices

The face polynomial of a finite family of finite sets is `∑ s, X ^ #s`. The face polynomial of the
boundary of a simplex with `m` vertices is `boundaryPoly m = (1 + X) ^ m - X ^ m`, and the face
polynomial of a join is the product of the face polynomials.

* `TopComb.MissingFaces.facePoly`, `TopComb.MissingFaces.boundaryPoly`: the definitions;
* `TopComb.MissingFaces.CoeffLE`: the comparison of polynomials coefficient by coefficient;
* `TopComb.MissingFaces.boundaryPoly_mul_boundaryPoly`: for `a + b = c + e` and `e ≤ a`, `e ≤ b`,
  the polynomial `boundaryPoly a * boundaryPoly b` is the sum of `boundaryPoly c * boundaryPoly e`
  and of a polynomial with nonnegative coefficients that is given explicitly;
* `TopComb.MissingFaces.exists_boundaryPoly_mul_eq`: the consequence for the products
  `boundaryPoly (i + 1) ^ q * boundaryPoly (r + 1)`.
-/

@[expose] public section

open Finset Polynomial

namespace TopComb.MissingFaces

/-! ### Comparison of coefficients -/

/-- The coefficients of `p` are at most those of `q`. -/
def CoeffLE (p q : ℕ[X]) : Prop := ∀ n, p.coeff n ≤ q.coeff n

theorem CoeffLE.refl (p : ℕ[X]) : CoeffLE p p := fun _ => le_rfl

theorem CoeffLE.trans {p q r : ℕ[X]} (h : CoeffLE p q) (h' : CoeffLE q r) : CoeffLE p r :=
  fun n => (h n).trans (h' n)

theorem CoeffLE.antisymm {p q : ℕ[X]} (h : CoeffLE p q) (h' : CoeffLE q p) : p = q := by
  ext n
  exact (h n).antisymm (h' n)

theorem coeffLE_add_right (p q : ℕ[X]) : CoeffLE p (p + q) := fun n => by
  rw [coeff_add]
  exact Nat.le_add_right _ _

theorem CoeffLE.mul_left {p q : ℕ[X]} (h : CoeffLE p q) (r : ℕ[X]) : CoeffLE (r * p) (r * q) :=
  fun n => by
    rw [coeff_mul, coeff_mul]
    exact Finset.sum_le_sum fun x _ => Nat.mul_le_mul_left _ (h _)

theorem CoeffLE.sum {ι : Type*} {s : Finset ι} {f g : ι → ℕ[X]}
    (h : ∀ a ∈ s, CoeffLE (f a) (g a)) : CoeffLE (∑ a ∈ s, f a) (∑ a ∈ s, g a) := fun n => by
  rw [finsetSum_coeff, finsetSum_coeff]
  exact Finset.sum_le_sum fun a ha => h a ha n

/-- Equality of sums of polynomials that are comparable coefficient by coefficient. -/
theorem eq_of_sum_eq_sum {ι : Type*} {s : Finset ι} {f g : ι → ℕ[X]}
    (h : ∀ a ∈ s, CoeffLE (f a) (g a)) (he : ∑ a ∈ s, f a = ∑ a ∈ s, g a) :
    ∀ a ∈ s, f a = g a := fun a ha => by
  ext n
  have h1 := congrArg (fun p : ℕ[X] => p.coeff n) he
  simp only [finsetSum_coeff] at h1
  exact (Finset.sum_eq_sum_iff_of_le fun b hb => h b hb n).mp h1 a ha

/-! ### Face polynomials -/

section FacePoly

variable {α : Type*}

/-- The face polynomial `∑ s ∈ F, X ^ #s` of a finite family of finite sets. -/
noncomputable def facePoly (F : Finset (Finset α)) : ℕ[X] := ∑ s ∈ F, X ^ #s

theorem coeff_facePoly (F : Finset (Finset α)) (n : ℕ) :
    (facePoly F).coeff n = #{s ∈ F | #s = n} := by
  simp only [facePoly, finsetSum_coeff, coeff_X_pow, Finset.card_filter]
  exact Finset.sum_congr rfl fun s _ => by simp only [eq_comm]

theorem facePoly_mono {F G : Finset (Finset α)} (h : F ⊆ G) :
    CoeffLE (facePoly F) (facePoly G) := fun n => by
  rw [coeff_facePoly, coeff_facePoly]
  exact card_le_card (filter_subset_filter _ h)

theorem eval_one_facePoly (F : Finset (Finset α)) : (facePoly F).eval 1 = #F := by
  simp [facePoly, eval_finsetSum]

theorem eq_of_facePoly_eq {F G : Finset (Finset α)} (h : F ⊆ G) (he : facePoly F = facePoly G) :
    F = G := by
  refine Finset.eq_of_subset_of_card_le h ?_
  rw [← eval_one_facePoly, ← eval_one_facePoly, he]

end FacePoly

/-! ### Boundaries of simplices -/

/-- The face polynomial of the boundary of a simplex with `m` vertices, including the empty
face. -/
noncomputable def boundaryPoly (m : ℕ) : ℕ[X] := ∑ k ∈ range m, m.choose k • X ^ k

theorem boundaryPoly_add (m : ℕ) : boundaryPoly m + X ^ m = (1 + X) ^ m := by
  rw [add_comm 1 X, add_pow, sum_range_succ, boundaryPoly]
  simp [nsmul_eq_mul, mul_comm]

@[simp] theorem boundaryPoly_zero : boundaryPoly 0 = 0 := by simp [boundaryPoly]

@[simp] theorem boundaryPoly_one : boundaryPoly 1 = 1 := by simp [boundaryPoly]

theorem boundaryPoly_ne_zero {m : ℕ} (hm : m ≠ 0) : boundaryPoly m ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  intro h
  have h1 := congrArg (fun p : ℕ[X] => p.coeff 0) h
  simp only [boundaryPoly, sum_range_succ', finsetSum_coeff, coeff_add, coeff_zero] at h1
  simp at h1

theorem sum_ssubsets {α : Type*} [DecidableEq α] (M : Finset α) :
    ∑ s ∈ M.ssubsets, (X : ℕ[X]) ^ #s = boundaryPoly #M := by
  have h := Finset.sum_pow_mul_eq_add_pow (X : ℕ[X]) 1 M
  simp only [one_pow, mul_one] at h
  rw [add_comm, ← boundaryPoly_add, ← Finset.insert_erase (mem_powerset_self M),
    Finset.sum_insert (notMem_erase _ _), add_comm] at h
  exact add_right_cancel h

theorem map_boundaryPoly (m : ℕ) :
    (boundaryPoly m).map (Nat.castRingHom ℤ) = (1 + X) ^ m - X ^ m := by
  have h := congrArg (Polynomial.map (Nat.castRingHom ℤ)) (boundaryPoly_add m)
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_one, map_X] at h
  exact eq_sub_of_add_eq h

/-- **The product of two boundary polynomials.** If `a + b = c + e` and `e ≤ a, b`, then
`((1+X)^a - X^a)((1+X)^b - X^b)` is the sum of `((1+X)^c - X^c)((1+X)^e - X^e)` and of
`(X(1+X))^e ((1+X)^(b-e) - X^(b-e)) ((1+X)^(a-e) - X^(a-e))`. -/
theorem boundaryPoly_mul_boundaryPoly {a b c e : ℕ} (h : a + b = c + e) (ha : e ≤ a)
    (hb : e ≤ b) : boundaryPoly a * boundaryPoly b = boundaryPoly c * boundaryPoly e +
      (X * (1 + X)) ^ e * (boundaryPoly (b - e) * boundaryPoly (a - e)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain rfl : c = e + a + b := by omega
  refine Polynomial.map_injective (Nat.castRingHom ℤ) (by exact Nat.cast_injective) ?_
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_boundaryPoly,
    Polynomial.map_one, map_X, Nat.add_sub_cancel_left, mul_pow]
  ring

/-- The comparison that is used in the induction on the dimension: let `n = q i + r` with `r ≤ i`
and `1 ≤ l ≤ i`, `l ≤ n`. Then `n - l = q' i + r'` with `r' ≤ i` such that the product for `q'` and
`r'`, multiplied by `boundaryPoly (l + 1)`, is the product for `q` and `r` plus a polynomial `ρ`,
and `ρ = 0` only for `l = r` or `l = i`. -/
theorem exists_boundaryPoly_mul_eq {i q r l : ℕ} (hr : r ≤ i) (hl : 1 ≤ l) (hli : l ≤ i)
    (hln : l ≤ q * i + r) : ∃ q' r' : ℕ, ∃ ρ : ℕ[X], r' ≤ i ∧ q * i + r = q' * i + r' + l ∧
      boundaryPoly (l + 1) * (boundaryPoly (i + 1) ^ q' * boundaryPoly (r' + 1)) =
        boundaryPoly (i + 1) ^ q * boundaryPoly (r + 1) + ρ ∧
      (ρ = 0 → l = r ∧ q' = q ∧ r' = 0 ∨ l = i ∧ q = q' + 1 ∧ r' = r) := by
  have hX : (X * (1 + X) : ℕ[X]) ≠ 0 := by
    refine mul_ne_zero X_ne_zero fun h => ?_
    have := congrArg (fun p : ℕ[X] => p.coeff 0) h
    simp at this
  rcases le_or_gt l r with hlr | hlr
  · refine ⟨q, r - l, boundaryPoly (i + 1) ^ q * ((X * (1 + X)) ^ 1 *
      (boundaryPoly (r - l + 1 - 1) * boundaryPoly (l + 1 - 1))), by omega, by omega, ?_, ?_⟩
    · rw [mul_left_comm, boundaryPoly_mul_boundaryPoly (a := l + 1) (b := r - l + 1) (c := r + 1)
        (e := 1) (by omega) (by omega) (by omega), boundaryPoly_one, mul_one, mul_add]
    · intro h
      left
      have h1 : r - l = 0 := by
        by_contra hne
        exact mul_ne_zero (pow_ne_zero _ (boundaryPoly_ne_zero (by omega)))
          (mul_ne_zero (pow_ne_zero _ hX) (mul_ne_zero (boundaryPoly_ne_zero (by omega))
            (boundaryPoly_ne_zero (by omega)))) h
      exact ⟨by omega, rfl, h1⟩
  · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero ?_
      rintro rfl
      omega
    refine ⟨q, i + r - l, boundaryPoly (i + 1) ^ q * ((X * (1 + X)) ^ (r + 1) *
      (boundaryPoly (i + r - l + 1 - (r + 1)) * boundaryPoly (l + 1 - (r + 1)))), by omega, ?_,
      ?_, ?_⟩
    · rw [add_mul]
      omega
    · rw [mul_left_comm, boundaryPoly_mul_boundaryPoly (a := l + 1) (b := i + r - l + 1)
        (c := i + 1) (e := r + 1) (by omega) (by omega) (by omega), mul_add,
        pow_succ (boundaryPoly (i + 1)), mul_assoc]
    · intro h
      right
      have h1 : i - l = 0 := by
        by_contra hne
        exact mul_ne_zero (pow_ne_zero _ (boundaryPoly_ne_zero (by omega)))
          (mul_ne_zero (pow_ne_zero _ hX) (mul_ne_zero (boundaryPoly_ne_zero (by omega))
            (boundaryPoly_ne_zero (by omega)))) h
      exact ⟨by omega, rfl, by omega⟩

end TopComb.MissingFaces

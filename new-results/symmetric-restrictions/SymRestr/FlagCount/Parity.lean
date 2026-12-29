module

public import SymRestr.FlagCount.Main
public import SymRestr.TheoremB

/-!
# The coefficients in Remark 3.2

Let `E = E_{2r₁} ⊕ ⋯ ⊕ E_{2rₘ}` be the bundle over `Fl_{n,2}` that belongs to forms of the even
degrees `2r₁, …, 2rₘ`, let `S = ∑ C(rᵢ + 2, 3)` and `A = ∑ C(rᵢ + 1, 2)`. If `A` is even and
`n = 2S + 3`, both coefficients of the Euler class `e(E)` in formula (2.2) vanish.

* `SymRestr.coeff_euler_eq_zero_of_even`: the coefficients of `x^u y^v` in `e(E)` with odd `v` are
  zero if `A` is even;
* `SymRestr.remark_3_2`: the two coefficients in (2.2) vanish, and the signed number of the zeros of
  every section of `E` with nondegenerate zeros is `0`.

That some section of `E` has no zero is not treated here.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace SymRestr

variable {m : ℕ}

/-- The substitution `(x, y) ↦ (x, -y)`. -/
def reflectSnd : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ := aeval ![X 0, -X 1]

theorem coeff_reflectSnd (P : MvPolynomial (Fin 2) ℤ) (u : Fin 2 →₀ ℕ) :
    (reflectSnd P).coeff u = (-1) ^ u 1 * P.coeff u := by
  induction P using MvPolynomial.induction_on' with
  | monomial v a =>
    have h : reflectSnd (monomial v a) = C ((-1) ^ v 1) * monomial v a := by
      rw [reflectSnd, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
        monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, algebraMap_eq,
        neg_pow (X 1 : MvPolynomial (Fin 2) ℤ), map_pow, map_neg, map_one]
      ring
    rw [h, coeff_C_mul, coeff_monomial]
    split_ifs with h1
    · rw [h1]
    · simp
  | add P Q hP hQ => rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, mul_add]; exact congrArg₂ (· + ·) hP hQ

/-- The Euler class of `E_{2r₁} ⊕ ⋯ ⊕ E_{2rₘ}`, the product of the linear forms of all weights. -/
def eulerEven (r : Fin m → ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∏ l : Σ i, WeightIndex 2 (2 * r i), (C (weight l.2.1 0) * X 0 + C (weight l.2.1 1) * X 1)

theorem reflectSnd_eulerEven (r : Fin m → ℕ) :
    reflectSnd (eulerEven r) = (-1) ^ (∑ i, (r i + 1).choose 2) * eulerEven r := by
  classical
  let R := weightReflection fun i => 2 * r i
  let e : (Σ i, WeightIndex 2 (2 * r i)) ≃ Σ i, WeightIndex 2 (2 * r i) :=
    ⟨R.map, R.map, R.map_map, R.map_map⟩
  have h (l : Σ i, WeightIndex 2 (2 * r i)) :
      reflectSnd (C (weight l.2.1 0) * X 0 + C (weight l.2.1 1) * X 1) =
        (if weight l.2.1 0 = 0 then -1 else 1) *
          (C (weight (e l).2.1 0) * X 0 + C (weight (e l).2.1 1) * X 1) := by
    have h1 : reflectSnd (C (weight l.2.1 0) * X 0 + C (weight l.2.1 1) * X 1) =
        C (weight l.2.1 0) * X 0 - C (weight l.2.1 1) * X 1 := by
      simp [reflectSnd, sub_eq_add_neg]
    rw [h1]
    split_ifs with h2
    · have h3 : (e l).2.1 = l.2.1 := ite_eq_left h2
      rw [h3, h2]
      simp
    · have h3 : (e l).2.1 = swapSecond l.2.1 := coe_reflectIndex h2
      rw [h3]
      have h4 : weight (swapSecond l.2.1) 1 = -weight l.2.1 1 := by simp [weight]
      have h5 : weight (swapSecond l.2.1) 0 = weight l.2.1 0 := rfl
      rw [h4, h5, C_neg]
      ring
  have h2 : (Finset.univ.filter fun l : Σ i, WeightIndex 2 (2 * r i) => weight l.2.1 0 = 0).card =
      ∑ i, (r i + 1).choose 2 := by
    rw [card_filter_sigma fun l : Σ i, WeightIndex 2 (2 * r i) => weight l.2.1 0 = 0]
    exact Finset.sum_congr rfl fun i _ => (card_axis_even (r i)).2
  rw [eulerEven, map_prod, Finset.prod_congr rfl fun l _ => h l, Finset.prod_mul_distrib,
    Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, h2,
    e.prod_comp fun l => C (weight l.2.1 0) * X 0 + C (weight l.2.1 1) * X 1]

/-- If `A` is even, the coefficients of `x^u y^v` in `e(E)` with odd `v` are zero. -/
theorem coeff_euler_eq_zero_of_even {r : Fin m → ℕ} (hA : Even (∑ i, (r i + 1).choose 2))
    {u : Fin 2 →₀ ℕ} (hu : Odd (u 1)) : (eulerEven r).coeff u = 0 := by
  have h := coeff_reflectSnd (eulerEven r) u
  rw [reflectSnd_eulerEven, hA.neg_one_pow, one_mul, hu.neg_one_pow] at h
  omega

theorem card_weights_even (r : Fin m → ℕ) :
    Fintype.card (Σ i, WeightIndex 2 (2 * r i)) = 4 * ∑ i, (r i + 2).choose 3 := by
  rw [Fintype.card_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := two_mul_card_weightIndex 2 (2 * r i)
  rw [torusRank_two_even] at h
  omega

/-- **Remark 3.2, the coefficients.** Let `A = ∑ C(rᵢ + 1, 2)` be even, `S = ∑ C(rᵢ + 2, 3) ≥ 1` and
`n = 2S + 3`. Then the coefficients of `x^{n-2} y^{n-4}` and `x^{n-4} y^{n-2}` in `e(E)` vanish, and
the signed number of the zeros of every continuously differentiable section of `E` with
nondegenerate zeros is `0`. -/
theorem remark_3_2 {n : ℕ} {r : Fin m → ℕ} (hA : Even (∑ i, (r i + 1).choose 2))
    (hS : 1 ≤ ∑ i, (r i + 2).choose 3) (hn : n = 2 * ∑ i, (r i + 2).choose 3 + 3) :
    (eulerEven r).coeff (Finsupp.single 0 (n - 2) + Finsupp.single 1 (n - 4)) = 0 ∧
    (eulerEven r).coeff (Finsupp.single 0 (n - 4) + Finsupp.single 1 (n - 2)) = 0 ∧
    ∀ F : (Fin 2 → EuclideanSpace ℂ (Fin n)) → (Σ i, WeightIndex 2 (2 * r i)) → ℂ,
      IsStiefelEquivariant (fun l => weight l.2.1) F →
      (∀ z ∈ stiefelFrames 2 n, ContDiffAt ℝ 1 F z) →
      (∀ z ∈ stiefelFrames 2 n, F z = 0 → IsStiefelNondegenerateZero F z) →
      (∃ R, IsStiefelTransversal F R) ∧
        ∀ R, IsStiefelTransversal F R → ∑ z ∈ R, stiefelSign F z = 0 := by
  have h1 : (eulerEven r).coeff (Finsupp.single 0 (n - 2) + Finsupp.single 1 (n - 4)) = 0 := by
    refine coeff_euler_eq_zero_of_even hA ?_
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    exact ⟨∑ i, (r i + 2).choose 3 - 1, by simp; omega⟩
  have h2 : (eulerEven r).coeff (Finsupp.single 0 (n - 4) + Finsupp.single 1 (n - 2)) = 0 := by
    refine coeff_euler_eq_zero_of_even hA ?_
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    exact ⟨∑ i, (r i + 2).choose 3, by simp; omega⟩
  refine ⟨h1, h2, fun F hF hd h0 => ?_⟩
  obtain ⟨h3, h4⟩ := formula_2_3 (by omega) (by rw [card_weights_even]; omega) hF hd h0
  refine ⟨h3, fun R hR => (h4 R hR).trans ?_⟩
  change 4 * ((eulerEven r).coeff _ - (eulerEven r).coeff _) = 0
  rw [h1, h2, sub_zero, mul_zero]

end SymRestr

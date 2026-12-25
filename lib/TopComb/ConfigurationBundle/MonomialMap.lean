module

public import TopComb.RegularMaps.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The map given by all monomials of bounded degree in each variable is regular

The map `x ↦ (x₁^{e₁} ⋯ x_d^{e_d})_e`, where `e` runs through the vectors of exponents with
`0 ≤ e_a < n`, takes any `n` distinct points of `ℝ^d` to linearly independent vectors
(`RegularMaps.isRegular_monomialMap`): for distinct points `p₁, …, p_n` and every `i` there is a
polynomial of degree less than `n` in each variable that vanishes at the points `p_j`, `j ≠ i`, and
not at `p_i`, namely a product of `n - 1` linear polynomials. So for all `d` and `n` there is an
`n`-regular map from `ℝ^d` to a space of finite dimension.
-/

@[expose] public section

noncomputable section

open Module

namespace TopComb.RegularMaps

variable {d n : ℕ}

/-- The map of `ℝ^d` given by the monomials `x₁^{e₁} ⋯ x_d^{e_d}` with `0 ≤ e_a < n`. -/
def monomialMap (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d → Fin n) :=
  WithLp.toLp 2 fun e ↦ ∏ a, x a ^ (e a : ℕ)

theorem continuous_monomialMap (d n : ℕ) : Continuous (monomialMap d n) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun e ↦ ?_)
  fun_prop

/-- The values of a polynomial of degree less than `n` in each variable are linear combinations of
the coordinates of `monomialMap d n`. -/
theorem eval_eq_sum_monomialMap {f : MvPolynomial (Fin d) ℝ} (hf : ∀ a, f.degreeOf a < n)
    (x : EuclideanSpace ℝ (Fin d)) : MvPolynomial.eval (fun a ↦ x a) f =
      ∑ e : Fin d → Fin n, f.coeff (Finsupp.equivFunOnFinite.symm fun a ↦ (e a : ℕ)) *
        monomialMap d n x e := by
  rw [MvPolynomial.eval_eq']
  have hinj : Function.Injective fun e : Fin d → Fin n ↦
      Finsupp.equivFunOnFinite.symm fun a ↦ (e a : ℕ) := fun e e' h ↦
    funext fun a ↦ Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) a)
  refine (Finset.sum_subset (s₁ := f.support) (s₂ := Finset.univ.image fun e : Fin d → Fin n ↦
    Finsupp.equivFunOnFinite.symm fun a ↦ (e a : ℕ)) (fun m hm ↦ ?_) fun m _ hm ↦ ?_).trans
    (Finset.sum_image fun e _ e' _ h ↦ hinj h)
  · have h (a : Fin d) : m a < n := (MvPolynomial.monomial_le_degreeOf a hm).trans_lt (hf a)
    exact Finset.mem_image.2 ⟨fun a ↦ ⟨m a, h a⟩, Finset.mem_univ _, Finsupp.ext fun _ ↦ rfl⟩
  · rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]

/-- For `n` distinct points and an index `i` there is a polynomial of degree less than `n` in each
variable that vanishes at the points with an index different from `i`, and not at the point with
index `i`. -/
theorem exists_polynomial_separating {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp : Function.Injective p) (i : Fin n) : ∃ f : MvPolynomial (Fin d) ℝ,
      (∀ a, f.degreeOf a < n) ∧ (∀ j, j ≠ i → MvPolynomial.eval (fun a ↦ p j a) f = 0) ∧
        MvPolynomial.eval (fun a ↦ p i a) f ≠ 0 := by
  classical
  have h (j : {j // j ≠ i}) : ∃ a, p i a ≠ p j a := by
    by_contra! h0
    exact j.2 (hp (PiLp.ext h0)).symm
  choose b hb using h
  let l (j : {j // j ≠ i}) : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.X (b j) - MvPolynomial.C (p j (b j))
  have hl (j : {j // j ≠ i}) (x : Fin d → ℝ) : MvPolynomial.eval x (l j) = x (b j) - p j (b j) := by
    simp [l]
  refine ⟨∏ j, l j, fun a ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · have h1 (s : Finset {j // j ≠ i}) : (∏ j ∈ s, l j).degreeOf a ≤ s.card := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hjs ih =>
        rw [Finset.prod_insert hjs, Finset.card_insert_of_notMem hjs]
        have h2 : (l j).degreeOf a ≤ 1 := by
          refine (MvPolynomial.degreeOf_sub_le a _ _).trans ?_
          rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]
          split_ifs <;> simp
        have h3 := MvPolynomial.degreeOf_mul_le a (l j) (∏ j ∈ s, l j)
        omega
    refine (h1 _).trans_lt ?_
    rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    exact Nat.sub_lt i.pos one_pos
  · rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨j, hj⟩) (by rw [hl, sub_self])
  · rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun j _ ↦ ?_
    rw [hl]
    exact sub_ne_zero.2 (hb j)

/-- **The monomials of degree less than `n` in each variable give an `n`-regular map** of `ℝ^d`. -/
theorem isRegular_monomialMap (d n : ℕ) : IsRegular n (monomialMap d n) := by
  refine ⟨continuous_monomialMap d n, fun p hp ↦ Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_⟩
  obtain ⟨f, hf, h0, hi⟩ := exists_polynomial_separating hp i
  have h1 (e : Fin d → Fin n) : ∑ j, c j * monomialMap d n (p j) e = 0 := by
    have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin d → Fin n) ↦ w e) hc
    simpa using h2
  have h2 : ∑ j, c j * MvPolynomial.eval (fun a ↦ p j a) f = 0 := by
    simp only [eval_eq_sum_monomialMap hf, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    simp only [mul_left_comm (c _)]
    rw [← Finset.mul_sum, h1, mul_zero]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj ↦ by rw [h0 j hj, mul_zero]]
    at h2
  exact (mul_eq_zero.1 h2).resolve_right hi

end TopComb.RegularMaps

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Fractions of polynomials with products of linear forms as denominators

Let `L i`, `i : K`, be finitely many polynomials of total degree at most one in the variables `σ`,
and let `U` be a set of points. The predicate `IsFractionOn U L k e g` says that on `U` the function
`g` is a fraction with the denominator `∏ i, (L i)^(k i)` and a numerator of total degree at most
`∑ i, k i + e`. The number `e` bounds the difference of the degrees of the numerator and the
denominator. The file contains the rules for sums, products, determinants and polynomials in such
functions.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, proof of Proposition 3.5.
-/

public section

open Finset MvPolynomial

namespace TopComb.PolytopeSections

variable {σ K : Type*} [Fintype K] {U : Set (σ → ℝ)} {L : K → MvPolynomial σ ℝ}
  {k k' : K → ℕ} {e e' : ℕ} {g g' : (σ → ℝ) → ℝ}

/-- On `U` the function `g` times `∏ i, (L i)^(k i)` is a polynomial of total degree at most
`∑ i, k i + e`. -/
@[expose]
def IsFractionOn (U : Set (σ → ℝ)) (L : K → MvPolynomial σ ℝ) (k : K → ℕ) (e : ℕ)
    (g : (σ → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ ∑ i, k i + e ∧
    ∀ y ∈ U, g y * ∏ i, eval y (L i) ^ k i = eval y p

namespace IsFractionOn

theorem congr (h : IsFractionOn U L k e g) (hg : ∀ y ∈ U, g' y = g y) :
    IsFractionOn U L k e g' := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨p, hp, fun y hy => by rw [hg y hy, h y hy]⟩

/-- A polynomial is a fraction with the denominator `1`. -/
theorem of_eval {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ e) (hg : ∀ y ∈ U, g y = eval y p) :
    IsFractionOn U L 0 e g :=
  ⟨p, by simpa using hp, fun y hy => by simp [hg y hy]⟩

theorem const (c : ℝ) : IsFractionOn U L 0 0 fun _ => c :=
  of_eval (p := C c) (by simp) (by simp)

theorem mul (h : IsFractionOn U L k e g) (h' : IsFractionOn U L k' e' g') :
    IsFractionOn U L (k + k') (e + e') fun y => g y * g' y := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨p', hp', h'⟩ := h'
  refine ⟨p * p', (totalDegree_mul _ _).trans ?_, fun y hy => ?_⟩
  · simp only [Pi.add_apply, sum_add_distrib]
    omega
  · rw [map_mul, ← h y hy, ← h' y hy]
    simp only [Pi.add_apply, pow_add, prod_mul_distrib]
    ring

/-- The denominator may be multiplied by further forms `L i`. -/
theorem mono (h : IsFractionOn U L k e g) (hL : ∀ i, (L i).totalDegree ≤ 1) (hk : k ≤ k')
    (he : e ≤ e') : IsFractionOn U L k' e' g := by
  obtain ⟨p, hp, h⟩ := h
  refine ⟨p * ∏ i, L i ^ (k' i - k i), (totalDegree_mul _ _).trans ?_, fun y hy => ?_⟩
  · have h1 : (∏ i, L i ^ (k' i - k i)).totalDegree ≤ ∑ i, (k' i - k i) :=
      (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ =>
        (totalDegree_pow _ _).trans (mul_le_of_le_one_right (Nat.zero_le _) (hL i)))
    have h2 : ∑ i, k i + ∑ i, (k' i - k i) = ∑ i, k' i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.add_sub_cancel' (hk i)
    omega
  · rw [map_mul, ← h y hy, mul_assoc, map_prod]
    simp only [map_pow]
    rw [← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun i _ => by rw [← pow_add, Nat.add_sub_cancel' (hk i)]

theorem sum {ι : Type*} {s : Finset ι} {g : ι → (σ → ℝ) → ℝ}
    (h : ∀ j ∈ s, IsFractionOn U L k e (g j)) : IsFractionOn U L k e fun y => ∑ j ∈ s, g j y := by
  choose! p hp h using h
  refine ⟨∑ j ∈ s, p j, totalDegree_finsetSum_le hp, fun y hy => ?_⟩
  rw [map_sum, sum_mul]
  exact sum_congr rfl fun j hj => h j hj y hy

theorem const_mul (h : IsFractionOn U L k e g) (c : ℝ) : IsFractionOn U L k e fun y => c * g y := by
  simpa using (const (U := U) (L := L) c).mul h

theorem sub (h : IsFractionOn U L k e g) (h' : IsFractionOn U L k e g') :
    IsFractionOn U L k e fun y => g y - g' y := by
  have h1 := IsFractionOn.sum (s := Finset.univ) (g := ![g, fun y => -1 * g' y])
    (fun j _ => by
      refine Fin.cases h (fun j => ?_) j
      simpa using h'.const_mul (-1))
  exact h1.congr fun y _ => by simp [sub_eq_add_neg]

theorem prod {ι : Type*} {s : Finset ι} {k : ι → K → ℕ} {e : ι → ℕ} {g : ι → (σ → ℝ) → ℝ}
    (h : ∀ j ∈ s, IsFractionOn U L (k j) (e j) (g j)) :
    IsFractionOn U L (∑ j ∈ s, k j) (∑ j ∈ s, e j) fun y => ∏ j ∈ s, g j y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (U := U) (L := L) 1
  | insert j s hj ih =>
    simp only [sum_insert hj, prod_insert hj]
    exact (h j (mem_insert_self j s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem pow (h : IsFractionOn U L k e g) (n : ℕ) :
    IsFractionOn U L (n • k) (n * e) fun y => g y ^ n := by
  simpa using IsFractionOn.prod (s := Finset.range n) fun _ _ => h

/-- **Determinants**: the bounds for the rows add up. -/
theorem det {n : ℕ} {M : (σ → ℝ) → Matrix (Fin n) (Fin n) ℝ} {k : Fin n → K → ℕ} {e : Fin n → ℕ}
    (h : ∀ i j, IsFractionOn U L (k i) (e i) fun y => M y i j) :
    IsFractionOn U L (∑ i, k i) (∑ i, e i) fun y => (M y).det := by
  simp only [Matrix.det_apply']
  refine IsFractionOn.sum fun π _ => IsFractionOn.const_mul ?_ _
  rw [← Equiv.sum_comp π k, ← Equiv.sum_comp π e]
  exact IsFractionOn.prod fun i _ => h (π i) i

/-- **Polynomials in fractions**: let the functions `w i j` have the denominator given by `k i`. If
a polynomial has total degree at most `D`, the denominator for its value is given by
`D • ∑ i, k i`. -/
theorem eval_polynomial {ι κ : Type*} [Fintype ι] [Fintype κ] {w : κ → ι → (σ → ℝ) → ℝ}
    {k : κ → K → ℕ} {e D : ℕ} (hL : ∀ i, (L i).totalDegree ≤ 1)
    (h : ∀ i j, IsFractionOn U L (k i) e (w i j)) {q : MvPolynomial (κ × ι) ℝ}
    (hq : q.totalDegree ≤ D) :
    IsFractionOn U L (D • ∑ i, k i) (D * e) fun y => eval (fun x => w x.1 x.2 y) q := by
  simp only [eval_eq']
  refine IsFractionOn.sum fun c hc => IsFractionOn.const_mul ?_ _
  have hc1 : ∑ x, c x ≤ D := by
    refine le_trans ?_ ((le_totalDegree hc).trans hq)
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  have h1 := IsFractionOn.prod (s := Finset.univ) fun x _ => (h x.1 x.2).pow (c x)
  refine h1.mono hL ?_ ?_
  · rw [Fintype.sum_prod_type, smul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [← sum_smul]
    refine smul_le_smul_of_nonneg_right ?_ zero_le
    rw [Fintype.sum_prod_type] at hc1
    exact (single_le_sum (f := fun i => ∑ j, c (i, j)) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans hc1
  · rw [← sum_mul]
    exact Nat.mul_le_mul_right e hc1

end IsFractionOn

end TopComb.PolytopeSections

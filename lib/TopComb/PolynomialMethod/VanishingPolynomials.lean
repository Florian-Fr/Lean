module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Polynomials of small degree that vanish on a finite set

Tools for the polynomial method in incidence geometry.

* `TopComb.PolynomialMethod.finrank_restrictTotalDegree`: the space of the polynomials in `d`
  variables of total degree at most `b` has dimension `C(b + d, d)`;
* `TopComb.PolynomialMethod.exists_vanishing_polynomial`: for every set of fewer than `C(b + d, d)`
  points there is a nonzero polynomial of degree at most `b` that vanishes on the set;
* `TopComb.PolynomialMethod.aeval_eq_zero_of_card_lt`: **restriction to curves**: a polynomial of
  degree at most `b` that vanishes at more than `b n` points of a curve with a polynomial
  parametrization of degree at most `n` vanishes on the curve;
* `TopComb.PolynomialMethod.eval_line_eq_zero_of_card_lt`: the same for a line, with more than `b`
  points;
* `TopComb.PolynomialMethod.derivative_aeval`,
  `TopComb.PolynomialMethod.sum_pderiv_mul_derivative_eq_zero`: the chain rule along a curve, and
  the orthogonality of the gradient and the tangents if the polynomial vanishes on the curve;
* `TopComb.PolynomialMethod.exists_pderiv_ne_zero_totalDegree_lt`: a polynomial of positive degree
  over a field of characteristic zero has a nonzero partial derivative of smaller degree.

## References

* H. Kaplan, M. Sharir, E. Shustin, *On lines and joints*, arXiv:0906.0558, Proposition 2.
-/

@[expose] public section

open Finset Module

namespace TopComb.PolynomialMethod

variable {σ K : Type*} [Fintype σ] [Field K]

/-! ### Polynomials that vanish on a finite set -/

variable (σ) in
/-- The number of monomials of degree at most `b` in `d` variables is `C(b + d, d)`. -/
theorem card_monomials_le (b : ℕ) :
    Nat.card {s : σ →₀ ℕ | (s.sum fun _ e => e) ≤ b} =
      (b + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  let e : {s : σ →₀ ℕ | (s.sum fun _ e => e) ≤ b} ≃ {P : Option σ → ℕ // ∑ i, P i = b} :=
    { toFun := fun s => ⟨fun o => o.elim (b - ∑ i, s.1 i) s.1, by
        have h : ∑ i, s.1 i ≤ b := by
          have := s.2
          rwa [Set.mem_ofPred_eq, Finsupp.sum_fintype _ _ fun _ => rfl] at this
        rw [Fintype.sum_option]
        simp only [Option.elim_none, Option.elim_some]
        omega⟩
      invFun := fun P => ⟨Finsupp.equivFunOnFinite.symm fun i => P.1 (some i), by
        have := P.2
        rw [Fintype.sum_option] at this
        rw [Set.mem_ofPred_eq, Finsupp.sum_fintype _ _ fun _ => rfl]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        omega⟩
      left_inv := fun s => by ext; simp
      right_inv := fun P => by
        ext o
        have := P.2
        rw [Fintype.sum_option] at this
        cases o
        · simp only [Option.elim_none, Finsupp.equivFunOnFinite_symm_apply_apply]
          omega
        · simp }
  rw [Nat.card_congr (e.trans (Sym.equivNatSumOfFintype (Option σ) b).symm),
    Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_option]
  rw [show Fintype.card σ + 1 + b - 1 = b + Fintype.card σ by omega]
  exact Nat.choose_symm_add

variable (σ K) in
/-- The space of the polynomials in `d` variables of total degree at most `b` has dimension
`C(b + d, d)`. -/
theorem finrank_restrictTotalDegree (b : ℕ) :
    finrank K (MvPolynomial.restrictTotalDegree σ K b) =
      (b + Fintype.card σ).choose (Fintype.card σ) := by
  rw [← card_monomials_le]
  exact finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport K _)

/-- **Vanishing polynomials** (Proposition 2 of H. Kaplan, M. Sharir and E. Shustin, *On lines and
joints*, arXiv:0906.0558). For a set of fewer than `C(b + d, d)` points in `d`-space there is a
nonzero polynomial of total degree at most `b` that vanishes at all points of the set. -/
theorem exists_vanishing_polynomial (S : Finset (σ → K)) {b : ℕ}
    (h : #S < (b + Fintype.card σ).choose (Fintype.card σ)) :
    ∃ p : MvPolynomial σ K, p ≠ 0 ∧ p.totalDegree ≤ b ∧ ∀ x ∈ S, MvPolynomial.eval x p = 0 := by
  let E : MvPolynomial.restrictTotalDegree σ K b →ₗ[K] (S → K) :=
    (LinearMap.pi fun x : S => (MvPolynomial.aeval (R := K) (x : σ → K)).toLinearMap).comp
      (Submodule.subtype _)
  have hE : LinearMap.ker E ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rwa [finrank_fintype_fun_eq_card, Fintype.card_coe, finrank_restrictTotalDegree])
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
  refine ⟨p, fun h => hp0 (Subtype.ext h), (MvPolynomial.mem_restrictTotalDegree σ b _).1 p.2,
    fun x hx => ?_⟩
  have := congrFun (LinearMap.mem_ker.1 hp) ⟨x, hx⟩
  simpa [E, MvPolynomial.aeval_def, MvPolynomial.eval₂_id] using this

/-! ### Restriction to curves and lines -/

omit [Fintype σ] in
/-- Evaluation on a curve with a polynomial parametrization. -/
theorem eval_aeval (F : σ → Polynomial K) (p : MvPolynomial σ K) (t : K) :
    (MvPolynomial.aeval F p).eval t = MvPolynomial.eval (fun i => (F i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

omit [Fintype σ] in
/-- **Restriction to curves.** Let `F` be a curve with coordinate polynomials of degree at most `n`.
If a polynomial `p` of degree at most `b` vanishes on more than `b n` points of the curve, then it
vanishes on the curve. -/
theorem aeval_eq_zero_of_card_lt {F : σ → Polynomial K} {n b : ℕ} (hF : ∀ i, (F i).natDegree ≤ n)
    {p : MvPolynomial σ K} (hp : p.totalDegree ≤ b) {S : Finset (σ → K)} (hS : b * n < #S)
    (h : ∀ x ∈ S, MvPolynomial.eval x p = 0 ∧ ∃ t, ∀ i, (F i).eval t = x i) :
    MvPolynomial.aeval F p = 0 := by
  classical
  by_contra h0
  have hsub : S ⊆ (MvPolynomial.aeval F p).roots.toFinset.image fun t i => (F i).eval t := by
    intro x hx
    obtain ⟨hx, t, ht⟩ := h x hx
    have ht : (fun i => (F i).eval t) = x := funext ht
    refine mem_image.2 ⟨t, ?_, ht⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots h0, Polynomial.IsRoot, eval_aeval, ht, hx]
  have h1 := (card_le_card hsub).trans (card_image_le.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (MvPolynomial.aeval_natDegree_le p hp F hF))))
  omega

/-- The parametrization `t ↦ a + t v` of a line. -/
noncomputable def lineParam (a v : σ → K) (i : σ) : Polynomial K :=
  Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)

omit [Fintype σ] in
@[simp]
theorem eval_lineParam (a v : σ → K) (i : σ) (t : K) :
    (lineParam a v i).eval t = a i + t * v i := by
  rw [lineParam, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C]

omit [Fintype σ] in
@[simp]
theorem eval_derivative_lineParam (a v : σ → K) (i : σ) (t : K) :
    (lineParam a v i).derivative.eval t = v i := by
  simp [lineParam]

omit [Fintype σ] in
theorem natDegree_lineParam_le (a v : σ → K) (i : σ) : (lineParam a v i).natDegree ≤ 1 := by
  rw [lineParam, Polynomial.natDegree_C_add]
  exact (Polynomial.natDegree_mul_C_le _ _).trans Polynomial.natDegree_X_le

omit [Fintype σ] in
/-- **Restriction to lines.** A polynomial of degree at most `b` that vanishes at more than `b`
points of the line `a + K v` vanishes on the line. -/
theorem eval_line_eq_zero_of_card_lt {a v : σ → K} {b : ℕ} {p : MvPolynomial σ K}
    (hp : p.totalDegree ≤ b) {S : Finset (σ → K)} (hS : b < #S)
    (h : ∀ x ∈ S, MvPolynomial.eval x p = 0 ∧ ∃ t : K, x = a + t • v) (t : K) :
    MvPolynomial.eval (a + t • v) p = 0 := by
  have := aeval_eq_zero_of_card_lt (natDegree_lineParam_le a v) hp (S := S) (by omega)
    fun x hx => ⟨(h x hx).1, (h x hx).2.imp fun t ht i => by simp [ht]⟩
  have h1 := eval_aeval (lineParam a v) p t
  rw [this, Polynomial.eval_zero] at h1
  rw [h1]
  congr 1
  congr 1
  funext i
  simp

/-- **The chain rule** for a polynomial on a curve with a polynomial parametrization. -/
theorem derivative_aeval (F : σ → Polynomial K) (p : MvPolynomial σ K) :
    (MvPolynomial.aeval F p).derivative =
      ∑ i, MvPolynomial.aeval F (MvPolynomial.pderiv i p) * (F i).derivative := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.derivative_mul, hp, sum_mul,
      MvPolynomial.pderiv_mul, map_add, MvPolynomial.pderiv_X, Pi.single_apply, add_mul,
      sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · simp [apply_ite, ite_mul]

/-- If a polynomial vanishes on a curve, its gradient is orthogonal to the tangents of the curve. -/
theorem sum_pderiv_mul_derivative_eq_zero {F : σ → Polynomial K} {p : MvPolynomial σ K}
    (h : MvPolynomial.aeval F p = 0) (t : K) :
    ∑ i, MvPolynomial.eval (fun j => (F j).eval t) (MvPolynomial.pderiv i p) *
      (F i).derivative.eval t = 0 := by
  have h1 := congrArg (Polynomial.eval t) (derivative_aeval F p)
  rw [h, Polynomial.derivative_zero, Polynomial.eval_zero, Polynomial.eval_finsetSum] at h1
  simpa only [Polynomial.eval_mul, eval_aeval] using h1.symm

omit [Fintype σ] in
/-- A partial derivative of a polynomial of positive degree has smaller degree. -/
theorem totalDegree_pderiv_lt {p : MvPolynomial σ K} (i : σ) (hp : 0 < p.totalDegree) :
    (MvPolynomial.pderiv i p).totalDegree < p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hp]
  intro s hs
  have h1 : p.coeff (s + Finsupp.single i 1) ≠ 0 := by
    intro h0
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv, h0, zero_mul] at hs
    exact hs rfl
  have h2 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h1)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at h2
  omega

omit [Fintype σ] in
/-- A polynomial of positive degree over a field of characteristic zero has a nonzero partial
derivative, and its degree is smaller. -/
theorem exists_pderiv_ne_zero_totalDegree_lt [CharZero K] {p : MvPolynomial σ K}
    (hp : 0 < p.totalDegree) :
    ∃ i, MvPolynomial.pderiv i p ≠ 0 ∧ (MvPolynomial.pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨s, hs, hsp⟩ := (Finset.lt_sup_iff (a := 0)).1 hp
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
    by_contra! h0
    have : s = 0 := Finsupp.ext h0
    simp [this] at hsp
  refine ⟨i, fun h0 => ?_, totalDegree_pderiv_lt i hp⟩
  have hle : Finsupp.single i 1 ≤ s := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.2 hi
  have h1 := MvPolynomial.coeff_pderiv (i := i) p (s - Finsupp.single i 1)
  rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, tsub_add_cancel_of_le hle] at h1
  exact mul_ne_zero (MvPolynomial.mem_support_iff.1 hs) (Nat.cast_add_one_ne_zero _) h1.symm

end TopComb.PolynomialMethod

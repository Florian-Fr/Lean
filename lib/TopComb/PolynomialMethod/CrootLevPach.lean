module

public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import TopComb.LinAlg.MatrixRigidity
public import TopComb.PolynomialMethod.MonomialCount

/-!
# The lemma of Croot, Lev and Pach

Let `K` be a finite field with `q` elements. The space `reducedPolynomials K n d` consists of the
polynomials over `K` in `n` variables of total degree at most `d` whose degree in each variable is
at most `q - 1`. Its dimension is the number `m_d(q, n)` of its monomials
(`finrank_reducedPolynomials`), and a polynomial of this space is determined by its values
(`eval_injOn_reducedPolynomials`).

## Main results

* `TopComb.PolynomialMethod.rank_eval_add_le`: **the lemma of Croot, Lev and Pach**: if `P` is in
  `reducedPolynomials K n d`, then the matrix `(P(x + y))` with `x, y ∈ K^n` has rank at most
  `2 m_{⌊d/2⌋}(q, n)`. The version `rank_eval_add_le_of_degree_lt` holds over every field, for all
  families of points and all bounds on the degrees of the variables.
* `TopComb.PolynomialMethod.exists_mem_reducedPolynomials_card_ne_le`: every function `K^n → K`
  agrees with some polynomial of `reducedPolynomials K n d` outside a set of at most
  `q^n - m_d(q, n)` points.

## References

* E. Croot, V. Lev, P. Pach, *Progression-free sets in Z_4^n are exponentially small*,
  arXiv:1605.01506.
* Z. Dvir, B. Edelman, *Matrix rigidity and the Croot-Lev-Pach lemma*, arXiv:1708.01646.
-/

@[expose] public section

open Finset Module MvPolynomial

namespace TopComb.PolynomialMethod

/-! ### The rank of the matrix `P(x + y)` -/

/-- The lemma of Croot, Lev and Pach over a field `K`: let `P` be a polynomial of total degree at
most `d` whose degree in each of the `n` variables is less than `q`. For all families `u`, `v` of
points of `K^n` the matrix `(P(u_x + v_y))` has rank at most `2 m_{⌊d/2⌋}(q, n)`. -/
theorem rank_eval_add_le_of_degree_lt {K X Y : Type*} [Field K] [Fintype Y]
    {q n d : ℕ} {P : MvPolynomial (Fin n) K} (hP : ∀ s ∈ P.support, ∀ i, s i < q)
    (hd : P.totalDegree ≤ d) (u : X → Fin n → K) (v : Y → Fin n → K) :
    (Matrix.of fun x y => eval (u x + v y) P).rank ≤ 2 * monomialCount q n (d / 2) := by
  classical
  -- The monomials of degree at most `d / 2`, and their values at the two families of points.
  let J := {a : Fin n → Fin q // a ∈ ({a | ∑ i, (a i : ℕ) ≤ d / 2} : Finset (Fin n → Fin q))}
  let U : Matrix X J K := Matrix.of fun x a => ∏ i, u x i ^ (a.1 i : ℕ)
  let V : Matrix J Y K := Matrix.of fun a y => ∏ i, v y i ^ (a.1 i : ℕ)
  -- The matrices `U * B + C * V` form a subspace; they have rank at most `2 |J|`.
  let S : Submodule K (Matrix X Y K) :=
    LinearMap.range (mulLeftLinearMap Y K U) ⊔ LinearMap.range (mulRightLinearMap X K V)
  have hJ : Fintype.card J = monomialCount q n (d / 2) := Fintype.card_coe _
  suffices h : (Matrix.of fun x y => eval (u x + v y) P) ∈ S by
    obtain ⟨_, ⟨B, rfl⟩, _, ⟨C, rfl⟩, h⟩ := Submodule.mem_sup.1 h
    rw [← h, two_mul, ← hJ, ← Fintype.card_sum, mulLeftLinearMap_apply, mulRightLinearMap_apply,
      ← Matrix.fromCols_mul_fromRows]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  -- Each term of the expansion of a monomial of `P` has a factor of degree at most `d / 2`.
  have hterm : ∀ a b : Fin n → ℕ, (∀ i, a i + b i < q) → ∑ i, (a i + b i) ≤ d →
      (Matrix.of fun x y => (∏ i, u x i ^ a i) * ∏ i, v y i ^ b i) ∈ S := by
    intro a b hab hsum
    rw [sum_add_distrib] at hsum
    rcases le_total (∑ i, a i) (∑ i, b i) with hle | hle
    · let j : J := ⟨fun i => ⟨a i, by have := hab i; omega⟩, mem_filter.2
        ⟨mem_univ _, by simp only; omega⟩⟩
      refine Submodule.mem_sup_left ⟨Matrix.of fun k y => if k = j then ∏ i, v y i ^ b i else 0, ?_⟩
      ext x y
      simp [Matrix.mul_apply, U, j]
    · let j : J := ⟨fun i => ⟨b i, by have := hab i; omega⟩, mem_filter.2
        ⟨mem_univ _, by simp only; omega⟩⟩
      refine Submodule.mem_sup_right
        ⟨Matrix.of fun x k => if k = j then ∏ i, u x i ^ a i else 0, ?_⟩
      ext x y
      simp [Matrix.mul_apply, V, j]
  have hexp : (Matrix.of fun x y => eval (u x + v y) P) = ∑ s ∈ P.support,
      ∑ p ∈ Fintype.piFinset fun i => range (s i + 1), (P.coeff s * ∏ i, ((s i).choose (p i) : K)) •
        Matrix.of fun x y => (∏ i, u x i ^ p i) * ∏ i, v y i ^ (s i - p i) := by
    ext x y
    simp only [Matrix.of_apply, eval_eq', Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.add_apply, add_pow, prod_univ_sum, mul_sum, prod_mul_distrib]
    refine sum_congr rfl fun s _ => sum_congr rfl fun p _ => ?_
    ring
  rw [hexp]
  refine Submodule.sum_mem _ fun s hs => Submodule.sum_mem _ fun p hp =>
    Submodule.smul_mem _ _ (hterm _ _ (fun i => ?_) ?_)
  · have h1 := mem_range_succ_iff.1 (Fintype.mem_piFinset.1 hp i)
    have h2 := hP s hs i
    omega
  · have h1 : ∑ i, (p i + (s i - p i)) = ∑ i, s i := sum_congr rfl fun i _ => by
      have := mem_range_succ_iff.1 (Fintype.mem_piFinset.1 hp i)
      omega
    rw [h1, ← Finsupp.sum_fintype s (fun _ e => e) fun _ => rfl]
    exact (le_totalDegree hs).trans hd

/-! ### Reduced polynomials over a finite field -/

variable (K : Type*) [Field K] [Fintype K]

/-- The space `ℱ_d(q, n)` of the polynomials in `n` variables over the field `K` with `q` elements
that are spanned by the monomials of total degree at most `d` with exponents at most `q - 1`. -/
noncomputable def reducedPolynomials (n d : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  restrictDegree (Fin n) K (Fintype.card K - 1) ⊓ restrictTotalDegree (Fin n) K d

variable {K} {n d : ℕ}

theorem mem_reducedPolynomials {P : MvPolynomial (Fin n) K} :
    P ∈ reducedPolynomials K n d ↔
      (∀ s ∈ P.support, ∀ i, s i < Fintype.card K) ∧ P.totalDegree ≤ d := by
  have h : ∀ k, k ≤ Fintype.card K - 1 ↔ k < Fintype.card K := fun k =>
    Nat.le_sub_one_iff_lt Fintype.card_pos
  simp only [reducedPolynomials, Submodule.mem_inf, mem_restrictDegree, mem_restrictTotalDegree, h]

/-- The dimension of the space of reduced polynomials of degree at most `d` is `m_d(q, n)`. -/
theorem finrank_reducedPolynomials (n d : ℕ) :
    finrank K (reducedPolynomials K n d) = monomialCount (Fintype.card K) n d := by
  classical
  let A : Set (Fin n →₀ ℕ) := {s | (∀ i, s i < Fintype.card K) ∧ ∑ i, s i ≤ d}
  have hA : reducedPolynomials K n d = restrictSupport K A := by
    ext P
    rw [mem_reducedPolynomials, restrictSupport, AddMonoidAlgebra.mem_supported,
      ← mem_restrictTotalDegree, restrictTotalDegree, restrictSupport,
      AddMonoidAlgebra.mem_supported]
    simp only [Set.subset_def, Finsupp.sum_fintype _ (fun _ e => e) fun _ => rfl]
    exact forall₂_and.symm
  let e : A ≃ {a : Fin n → Fin (Fintype.card K) // ∑ i, (a i : ℕ) ≤ d} :=
    { toFun := fun s => ⟨fun i => ⟨s.1 i, s.2.1 i⟩, s.2.2⟩
      invFun := fun a => ⟨Finsupp.equivFunOnFinite.symm fun i => (a.1 i : ℕ),
        fun i => (a.1 i).2, a.2⟩
      left_inv := fun s => Subtype.ext (Finsupp.ext fun i => rfl)
      right_inv := fun a => rfl }
  rw [hA, finrank_eq_nat_card_basis (basisRestrictSupport K A), Nat.card_congr e,
    Nat.card_eq_fintype_card, Fintype.card_subtype, monomialCount]

/-- A reduced polynomial over a finite field is determined by its values. -/
theorem eval_injOn_reducedPolynomials (n d : ℕ) :
    Set.InjOn (evalₗ K (Fin n)) (reducedPolynomials K n d) := by
  classical
  intro P hP Q hQ h
  have hPQ := mem_reducedPolynomials.1 (Submodule.sub_mem _ hP hQ)
  refine sub_eq_zero.1 (eq_zero_of_eval_zero_at_prod_finset _ (fun _ => univ) (fun i => ?_)
    fun x _ => ?_)
  · rw [card_univ, degreeOf_lt_iff Fintype.card_pos]
    exact fun s hs => hPQ.1 s hs i
  · rw [map_sub, sub_eq_zero]
    exact congrFun h x

/-- The functions `K^n → K` given by reduced polynomials of degree at most `d` form a space of
dimension `m_d(q, n)`. -/
theorem finrank_map_evalₗ_reducedPolynomials (n d : ℕ) :
    finrank K ((reducedPolynomials K n d).map (evalₗ K (Fin n))) =
      monomialCount (Fintype.card K) n d := by
  rw [← finrank_reducedPolynomials, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj (Set.injOn_iff_injective.1
    (eval_injOn_reducedPolynomials n d))

/-- **The lemma of Croot, Lev and Pach**, Lemma 2.1 of arXiv:1708.01646: if `P` is a reduced
polynomial of degree at most `d` in `n` variables over the field `K` with `q` elements, then the
matrix `(P(x + y))` with `x, y ∈ K^n` has rank at most `2 m_{⌊d/2⌋}(q, n)`. -/
theorem rank_eval_add_le {P : MvPolynomial (Fin n) K} (hP : P ∈ reducedPolynomials K n d) :
    (Matrix.of fun x y : Fin n → K => eval (x + y) P).rank ≤
      2 * monomialCount (Fintype.card K) n (d / 2) :=
  have h := mem_reducedPolynomials.1 hP
  rank_eval_add_le_of_degree_lt h.1 h.2 id id

/-- Corollary 2.4 of arXiv:1708.01646: for every function `f : K^n → K` and every `d` there is a
reduced polynomial of degree at most `d` that differs from `f` in at most `q^n - m_d(q, n)` points;
there for `d ≤ n`. -/
theorem exists_mem_reducedPolynomials_card_ne_le [DecidableEq K] (f : (Fin n → K) → K) (d : ℕ) :
    ∃ P ∈ reducedPolynomials K n d,
      #{x | f x ≠ eval x P} ≤ Fintype.card K ^ n - monomialCount (Fintype.card K) n d := by
  obtain ⟨_, ⟨P, hP, rfl⟩, h⟩ :=
    exists_mem_hammingDist_le ((reducedPolynomials K n d).map (evalₗ K (Fin n))) f
  rw [finrank_map_evalₗ_reducedPolynomials, Fintype.card_fun, Fintype.card_fin] at h
  exact ⟨P, hP, h⟩

end TopComb.PolynomialMethod

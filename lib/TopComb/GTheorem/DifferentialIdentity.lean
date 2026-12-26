module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The differential identity of Papadakis and Petrotou for one facet

Let `R` be a commutative ring of characteristic two with derivations `D j w`, for `j < n` and
`w ∈ ι`, and let `x_v`, `B_{v,i}` and `δ` be elements of `R` with

`D j w x_v = B_{v,j} x_w`, `D j w B_{v,i} = B_{v,j} B_{w,i}`, `D j w δ = δ B_{w,j}`.

These are the rules for the partial derivatives with respect to the entries `a_{j,w}` of a matrix
`A`, where `B` is the inverse of `A`, `δ` the inverse of its determinant, and `x = B t` for a
constant vector `t`. Let `L_v = x_v + ∑ i, B_{v,i} ε_i`, affine forms in new variables `ε_i`.

* `TopComb.GTheorem.coeffRel_prod_affineForm`: applying `D j w` to the coefficients of
  `δ ∏_{v ∈ M} L_v` gives `∂ / ∂ε_j (δ L_w ∏_{v ∈ M} L_v)`.
* `TopComb.GTheorem.iterateD_prod`: so the derivative of `δ ∏_{v ∈ M} x_v` for the operator
  `D (n - 1) w_{n-1} ⋯ D 0 w_0` is the constant term of the derivative of
  `δ ∏_j L_{w_j} ∏_{v ∈ M} L_v` with respect to all `ε_j`.
* `TopComb.GTheorem.iterateD_prod_add`: if `M` together with the `w_j` consists of the elements of
  the facet, listed by `g : Fin n → ι`, and of the double of `N`, the derivative is
  `δ det(B_{g a, i}) (∏_{v ∈ N} x_v) ^ 2`.

This is the local form of the identity for the degree map in S. Papadakis, V. Petrotou, *The
characteristic 2 anisotropicity of simplicial spheres*, arXiv:2012.09815, which was proved in
general by K. Karu, E. Xiao, *On the anisotropy theorem of Papadakis and Petrotou*,
arXiv:2204.07758. The proof with the affine forms `L_v` is different from the proofs in these
papers.
-/

@[expose] public section

open MvPolynomial

namespace TopComb.GTheorem

/-! ### Compositions of operators -/

/-- The composition `D (n - 1) ∘ ⋯ ∘ D 0`. -/
def iterateD {V : Type*} : (n : ℕ) → (Fin n → V → V) → V → V
  | 0, _, x => x
  | n + 1, D, x => D (Fin.last n) (iterateD n (fun i => D i.castSucc) x)

/-- The composition `D 0 ∘ ⋯ ∘ D (n - 1)`. -/
def iterateRev {V : Type*} : (n : ℕ) → (Fin n → V → V) → V → V
  | 0, _, x => x
  | n + 1, D, x => iterateRev n (fun i => D i.castSucc) (D (Fin.last n) x)

theorem iterateD_zero_of_map_zero {V : Type*} [Zero V] {n : ℕ} {D : Fin n → V → V}
    (h : ∀ i, D i 0 = 0) : iterateD n D 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterateD, ih fun i => h _, h]

theorem iterateD_add {V : Type*} [AddCommMonoid V] {n : ℕ} {D : Fin n → V → V}
    (h : ∀ i x y, D i (x + y) = D i x + D i y) (x y : V) :
    iterateD n D (x + y) = iterateD n D x + iterateD n D y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterateD, ih fun i => h _, h]; rfl

theorem iterateD_sum {V κ : Type*} [AddCommMonoid V] {n : ℕ} {D : Fin n → V → V}
    (h0 : ∀ i, D i 0 = 0) (h : ∀ i x y, D i (x + y) = D i x + D i y) (s : Finset κ) (f : κ → V) :
    iterateD n D (∑ a ∈ s, f a) = ∑ a ∈ s, iterateD n D (f a) :=
  map_sum (⟨⟨iterateD n D, iterateD_zero_of_map_zero h0⟩, iterateD_add h⟩ : V →+ V) f s

theorem iterateD_mul {R : Type*} [CommRing R] {n : ℕ} {D : Fin n → R → R} {c : R}
    (h : ∀ i x, D i (c * x) = c * D i x) (x : R) :
    iterateD n D (c * x) = c * iterateD n D x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterateD, ih fun i => h _, h]; rfl

theorem iterateRev_sum {V κ : Type*} [AddCommMonoid V] {n : ℕ} {D : Fin n → V → V}
    (h0 : ∀ i, D i 0 = 0) (h : ∀ i x y, D i (x + y) = D i x + D i y) (s : Finset κ) (f : κ → V) :
    iterateRev n D (∑ a ∈ s, f a) = ∑ a ∈ s, iterateRev n D (f a) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h1 : D (Fin.last n) (∑ a ∈ s, f a) = ∑ a ∈ s, D (Fin.last n) (f a) :=
      map_sum (⟨⟨D (Fin.last n), h0 _⟩, h _⟩ : V →+ V) f s
    rw [iterateRev, h1, ih (fun i => h0 _) fun i => h _]
    rfl

theorem iterateRev_mul {R : Type*} [CommRing R] {n : ℕ} {D : Fin n → R → R} {c : R}
    (h : ∀ i x, D i (c * x) = c * D i x) (x : R) :
    iterateRev n D (c * x) = c * iterateRev n D x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterateRev, h, ih fun i => h _]; rfl

/-! ### Derivations of the coefficients -/

section CoeffRel

variable {R : Type*} [CommRing R] {σ : Type*}

theorem coeff_add (P Q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (P + Q).coeff m = P.coeff m + Q.coeff m := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

/-- `Q` arises from `P` if the derivation `D` is applied to the coefficients. -/
def CoeffRel (D : Derivation ℤ R R) (P Q : MvPolynomial σ R) : Prop :=
  ∀ m, D (P.coeff m) = Q.coeff m

variable {D : Derivation ℤ R R} {P P' Q Q' : MvPolynomial σ R}

theorem CoeffRel.congr (h : CoeffRel D P Q) (hQ : Q = Q') : CoeffRel D P Q' := hQ ▸ h

theorem CoeffRel.add (h : CoeffRel D P Q) (h' : CoeffRel D P' Q') :
    CoeffRel D (P + P') (Q + Q') := fun m => by
  rw [coeff_add, coeff_add, map_add, h, h']

theorem CoeffRel.mul (h : CoeffRel D P Q) (h' : CoeffRel D P' Q') :
    CoeffRel D (P * P') (Q * P' + P * Q') := fun m => by
  classical
  rw [coeff_add, coeff_mul, coeff_mul, coeff_mul, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Derivation.leibniz, h, h', smul_eq_mul, smul_eq_mul]
  ring

theorem CoeffRel.C {a b : R} (h : D a = b) :
    CoeffRel D (MvPolynomial.C a : MvPolynomial σ R) (MvPolynomial.C b) := fun m => by
  classical
  rw [coeff_C, coeff_C]
  split_ifs
  · exact h
  · exact map_zero D

theorem CoeffRel.X (i : σ) : CoeffRel D (MvPolynomial.X i : MvPolynomial σ R) 0 := fun m => by
  classical
  rw [coeff_X, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs
  · exact D.map_one_eq_zero
  · exact map_zero D

theorem CoeffRel.sum {κ : Type*} {s : Finset κ} {f g : κ → MvPolynomial σ R}
    (h : ∀ a ∈ s, CoeffRel D (f a) (g a)) : CoeffRel D (∑ a ∈ s, f a) (∑ a ∈ s, g a) := fun m => by
  rw [coeff_sum, coeff_sum, map_sum]
  exact Finset.sum_congr rfl fun a ha => h a ha m

theorem CoeffRel.pderiv (i : σ) (h : CoeffRel D P Q) :
    CoeffRel D (MvPolynomial.pderiv i P) (MvPolynomial.pderiv i Q) := fun m => by
  rw [coeff_pderiv, coeff_pderiv, ← h, Derivation.leibniz]
  have : D ((m i : R) + 1) = 0 := by
    rw [map_add, D.map_natCast, D.map_one_eq_zero, add_zero]
  rw [this, smul_zero, zero_add, smul_eq_mul, mul_comm]

theorem CoeffRel.iterateRev {n : ℕ} (e : Fin n → σ) (h : CoeffRel D P Q) :
    CoeffRel D (iterateRev n (fun i => MvPolynomial.pderiv (e i)) P)
      (iterateRev n (fun i => MvPolynomial.pderiv (e i)) Q) := by
  induction n generalizing P Q with
  | zero => exact h
  | succ n ih => exact ih (fun i => e i.castSucc) (h.pderiv _)

end CoeffRel

/-! ### The affine forms -/

section AffineForm

variable {R : Type*} [CommRing R] {ι σ : Type*} [Fintype σ] {x : ι → R} {B : ι → σ → R} {δ : R}

variable (x B) in
/-- The affine form `x_v + ∑ i, B_{v,i} ε_i`. -/
noncomputable def affineForm (v : ι) : MvPolynomial σ R := C (x v) + ∑ i, C (B v i) * X i

theorem pderiv_affineForm (v : ι) (j : σ) : pderiv j (affineForm x B v) = C (B v j) := by
  classical
  rw [affineForm, map_add, pderiv_C, zero_add, map_sum, Finset.sum_eq_single j]
  · rw [pderiv_C_mul, pderiv_X_self, mul_one]
  · intro i _ hi
    rw [pderiv_C_mul, pderiv_X_of_ne hi, mul_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

theorem constantCoeff_affineForm (v : ι) : constantCoeff (affineForm x B v) = x v := by
  simp [affineForm]

variable {D : Derivation ℤ R R} {w : ι} {j : σ}

theorem coeffRel_affineForm (hx : ∀ v, D (x v) = B v j * x w)
    (hB : ∀ v i, D (B v i) = B v j * B w i) (v : ι) :
    CoeffRel D (affineForm x B v) (C (B v j) * affineForm x B w) := by
  have h1 := (CoeffRel.C (σ := σ) (hx v)).add (CoeffRel.sum (s := Finset.univ) fun i _ =>
    (CoeffRel.C (σ := σ) (hB v i)).mul (CoeffRel.X i))
  refine h1.congr ?_
  rw [affineForm, mul_add, Finset.mul_sum, C_mul]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [mul_zero, add_zero, C_mul, mul_assoc]

/-- **The derivation of the coefficients is a derivative with respect to the new variables.** -/
theorem coeffRel_prod_affineForm (hx : ∀ v, D (x v) = B v j * x w)
    (hB : ∀ v i, D (B v i) = B v j * B w i) (hδ : D δ = δ * B w j) (M : Multiset ι) :
    CoeffRel D (C δ * (M.map (affineForm x B)).prod)
      (pderiv j (C δ * ((w ::ₘ M).map (affineForm x B)).prod)) := by
  have key : CoeffRel D (M.map (affineForm x B)).prod
      (affineForm x B w * pderiv j (M.map (affineForm x B)).prod) := by
    induction M using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.prod_zero, pderiv_one, mul_zero]
      exact fun m => (CoeffRel.C (σ := σ) (D.map_one_eq_zero) m).trans (by rw [C_0])
    | cons v M ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, pderiv_mul, pderiv_affineForm]
      refine ((coeffRel_affineForm hx hB v).mul ih).congr ?_
      ring
  refine ((CoeffRel.C (σ := σ) hδ).mul key).congr ?_
  rw [Multiset.map_cons, Multiset.prod_cons, pderiv_C_mul, pderiv_mul, pderiv_affineForm, C_mul]
  ring

end AffineForm

section Iterate

variable {R : Type*} [CommRing R] {ι : Type*} {δ : R}

/-- The derivative of `δ ∏ x_v` for the operator `D (n - 1) w_{n-1} ⋯ D 0 w_0`. -/
theorem iterateD_prod {n : ℕ} {σ : Type*} [Fintype σ] {x : ι → R} {B : ι → σ → R} (e : Fin n → σ)
    {D : Fin n → Derivation ℤ R R} {w : Fin n → ι}
    (hx : ∀ j v, D j (x v) = B v (e j) * x (w j))
    (hB : ∀ j v i, D j (B v i) = B v (e j) * B (w j) i) (hδ : ∀ j, D j δ = δ * B (w j) (e j))
    (M : Multiset ι) :
    iterateD n (fun j => D j) (δ * (M.map x).prod) = constantCoeff (iterateRev n
      (fun j => pderiv (e j)) (C δ * ((Finset.univ.val.map w + M).map (affineForm x B)).prod)) := by
  induction n with
  | zero =>
    simp only [iterateD, iterateRev, Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero,
      zero_add, map_mul, constantCoeff_C]
    rw [map_multiset_prod, Multiset.map_map]
    exact congrArg (δ * ·) (congrArg Multiset.prod
      (Multiset.map_congr rfl fun v _ => (constantCoeff_affineForm v).symm))
  | succ n ih =>
    rw [iterateD, ih (fun j => e j.castSucc) (fun j => hx _) (fun j => hB _) fun j => hδ _,
      constantCoeff_eq, constantCoeff_eq]
    have h := (coeffRel_prod_affineForm (hx (Fin.last n)) (hB (Fin.last n)) (hδ (Fin.last n))
      (Finset.univ.val.map (fun j : Fin n => w j.castSucc) + M)).iterateRev
        (fun j => e j.castSucc)
    refine h.congr ?_ 0
    rw [iterateRev, ← Multiset.cons_add]
    congr 6
    rw [Fin.univ_castSuccEmb, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
    rfl

theorem pderiv_prod_succ {σ : Type*} (j : σ) {n : ℕ} (f : Fin (n + 1) → MvPolynomial σ R) :
    pderiv j (∏ a, f a) = ∑ a, pderiv j (f a) * ∏ b, f (a.succAbove b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, pderiv_mul, ih fun a => f a.succ, Finset.mul_sum,
      Fin.sum_univ_succ (n := n + 1)]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.prod_univ_succ (fun b => f (a.succ.succAbove b)), Fin.succ_succAbove_zero]
    simp only [Fin.succ_succAbove_succ]
    ring

/-- The derivative of a product of `n` affine forms with respect to all variables, in characteristic
two. -/
theorem iterateRev_prod_affineForm [CharP R 2] {n : ℕ} {σ : Type*} [Fintype σ] (x : Fin n → R)
    (B : Fin n → σ → R) (e : Fin n → σ) :
    iterateRev n (fun j => pderiv (e j)) (∏ a, affineForm x B a) =
      C (Matrix.det (Matrix.of fun a j => B a (e j))) := by
  induction n with
  | zero => simp [iterateRev]
  | succ n ih =>
    have h1 : pderiv (e (Fin.last n)) (∏ a, affineForm x B a) = ∑ a, C (B a (e (Fin.last n))) *
        ∏ b, affineForm (x ∘ a.succAbove) (B ∘ a.succAbove) b := by
      rw [pderiv_prod_succ]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [pderiv_affineForm]
      rfl
    rw [iterateRev, h1, iterateRev_sum (fun i => map_zero _) fun i => map_add _,
      Matrix.det_succ_column _ (Fin.last n), map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [iterateRev_mul fun i y => pderiv_C_mul, ih, ← C_mul]
    have h2 : ∀ m : ℕ, (-1 : R) ^ m = 1 := fun m => by rw [CharTwo.neg_eq, one_pow]
    rw [h2, one_mul]
    congr 3
    ext b i
    simp [Fin.succAbove_last]

theorem pderiv_sq_mul [CharP R 2] {σ : Type*} (j : σ) (P Q : MvPolynomial σ R) :
    pderiv j (P ^ 2 * Q) = P ^ 2 * pderiv j Q := by
  have h : (2 : MvPolynomial σ R) = 0 := by
    rw [show (2 : MvPolynomial σ R) = C 2 from (map_ofNat C 2).symm, CharTwo.two_eq_zero, C_0]
  rw [pderiv_mul, _root_.sq, pderiv_mul]
  linear_combination (P * pderiv j P * Q) * h

/-- **The differential identity for one facet.** Let `g` list the elements of a facet, and let the
`w_j` and the elements of `M` be together the `g a` and the elements of `N`, each taken twice. The
operator `D (n - 1) w_{n-1} ⋯ D 0 w_0` maps `δ ∏_{v ∈ M} x_v` to
`δ det(B_{g a, i}) (∏_{v ∈ N} x_v) ^ 2`. -/
theorem iterateD_prod_add [CharP R 2] {n : ℕ} {x : ι → R} {B : ι → Fin n → R}
    {D : Fin n → Derivation ℤ R R} {w : Fin n → ι}
    (hx : ∀ j v, D j (x v) = B v j * x (w j))
    (hB : ∀ j v i, D j (B v i) = B v j * B (w j) i) (hδ : ∀ j, D j δ = δ * B (w j) j)
    {M N : Multiset ι} {g : Fin n → ι}
    (hM : Finset.univ.val.map w + M = Finset.univ.val.map g + (N + N)) :
    iterateD n (fun j => D j) (δ * (M.map x).prod) =
      δ * Matrix.det (Matrix.of fun a i => B (g a) i) * (N.map x).prod ^ 2 := by
  rw [iterateD_prod (fun j => j) hx hB hδ, hM, Multiset.map_add, Multiset.map_add,
    Multiset.prod_add, Multiset.prod_add, ← _root_.sq]
  have h1 : (Multiset.map (affineForm x B) (Finset.univ.val.map g)).prod =
      ∏ a, affineForm (x ∘ g) (B ∘ g) a := by
    rw [Multiset.map_map]
    rfl
  rw [h1, iterateRev_mul fun i y => pderiv_C_mul,
    mul_comm (∏ a, affineForm (x ∘ g) (B ∘ g) a), iterateRev_mul fun i y => pderiv_sq_mul i _ y,
    iterateRev_prod_affineForm, map_mul, map_mul, map_pow, constantCoeff_C, constantCoeff_C,
    map_multiset_prod, Multiset.map_map]
  have h2 : (constantCoeff ∘ affineForm x B : ι → R) = x :=
    funext fun v => constantCoeff_affineForm v
  rw [h2]
  simp only [Function.comp_apply]
  ring

end Iterate

end TopComb.GTheorem

module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous harmonic polynomials

Let `ι` be a finite set and `R` a commutative ring.

* `TopComb.Harmonic.subst A`: the linear substitution `p ↦ p(A u)` for a matrix `A`;
* `TopComb.Harmonic.secondOrder M`: the operator `∑ i j, M i j ∂ᵢ ∂ⱼ`, with the transformation rule
  `secondOrder_subst`; the Laplace operator is `laplacian = secondOrder 1`, and it commutes with the
  substitutions by orthogonal matrices (`laplacian_subst`);
* `TopComb.Harmonic.harmonics ι R l`: the submodule of the homogeneous harmonic polynomials of
  degree `l`;
* `TopComb.Harmonic.finrank_homogeneousSubmodule`, `TopComb.Harmonic.multichoose_le_finrank`: the
  dimension of the homogeneous polynomials, and the lower bound
  `dim H(ι, l + 2) ≥ dim P(ι, l + 2) - dim P(ι, l)`.

For `ι = Fin n` and `R = ℝ` the operator `laplacian` agrees with `TopComb.Zonal.lap` by definition.
-/

@[expose] public section

noncomputable section

open MvPolynomial Matrix Module Finset

namespace TopComb.Harmonic

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- The linear substitution `p ↦ p(A u)`. -/
def subst (A : Matrix ι ι R) : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
  aeval fun i => ∑ j, C (A i j) * X j

theorem subst_X (A : Matrix ι ι R) (i : ι) : subst A (X i) = ∑ j, C (A i j) * X j := aeval_X _ _

theorem eval_subst (A : Matrix ι ι R) (u : ι → R) (p : MvPolynomial ι R) :
    eval u (subst A p) = eval (A *ᵥ u) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp [hp, subst_X, mulVec, dotProduct, map_sum]

theorem subst_subst (A B : Matrix ι ι R) (p : MvPolynomial ι R) :
    subst A (subst B p) = subst (B * A) p := by
  suffices h : (subst A).comp (subst B) = subst (B * A) from DFunLike.congr_fun h p
  ext1 i
  simp only [AlgHom.comp_apply, subst_X, map_sum, map_mul, algHom_C, Matrix.mul_apply, mul_sum,
    sum_mul, mul_assoc, algebraMap_eq]
  exact sum_comm

theorem subst_one [DecidableEq ι] (p : MvPolynomial ι R) : subst 1 p = p := by
  suffices h : subst (1 : Matrix ι ι R) = AlgHom.id R _ from DFunLike.congr_fun h p
  ext1 i
  simp [subst_X, Matrix.one_apply, ite_mul]

theorem isHomogeneous_subst (A : Matrix ι ι R) {p : MvPolynomial ι R} {l : ℕ}
    (hp : p.IsHomogeneous l) : (subst A p).IsHomogeneous l := by
  have h := hp.aeval (fun i => ∑ j, C (A i j) * X j) fun i => IsHomogeneous.sum _ _ 1 fun j _ =>
    (isHomogeneous_C_mul_X (A i j) j)
  rwa [one_mul] at h

theorem pderiv_subst (A : Matrix ι ι R) (j : ι) (p : MvPolynomial ι R) :
    pderiv j (subst A p) = ∑ i, C (A i j) * subst A (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, pderiv_mul, hp, subst_X, map_add, mul_add, sum_add_distrib, sum_mul,
      map_sum, pderiv_X]
    congr 1
    · simp only [mul_assoc]
    · simp [Pi.single_apply, mul_comm]

/-- The second order operator `∑ i j, M i j ∂ᵢ ∂ⱼ` with constant coefficients. -/
def secondOrder (M : Matrix ι ι R) : MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  ∑ i, ∑ j, M i j • ((pderiv i).toLinearMap ∘ₗ (pderiv j).toLinearMap)

theorem secondOrder_apply (M : Matrix ι ι R) (p : MvPolynomial ι R) :
    secondOrder M p = ∑ i, ∑ j, C (M i j) * pderiv i (pderiv j p) := by
  simp [secondOrder, LinearMap.sum_apply, smul_eq_C_mul]

theorem secondOrder_subst (A M : Matrix ι ι R) (p : MvPolynomial ι R) :
    secondOrder M (subst A p) = subst A (secondOrder (A * M * Aᵀ) p) := by
  have h (i j : ι) : pderiv i (pderiv j (subst A p)) =
      ∑ k, ∑ l, C (A k i) * C (A l j) * subst A (pderiv k (pderiv l p)) := by
    simp only [pderiv_subst, map_sum, pderiv_C_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  simp only [secondOrder_apply, h, map_sum, map_mul, algHom_C, algebraMap_eq,
    Matrix.mul_apply, transpose_apply, mul_sum, sum_mul]
  calc _ = ∑ k, ∑ i, ∑ j, ∑ l, C (M i j) * (C (A k i) * C (A l j) *
          subst A (pderiv k (pderiv l p))) := by
        refine (sum_congr rfl fun i _ => sum_comm).trans ?_
        exact sum_comm
    _ = ∑ k, ∑ l, ∑ j, ∑ i, C (M i j) * (C (A k i) * C (A l j) *
          subst A (pderiv k (pderiv l p))) := by
        refine sum_congr rfl fun k _ => ?_
        rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
        exact sum_congr rfl fun l _ => sum_comm
    _ = _ := sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun i _ => by ring

theorem isHomogeneous_secondOrder (M : Matrix ι ι R) {p : MvPolynomial ι R} {l : ℕ}
    (hp : p.IsHomogeneous l) : (secondOrder M p).IsHomogeneous (l - 2) := by
  rw [secondOrder_apply]
  refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => ?_
  have h := (isHomogeneous_C ι (M i j)).mul
    (IsHomogeneous.pderiv (i := i) (IsHomogeneous.pderiv (i := j) hp))
  rwa [zero_add, Nat.sub_sub] at h

variable (R ι) in
/-- The Laplace operator `∑ i, ∂ᵢ²`. -/
def laplacian : MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  ∑ i, (pderiv i).toLinearMap ∘ₗ (pderiv i).toLinearMap

theorem laplacian_apply (p : MvPolynomial ι R) : laplacian ι R p = ∑ i, pderiv i (pderiv i p) := by
  simp [laplacian, LinearMap.sum_apply]

theorem secondOrder_one [DecidableEq ι] : secondOrder (1 : Matrix ι ι R) = laplacian ι R := by
  refine LinearMap.ext fun p => ?_
  rw [secondOrder_apply, laplacian_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i (fun j _ hj => by rw [Matrix.one_apply_ne hj.symm, C_0, zero_mul]) (by simp),
    Matrix.one_apply_eq, C_1, one_mul]

/-- The Laplace operator commutes with the substitutions by orthogonal matrices. -/
theorem laplacian_subst [DecidableEq ι] {A : Matrix ι ι R} (hA : A * Aᵀ = 1)
    (p : MvPolynomial ι R) : laplacian ι R (subst A p) = subst A (laplacian ι R p) := by
  rw [← secondOrder_one, secondOrder_subst, Matrix.mul_one, hA]

variable (R ι) in
/-- The homogeneous harmonic polynomials of degree `l` in the variables `ι`. -/
def harmonics (l : ℕ) : Submodule R (MvPolynomial ι R) :=
  homogeneousSubmodule ι R l ⊓ LinearMap.ker (laplacian ι R)

theorem mem_harmonics {l : ℕ} {p : MvPolynomial ι R} :
    p ∈ harmonics ι R l ↔ p.IsHomogeneous l ∧ laplacian ι R p = 0 := Iff.rfl

theorem subst_mem_harmonics [DecidableEq ι] {A : Matrix ι ι R} (hA : A * Aᵀ = 1) {l : ℕ}
    {p : MvPolynomial ι R} (hp : p ∈ harmonics ι R l) : subst A p ∈ harmonics ι R l :=
  ⟨isHomogeneous_subst A hp.1, by
    change laplacian ι R (subst A p) = 0
    rw [laplacian_subst hA, (mem_harmonics.1 hp).2, map_zero]⟩

/-! ### Dimensions -/

variable (R ι) in
/-- The monomials of degree `l` as a basis of the homogeneous polynomials of degree `l`. -/
def monomialBasis (l : ℕ) : Basis {d : ι →₀ ℕ | d.degree = l} R (homogeneousSubmodule ι R l) :=
  (basisRestrictSupport R _).map
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported ι R l).symm)

theorem natCard_degree_eq (κ : Type*) [Fintype κ] [DecidableEq κ] (l : ℕ) :
    Nat.card {d : κ →₀ ℕ | d.degree = l} = Nat.multichoose (Fintype.card κ) l := by
  have h : {d : κ →₀ ℕ | d.degree = l} = (univ.finsuppAntidiag l : Finset (κ →₀ ℕ)) := by
    ext d
    simp [mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [h, Nat.card_coe_set_eq, Set.ncard_coe_finset, card_finsuppAntidiag_nat_eq_multichoose,
    card_univ]

instance (l : ℕ) : Module.Finite R (homogeneousSubmodule ι R l) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg ι R l)

theorem finrank_homogeneousSubmodule [StrongRankCondition R] (l : ℕ) :
    finrank R (homogeneousSubmodule ι R l) = Nat.multichoose (Fintype.card ι) l := by
  classical
  rw [finrank_eq_nat_card_basis (monomialBasis ι R l), natCard_degree_eq]

section Field

variable {k : Type*} [Field k]

instance (l : ℕ) : FiniteDimensional k (harmonics ι k l) :=
  Submodule.finiteDimensional_inf_left _ _

/-- The kernel of the Laplace operator on the homogeneous polynomials of degree `l + 2` has at least
the dimension `dim P(ι, l + 2) - dim P(ι, l)`. -/
theorem multichoose_le_finrank (l : ℕ) : Nat.multichoose (Fintype.card ι) (l + 2) ≤
    finrank k (harmonics ι k (l + 2)) + Nat.multichoose (Fintype.card ι) l := by
  let L : homogeneousSubmodule ι k (l + 2) →ₗ[k] homogeneousSubmodule ι k l :=
    ((laplacian ι k).domRestrict _).codRestrict _ fun p => by
      classical
      have h := isHomogeneous_secondOrder (1 : Matrix ι ι k) p.2
      rw [secondOrder_one] at h
      exact h
  have h1 := L.finrank_range_add_finrank_ker
  have h2 : finrank k (LinearMap.range L) ≤ _ := Submodule.finrank_le _
  let e : LinearMap.ker L →ₗ[k] harmonics ι k (l + 2) :=
    { toFun := fun p => ⟨p.1.1, p.1.2, congrArg Subtype.val p.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h3 := LinearMap.finrank_le_finrank_of_injective (f := e) fun p q h =>
    Subtype.ext (Subtype.ext (congrArg (fun r : harmonics ι k (l + 2) => r.1) h))
  rw [finrank_homogeneousSubmodule] at h1 h2
  omega

end Field

end TopComb.Harmonic

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The grading of a polynomial ring over a graded algebra

Let `A = ⨁ A_i` be a graded algebra over the commutative ring `R`. Then `A[U]` is a graded algebra
with `U` of degree `1`: a polynomial is homogeneous of degree `j` if the coefficient of `U^q` is
homogeneous of degree `j - q` for `q ≤ j` and zero for `q > j`.

* `TopComb.StageTangent.polynomialDegree`: the homogeneous polynomials;
* `TopComb.StageTangent.polynomialGradedAlgebra`: the grading.
-/

@[expose] public section

noncomputable section

open Polynomial DirectSum

namespace TopComb.StageTangent

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A)

/-- **The homogeneous polynomials of degree** `j`: the coefficient of `U^q` has degree `j - q`, and
it is zero for `q > j`. -/
def polynomialDegree (j : ℕ) : Submodule R A[X] where
  carrier := {p | ∀ q, (q ≤ j → p.coeff q ∈ 𝒜 (j - q)) ∧ (j < q → p.coeff q = 0)}
  zero_mem' q := ⟨fun _ ↦ by rw [coeff_zero]; exact Submodule.zero_mem _, fun _ ↦ coeff_zero q⟩
  add_mem' hp hp' q := ⟨fun h ↦ by
    rw [coeff_add]
    exact Submodule.add_mem _ ((hp q).1 h) ((hp' q).1 h), fun h ↦ by
    rw [coeff_add, (hp q).2 h, (hp' q).2 h, add_zero]⟩
  smul_mem' c p hp q := ⟨fun h ↦ by
    exact Submodule.smul_mem _ c ((hp q).1 h), fun h ↦ by
    exact (congrArg (c • ·) ((hp q).2 h)).trans (smul_zero c)⟩

variable {𝒜}

theorem mem_polynomialDegree {j : ℕ} {p : A[X]} : p ∈ polynomialDegree 𝒜 j ↔
    ∀ q, (q ≤ j → p.coeff q ∈ 𝒜 (j - q)) ∧ (j < q → p.coeff q = 0) := Iff.rfl

/-- The monomial `a U^q` with `a` of degree `i` has degree `i + q`. -/
theorem monomial_mem_polynomialDegree {i q : ℕ} {a : A} (ha : a ∈ 𝒜 i) :
    monomial q a ∈ polynomialDegree 𝒜 (i + q) := fun l ↦ by
  rw [coeff_monomial]
  refine ⟨fun _ ↦ ?_, fun h ↦ Finsupp.single_eq_of_ne (by omega)⟩
  by_cases h : l = q
  · rw [h, Finsupp.single_eq_same, Nat.add_sub_cancel]
    exact ha
  · rw [Finsupp.single_eq_of_ne h]
    exact Submodule.zero_mem _

theorem C_mem_polynomialDegree {i : ℕ} {a : A} (ha : a ∈ 𝒜 i) :
    (C a : A[X]) ∈ polynomialDegree 𝒜 i := monomial_mem_polynomialDegree (q := 0) ha

variable (𝒜) [GradedAlgebra 𝒜]

theorem X_mem_polynomialDegree : (X : A[X]) ∈ polynomialDegree 𝒜 1 := by
  have h := monomial_mem_polynomialDegree (q := 1) (SetLike.one_mem_graded 𝒜)
  rwa [zero_add, monomial_one_one_eq_X] at h

instance : SetLike.GradedMonoid (polynomialDegree 𝒜) where
  one_mem := C_mem_polynomialDegree (SetLike.one_mem_graded 𝒜)
  mul_mem := by
    intro i j p p' hp hp' q
    rw [coeff_mul]
    refine ⟨fun h ↦ Submodule.sum_mem _ fun x hx ↦ ?_, fun h ↦ Finset.sum_eq_zero fun x hx ↦ ?_⟩
    · have hq := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      by_cases h₁ : x.1 ≤ i
      · by_cases h₂ : x.2 ≤ j
        · rw [show i + j - q = (i - x.1) + (j - x.2) by omega]
          exact SetLike.mul_mem_graded ((hp _).1 h₁) ((hp' _).1 h₂)
        · rw [(hp' _).2 (not_le.1 h₂), mul_zero]
          exact Submodule.zero_mem _
      · rw [(hp _).2 (not_le.1 h₁), zero_mul]
        exact Submodule.zero_mem _
    · have hq := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      by_cases h₁ : x.1 ≤ i
      · rw [(hp' x.2).2 (by omega), mul_zero]
      · rw [(hp _).2 (not_le.1 h₁), zero_mul]

/-- The inclusion of the constant polynomials as a map of the direct sums. -/
def constDecompose : A →ₐ[R] ⨁ i, polynomialDegree 𝒜 i :=
  (DirectSum.toAlgebra (R := R) (A := fun i ↦ 𝒜 i) (B := ⨁ i, polynomialDegree 𝒜 i)
    (fun i ↦ (DirectSum.lof R ℕ (fun i ↦ polynomialDegree 𝒜 i) i).comp
      (((CAlgHom : A →ₐ[R] A[X]).toLinearMap.comp (𝒜 i).subtype).codRestrict _
        fun a ↦ C_mem_polynomialDegree a.2))
    rfl
    (fun {i j} a b ↦ by
      refine Eq.trans ?_ (DirectSum.of_mul_of _ _).symm
      refine congrArg (DirectSum.of (fun i ↦ polynomialDegree 𝒜 i) (i + j)) (Subtype.ext ?_)
      exact C_mul (a := (a : A)) (b := b))).comp
        (DirectSum.decomposeAlgEquiv 𝒜 : A →ₐ[R] _)

theorem constDecompose_of_mem {i : ℕ} {a : A} (ha : a ∈ 𝒜 i) : constDecompose 𝒜 a =
    DirectSum.of (fun i ↦ polynomialDegree 𝒜 i) i ⟨C a, C_mem_polynomialDegree ha⟩ := by
  have h : (DirectSum.decomposeAlgEquiv 𝒜 : A →ₐ[R] _) a = DirectSum.of (fun i ↦ 𝒜 i) i ⟨a, ha⟩ :=
    DirectSum.decompose_of_mem 𝒜 ha
  rw [constDecompose, AlgHom.comp_apply, h]
  exact DirectSum.toAddMonoid_of _ _ _

/-- The decomposition of a polynomial into its homogeneous parts. -/
def polynomialDecompose : A[X] →ₐ[R] ⨁ i, polynomialDegree 𝒜 i :=
  { eval₂RingHom (constDecompose 𝒜 : A →+* _)
      (DirectSum.of (fun i ↦ polynomialDegree 𝒜 i) 1 ⟨X, X_mem_polynomialDegree 𝒜⟩) with
    commutes' := fun c ↦ (eval₂_C _ _).trans ((constDecompose 𝒜).commutes c) }

theorem polynomialDecompose_monomial {i : ℕ} {a : A} (ha : a ∈ 𝒜 i) (q : ℕ) :
    polynomialDecompose 𝒜 (monomial q a) = DirectSum.of (fun i ↦ polynomialDegree 𝒜 i) (i + q)
      ⟨monomial q a, monomial_mem_polynomialDegree ha⟩ := by
  refine (eval₂_monomial _ _).trans ?_
  change constDecompose 𝒜 a * _ = _
  rw [constDecompose_of_mem 𝒜 ha]
  induction q with
  | zero =>
    rw [pow_zero, mul_one]
    rfl
  | succ q IH =>
    rw [pow_succ, ← mul_assoc, IH, DirectSum.of_mul_of]
    refine congrArg (DirectSum.of (fun i ↦ polynomialDegree 𝒜 i) (i + (q + 1))) (Subtype.ext ?_)
    exact monomial_mul_X q a

/-- **The grading of the polynomial ring.** -/
instance polynomialGradedAlgebra : GradedAlgebra (polynomialDegree 𝒜) :=
  GradedAlgebra.ofAlgHom _ (polynomialDecompose 𝒜)
    (by
      refine algHom_ext' ?_ ?_
      · refine AlgHom.ext fun a ↦ ?_
        change DirectSum.coeAlgHom _ (polynomialDecompose 𝒜 (monomial 0 a)) = monomial 0 a
        induction a using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero => rw [map_zero, map_zero, map_zero]
        | homogeneous a => rw [polynomialDecompose_monomial 𝒜 a.2, DirectSum.coeAlgHom_of]
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      · change DirectSum.coeAlgHom _ (polynomialDecompose 𝒜 X) = X
        rw [← monomial_one_one_eq_X, polynomialDecompose_monomial 𝒜 (SetLike.one_mem_graded 𝒜),
          DirectSum.coeAlgHom_of])
    (fun j x ↦ by
      obtain ⟨p, hp⟩ := x
      change polynomialDecompose 𝒜 p = _
      have h₁ (q : ℕ) (hq : q ∈ p.support) : q ≤ j :=
        not_lt.1 fun h ↦ mem_support_iff.1 hq ((hp q).2 h)
      have h₂ (q : ℕ) (hq : q ∈ p.support) : monomial q (p.coeff q) ∈ polynomialDegree 𝒜 j := by
        have h := monomial_mem_polynomialDegree (q := q) ((hp q).1 (h₁ q hq))
        rwa [Nat.sub_add_cancel (h₁ q hq)] at h
      have h₃ : (⟨p, hp⟩ : polynomialDegree 𝒜 j) =
          ∑ q ∈ p.support.attach, ⟨monomial q.1 (p.coeff q), h₂ q q.2⟩ := by
        refine Subtype.ext ?_
        rw [AddSubmonoidClass.coe_finsetSum]
        exact (as_sum_support p).trans
          (Finset.sum_attach p.support fun q ↦ monomial q (p.coeff q)).symm
      rw [h₃, map_sum]
      conv_lhs => rw [as_sum_support p, map_sum, ← Finset.sum_attach]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [polynomialDecompose_monomial 𝒜 ((hp q).1 (h₁ q q.2))]
      exact DirectSum.of_eq_of_gradedMonoid_eq
        (Sigma.subtype_ext (Nat.sub_add_cancel (h₁ q q.2)) rfl))

end TopComb.StageTangent

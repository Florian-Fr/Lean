module

public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

@[expose] public section

/-!
# Nonsingular bilinear maps from polynomial multiplication

Real and complex polynomial multiplication give the nonsingular bilinear maps of
Lemma 3.1(a), (e), and (f) of arXiv:2010.11996.
-/

noncomputable section

namespace TopComb.Embedding

open Polynomial

/-- A bilinear map is nonsingular if a zero value forces one of its arguments to vanish. -/
def Nonsingular {a b c : ℕ}
    (B : EuclideanSpace ℝ (Fin a) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin b) →ₗ[ℝ] EuclideanSpace ℝ (Fin c)) : Prop :=
  ∀ x y, B x y = 0 → x = 0 ∨ y = 0

/-- Coefficient multiplication of polynomials of degrees at most `p` and `q`. -/
def coefficientMul (K : Type*) [Field K] (p q : ℕ) :
    (Fin (p + 1) → K) →ₗ[K] (Fin (q + 1) → K) →ₗ[K] Fin (p + q + 1) → K := by
  classical
  exact ((LinearMap.mul K K[X]).compl₁₂ (ofFn (p + 1)) (ofFn (q + 1))).compr₂
    (toFn (p + q + 1))

/-- Polynomial multiplication has no zero divisors, so coefficient multiplication is
nonsingular. This is the algebraic construction in Lemma 3.1(e), (f) of arXiv:2010.11996. -/
theorem coefficientMul_eq_zero {K : Type*} [Field K] (p q : ℕ)
    (x : Fin (p + 1) → K) (y : Fin (q + 1) → K)
    (h : coefficientMul K p q x y = 0) : x = 0 ∨ y = 0 := by
  classical
  have hx : (ofFn (p + 1) x).natDegree < p + 1 := ofFn_natDegree_lt (by omega) x
  have hy : (ofFn (q + 1) y).natDegree < q + 1 := ofFn_natDegree_lt (by omega) y
  have hdeg : (ofFn (p + 1) x * ofFn (q + 1) y).natDegree < p + q + 1 :=
    natDegree_mul_le.trans_lt (by omega)
  have hz : ofFn (p + 1) x * ofFn (q + 1) y = 0 := by
    rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg]
    change ofFn (p + q + 1) (coefficientMul K p q x y) = 0
    rw [h, map_zero]
  rcases mul_eq_zero.mp hz with hx | hy
  · exact Or.inl ((injective_ofFn (p + 1)) (by simpa using hx))
  · exact Or.inr ((injective_ofFn (q + 1)) (by simpa using hy))

/-- The real polynomial-multiplication map in Euclidean coordinates. -/
def polynomialBilinear (p q : ℕ) :
    EuclideanSpace ℝ (Fin (p + 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (q + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (p + q + 1)) :=
  ((coefficientMul ℝ p q).compl₁₂
    (WithLp.linearEquiv 2 ℝ (Fin (p + 1) → ℝ)).toLinearMap
    (WithLp.linearEquiv 2 ℝ (Fin (q + 1) → ℝ)).toLinearMap).compr₂
      (WithLp.linearEquiv 2 ℝ (Fin (p + q + 1) → ℝ)).symm.toLinearMap

/-- Lemma 3.1(e) of arXiv:2010.11996: real polynomial multiplication is nonsingular. -/
theorem polynomialBilinear_nonsingular (p q : ℕ) : Nonsingular (polynomialBilinear p q) := by
  intro x y h
  have hz : coefficientMul ℝ p q (WithLp.ofLp x) (WithLp.ofLp y) = 0 := by
    exact (WithLp.linearEquiv 2 ℝ (Fin (p + q + 1) → ℝ)).symm.injective
      (by simpa [polynomialBilinear] using h)
  rcases coefficientMul_eq_zero p q _ _ hz with hx | hy
  · exact Or.inl ((WithLp.linearEquiv 2 ℝ (Fin (p + 1) → ℝ)).injective
      (by simpa using hx))
  · exact Or.inr ((WithLp.linearEquiv 2 ℝ (Fin (q + 1) → ℝ)).injective
      (by simpa using hy))

/-- Lemma 3.1(e) of arXiv:2010.11996. -/
theorem exists_nonsingular_polynomial (p q : ℕ) :
    ∃ B : EuclideanSpace ℝ (Fin (p + 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (q + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (p + q + 1)),
      Nonsingular B :=
  ⟨polynomialBilinear p q, polynomialBilinear_nonsingular p q⟩

/-- A real coordinate identification for a finite-dimensional complex vector space. -/
def complexCoordinates (n : ℕ) : EuclideanSpace ℝ (Fin (2 * n)) ≃ₗ[ℝ] (Fin n → ℂ) :=
  LinearEquiv.ofFinrankEq _ _ (by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm])

/-- Complex polynomial multiplication, regarded as a real bilinear map. -/
def complexPolynomialBilinear (p q : ℕ) :
    EuclideanSpace ℝ (Fin (2 * (p + 1))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (2 * (q + 1))) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (2 * (p + q + 1))) :=
  (((coefficientMul ℂ p q).restrictScalars₁₂ ℝ ℝ).compl₁₂
    (complexCoordinates (p + 1)).toLinearMap
    (complexCoordinates (q + 1)).toLinearMap).compr₂
      (complexCoordinates (p + q + 1)).symm.toLinearMap

/-- Lemma 3.1(f) of arXiv:2010.11996: complex polynomial multiplication is nonsingular
as a real bilinear map. -/
theorem complexPolynomialBilinear_nonsingular (p q : ℕ) :
    Nonsingular (complexPolynomialBilinear p q) := by
  intro x y h
  have hz : coefficientMul ℂ p q (complexCoordinates (p + 1) x)
      (complexCoordinates (q + 1) y) = 0 := by
    exact (complexCoordinates (p + q + 1)).symm.injective
      (by simpa [complexPolynomialBilinear] using h)
  rcases coefficientMul_eq_zero p q _ _ hz with hx | hy
  · exact Or.inl ((complexCoordinates (p + 1)).injective (by simpa using hx))
  · exact Or.inr ((complexCoordinates (q + 1)).injective (by simpa using hy))

/-- Lemma 3.1(f) of arXiv:2010.11996: for odd `p` and `q` the target dimension is `p + q`. -/
theorem exists_nonsingular_complex {p q : ℕ} (hp : Odd p) (hq : Odd q) :
    ∃ B : EuclideanSpace ℝ (Fin (p + 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (q + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (p + q)),
      Nonsingular B := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  have hpa : p + 1 = 2 * (a + 1) := by omega
  have hqb : q + 1 = 2 * (b + 1) := by omega
  have hab : p + q = 2 * (a + b + 1) := by omega
  rw [hpa, hqb, hab]
  exact ⟨complexPolynomialBilinear a b, complexPolynomialBilinear_nonsingular a b⟩

/-- Scalar multiplication, with the scalar written in one-dimensional Euclidean coordinates. -/
def scalarBilinear (n : ℕ) : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearMap.lsmul ℝ (EuclideanSpace ℝ (Fin n))).comp
    ((LinearMap.proj (0 : Fin 1)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toLinearMap)

/-- Lemma 3.1(a) of arXiv:2010.11996: scalar multiplication is nonsingular. -/
theorem scalarBilinear_nonsingular (n : ℕ) : Nonsingular (scalarBilinear n) := by
  intro x y h
  change x 0 • y = 0 at h
  rcases smul_eq_zero.mp h with hx | hy
  · left
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    simpa [hi] using hx
  · exact Or.inr hy

/-- Lemma 3.1(a) of arXiv:2010.11996. -/
theorem exists_nonsingular_scalar (n : ℕ) :
    ∃ B : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n), Nonsingular B :=
  ⟨scalarBilinear n, scalarBilinear_nonsingular n⟩

/-- Fixing a nonzero second argument in a nonsingular bilinear map gives an injective map. -/
theorem Nonsingular.injective_left {a b c : ℕ}
    {B : EuclideanSpace ℝ (Fin a) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin b) →ₗ[ℝ] EuclideanSpace ℝ (Fin c)}
    (hB : Nonsingular B) {y : EuclideanSpace ℝ (Fin b)} (hy : y ≠ 0) :
    Function.Injective (fun x => B x y) := by
  intro x z hxz
  change B x y = B z y at hxz
  have hz : B (x - z) y = 0 := by rw [B.map_sub₂, hxz, sub_self]
  exact sub_eq_zero.mp ((hB _ _ hz).resolve_right hy)

/-- Fixing a nonzero first argument in a nonsingular bilinear map gives an injective map. -/
theorem Nonsingular.injective_right {a b c : ℕ}
    {B : EuclideanSpace ℝ (Fin a) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin b) →ₗ[ℝ] EuclideanSpace ℝ (Fin c)}
    (hB : Nonsingular B) {x : EuclideanSpace ℝ (Fin a)} (hx : x ≠ 0) :
    Function.Injective (B x) := by
  intro y z hyz
  have hz : B x (y - z) = 0 := by rw [map_sub, hyz, sub_self]
  exact sub_eq_zero.mp ((hB _ _ hz).resolve_left hx)

/-- Bilinear maps between Euclidean spaces are jointly continuous. -/
theorem continuous_bilinear {a b c : ℕ}
    (B : EuclideanSpace ℝ (Fin a) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin b) →ₗ[ℝ] EuclideanSpace ℝ (Fin c)) :
    Continuous (fun z : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) => B z.1 z.2) :=
  B.toContinuousBilinearMap.continuous₂

end TopComb.Embedding

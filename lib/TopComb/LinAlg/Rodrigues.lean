module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Rodrigues' formula in every dimension

Let `b i` be finitely many elements of a real Banach algebra with `b i ^ 3 = - b i` and
`b i * b j = 0` for `i ≠ j`. Then for real numbers `θ i`

`exp (∑ i, θ i • b i) = 1 + ∑ i, (sin (θ i) • b i + (1 - cos (θ i)) • b i ^ 2)`

(`exp_rodrigues`). For one skew-symmetric `3 × 3` matrix this is the formula of Rodrigues for the
rotation with given axis and angle. For matrices, the exponential of the block matrix with rows
`(B, U)` and `(0, 0)`, `B = ∑ i, θ i • b i`, has rows `(exp B, V U)` and `(0, 1)` with

`V = 1 + ∑ i, (((1 - cos (θ i)) / θ i) • b i + ((θ i - sin (θ i)) / θ i) • b i ^ 2)`

(`exp_fromBlocks_rodrigues`); for angles `0 < θ i < 2 π` the inverse of `V` is given by a formula of
the same kind (`rodriguesV_mul_inv`).

Reference: J. Gallier and D. Xu, *Computing exponentials of skew-symmetric matrices and logarithms
of orthogonal matrices*, Internat. J. Robot. Autom. 18 (2003), 10–20.
-/

open Real NormedSpace

namespace TopComb

section Definitions

variable {ι : Type*} [Fintype ι] {R : Type*} [Ring R] [Algebra ℝ R]

/-- The element `V = 1 + ∑ i, (((1 - cos θᵢ) / θᵢ) • bᵢ + ((θᵢ - sin θᵢ) / θᵢ) • bᵢ²)`. -/
noncomputable def rodriguesV (θ : ι → ℝ) (b : ι → R) : R :=
  1 + ∑ i, (((1 - cos (θ i)) / θ i) • b i + ((θ i - sin (θ i)) / θ i) • b i ^ 2)

/-- The inverse of `rodriguesV θ b` for angles in `(0, 2 π)`. -/
noncomputable def rodriguesVInv (θ : ι → ℝ) (b : ι → R) : R :=
  1 + ∑ i, ((-(θ i / 2)) • b i + (1 - θ i * sin (θ i) / (2 * (1 - cos (θ i)))) • b i ^ 2)

end Definitions

section BanachAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- A solution of `γ' = x γ` with `γ 0 = 1` has the value `exp x` at `1`. -/
theorem exp_eq_of_hasDerivAt {x : A} {γ : ℝ → A} (h0 : γ 0 = 1)
    (h : ∀ t, HasDerivAt γ (x * γ t) t) : exp x = γ 1 := by
  have h1 : ∀ t, HasDerivAt (fun t : ℝ => exp (t • (-x)) * γ t) 0 t := fun t => by
    have h2 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-x) t).mul (h t)
    convert h2 using 1
    noncomm_ring
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) 1 0
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, h0, mul_one] at h2
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have h3 : exp x * exp (-x) = 1 := by
    rw [← exp_add_of_commute (Commute.neg_right (Commute.refl x)), add_neg_cancel,
      NormedSpace.exp_zero]
  calc exp x = exp x * (exp (-x) * γ 1) := by rw [h2, mul_one]
    _ = γ 1 := by rw [← mul_assoc, h3, one_mul]

variable {ι : Type*} [Fintype ι]

/-- For elements with pairwise zero products and `b i ^ 3 = - b i`, multiplication by
`∑ i, θ i • b i` acts on a combination of the `b i` and `b i ^ 2` separately for every `i`. -/
theorem sum_smul_mul_sum {R : Type*} [Ring R] [Algebra ℝ R] {b : ι → R}
    (h3 : ∀ i, b i ^ 3 = -b i) (h0 : ∀ i j, i ≠ j → b i * b j = 0) (u v u' v' : ι → ℝ) :
    (∑ i, (u i • b i + v i • b i ^ 2)) * ∑ i, (u' i • b i + v' i • b i ^ 2) =
      ∑ i, ((-(u i * v' i) - v i * u' i) • b i + (u i * u' i - v i * v' i) • b i ^ 2) := by
  classical
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · have h1 : b i * b i ^ 2 = -b i := by rw [← h3 i, pow_succ' _ 2]
    have h2 : b i ^ 2 * b i = -b i := by rw [← h3 i, pow_succ _ 2]
    have h4 : b i ^ 2 * b i ^ 2 = -b i ^ 2 := by
      calc b i ^ 2 * b i ^ 2 = b i ^ 3 * b i := by rw [← pow_add, ← pow_succ]
        _ = -b i ^ 2 := by rw [h3, neg_mul, ← pow_two]
    simp only [add_mul, mul_add, smul_mul_smul_comm, h1, h2, h4, ← pow_two (b i)]
    module
  · intro j _ hj
    have hij := h0 i j hj.symm
    have h1 : b i ^ 2 * b j = 0 := by rw [pow_two, mul_assoc, hij, mul_zero]
    have h2 : b i * b j ^ 2 = 0 := by rw [pow_two, ← mul_assoc, hij, zero_mul]
    have h4 : b i ^ 2 * b j ^ 2 = 0 := by rw [pow_two (b j), ← mul_assoc, h1, zero_mul]
    simp only [add_mul, mul_add, smul_mul_smul_comm, hij, h1, h2, h4, smul_zero, add_zero]
  · simp

omit [CompleteSpace A] in
/-- The right-hand side of Rodrigues' formula solves the differential equation of the exponential.
-/
theorem hasDerivAt_rodrigues {b : ι → A} (h3 : ∀ i, b i ^ 3 = -b i)
    (h0 : ∀ i j, i ≠ j → b i * b j = 0) (θ : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => 1 + ∑ i, (sin (t * θ i) • b i + (1 - cos (t * θ i)) • b i ^ 2))
      ((∑ i, θ i • b i) *
        (1 + ∑ i, (sin (t * θ i) • b i + (1 - cos (t * θ i)) • b i ^ 2))) t := by
  have h1 : ∀ i, HasDerivAt (fun t : ℝ => sin (t * θ i) • b i + (1 - cos (t * θ i)) • b i ^ 2)
      ((cos (t * θ i) * θ i) • b i + (sin (t * θ i) * θ i) • b i ^ 2) t := fun i => by
    have hm : HasDerivAt (fun t : ℝ => t * θ i) (θ i) t := by
      simpa using (hasDerivAt_id t).mul_const (θ i)
    have hc : HasDerivAt (fun t : ℝ => 1 - cos (t * θ i)) (sin (t * θ i) * θ i) t := by
      simpa using hm.cos.const_sub 1
    exact (hm.sin.smul_const _).add (hc.smul_const _)
  convert (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h1 i).const_add (1 : A) using 1
  have h2 := sum_smul_mul_sum h3 h0 θ (fun _ => 0) (fun i => sin (t * θ i))
    (fun i => 1 - cos (t * θ i))
  simp only [zero_smul, add_zero] at h2
  rw [mul_add, mul_one, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  module

/-- **Rodrigues' formula** for finitely many pairwise annihilating elements `b i` with
`b i ^ 3 = - b i`. -/
theorem exp_rodrigues {b : ι → A} (h3 : ∀ i, b i ^ 3 = -b i)
    (h0 : ∀ i j, i ≠ j → b i * b j = 0) (θ : ι → ℝ) :
    exp (∑ i, θ i • b i) = 1 + ∑ i, (sin (θ i) • b i + (1 - cos (θ i)) • b i ^ 2) := by
  have h := exp_eq_of_hasDerivAt (by simp) (hasDerivAt_rodrigues h3 h0 θ)
  simpa only [one_mul] using h

/-- The exponential of `∑ i, θ i • b i + u` if `u * b i = 0` and `u * u = 0`. -/
theorem exp_rodrigues_add {b : ι → A} (h3 : ∀ i, b i ^ 3 = -b i)
    (h0 : ∀ i j, i ≠ j → b i * b j = 0) {θ : ι → ℝ} (hθ : ∀ i, θ i ≠ 0) {u : A}
    (hub : ∀ i, u * b i = 0) (huu : u * u = 0) :
    exp (∑ i, θ i • b i + u) = exp (∑ i, θ i • b i) + rodriguesV θ b * u := by
  let B : A := ∑ i, θ i • b i
  let G : ℝ → A := fun t => 1 + ∑ i, (sin (t * θ i) • b i + (1 - cos (t * θ i)) • b i ^ 2)
  let W : ℝ → A := fun t =>
    t • 1 + ∑ i, (((1 - cos (t * θ i)) / θ i) • b i + ((t * θ i - sin (t * θ i)) / θ i) • b i ^ 2)
  have hG : ∀ t, HasDerivAt G (B * G t) t := hasDerivAt_rodrigues h3 h0 θ
  have hW : ∀ t, HasDerivAt W (G t) t := fun t => by
    have h1 : ∀ i, HasDerivAt (fun t : ℝ => ((1 - cos (t * θ i)) / θ i) • b i +
        ((t * θ i - sin (t * θ i)) / θ i) • b i ^ 2)
        (sin (t * θ i) • b i + (1 - cos (t * θ i)) • b i ^ 2) t := fun i => by
      have hm : HasDerivAt (fun t : ℝ => t * θ i) (θ i) t := by
        simpa using (hasDerivAt_id t).mul_const (θ i)
      have hc : HasDerivAt (fun t : ℝ => (1 - cos (t * θ i)) / θ i) (sin (t * θ i)) t := by
        convert (hm.cos.const_sub 1).div_const (θ i) using 1
        field_simp [hθ i]
      have hs : HasDerivAt (fun t : ℝ => (t * θ i - sin (t * θ i)) / θ i)
          (1 - cos (t * θ i)) t := by
        convert (hm.sub hm.sin).div_const (θ i) using 1
        field_simp [hθ i]
      exact (hc.smul_const _).add (hs.smul_const _)
    have h2 : HasDerivAt (fun t : ℝ => t • (1 : A)) 1 t := by
      simpa using (hasDerivAt_id t).smul_const (1 : A)
    exact h2.add (HasDerivAt.fun_sum fun i _ => h1 i)
  have hBW : ∀ t, B * W t + 1 = G t := fun t => by
    have h2 := sum_smul_mul_sum h3 h0 θ (fun _ => 0) (fun i => (1 - cos (t * θ i)) / θ i)
      (fun i => (t * θ i - sin (t * θ i)) / θ i)
    simp only [zero_smul, add_zero] at h2
    simp only [B, W, G]
    rw [mul_add, h2, mul_smul_comm, mul_one, Finset.smul_sum, ← Finset.sum_add_distrib, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : θ i * ((1 - cos (t * θ i)) / θ i) = 1 - cos (t * θ i) := mul_div_cancel₀ _ (hθ i)
    have e2 : θ i * ((t * θ i - sin (t * θ i)) / θ i) = t * θ i - sin (t * θ i) :=
      mul_div_cancel₀ _ (hθ i)
    rw [e1, e2]
    module
  have hu : ∀ (c : A) (p q : ι → ℝ), u * (c + ∑ i, (p i • b i + q i • b i ^ 2)) = u * c := by
    intro c p q
    rw [mul_add, Finset.mul_sum, Finset.sum_eq_zero, add_zero]
    intro i _
    rw [mul_add, mul_smul_comm, mul_smul_comm, pow_two, ← mul_assoc, hub, zero_mul]
    simp
  have hγ : ∀ t, HasDerivAt (fun t => G t + W t * u) ((B + u) * (G t + W t * u)) t := fun t => by
    convert (hG t).add ((hW t).mul_const u) using 1
    have e1 : u * G t = u := by rw [hu, mul_one]
    have e2 : u * W t * u = 0 := by rw [hu, mul_smul_comm, mul_one, smul_mul_assoc, huu, smul_zero]
    calc (B + u) * (G t + W t * u) = B * G t + (B * W t * u + u * G t) + u * W t * u := by
          noncomm_ring
      _ = B * G t + (B * W t + 1) * u := by
          rw [e1, e2]
          noncomm_ring
      _ = B * G t + G t * u := by rw [hBW]
  have h := exp_eq_of_hasDerivAt (by simp [G, W]) hγ
  rw [exp_rodrigues h3 h0]
  simpa only [G, W, B, one_mul, one_smul, rodriguesV] using h

end BanachAlgebra

section RodriguesV

variable {ι : Type*} [Fintype ι] {R : Type*} [Ring R] [Algebra ℝ R]

/-- The product of `V` with its inverse, for angles `0 < θ i < 2 π`. -/
theorem rodriguesV_mul_inv {b : ι → R} (h3 : ∀ i, b i ^ 3 = -b i)
    (h0 : ∀ i j, i ≠ j → b i * b j = 0) {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ Set.Ioo 0 (2 * π)) :
    rodriguesV θ b * rodriguesVInv θ b = 1 := by
  rw [rodriguesV, rodriguesVInv, add_mul, one_mul, mul_add, mul_one, sum_smul_mul_sum h3 h0,
    add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  convert add_zero (1 : R)
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : θ i ≠ 0 := (hθ i).1.ne'
  have h2 : 1 - cos (θ i) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := (cos_eq_one_iff (θ i)).1 (by linarith)
    have h4 := hθ i
    rw [← hn] at h4
    have h5 : (0 : ℝ) < n := pos_of_mul_pos_left h4.1 two_pi_pos.le
    have h6 : (n : ℝ) < 1 := by
      by_contra! h7
      nlinarith [h4.2, two_pi_pos]
    have h7 : (0 : ℤ) < n := by exact_mod_cast h5
    have h8 : n < (1 : ℤ) := by exact_mod_cast h6
    omega
  have hcs := sin_sq_add_cos_sq (θ i)
  generalize sin (θ i) = s at *
  generalize cos (θ i) = c at *
  generalize θ i = x at *
  have e1 : -(x / 2) + ((1 - c) / x + (-((1 - c) / x * (1 - x * s / (2 * (1 - c)))) -
      (x - s) / x * -(x / 2))) = 0 := by
    field_simp
    ring
  have e2 : 1 - x * s / (2 * (1 - c)) + ((x - s) / x + ((1 - c) / x * -(x / 2) -
      (x - s) / x * (1 - x * s / (2 * (1 - c))))) = 0 := by
    field_simp
    linear_combination (-x) * hcs
  calc _ = (-(x / 2) + ((1 - c) / x + (-((1 - c) / x * (1 - x * s / (2 * (1 - c)))) -
        (x - s) / x * -(x / 2)))) • b i + (1 - x * s / (2 * (1 - c)) + ((x - s) / x +
        ((1 - c) / x * -(x / 2) - (x - s) / x * (1 - x * s / (2 * (1 - c)))))) • b i ^ 2 := by
        module
    _ = 0 := by rw [e1, e2, zero_smul, zero_smul, add_zero]

end RodriguesV

section Matrix

open Matrix

variable {m n ι : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Fintype ι]

/-- **Rodrigues' formula** for matrices. -/
theorem matrix_exp_rodrigues {b : ι → Matrix m m ℝ} (h3 : ∀ i, b i ^ 3 = -b i)
    (h0 : ∀ i j, i ≠ j → b i * b j = 0) (θ : ι → ℝ) :
    exp (∑ i, θ i • b i) = 1 + ∑ i, (sin (θ i) • b i + (1 - cos (θ i)) • b i ^ 2) := by
  let : NormedRing (Matrix m m ℝ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.linftyOpNormedAlgebra
  exact exp_rodrigues h3 h0 θ

/-- The exponential of an infinitesimal affine motion: the block matrix with rows `(B, U)` and
`(0, 0)`, `B = ∑ i, θ i • b i`, has the exponential with rows `(exp B, V U)` and `(0, 1)`. -/
theorem exp_fromBlocks_rodrigues {b : ι → Matrix m m ℝ} (h3 : ∀ i, b i ^ 3 = -b i)
    (h0 : ∀ i j, i ≠ j → b i * b j = 0) {θ : ι → ℝ} (hθ : ∀ i, θ i ≠ 0) (U : Matrix m n ℝ) :
    exp (fromBlocks (∑ i, θ i • b i) U 0 0 : Matrix (m ⊕ n) (m ⊕ n) ℝ) =
      fromBlocks (exp (∑ i, θ i • b i)) (rodriguesV θ b * U) 0 1 := by
  let : NormedRing (Matrix (m ⊕ n) (m ⊕ n) ℝ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix (m ⊕ n) (m ⊕ n) ℝ) := Matrix.linftyOpNormedAlgebra
  let L : Matrix m m ℝ →ₗ[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℝ :=
    { toFun := fun X => fromBlocks X 0 0 0
      map_add' := fun X Y => by simp [fromBlocks_add]
      map_smul' := fun c X => by simp [fromBlocks_smul] }
  have hL : ∀ X, L X = fromBlocks X 0 0 0 := fun _ => rfl
  have hmul : ∀ X Y, L X * L Y = L (X * Y) := fun X Y => by simp [hL, fromBlocks_multiply]
  have hsq : ∀ X, L X ^ 2 = L (X ^ 2) := fun X => by rw [pow_two, hmul, pow_two]
  have h3' : ∀ i, L (b i) ^ 3 = -L (b i) := fun i => by
    rw [pow_succ, hsq, hmul, ← pow_succ, h3, map_neg]
  have h0' : ∀ i j, i ≠ j → L (b i) * L (b j) = 0 := fun i j hij => by
    rw [hmul, h0 i j hij, map_zero]
  let u : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 0 U 0 0
  have h := exp_rodrigues_add h3' h0' hθ (u := u)
    (fun i => by simp [u, hL, fromBlocks_multiply]) (by simp [u, fromBlocks_multiply])
  have e1 : ∑ i, θ i • L (b i) + u = fromBlocks (∑ i, θ i • b i) U 0 0 := by
    simp_rw [← map_smul]
    rw [← map_sum, hL]
    simp [u, fromBlocks_add]
  have e2 : ∀ p q : ι → ℝ, ∑ i, (p i • L (b i) + q i • L (b i) ^ 2) =
      L (∑ i, (p i • b i + q i • b i ^ 2)) := fun p q => by
    simp_rw [hsq, ← map_smul, ← map_add]
    rw [map_sum]
  rw [e1, exp_rodrigues h3' h0', e2, rodriguesV, e2] at h
  refine h.trans ?_
  rw [matrix_exp_rodrigues h3 h0, rodriguesV, hL, hL, ← fromBlocks_one]
  simp only [u, fromBlocks_add, fromBlocks_multiply, add_zero, zero_add, Matrix.mul_zero,
    Matrix.zero_mul]

end Matrix

end TopComb

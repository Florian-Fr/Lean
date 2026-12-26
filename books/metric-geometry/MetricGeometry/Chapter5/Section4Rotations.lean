module

public import MetricGeometry.Chapter5.Section4Examples
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Chapter 5, Section 4: left invariant fields on the rotation group

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Exercise 5.4.8 (4), p. 184.

The left invariant fields on `SO(3)` are the fields `g ↦ g A` for the skew-symmetric matrices `A`.
The computation uses the Cayley transform `x ↦ (1 + x̂) (1 - x̂)⁻¹` as a parametrization of the
rotations by the vectors of `ℝ³`, where `x̂` is the matrix of the map `v ↦ x × v`. The field
`g ↦ g â` corresponds to the field `x ↦ (a + x × a + (a · x) x) / 2`.
-/

@[expose] public section

open Set VectorField TopComb.CarnotCaratheodory Matrix

namespace MetricGeometry

/-- The matrix of the map `v ↦ x × v`. -/
def crossMatrix (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -x 2, x 1; x 2, 0, -x 0; -x 1, x 0, 0]

/-- The skew-symmetric matrices are the matrices of the maps `v ↦ x × v`. -/
theorem exists_crossMatrix_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A) :
    ∃ a, crossMatrix a = A := by
  have h (i j : Fin 3) : A j i = -A i j := congrFun₂ hA i j
  have h0 := h 0 0
  have h1 := h 1 1
  have h2 := h 2 2
  refine ⟨![A 2 1, A 0 2, A 1 0], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix] <;> linarith [h 0 1, h 0 2, h 1 2]

/-- The rotation with the parameter `x`, that is `(1 + x̂) (1 - x̂)⁻¹`. -/
noncomputable def cayley (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)⁻¹ •
    !![1 + x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2, 2 * (x 0 * x 1 - x 2), 2 * (x 0 * x 2 + x 1);
      2 * (x 0 * x 1 + x 2), 1 - x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2, 2 * (x 1 * x 2 - x 0);
      2 * (x 0 * x 2 - x 1), 2 * (x 1 * x 2 + x 0), 1 - x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2]

theorem cayley_zero : cayley 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cayley]

theorem cayley_mem (x : Fin 3 → ℝ) : cayley x ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  have h : 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by positivity
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cayley, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp <;> ring
  · rw [det_fin_three]
    simp [cayley]
    field_simp
    ring

theorem cayley_mul (x : Fin 3 → ℝ) :
    cayley x * (1 - crossMatrix x) = 1 + crossMatrix x := by
  have h : 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cayley, crossMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

theorem isUnit_one_sub_crossMatrix (x : Fin 3 → ℝ) : IsUnit (1 - crossMatrix x) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have h : 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by positivity
  convert h using 1
  rw [det_fin_three]
  simp [crossMatrix]
  ring

/-- A rotation `Q` for which `1 + Q` is invertible is a value of the Cayley transform. -/
theorem exists_cayley_eq {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q * Qᵀ = 1) (h : IsUnit (1 + Q)) :
    ∃ x, cayley x = Q := by
  obtain ⟨u, hu⟩ := h
  have hQ' : Qᵀ * Q = 1 := mul_eq_one_comm.1 hQ
  set R : Matrix (Fin 3) (Fin 3) ℝ := ↑u⁻¹
  have h1 : (1 + Q) * R = 1 := by rw [← hu]; exact u.mul_inv
  have h2 : R * (1 + Q) = 1 := by rw [← hu]; exact u.inv_mul
  -- The matrix `(Q - 1) (1 + Q)⁻¹` is skew-symmetric.
  have h3 : ((Q - 1) * R)ᵀ = -((Q - 1) * R) := by
    have h4 : Rᵀ * (1 + Qᵀ) = 1 := by
      have := congrArg transpose h1
      simpa using this
    have h5 : (1 + Qᵀ) * (Q * R) = 1 := by
      rw [← mul_assoc, add_mul, hQ', one_mul, add_comm, h1]
    have h6 : Rᵀ = Q * R := by
      calc Rᵀ = Rᵀ * ((1 + Qᵀ) * (Q * R)) := by rw [h5, mul_one]
        _ = Q * R := by rw [← mul_assoc, h4, one_mul]
    have h7 : R * Q = Q * R := by
      have : R * Q = 1 - R := by rw [← h2]; noncomm_ring
      rw [this, ← h1]; noncomm_ring
    rw [transpose_mul, transpose_sub, transpose_one, h6, ← h7, mul_sub, mul_assoc, hQ, sub_mul, h7]
    simp
  obtain ⟨x, hx⟩ := exists_crossMatrix_eq h3
  refine ⟨x, (isUnit_one_sub_crossMatrix x).mul_right_cancel ?_⟩
  rw [cayley_mul, hx]
  have h9 : Q * R = 1 - R := eq_sub_iff_add_eq.2 (by rw [add_comm, ← h1, add_mul, one_mul])
  have h8 : (Q - 1) * R = 1 - R - R := by rw [sub_mul, h9, one_mul]
  have h10 : (1 : Matrix (Fin 3) (Fin 3) ℝ) - (1 - R - R) = R + R := by abel
  rw [h8, h10, mul_add, h9]
  abel

/-- Each rotation is a product of three values of the Cayley transform. -/
theorem exists_cayley_mul_eq {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ x y, cayley x * cayley x * cayley y = Q := by
  obtain ⟨hQ1, hQ2⟩ := mem_specialOrthogonalGroup_iff.1 hQ
  have hQ3 : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hQ1
  -- The identity and the half turns about the axes.
  let D : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
    ![1, diagonal ![1, -1, -1], diagonal ![-1, 1, -1], diagonal ![-1, -1, 1]]
  let e : Fin 4 → Fin 3 → ℝ := ![0, ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  have hD (k : Fin 4) : cayley (e k) * cayley (e k) = D k := by
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [cayley, e, D, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hD2 (k : Fin 4) : D k * D k = 1 := by
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_three]
  have hDt (k : Fin 4) : (D k)ᵀ = D k := by
    fin_cases k <;> simp [D]
  have hsum : ∑ k, det (1 + D k * Q) = 8 := by
    have : ∑ k, det (1 + D k * Q) = 4 + 4 * det Q := by
      rw [Fin.sum_univ_four]
      simp only [det_fin_three]
      simp [D, Matrix.mul_apply, Fin.sum_univ_three]
      ring
    rw [this, hQ2]
    norm_num
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne (by norm_num))
  obtain ⟨y, hy⟩ := exists_cayley_eq (Q := D k * Q) (by
      rw [transpose_mul, hDt, mul_assoc, ← mul_assoc Q, hQ3, one_mul, hD2])
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hk))
  exact ⟨e k, y, by rw [hD, hy, ← mul_assoc, hD2, one_mul]⟩

/-! ### The left invariant fields in the coordinates of the Cayley transform -/

/-- The field on `ℝ³` that corresponds to the left invariant field `g ↦ g â`. -/
noncomputable def cayleyField (a : Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(a 0 + (x 1 * a 2 - x 2 * a 1) + (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) * x 0) / 2,
    (a 1 + (x 2 * a 0 - x 0 * a 2) + (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) * x 1) / 2,
    (a 2 + (x 0 * a 1 - x 1 * a 0) + (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) * x 2) / 2]

theorem contDiff_cayleyField (a : Fin 3 → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cayleyField a) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp only [cayleyField] <;> simp <;> fun_prop

/-- The derivative of the field `cayleyField b` at `x` in the direction `w`. -/
noncomputable def cayleyFieldDeriv (b x w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![((w 1 * b 2 - w 2 * b 1) + (b 0 * w 0 + b 1 * w 1 + b 2 * w 2) * x 0 +
      (b 0 * x 0 + b 1 * x 1 + b 2 * x 2) * w 0) / 2,
    ((w 2 * b 0 - w 0 * b 2) + (b 0 * w 0 + b 1 * w 1 + b 2 * w 2) * x 1 +
      (b 0 * x 0 + b 1 * x 1 + b 2 * x 2) * w 1) / 2,
    ((w 0 * b 1 - w 1 * b 0) + (b 0 * w 0 + b 1 * w 1 + b 2 * w 2) * x 2 +
      (b 0 * x 0 + b 1 * x 1 + b 2 * x 2) * w 2) / 2]

theorem fderiv_cayleyField (b x w : Fin 3 → ℝ) :
    fderiv ℝ (cayleyField b) x w = cayleyFieldDeriv b x w := by
  set L := cayleyFieldDeriv b x w
  -- Along the line `x + s w` the field is a quadratic polynomial in `s`.
  have h1 : (fun s : ℝ => cayleyField b (x + s • w)) = fun s : ℝ => cayleyField b x + s • L +
      s ^ 2 • ((b 0 * w 0 + b 1 * w 1 + b 2 * w 2) / 2) • w := by
    ext s i
    fin_cases i <;> simp [cayleyField, cayleyFieldDeriv, L] <;> ring
  have h2 : HasDerivAt (fun s : ℝ => cayleyField b (x + s • w)) L 0 := by
    rw [h1]
    refine ((((hasDerivAt_id (0 : ℝ)).smul_const L).const_add (cayleyField b x)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const
        (((b 0 * w 0 + b 1 * w 1 + b 2 * w 2) / 2) • w))).congr_deriv ?_
    simp
  have h3 : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have h4 : HasFDerivAt (cayleyField b) (fderiv ℝ (cayleyField b) x) (x + (0 : ℝ) • w) := by
    rw [zero_smul, add_zero]
    exact ((contDiff_cayleyField b).differentiable (by simp) x).hasFDerivAt
  have h5 : HasDerivAt (fun s : ℝ => cayleyField b (x + s • w))
      (fderiv ℝ (cayleyField b) x w) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => x + s • w) (0 : ℝ) h4 h3
  exact h5.unique h2

/-- The brackets of the fields correspond to the vector product. -/
theorem lieBracket_cayleyField (a b : Fin 3 → ℝ) :
    lieBracket ℝ (cayleyField a) (cayleyField b) = cayleyField (crossProduct a b) := by
  ext x i
  rw [lieBracket, fderiv_cayleyField, fderiv_cayleyField]
  fin_cases i <;> simp [cayleyField, cayleyFieldDeriv, cross_apply] <;> ring

/-- Linearly independent vectors `a`, `b` of `ℝ³` and their vector product span the space. -/
theorem exists_eq_combination_crossProduct {a b : Fin 3 → ℝ} (h : LinearIndependent ℝ ![a, b])
    (c : Fin 3 → ℝ) : ∃ α β δ : ℝ, ∀ i, c i = α * a i + β * b i + δ * crossProduct a b i := by
  set n := crossProduct a b
  have hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 ≠ 0 := by
    intro h0
    refine crossProduct_ne_zero_iff_linearIndependent.2 h ?_
    have := sq_nonneg (n 0)
    have := sq_nonneg (n 1)
    have := sq_nonneg (n 2)
    ext i
    fin_cases i
    · exact (pow_eq_zero_iff two_ne_zero).1 (show n 0 ^ 2 = 0 by linarith)
    · exact (pow_eq_zero_iff two_ne_zero).1 (show n 1 ^ 2 = 0 by linarith)
    · exact (pow_eq_zero_iff two_ne_zero).1 (show n 2 ^ 2 = 0 by linarith)
  let r : ℝ := (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)⁻¹
  refine ⟨r * (c ⬝ᵥ crossProduct b n), r * (c ⬝ᵥ crossProduct n a), r * (c ⬝ᵥ n), fun i => ?_⟩
  have h1 : r * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) = 1 := inv_mul_cancel₀ hn
  have h2 : (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * c i = (c ⬝ᵥ crossProduct b n) * a i +
      (c ⬝ᵥ crossProduct n a) * b i + (c ⬝ᵥ n) * n i := by
    fin_cases i <;> simp [n, cross_apply, Fin.sum_univ_three, dotProduct] <;> ring
  calc c i = r * ((n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * c i) := by rw [← mul_assoc, h1, one_mul]
    _ = _ := by rw [h2]; ring

/-- The iterated brackets of the fields of two linearly independent vectors span the space. -/
theorem isBracketGenerating_cayleyField {a b : Fin 3 → ℝ} (h : LinearIndependent ℝ ![a, b]) :
    IsBracketGenerating ![cayleyField a, cayleyField b] univ := by
  intro x _
  have hd (c : Fin 3 → ℝ) : DifferentiableOn ℝ (cayleyField c) univ :=
    ((contDiff_cayleyField c).differentiable (by simp)).differentiableOn
  have hN : 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by positivity
  refine eq_top_iff.2 fun z _ => ?_
  -- The vector `c` with `cayleyField c x = z`.
  let c : Fin 3 → ℝ := (2 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) • (z - crossProduct x z)
  have hc : cayleyField c x = z := by
    ext i
    fin_cases i <;> simp [cayleyField, c, cross_apply, vecHead, vecTail] <;>
      field_simp <;> ring
  obtain ⟨α, β, δ, hcomb⟩ := exists_eq_combination_crossProduct h c
  have hz : z = α • cayleyField a x + β • cayleyField b x +
      δ • cayleyField (crossProduct a b) x := by
    have h0 := hcomb 0
    have h1 := hcomb 1
    have h2 := hcomb 2
    rw [← hc]
    generalize crossProduct a b = n at *
    ext i
    fin_cases i <;> simp [cayleyField, h0, h1, h2] <;> ring
  rw [hz]
  refine add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .of 0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .of 1, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .bracket (.of 0) (.of 1)
      (hd a) (hd b), ?_⟩))
  exact congrFun (lieBracket_cayleyField a b) x

/-- The Cayley transform maps the integral curves of the fields `cayleyField a` to the integral
curves of the left invariant fields. -/
theorem hasDerivAt_cayley {x : ℝ → Fin 3 → ℝ} {t : ℝ} {a : Fin 3 → ℝ}
    (h : HasDerivAt x (cayleyField a (x t)) t) (i j : Fin 3) :
    HasDerivAt (fun t => cayley (x t) i j) ((cayley (x t) * crossMatrix a) i j) t := by
  have h0 := hasDerivAt_pi.1 h 0
  have h1 := hasDerivAt_pi.1 h 1
  have h2 := hasDerivAt_pi.1 h 2
  have hN : 1 + x t 0 ^ 2 + x t 1 ^ 2 + x t 2 ^ 2 ≠ 0 := by positivity
  have hI := ((((h0.pow 2).const_add 1).add (h1.pow 2)).add (h2.pow 2)).inv hN
  have key {f : ℝ → ℝ} {f' v : ℝ} (hf : HasDerivAt f f' t) (hv : v = _) :
      HasDerivAt (fun t => (1 + x t 0 ^ 2 + x t 1 ^ 2 + x t 2 ^ 2)⁻¹ * f t) v t :=
    (hI.mul hf).congr_deriv hv.symm
  fin_cases i <;> fin_cases j
  · refine key ((((h0.pow 2).const_add 1).sub (h1.pow 2)).sub (h2.pow 2)) ?_
    simp [cayley, cayleyField, crossMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp
    ring
  · refine key (((h0.mul h1).sub h2).const_mul 2) ?_
    simp [cayley, cayleyField, crossMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp
    ring
  · refine key (((h0.mul h2).add h1).const_mul 2) ?_
    simp [cayley, cayleyField, crossMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp
    ring
  · refine key (((h0.mul h1).add h2).const_mul 2) ?_
    simp [cayley, cayleyField, crossMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp
    ring
  · refine key ((((h0.pow 2).const_sub 1).add (h1.pow 2)).sub (h2.pow 2)) ?_
    simp [cayley, cayleyField, crossMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp
    ring
  · refine key (((h1.mul h2).sub h0).const_mul 2) ?_
    simp [cayley, cayleyField, crossMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp
    ring
  · refine key (((h0.mul h2).sub h1).const_mul 2) ?_
    simp [cayley, cayleyField, crossMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp
    ring
  · refine key (((h1.mul h2).add h0).const_mul 2) ?_
    simp [cayley, cayleyField, crossMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp
    ring
  · refine key ((((h0.pow 2).const_sub 1).sub (h1.pow 2)).add (h2.pow 2)) ?_
    simp [cayley, cayleyField, crossMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp
    ring

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- The Cayley transform and a rotation `R` map the paths with smooth controls of the fields
`cayleyField` to paths with smooth controls of the left invariant fields. -/
theorem joinedByControls_cayley {a b x y : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (h : JoinedByControls ⊤ ![cayleyField a, cayleyField b] univ x y) :
    JoinedByControls ⊤ ![fun g => g * crossMatrix a, fun g => g * crossMatrix b]
      {g : Matrix (Fin 3) (Fin 3) ℝ | g ∈ specialOrthogonalGroup (Fin 3) ℝ}
      (R * cayley x) (R * cayley y) := by
  obtain ⟨γ, J, u, h1, h2, h3, -, h5, η, hη, h6, h7⟩ := h
  have h8 (t : ℝ) (i j : Fin 3) : HasDerivAt (fun t => cayley (γ t) i j)
      ((cayley (γ t) * crossMatrix (u 0 t • a + u 1 t • b)) i j) t := by
    refine hasDerivAt_cayley ((h5 t).congr_deriv ?_) i j
    rw [Finset.sum_subset (Finset.subset_univ J) fun i _ hi => by simp [h3 i hi]]
    ext i
    fin_cases i <;> simp [Fin.sum_univ_two, cayleyField] <;> ring
  have hs (i j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) fun t => cayley (γ t) i j := by
    have h0 := contDiff_pi.1 h1 0
    have h1' := contDiff_pi.1 h1 1
    have h2' := contDiff_pi.1 h1 2
    have hN (t : ℝ) : 1 + γ t 0 ^ 2 + γ t 1 ^ 2 + γ t 2 ^ 2 ≠ 0 := by positivity
    have hI : ContDiff ℝ (⊤ : ℕ∞) fun t => (1 + γ t 0 ^ 2 + γ t 1 ^ 2 + γ t 2 ^ 2)⁻¹ :=
      ContDiff.inv (by fun_prop) hN
    fin_cases i <;> fin_cases j <;> simp [cayley] <;> fun_prop
  refine ⟨fun t => R * cayley (γ t), J, u, ?_, h2, h3, fun t => mul_mem hR (cayley_mem _),
    fun t => ?_, η, hη, fun t ht => ⟨by simp only [(h6 t ht).1], (h6 t ht).2⟩,
    fun t ht => ⟨by simp only [(h7 t ht).1], (h7 t ht).2⟩⟩
  · refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun k _ => contDiff_const.mul (hs k j)
  · rw [Finset.sum_subset (Finset.subset_univ J) fun i _ hi => by simp [h3 i hi]]
    refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
    simp only [Matrix.mul_apply]
    refine (HasDerivAt.fun_sum fun k _ => (h8 t k j).const_mul (R i k)).congr_deriv ?_
    have h9 : crossMatrix (u 0 t • a + u 1 t • b) =
        u 0 t • crossMatrix a + u 1 t • crossMatrix b := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [crossMatrix] <;> ring
    rw [h9, ← Matrix.mul_apply, ← mul_assoc]
    simp [Fin.sum_univ_two, mul_add]

/-- **Exercise 5.4.8** (4) (p. 184): any two linearly independent left invariant fields on `SO(3)`
satisfy the hypotheses of the theorem of Chow and Rashevsky, and any two rotations are joined by a
smooth admissible path. Here the fields are `g ↦ g A` and `g ↦ g B` for linearly independent
skew-symmetric matrices `A`, `B`, and the statements on derivatives are statements on the entries of
the matrices. The first part of the statement says that `A`, `B` and `[A, B]` span the
skew-symmetric matrices. -/
theorem exercise_5_4_8_4 {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A) (hB : Bᵀ = -B)
    (h : LinearIndependent ℝ ![A, B]) :
    (∀ C : Matrix (Fin 3) (Fin 3) ℝ, Cᵀ = -C → C ∈ Submodule.span ℝ {A, B, A * B - B * A}) ∧
    ∀ R ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ S ∈ specialOrthogonalGroup (Fin 3) ℝ,
      ∃ (γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (v₁ v₂ : ℝ → ℝ),
        (∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun t => γ t i j) ∧ ContDiff ℝ (⊤ : ℕ∞) v₁ ∧
        ContDiff ℝ (⊤ : ℕ∞) v₂ ∧ γ 0 = R ∧ γ 1 = S ∧
        ∀ t, γ t ∈ specialOrthogonalGroup (Fin 3) ℝ ∧ ∀ i j, HasDerivAt (fun t => γ t i j)
          ((v₁ t • (γ t * A) + v₂ t • (γ t * B)) i j) t := by
  obtain ⟨a, rfl⟩ := exists_crossMatrix_eq hA
  obtain ⟨b, rfl⟩ := exists_crossMatrix_eq hB
  have hab : LinearIndependent ℝ ![a, b] := by
    rw [LinearIndependent.pair_iff] at h ⊢
    intro s t hst
    refine h s t ?_
    have h0 := congrFun hst 0
    have h1 := congrFun hst 1
    have h2 := congrFun hst 2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h0 h1 h2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [crossMatrix] <;> linarith
  refine ⟨fun C hC => ?_, fun R hR S hS => ?_⟩
  · obtain ⟨c, rfl⟩ := exists_crossMatrix_eq hC
    obtain ⟨α, β, δ, hcomb⟩ := exists_eq_combination_crossProduct hab c
    have h0 := hcomb 0
    have h1 := hcomb 1
    have h2 := hcomb 2
    have hc : crossMatrix c = α • crossMatrix a + β • crossMatrix b +
        δ • (crossMatrix a * crossMatrix b - crossMatrix b * crossMatrix a) := by
      have h3 : crossMatrix a * crossMatrix b - crossMatrix b * crossMatrix a =
          crossMatrix (crossProduct a b) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [crossMatrix, cross_apply] <;> ring
      rw [h3]
      generalize crossProduct a b = n at *
      ext i j
      fin_cases i <;> fin_cases j <;> simp [crossMatrix, h0, h1, h2] <;> ring
    rw [hc]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hR' : R * Rᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 (mem_specialOrthogonalGroup_iff.1 hR).1
  have hRt : Rᵀ ∈ specialOrthogonalGroup (Fin 3) ℝ := by
    refine mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
    · rw [transpose_transpose]
      exact mul_eq_one_comm.1 hR'
    · rw [det_transpose, (mem_specialOrthogonalGroup_iff.1 hR).2]
  have hstep {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ)
      (x : Fin 3 → ℝ) := joinedByControls_cayley hR
    (joinedByControls_of_isBracketGenerating (n := ⊤) isOpen_univ isPreconnected_univ le_top
      (V := ![cayleyField a, cayleyField b]) (fun i => by
        fin_cases i
        exacts [(contDiff_cayleyField a).contDiffOn, (contDiff_cayleyField b).contDiffOn])
      (isBracketGenerating_cayleyField hab) (mem_univ 0) (mem_univ x))
  obtain ⟨x, y, hxy⟩ := exists_cayley_mul_eq (mul_mem hRt hS)
  have hR1 := hstep hR x
  have hR2 := hstep (mul_mem hR (cayley_mem x)) x
  have hR3 := hstep (mul_mem (mul_mem hR (cayley_mem x)) (cayley_mem x)) y
  rw [cayley_zero, mul_one] at hR1 hR2 hR3
  have hS' : R * cayley x * cayley x * cayley y = S := by
    rw [mul_assoc, mul_assoc, ← mul_assoc (cayley x), hxy, ← mul_assoc, hR',
      one_mul]
  rw [hS'] at hR3
  obtain ⟨γ, J, u, h1, h2, h3, h4, h5, η, hη, h6, h7⟩ := (hR1.trans hR2).trans hR3
  refine ⟨γ, u 0, u 1, fun i j => contDiff_pi.1 (contDiff_pi.1 h1 i) j, h2 0, h2 1,
    (h6 0 hη.le).1, (h7 1 (by linarith)).1, fun t => ⟨h4 t, fun i j => ?_⟩⟩
  have h8 := (h5 t).congr_deriv
    (Finset.sum_subset (Finset.subset_univ J) fun i _ hi => by simp [h3 i hi])
  simpa [Fin.sum_univ_two] using hasDerivAt_pi.1 (hasDerivAt_pi.1 h8 i) j

end MetricGeometry

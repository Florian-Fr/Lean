module

public import TopComb.CliffordClasses.LineModules

/-!
# Creation and annihilation operators

Let `E` be a complex vector bundle and `H` a complex Clifford bundle for the underlying real bundle.
The multiplication by a vector is the sum `c(v) = a(v) + a^*(v)` of the operators
`a(v) = (c(v) + i c(iv))/2` and `a^*(v) = (c(v) - i c(iv))/2`. The operators `a^*(v)` are complex
linear in `v`, any two of them anticommute, and `a(v) a^*(w) + a^*(w) a(v) = ⟨v, w⟩`.

* `CliffordBundle.cre`: the operators `a^*(v)`; the operator `a(v)` is the adjoint `(cre x v)ᴴ`;
* `CliffordBundle.ann_mul_cre_add`, `CliffordBundle.cre_mul_cre_add`: **the relations**.
-/

@[expose] public section

noncomputable section

open Matrix Module
open scoped ComplexOrder RealInnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

namespace TopComb.CliffordBundle

variable {B V ι : Type} [TopologicalSpace B] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] {E : ComplexProjectionBundle B V} (H : CliffordBundle ℂ E.realify ι)

/-- **The operator** `a^*(v) = (c(v) - i c(iv))/2`, complex linear in the vector `v`. -/
def cre (x : B) : V →ₗ[ℂ] Matrix ι ι ℂ where
  toFun v := (2⁻¹ : ℂ) • (H.cl x v - Complex.I • H.cl x (Complex.I • v))
  map_add' v w := by
    rw [smul_add, map_add, map_add]
    module
  map_smul' a v := by
    have h₁ (r : ℝ) (u : V) : H.cl x ((r : ℂ) • u) = (r : ℂ) • H.cl x u := by
      rw [Complex.coe_smul, map_smul, Complex.coe_smul]
    have h₂ : a • v = (a.re : ℂ) • v + (a.im : ℂ) • (Complex.I • v) := by
      rw [smul_smul, ← add_smul, Complex.re_add_im]
    have h₃ : Complex.I • (a • v) = (a.re : ℂ) • (Complex.I • v) + ((-a.im : ℝ) : ℂ) • v := by
      rw [h₂, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul, ← add_smul]
      congr 1
      push_cast
      linear_combination (a.im : ℂ) * Complex.I_mul_I
    rw [h₃, h₂, map_add, map_add, h₁, h₁, h₁, h₁, RingHom.id_apply]
    conv_rhs => rw [← Complex.re_add_im a]
    push_cast
    match_scalars
    · ring1
    · linear_combination ((2⁻¹ : ℂ) * a.im) * Complex.I_mul_I

theorem cre_apply (x : B) (v : V) :
    H.cre x v = (2⁻¹ : ℂ) • (H.cl x v - Complex.I • H.cl x (Complex.I • v)) := rfl

/-- The adjoint operator `a(v) = (c(v) + i c(iv))/2`. -/
theorem conjTranspose_cre (x : B) (v : V) :
    (H.cre x v)ᴴ = (2⁻¹ : ℂ) • (H.cl x v + Complex.I • H.cl x (Complex.I • v)) := by
  rw [cre_apply, conjTranspose_smul, conjTranspose_sub, conjTranspose_smul, H.cl_conjTranspose,
    H.cl_conjTranspose]
  simp

/-- The multiplication `c(v) = a(v) + a^*(v)`. -/
theorem ann_add_cre (x : B) (v : V) : (H.cre x v)ᴴ + H.cre x v = H.cl x v := by
  rw [conjTranspose_cre, cre_apply]
  module

/-- The relation of two multiplications in terms of the hermitian inner product. -/
theorem cl_mul_cl_add (x : B) (v w : V) : H.cl x v * H.cl x w + H.cl x w * H.cl x v =
    (2 * ((inner ℂ (E.pr x v) (E.pr x w)).re : ℂ)) • H.pr x := by
  refine (H.cl_mul_add_cl_mul x v w).trans ?_
  rw [← Complex.coe_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rfl

/-- The relations of the multiplications by `v`, `iv`, `w`, `iw`. -/
theorem cl_relations (x : B) (v w : V) {z : ℂ} (hz : inner ℂ (E.pr x v) (E.pr x w) = z) :
    H.cl x v * H.cl x w + H.cl x w * H.cl x v = (2 * (z.re : ℂ)) • H.pr x ∧
    H.cl x (Complex.I • v) * H.cl x (Complex.I • w) +
      H.cl x (Complex.I • w) * H.cl x (Complex.I • v) = (2 * (z.re : ℂ)) • H.pr x ∧
    H.cl x (Complex.I • v) * H.cl x w + H.cl x w * H.cl x (Complex.I • v) =
      (2 * (z.im : ℂ)) • H.pr x ∧
    H.cl x v * H.cl x (Complex.I • w) + H.cl x (Complex.I • w) * H.cl x v =
      (-2 * (z.im : ℂ)) • H.pr x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [cl_mul_cl_add]
    try rw [(E.pr x).map_smul, inner_smul_left]
    try rw [(E.pr x).map_smul, inner_smul_right]
    rw [hz]
  all_goals simp

/-- **The relation** `a(v) a^*(w) + a^*(w) a(v) = ⟨v, w⟩`. -/
theorem ann_mul_cre_add (x : B) (v w : V) : (H.cre x v)ᴴ * H.cre x w + H.cre x w * (H.cre x v)ᴴ =
    (inner ℂ (E.pr x v) (E.pr x w)) • H.pr x := by
  rw [← Complex.re_add_im (inner ℂ (E.pr x v) (E.pr x w))]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := H.cl_relations x v w rfl
  rw [conjTranspose_cre, cre_apply]
  generalize H.cl x (Complex.I • v) = c, H.cl x (Complex.I • w) = d at *
  refine Eq.trans (b := (4⁻¹ : ℂ) • (H.cl x v * H.cl x w + H.cl x w * H.cl x v) +
    (4⁻¹ : ℂ) • (c * d + d * c) + (4⁻¹ * Complex.I) • (c * H.cl x w + H.cl x w * c) -
    (4⁻¹ * Complex.I) • (H.cl x v * d + d * H.cl x v)) ?_ ?_
  · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub]
    match_scalars
    all_goals first
      | ring1
      | linear_combination (-4⁻¹ : ℂ) * Complex.I_mul_I
  · rw [h₁, h₂, h₃, h₄]
    module

/-- **The relation** `a^*(v) a^*(w) + a^*(w) a^*(v) = 0`. -/
theorem cre_mul_cre_add (x : B) (v w : V) : H.cre x v * H.cre x w + H.cre x w * H.cre x v = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := H.cl_relations x v w rfl
  rw [cre_apply, cre_apply]
  generalize H.cl x (Complex.I • v) = c, H.cl x (Complex.I • w) = d at *
  refine Eq.trans (b := (4⁻¹ : ℂ) • (H.cl x v * H.cl x w + H.cl x w * H.cl x v) -
    (4⁻¹ : ℂ) • (c * d + d * c) - (4⁻¹ * Complex.I) • (c * H.cl x w + H.cl x w * c) -
    (4⁻¹ * Complex.I) • (H.cl x v * d + d * H.cl x v)) ?_ ?_
  · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub]
    match_scalars
    all_goals first
      | ring1
      | linear_combination (4⁻¹ : ℂ) * Complex.I_mul_I
  · rw [h₁, h₂, h₃, h₄]
    module

end TopComb.CliffordBundle

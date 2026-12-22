module

public import GHSpheres.KatzShape
public import GHSpheres.KatzSymmetry

@[expose] public section

/-!
# Reference coordinates for ordered tetrahedra

For Remark 5.7 of arXiv:2301.00246, a list of four vectors with sum zero is
determined by a matrix taking the four reference vertices to that list.
Removing the lengths gives the vertices on the sphere.
-/

noncomputable section
namespace GHSpheres.Katz.Gram

open Finset Matrix
open scoped RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ

/-- The matrix image of the reference vertices. -/
def vertices (M : Mat) (i : Fin 4) : E := WithLp.toLp 2 (M *ᵥ p i)

theorem vertices_sum (M : Mat) : ∑ i, vertices M i = 0 := by
  rw [show vertices M = fun i => WithLp.toLp 2 (M *ᵥ p i) from rfl,
    ← WithLp.toLp_sum, ← Matrix.mulVec_sum, p_sum, mulVec_zero, WithLp.toLp_zero]

theorem vertices_continuous (i : Fin 4) : Continuous fun M => vertices M i :=
  (PiLp.continuous_toLp _ _).comp (continuous_id.matrix_mulVec continuous_const)

theorem vertices_perm (M : Mat) (e : Equiv.Perm (Fin 4)) (i : Fin 4) :
    vertices (M * (symmetries e).val) i = vertices M (e i) := by
  rw [vertices, ← mulVec_mulVec, symmetries_mulVec, vertices]

theorem inner_vertices (M : Mat) (i j : Fin 4) :
    ⟪vertices M i, vertices M j⟫ = pairing (Mᵀ * M) i j := by
  rw [pairing_gram, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

theorem sqrt_pairing (M : Mat) (i : Fin 4) :
    Real.sqrt (pairing (Mᵀ * M) i i) = ‖vertices M i‖ := by
  rw [← inner_vertices, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem vertices_injective : Function.Injective vertices := by
  intro M N h
  ext i j
  have h₁ := congrArg (fun v : Fin 4 → E => v 0 i) h
  have h₂ := congrArg (fun v : Fin 4 → E => v j.succ i) h
  fin_cases j <;> norm_num [vertices, mulVec, dotProduct, Fin.sum_univ_three, p] at h₁ h₂ ⊢ <;>
    linarith

/-- A matrix obtained by taking half of the sums of the first vertex and each other one. -/
def assemble (u : Fin 4 → E) : Mat :=
  of fun i j => (u 0 i + u j.succ i) / 2

theorem continuous_assemble : Continuous assemble := by
  apply continuous_matrix
  intro i j
  change Continuous fun u : Fin 4 → E => (u 0 i + u j.succ i) / 2
  have h (k : Fin 4) : Continuous fun u : Fin 4 → E => u k i :=
    (PiLp.continuous_apply _ _ i).comp (continuous_apply k)
  exact ((h 0).add (h j.succ)).div_const 2

theorem vertices_assemble {u : Fin 4 → E} (hu : ∑ i, u i = 0) :
    vertices (assemble u) = u := by
  ext j i
  have he := congrArg (fun x : E => x i) hu
  rw [Fin.sum_univ_four] at he
  simp only [vertices, PiLp.toLp_apply, mulVec, dotProduct, Fin.sum_univ_three, assemble,
    Matrix.of_apply]
  fin_cases j <;>
    norm_num [p] at he ⊢ <;>
    linarith

variable {q : ℝ} {M : Mat}

private theorem gram_posDef (h : Function.Surjective M.mulVec) : (Mᵀ * M).PosDef := by
  have hi := mulVec_injective_of_isUnit (mulVec_surjective_iff_isUnit.mp h)
  simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
    PosDef.one.conjTranspose_mul_mul_same hi

theorem admissible_of_shape (hq : q < cutoff) {v : Fin 4 → E} (hv : Shape q v)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) (hM : ∀ i, vertices M i = w i • v i) :
    Admissible q (Mᵀ * M) := by
  constructor
  · apply gram_posDef
    intro x
    have har : affineSpan ℝ (Set.range v) = ⊤ :=
      (hv.independent hq).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
    have hs : WithLp.toLp 2 x ∈ Submodule.span ℝ (Set.range v) :=
      affineSpan_subset_span (show WithLp.toLp 2 x ∈ affineSpan ℝ (Set.range v) by
        rw [har]; trivial)
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hs
    refine ⟨∑ i, (f i / w i) • p i, ?_⟩
    apply WithLp.toLp_injective 2
    rw [mulVec_sum, WithLp.toLp_sum, ← hf]
    refine sum_congr rfl fun i _ => ?_
    rw [mulVec_smul]
    change (f i / w i) • vertices M i = _
    rw [hM, smul_smul, div_mul_cancel₀ _ (hw i).ne']
  intro i j
  rw [sqrt_pairing, sqrt_pairing, ← inner_vertices, hM, hM, norm_smul, norm_smul,
    hv.1 i, hv.1 j, mul_one, mul_one, Real.norm_of_nonneg (hw i).le,
    Real.norm_of_nonneg (hw j).le, real_inner_smul_left, real_inner_smul_right]
  linarith only [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hv.2.1 i j) (hw j)) (hw i)]

theorem admissible_perm {M : Weighted q} (e : Equiv.Perm (Fin 4)) :
    Admissible q ((M.val * (symmetries e).val)ᵀ * (M.val * (symmetries e).val)) := by
  have hc := (mem_orthogonalGroup_iff' _ _).mp (symmetries e).property
  have hi := mulVec_injective_of_isUnit (isUnit_of_mul_isUnit_right
    (show IsUnit ((symmetries e).valᵀ * (symmetries e).val) by rw [hc]; exact isUnit_one))
  constructor
  · simpa only [conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc] using
      M.property.1.conjTranspose_mul_mul_same hi
  intro i j
  simpa only [sqrt_pairing, ← inner_vertices, vertices_perm]
    using M.property.2 (e i) (e j)

theorem norm_vertices_pos (h : Admissible q (Mᵀ * M)) (i : Fin 4) :
    0 < ‖vertices M i‖ := by
  rw [← sqrt_pairing]
  exact Real.sqrt_pos.mpr (pairing_pos h.1 i)

end GHSpheres.Katz.Gram

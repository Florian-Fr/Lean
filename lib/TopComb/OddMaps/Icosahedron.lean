module

public import TopComb.OddMaps.ProjCode
public import Mathlib.NumberTheory.Real.GoldenRatio

@[expose] public section

/-!
# The six icosahedral lines

One representative from each antipodal pair of icosahedral vertices gives a projective
code in `ℝP²` whose pairwise separation is `arccos (φ / (1 + φ²))`.

From the formalization of arXiv:2106.14677 (`papers/2106.14677`): Example 4.5.
-/

noncomputable section
namespace TopComb.OddMaps
open Rips
open scoped InnerProductSpace RealInnerProductSpace goldenRatio

/-- Unnormalized representatives of the six icosahedral lines. -/
def icosaRaw (i : Fin 6) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (![![0, 1, φ], ![0, -1, φ], ![φ, 0, 1], ![φ, 0, -1],
    ![1, φ, 0], ![-1, φ, 0]] i)

private theorem icosaRaw_norm (i : Fin 6) : ‖icosaRaw i‖ = Real.sqrt (1 + φ ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  fin_cases i <;> norm_num [icosaRaw, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs] <;> ring

private theorem icosaRaw_inner (i j : Fin 6) (hij : i ≠ j) :
    |⟪icosaRaw i, icosaRaw j⟫_ℝ| = φ := by
  have hφ := Real.goldenRatio_pos
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    norm_num [icosaRaw, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_succ, ← pow_two, Real.goldenRatio_sq]
  all_goals exact hφ.le

private theorem icosaDen_pos : 0 < Real.sqrt (1 + φ ^ 2) := by positivity

/-- The six normalized icosahedral vertices, one on each of the six lines. -/
def icosahedronLines (i : Fin 6) : S 2 :=
  ⟨(Real.sqrt (1 + φ ^ 2))⁻¹ • icosaRaw i, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr icosaDen_pos),
      icosaRaw_norm, inv_mul_cancel₀ (ne_of_gt icosaDen_pos)]⟩

theorem icosahedronLines_inner (i j : Fin 6) (hij : i ≠ j) :
    |⟪(icosahedronLines i).val, (icosahedronLines j).val⟫_ℝ| = φ / (1 + φ ^ 2) := by
  have hs : Real.sqrt (1 + φ ^ 2) ^ 2 = 1 + φ ^ 2 := Real.sq_sqrt (by positivity)
  simp only [icosahedronLines, real_inner_smul_left, real_inner_smul_right,
    abs_mul, abs_of_pos (inv_pos.mpr icosaDen_pos), icosaRaw_inner i j hij]
  calc
    _ = (Real.sqrt (1 + φ ^ 2) * Real.sqrt (1 + φ ^ 2))⁻¹ * φ := by
      rw [mul_inv_rev]
      ring
    _ = φ / (1 + φ ^ 2) := by rw [← pow_two, hs]; ring

theorem icosahedronLines_separation (i j : Fin 6) (hij : i ≠ j) :
    Real.arccos (φ / (1 + φ ^ 2)) ≤ sep (icosahedronLines i) (icosahedronLines j) := by
  have h := icosahedronLines_inner i j hij
  have hp := le_abs_self ⟪(icosahedronLines i).val, (icosahedronLines j).val⟫_ℝ
  have hn := neg_le_abs ⟪(icosahedronLines i).val, (icosahedronLines j).val⟫_ℝ
  rw [h] at hp hn
  apply le_min
  · rw [angle_formula]
    exact Real.arccos_le_arccos hp
  · rw [angle_formula]
    change Real.arccos (φ / (1 + φ ^ 2)) ≤
      Real.arccos ⟪(icosahedronLines i).val, -(icosahedronLines j).val⟫_ℝ
    rw [inner_neg_right]
    exact Real.arccos_le_arccos hn

/-- The six icosahedral lines give the projective-code bound used in Example 4.5 of
arXiv:2106.14677. -/
theorem icosahedron_projCode : Real.arccos (φ / (1 + φ ^ 2)) ≤ projCode 2 6 :=
  le_projCode_of_lifted_code (by norm_num) icosahedronLines icosahedronLines_separation

end TopComb.OddMaps

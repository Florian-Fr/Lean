module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# A bound on neighboring edges of a tetrahedron

For Remark 5.7 of arXiv:2301.00246, put `q = 1 / √5`. For a tetrahedron containing
the origin with edge inner products in `(-q,q)`, one of two prescribed neighbors
of the edge `ab` has inner product strictly less than `-⟪a,b⟫`. Otherwise the vector
`a + b + φ • (c + d)`, where `φ` is the golden ratio, strictly separates all four
vertices from the origin.
-/

noncomputable section
namespace GHSpheres.Katz

open scoped RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "q" => (1 / Real.sqrt 5)
local notation "φ" => ((1 + Real.sqrt 5) / 2)

private theorem ratio_identities : 1 < φ ∧ 1 + q = 2 * φ * q ∧ φ * (1 - q) = 2 * q := by
  have hs : 0 < Real.sqrt 5 := by positivity
  have he := Real.sq_sqrt (show 0 ≤ (5 : ℝ) by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · field_simp
    ring
  · field_simp
    nlinarith

private theorem near_edge {x y z : ℝ} (hx : x < q) (hy : -y ≤ x) (hz : -q < z) :
    0 < 1 + x + φ * (y + z) := by
  obtain ⟨h, hq, -⟩ := ratio_identities
  have hp : 0 < φ := by linarith
  have h₁ := mul_pos (sub_pos.mpr h) (sub_pos.mpr hx)
  have h₂ := mul_nonneg hp.le (show 0 ≤ y + x by linarith)
  have h₃ := mul_pos hp (show 0 < z + q by linarith)
  linarith

private theorem far_edge {x y z : ℝ} (hx : -q < x) (hy : -q < y) (hz : -q < z) :
    0 < x + y + φ * (1 + z) := by
  obtain ⟨h, -, hq⟩ := ratio_identities
  have h₁ := mul_pos (show 0 < φ by linarith) (show 0 < z + q by linarith)
  linarith

/-- Neighboring edge bound for a tetrahedron with positive barycentric coordinates at zero. -/
theorem tetra_deficit {a b c d : E} {A B C D : ℝ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hz : A • a + B • b + C • c + D • d = 0)
    (_hab : -q < ⟪a, b⟫) (hac : -q < ⟪a, c⟫) (had : -q < ⟪a, d⟫)
    (hbc : -q < ⟪b, c⟫) (hbd : -q < ⟪b, d⟫) (hcd : -q < ⟪c, d⟫)
    (hu : ⟪a, b⟫ < q) : ⟪a, b⟫ < -⟪a, c⟫ ∨ ⟪a, b⟫ < -⟪b, d⟫ := by
  by_contra! h
  let v := a + b + φ • (c + d)
  have va : 0 < ⟪v, a⟫ := by
    simp only [v, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ha, one_pow]
    rw [← real_inner_comm b a, ← real_inner_comm c a, ← real_inner_comm d a]
    exact near_edge hu h.1 had
  have vb : 0 < ⟪v, b⟫ := by
    simp only [v, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hb, one_pow]
    rw [← real_inner_comm c b, ← real_inner_comm d b, add_comm _ (1 : ℝ),
      add_comm ⟪b, c⟫ ⟪b, d⟫]
    exact near_edge hu h.2 hbc
  have vc : 0 < ⟪v, c⟫ := by
    simp only [v, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hc, one_pow]
    rw [← real_inner_comm d c]
    exact far_edge hac hbc hcd
  have vd : 0 < ⟪v, d⟫ := by
    simp only [v, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hd, one_pow]
    rw [add_comm _ (1 : ℝ)]
    exact far_edge had hbd hcd
  have hp : 0 < ⟪v, A • a + B • b + C • c + D • d⟫ := by
    simp only [inner_add_right, real_inner_smul_right]
    exact add_pos (add_pos (add_pos (mul_pos hA va) (mul_pos hB vb)) (mul_pos hC vc))
      (mul_pos hD vd)
  simp [hz] at hp

end GHSpheres.Katz

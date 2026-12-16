module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The action of an orthogonal representation

A homomorphism `ρ : G →* O(n)` (`Matrix.orthogonalGroup (Fin n) ℝ`) makes `G` act on
`ℝⁿ = EuclideanSpace ℝ (Fin n)` by `g • v = ρ(g) v`:

* `orthogonalOp ρ g`: the operator `ρ(g)` of `ℝⁿ`, with `orthogonalOp_one`, `orthogonalOp_mul`,
  `orthogonalOp_mem_unitary`;
* `orthogonalMulAction ρ`: the action, a definition used through `letI`;
* `dist_orthogonalMulAction_smul`: the action is isometric;
* `continuous_orthogonalOp`, `continuousSMul_orthogonalMulAction`: for a continuous `ρ`,
  `g ↦ ρ(g)` and the action are continuous.
-/

@[expose] public section

noncomputable section

namespace TopComb

variable {n : ℕ} {G : Type*} [Group G]

/-- The operator `ρ(g)` of `ℝⁿ` for an orthogonal representation `ρ : G →* O(n)`. -/
def orthogonalOp (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (g : G) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (ρ g : Matrix (Fin n) (Fin n) ℝ)

/-- `ρ(e)` is the identity. -/
theorem orthogonalOp_one (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalOp ρ 1 = 1 := by
  rw [orthogonalOp, map_one, Submonoid.coe_one, map_one]

/-- `ρ(g h) = ρ(g) ρ(h)`. -/
theorem orthogonalOp_mul (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (g h : G) :
    orthogonalOp ρ (g * h) = orthogonalOp ρ g * orthogonalOp ρ h := by
  rw [orthogonalOp, map_mul, Submonoid.coe_mul, map_mul]
  rfl

/-- `ρ(g h) v = ρ(g) (ρ(h) v)`. -/
theorem orthogonalOp_mul_apply (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (g h : G)
    (v : EuclideanSpace ℝ (Fin n)) :
    orthogonalOp ρ (g * h) v = orthogonalOp ρ g (orthogonalOp ρ h v) := by
  rw [orthogonalOp_mul]
  rfl

/-- **The action of an orthogonal representation.** The action of `G` on `ℝⁿ` given by
`ρ : G →* O(n)`, `g • v = ρ(g) v`. It is a definition, to be used through `letI`. -/
abbrev orthogonalMulAction (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ) :
    MulAction G (EuclideanSpace ℝ (Fin n)) where
  smul g v := Matrix.toEuclideanLin (ρ g : Matrix (Fin n) (Fin n) ℝ) v
  one_smul v := by
    change orthogonalOp ρ 1 v = v
    rw [orthogonalOp_one]
    rfl
  mul_smul g h v := by
    change orthogonalOp ρ (g * h) v = orthogonalOp ρ g (orthogonalOp ρ h v)
    rw [orthogonalOp_mul]
    rfl

variable (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ)

/-- In the action of `ρ`, `g • v = ρ(g) v`. -/
theorem orthogonalMulAction_smul (g : G) (v : EuclideanSpace ℝ (Fin n)) :
    letI := orthogonalMulAction ρ
    g • v = orthogonalOp ρ g v :=
  rfl

/-- The operator `ρ(g)` is orthogonal. -/
theorem orthogonalOp_mem_unitary (g : G) :
    orthogonalOp ρ g ∈ unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (ρ g).2

/-- An orthogonal action is isometric. -/
theorem dist_orthogonalMulAction_smul (g : G) (v w : EuclideanSpace ℝ (Fin n)) :
    letI := orthogonalMulAction ρ
    dist (g • v) (g • w) = dist v w := by
  rw [orthogonalMulAction_smul, orthogonalMulAction_smul, dist_eq_norm, dist_eq_norm,
    ← map_sub]
  exact ContinuousLinearMap.norm_map_of_mem_unitary (orthogonalOp_mem_unitary ρ g) _

variable [TopologicalSpace G]

/-- `g ↦ ρ(g)` is continuous for a continuous representation `ρ`. -/
theorem continuous_orthogonalOp (hρ : Continuous ρ) : Continuous (orthogonalOp ρ) :=
  (LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap).comp
    (continuous_subtype_val.comp hρ)

/-- The action of a continuous orthogonal representation is continuous. -/
theorem continuousSMul_orthogonalMulAction (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    ContinuousSMul G (EuclideanSpace ℝ (Fin n)) :=
  letI := orthogonalMulAction ρ
  ⟨(continuous_orthogonalOp ρ hρ).comp continuous_fst |>.clm_apply continuous_snd⟩

end TopComb

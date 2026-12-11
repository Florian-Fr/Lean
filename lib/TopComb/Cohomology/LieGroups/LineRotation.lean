module

public import TopComb.Cohomology.Projective.LineProjection
public import TopComb.Cohomology.LieGroups.UnitaryRankDetection
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TopComb.Cohomology.Powers

public section

/-!
# Line rotations

The rank-one unitary family on a complex projective space. Multiplication
by a phase on a line and the identity on its orthogonal complement give a
continuous map from the circle times projective space to the unitary group.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/UnitaryLineRotation.lean`.
-/

noncomputable section
namespace TopComb.Geometry.LineRotation
open Matrix TauCeti ContinuousMap Projectivization
open scoped InnerProductSpace LinearAlgebra.Projectivization
variable {n : ℕ}

abbrev End (n : ℕ) := ComplexEuclidean n →L[ℂ] ComplexEuclidean n

/-- Rotate the chosen line by `z` and fix its orthogonal complement. -/
def operator (z : Circle) (L : ComplexLines n) : End n :=
  (z : ℂ) • L.submodule.starProjection + (1 - L.submodule.starProjection)

private theorem unitary_operator (z : Circle) (L : ComplexLines n) : star (operator z L) * operator z L = 1 := by
  let P := L.submodule.starProjection
  have hP := L.submodule.isIdempotentElem_starProjection
  have hs : star P = P := isSelfAdjoint_starProjection _
  have hz : star (z : ℂ) * (z : ℂ) = 1 := by
    rw [Complex.star_def,←Circle.coe_inv_eq_conj,←Circle.coe_mul,inv_mul_cancel, Circle.coe_one]
  change star ((z:ℂ) • P + (1-P)) * ((z:ℂ) • P + (1-P)) = 1
  rw [star_add,star_sub,star_one,star_smul,hs,add_mul,mul_add,mul_add,
    smul_mul_assoc,mul_smul_comm,smul_smul,hz,one_smul,smul_mul_assoc,mul_smul_comm,
    hP.mul_one_sub_self,hP.one_sub_mul_self,smul_zero,smul_zero,hP.eq,hP.one_sub.eq]
  abel

private abbrev toMatrix (n : ℕ) := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm

/-- The unitary matrix of a line rotation. -/
def rotation (z : Circle) (L : ComplexLines n) : Unitary n :=
  ⟨toMatrix n (operator z L),Matrix.mem_unitaryGroup_iff'.mpr (by
    rw [←map_star,←map_mul,unitary_operator,map_one])⟩

theorem continuous_rotation (n : ℕ) : Continuous (fun w : Circle × ComplexLines n => rotation w.1 w.2) := by
  apply Continuous.subtype_mk
  let T := (toMatrix n).toAlgEquiv.toLinearEquiv
  have hT : Continuous T := T.toLinearMap.continuous_of_finiteDimensional
  change Continuous (T ∘ fun w : Circle × ComplexLines n => operator w.1 w.2)
  apply hT.comp
  have hP := (continuous_line_starProjection n).comp (continuous_snd (X := Circle))
  exact ((continuous_subtype_val.comp continuous_fst).smul hP).add (continuous_const.sub hP)

/-- The Bott map on the product before collapsing its basepoint slice. -/
def bott (n : ℕ) : C(Circle × ComplexLines n,Unitary n) :=
  ⟨fun w => rotation w.1 w.2,continuous_rotation n⟩

@[simp] theorem rotation_one (L : ComplexLines n) : rotation 1 L = 1 := by
  apply Subtype.ext
  change toMatrix n (operator 1 L) = 1
  simp [operator]

theorem operator_on_line (z : Circle) (L : ComplexLines n) {v : ComplexEuclidean n} (hv : v ∈ L.submodule) :
    operator z L v = (z : ℂ) • v := by
  simp [operator,L.submodule.starProjection_eq_self_iff.mpr hv]

theorem operator_on_orthogonal (z : Circle) (L : ComplexLines n) {v : ComplexEuclidean n}
    (hv : v ∈ L.submoduleᗮ) : operator z L v = v := by
  have hp : L.submodule.starProjection v = 0 := by
    have h := L.submodule.starProjection_orthogonal_val v
    rw [L.submoduleᗮ.starProjection_eq_self_iff.mpr hv] at h
    exact (sub_eq_self.mp h.symm)
  simp [operator,hp]

end TopComb.Geometry.LineRotation

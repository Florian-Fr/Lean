module

public import TopComb.MetricThickening.CriticalSphere.SimplexFrames
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TopComb.TransformationGroups.OrthogonalAction

@[expose] public section

/-!
# The special orthogonal group and the alternating permutations of a regular simplex

This is part of the proof of Theorem 5.4 of M. Adamaszek, H. Adams, F. Frick, *Metric
reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open TopComb TopComb.Discontinuity Real Set Finset
open scoped Classical RealInnerProductSpace

namespace TopComb.CriticalSphere.RegularFrame

variable {n : ℕ}

theorem frameMap_ext (b : RegularFrame n) {L N : SphereAmbient n →ₗ[ℝ] SphereAmbient n}
    (h : ∀ i, L (b.ambient i) = N (b.ambient i)) : L = N := by
  have he : L.prodMap (LinearMap.id (R := ℝ) (M := ℝ)) = N.prodMap LinearMap.id := by
    apply b.augmentedBasis.ext
    intro i
    simp [h]
  apply LinearMap.ext
  intro x
  exact congrArg Prod.fst (congrArg (fun f : (SphereAmbient n × ℝ) →ₗ[ℝ] _ => f (x,0)) he)

/-- The isometry that takes each labeled vertex to its prescribed partner. -/
def frameIsometry (b c : RegularFrame n) (σ : Equiv.Perm (Vertices n)) :
    SphereAmbient n ≃ₗᵢ[ℝ] SphereAmbient n := by
  let L := frameMap b c σ
  have hnorm (x) : ‖L x‖ = ‖x‖ := by
    have hh := inner_frameMap b c σ x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh
  have hi : Function.Injective L := by
    intro x y h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hnorm, map_sub, h, sub_self, norm_zero]))
  exact ⟨LinearEquiv.ofBijective L ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩, hnorm⟩

abbrev Rotation (n : ℕ) := Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ

def frameMatrix (b c : RegularFrame n) (σ : Equiv.Perm (Vertices n)) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.toEuclideanLin.symm (frameMap b c σ)

@[simp] theorem toEuclideanLin_frameMatrix (b c : RegularFrame n) (σ : Equiv.Perm (Vertices n)) :
    Matrix.toEuclideanLin (frameMatrix b c σ) = frameMap b c σ :=
  LinearEquiv.apply_symm_apply _ _

theorem frameMatrix_mem_orthogonal (b c : RegularFrame n) (σ : Equiv.Perm (Vertices n)) :
    frameMatrix b c σ ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ := by
  have h := (frameIsometry b c σ).toMatrix_mem_unitaryGroup
    (EuclideanSpace.basisFun (Fin (n+1)) ℝ) (EuclideanSpace.basisFun (Fin (n+1)) ℝ)
  rw [frameMatrix, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact h

theorem det_frameMatrix (b c : RegularFrame n) (σ : Equiv.Perm (Vertices n)) :
    (frameMatrix b c σ).det = LinearMap.det (frameMap b c σ) := by
  rw [frameMatrix, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis (frameMap b c σ)

theorem det_frameMatrix_eq (b c : RegularFrame n) (σ : Equiv.Perm (Vertices n)) :
    (frameMatrix b c σ).det = 1 ∨ (frameMatrix b c σ).det = -1 := by
  have h := (Matrix.det_of_mem_unitary (frameMatrix_mem_orthogonal b c σ)).1
  simp only [star_trivial] at h
  rcases (mul_eq_zero.mp (show ((frameMatrix b c σ).det - 1) *
      ((frameMatrix b c σ).det + 1) = 0 by nlinarith)) with h' | h'
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem toEuclideanLin_mul (A B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    Matrix.toEuclideanLin (A * B) = (Matrix.toEuclideanLin A).comp (Matrix.toEuclideanLin B) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  let e := (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis
  exact Matrix.toLin_mul e e e A B

theorem frameMatrix_mul (a b c : RegularFrame n) (σ τ : Equiv.Perm (Vertices n)) :
    frameMatrix b c σ * frameMatrix a b τ = frameMatrix a c (σ * τ) := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_mul]
  simp only [toEuclideanLin_frameMatrix]
  apply frameMap_ext a
  intro i
  simp [Equiv.Perm.mul_apply]

theorem frameMatrix_one (b : RegularFrame n) : frameMatrix b b 1 = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_frameMatrix, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
  apply frameMap_ext b
  intro i
  simp

/-- The alternating group acts by rotations on the reference simplex. -/
def alternatingRotation (n : ℕ) : alternatingGroup (Vertices n) →* Rotation n where
  toFun σ := ⟨frameMatrix (reference n) (reference n) σ, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨frameMatrix_mem_orthogonal _ _ _, by
      rw [det_frameMatrix, det_frameMap_perm, Equiv.Perm.mem_alternatingGroup.mp σ.2]
      norm_num⟩⟩
  map_one' := Subtype.ext (frameMatrix_one _)
  map_mul' σ τ := Subtype.ext (frameMatrix_mul _ _ _ _ _).symm

/-- The subgroup of rotations that permute the vertices of the reference simplex. -/
def simplexRotationGroup (n : ℕ) : Subgroup (Rotation n) := (alternatingRotation n).range

theorem alternatingRotation_injective (n : ℕ) : Function.Injective (alternatingRotation n) := by
  intro σ τ h
  have hh := congrArg (fun g : Rotation n => Matrix.toEuclideanLin g.1) h
  apply Subtype.ext
  apply Equiv.ext
  intro i
  have h' := congrArg (fun L : SphereAmbient n →ₗ[ℝ] SphereAmbient n =>
    L ((reference n).ambient i)) hh
  change Matrix.toEuclideanLin (frameMatrix (reference n) (reference n) σ) _ =
    Matrix.toEuclideanLin (frameMatrix (reference n) (reference n) τ) _ at h'
  simp only [toEuclideanLin_frameMatrix, frameMap_vertex] at h'
  exact (reference n).injective_vertex (AngSphere.ext h')

end TopComb.CriticalSphere.RegularFrame

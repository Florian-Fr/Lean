module

public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TopComb.Cohomology.LieGroups.LineRotation
public import TopComb.Cohomology.Projective.LinearTest
public import TopComb.Cohomology.Steenrod.CupOneEvaluation
public import TauCeti.Analysis.Matrix.EuclideanLin
import all TopComb.Cohomology.LieGroups.LineRotation
import all TopComb.Homotopy.UnitaryStability
import all TopComb.Cohomology.Projective.LinearTest
import all TopComb.Cohomology.Steenrod.CupOneEvaluation
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Projective.LineProjection
public import TopComb.Homotopy.UnitaryStability

public section

/-!
# Line rotations in larger blocks

Adding unused coordinates to a projective line adds an identity block
to its unitary rotation. The closed, based cylinder of line rotations
therefore restricts exactly to the same family in smaller rank.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/LineRotationBlocks.lean`.
-/

noncomputable section
namespace TopComb.Geometry.LineRotation
open Matrix Projectivization ContinuousMap TauCeti
open scoped InnerProductSpace LinearAlgebra.Projectivization unitInterval ComplexConjugate

/-- Include a vector in the last coordinates, padding it with zeros. -/
def tailLinear (r m : ℕ) : ComplexEuclidean m →ₗ[ℂ] ComplexEuclidean (r+m) where
  toFun v := WithLp.toLp 2 (Fin.append 0 (WithLp.ofLp v))
  map_add' v w := by
    ext i; refine Fin.addCases (fun j => ?_) (fun k => ?_) i <;> simp
  map_smul' c v := by
    ext i; refine Fin.addCases (fun j => ?_) (fun k => ?_) i <;> simp

private theorem tail_left (r m : ℕ) (v : ComplexEuclidean m) (i : Fin r) :
    tailLinear r m v (i.castAdd m) = 0 := Fin.append_left ..
private theorem tail_right (r m : ℕ) (v : ComplexEuclidean m) (i : Fin m) :
    tailLinear r m v (i.natAdd r) = v i := Fin.append_right ..

private theorem tail_injective (r m : ℕ) : Function.Injective (tailLinear r m) := by
  intro v w h
  ext i
  simpa only [tail_right] using congrArg (fun u : ComplexEuclidean (r+m) => u (i.natAdd r)) h

private theorem tail_norm (r m : ℕ) (v : ComplexEuclidean m) : ‖tailLinear r m v‖ = ‖v‖ := by
  have he : ⟪tailLinear r m v,tailLinear r m v⟫_ℂ = ⟪v,v⟫_ℂ := by
    rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_add]
    simp [tail_left,tail_right]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (tailLinear r m v),he,←norm_eq_sqrt_re_inner]

def tailLines (r m : ℕ) : C(ComplexLines m,ComplexLines (r+m)) :=
  projectiveLinear (tailLinear r m) (tail_injective r m)

/-- Coordinate formula for a unitary rotation about a line. -/
theorem rotation_entry {m : ℕ} (v : ComplexEuclidean m) (hv : v ≠ 0) (z : Circle) (i j : Fin m) :
    (rotation z (mk ℂ v hv)).val i j = (if i=j then 1 else 0) +
      ((z:ℂ)-1) * (conj (v j) / ((‖v‖^2 : ℝ):ℂ) * v i) := by
  change ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)).symm (operator z (mk ℂ v hv))) i j = _
  rw [ContinuousLinearMap.toEuclideanCLM_symm_eq_toMatrix,LinearMap.toMatrix_apply]
  rw [OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  change (operator z (mk ℂ v hv) (EuclideanSpace.single j 1)) i = _
  simp [operator,Submodule.starProjection_singleton,PiLp.single_apply]
  split_ifs <;> ring

/-- Restricting the line parameter to a coordinate subspace agrees with
block inclusion of the resulting unitary matrix. -/
theorem rotation_block (r m : ℕ) (L : ComplexLines m) (z : Circle) :
    rotation z (tailLines r m L) = unitaryBlockMap r m (rotation z L) := by
  induction L using ind with | h v hv =>
    have hi : tailLinear r m v ≠ 0 := (map_ne_zero_iff _ (tail_injective r m)).mpr hv
    have line : tailLines r m (mk ℂ v hv)=mk ℂ (tailLinear r m v) hi := rfl
    rw [line]
    apply Subtype.ext
    ext a b
    change _ = (UnitaryGroup.fromBlocksOne ℂ r m (rotation z (mk ℂ v hv))).val a b
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    all_goals simp [rotation_entry,tail_left,tail_right,tail_norm,Fin.ext_iff,
      show ∀ (u : Fin r) (v : Fin m), (u : ℕ) ≠ r+(v : ℕ) from fun u v => by omega,
      show ∀ (u : Fin r) (v : Fin m), r+(v : ℕ) ≠ (u : ℕ) from fun u v => by omega]

/-- Traverse the unit circle once while rotating the specified line. -/
def cylinder (n : ℕ) : C(I × ComplexLines n,Unitary n) :=
  (bott n).comp ((⟨fun t : I => Circle.exp (2*Real.pi*(t:ℝ)), by fun_prop⟩ : C(I,Circle)).prodMap (ContinuousMap.id _))

theorem cylinder_start (n : ℕ) : (cylinder n).comp (CupOne.edge _ 0) = ContinuousMap.const _ 1 := by
  ext L : 1; change rotation (Circle.exp (2*Real.pi*0)) L = 1; simp

theorem cylinder_loop (n : ℕ) : (cylinder n).comp (CupOne.edge _ 0) = (cylinder n).comp (CupOne.edge _ 1) := by
  rw [cylinder_start]; ext L : 1; change 1 = rotation (Circle.exp (2*Real.pi*1)) L; simp

theorem cylinder_block (r m : ℕ) : (cylinder (r+m)).comp ((ContinuousMap.id I).prodMap (tailLines r m)) =
    (unitaryBlockMap r m).comp (cylinder m) :=
  ContinuousMap.ext fun w => rotation_block r m w.2 _

end TopComb.Geometry.LineRotation

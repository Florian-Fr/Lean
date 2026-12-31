module

public import TopComb.Hedetniemi.Height.Transfer
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Untwisting the nullhomotopy family by an odd family of orthogonal matrices

An odd continuous map `F : S^d → O(k)` trivializes the sum of `k` copies of the sign line bundle
over the projective space `ℝP^d`. Applied to the sign coordinates of the model sphere it conjugates
the diagonal action of the involution on `S^d × NullSpace p b k` to the antipodal action on the
first factor (`untwistNull_neg_flip`), naturally in the precomposition maps (`untwist_precompose`).
-/

@[expose] public section

noncomputable section
open Set Topology Metric Matrix
open scoped unitInterval

namespace TopComb.Hedetniemi.Height.SignLines

/-- An odd continuous family of orthogonal `k × k` matrices over the sphere `S^d`. -/
structure OrthogonalFamily (k d : ℕ) where
  /-- The matrix at a point of the sphere. -/
  mat : C(TopComb.Examples.Sphere d, Matrix (Fin k) (Fin k) ℝ)
  mat_mem : ∀ z, mat z ∈ Matrix.orthogonalGroup (Fin k) ℝ
  mat_neg : ∀ z, mat (-z) = -mat z

/-- The linear map of Euclidean space given by a matrix. -/
def applyMatrix {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (v : W k) : W k :=
  WithLp.toLp 2 (A *ᵥ v.ofLp)

lemma applyMatrix_continuous {k : ℕ} {Z : Type} [TopologicalSpace Z]
    {A : Z → Matrix (Fin k) (Fin k) ℝ} (hA : Continuous A) :
    Continuous fun q : Z × W k => applyMatrix (A q.1) q.2 :=
  (PiLp.continuous_toLp 2 _).comp ((hA.comp continuous_fst).matrix_mulVec
    ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

lemma applyMatrix_applyMatrix {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) (h : A * B = 1) (v : W k) :
    applyMatrix A (applyMatrix B v) = v := by
  apply PiLp.ext
  intro i
  change (A *ᵥ B *ᵥ v.ofLp) i = v.ofLp i
  rw [mulVec_mulVec, h, one_mulVec]

lemma norm_applyMatrix {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (h : Aᵀ * A = 1) (v : W k) :
    ‖applyMatrix A v‖ = ‖v‖ := by
  have hd : ∀ w : W k, ‖w‖ ^ 2 = w.ofLp ⬝ᵥ w.ofLp := by
    intro w
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => sq _
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hd, hd]
  change (A *ᵥ v.ofLp) ⬝ᵥ (A *ᵥ v.ofLp) = _
  rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, h, one_mulVec]

lemma applyMatrix_neg {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (v : W k) :
    applyMatrix (-A) v = -applyMatrix A v := by
  apply PiLp.ext
  intro i
  change ((-A) *ᵥ v.ofLp) i = -(A *ᵥ v.ofLp) i
  rw [neg_mulVec, Pi.neg_apply]

lemma applyMatrix_neg_neg {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (v : W k) :
    applyMatrix (-A) (-v) = applyMatrix A v := by
  apply PiLp.ext
  intro i
  change ((-A) *ᵥ (-v.ofLp)) i = (A *ᵥ v.ofLp) i
  rw [neg_mulVec_neg]

/-- The map of the model sphere applying an orthogonal matrix to the sign coordinates. -/
def matrixSphere {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (h : Aᵀ * A = 1) (x : ModelSphere k) :
    ModelSphere k :=
  ⟨(x.1.1, applyMatrix A x.1.2), by
    rw [mem_sphere_zero_iff_norm, Prod.norm_def, norm_applyMatrix A h]
    exact mem_sphere_zero_iff_norm.mp x.2⟩

variable {k d : ℕ} (F : OrthogonalFamily k d)

lemma OrthogonalFamily.transpose_mul (z : TopComb.Examples.Sphere d) :
    (F.mat z)ᵀ * F.mat z = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).1 (F.mat_mem z)
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h

lemma OrthogonalFamily.mul_transpose (z : TopComb.Examples.Sphere d) :
    F.mat z * (F.mat z)ᵀ = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).1 (F.mat_mem z)
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h

/-- The matrix of `z` applied to the sign coordinates of the model sphere. -/
def twistSphere (z : TopComb.Examples.Sphere d) (x : ModelSphere k) : ModelSphere k :=
  matrixSphere (F.mat z) (F.transpose_mul z) x

/-- The inverse matrix of `z` applied to the sign coordinates of the model sphere. -/
def untwistSphere (z : TopComb.Examples.Sphere d) (x : ModelSphere k) : ModelSphere k :=
  matrixSphere (F.mat z)ᵀ ((congrArg (· * _) (transpose_transpose _)).trans (F.mul_transpose z)) x

theorem twistSphere_continuous :
    Continuous (fun q : TopComb.Examples.Sphere d × ModelSphere k => twistSphere F q.1 q.2) :=
  (((continuous_subtype_val.comp continuous_snd).fst).prodMk
    ((applyMatrix_continuous F.mat.continuous).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd).snd))).subtype_mk _

theorem untwistSphere_continuous :
    Continuous (fun q : TopComb.Examples.Sphere d × ModelSphere k => untwistSphere F q.1 q.2) :=
  (((continuous_subtype_val.comp continuous_snd).fst).prodMk
    ((applyMatrix_continuous F.mat.continuous.matrix_transpose).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd).snd))).subtype_mk _

lemma matrixSphere_inclusion (A : Matrix (Fin k) (Fin k) ℝ) (h : Aᵀ * A = 1) (x : FixedCircle) :
    matrixSphere A h (inclusion x) = inclusion x := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact norm_eq_zero.1 ((norm_applyMatrix A h _).trans norm_zero)

lemma twistSphere_inclusion (z : TopComb.Examples.Sphere d) (x : FixedCircle) :
    twistSphere F z (inclusion x) = inclusion x :=
  matrixSphere_inclusion _ (F.transpose_mul z) x

lemma untwistSphere_inclusion (z : TopComb.Examples.Sphere d) (x : FixedCircle) :
    untwistSphere F z (inclusion x) = inclusion x :=
  matrixSphere_inclusion (F.mat z)ᵀ
    ((congrArg (· * _) (transpose_transpose _)).trans (F.mul_transpose z)) x

/-- The self-map `twistSphere` at a fixed parameter. -/
def twistMap (z : TopComb.Examples.Sphere d) : C(ModelSphere k, ModelSphere k) :=
  ⟨twistSphere F z, (twistSphere_continuous F).comp (continuous_const.prodMk continuous_id)⟩

/-- The self-map `untwistSphere` at a fixed parameter. -/
def untwistMap (z : TopComb.Examples.Sphere d) : C(ModelSphere k, ModelSphere k) :=
  ⟨untwistSphere F z, (untwistSphere_continuous F).comp (continuous_const.prodMk continuous_id)⟩

theorem untwistSphere_twistSphere (z : TopComb.Examples.Sphere d) (x : ModelSphere k) :
    untwistSphere F z (twistSphere F z x) = x :=
  Subtype.ext (Prod.ext rfl (applyMatrix_applyMatrix _ _ (F.transpose_mul z) _))

theorem twistSphere_untwistSphere (z : TopComb.Examples.Sphere d) (x : ModelSphere k) :
    twistSphere F z (untwistSphere F z x) = x :=
  Subtype.ext (Prod.ext rfl (applyMatrix_applyMatrix _ _ (F.mul_transpose z) _))

theorem untwistSphere_neg_reflect (z : TopComb.Examples.Sphere d) (x : ModelSphere k) :
    untwistSphere F (-z) (reflect x) = untwistSphere F z x := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change applyMatrix (F.mat (-z))ᵀ (-x.1.2) = applyMatrix (F.mat z)ᵀ x.1.2
  rw [F.mat_neg, transpose_neg, applyMatrix_neg_neg]

variable {p : FixedCircle} {b : C(FixedCircle, FixedCircle)}

/-- Composition of a nullhomotopy with a self-map of the model sphere that fixes the circle. -/
def composeNull (g : C(ModelSphere k, ModelSphere k)) (hg : ∀ x, g (inclusion x) = inclusion x)
    (H : NullSpace p b k) : NullSpace p b k :=
  ⟨g.comp H.1, fun x => (congrArg g (H.2.1 x)).trans (hg _),
    fun x => (congrArg g (H.2.2.1 x)).trans (hg _),
    fun t => (congrArg g (H.2.2.2 t)).trans (hg _)⟩

lemma composeNull_continuous {Z : Type} [TopologicalSpace Z]
    (g : Z → C(ModelSphere k, ModelSphere k)) (hg : ∀ z x, g z (inclusion x) = inclusion x)
    (h : Continuous fun q : Z × ModelSphere k => g q.1 q.2) :
    Continuous fun q : Z × NullSpace p b k => composeNull (g q.1) (hg q.1) q.2 := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact h.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_eval.comp ((continuous_subtype_val.comp
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))

/-- The map of the nullhomotopy family given by the matrix of `z`. -/
def twistNull (z : TopComb.Examples.Sphere d) (H : NullSpace p b k) : NullSpace p b k :=
  composeNull (twistMap F z) (twistSphere_inclusion F z) H

/-- The map of the nullhomotopy family given by the inverse matrix of `z`. -/
def untwistNull (z : TopComb.Examples.Sphere d) (H : NullSpace p b k) : NullSpace p b k :=
  composeNull (untwistMap F z) (untwistSphere_inclusion F z) H

theorem twistNull_continuous : Continuous
    (fun q : TopComb.Examples.Sphere d × NullSpace p b k => twistNull F q.1 q.2) :=
  composeNull_continuous (twistMap F) (twistSphere_inclusion F) (twistSphere_continuous F)

theorem untwistNull_continuous : Continuous
    (fun q : TopComb.Examples.Sphere d × NullSpace p b k => untwistNull F q.1 q.2) :=
  composeNull_continuous (untwistMap F) (untwistSphere_inclusion F) (untwistSphere_continuous F)

theorem untwistNull_twistNull (z : TopComb.Examples.Sphere d) (H : NullSpace p b k) :
    untwistNull F z (twistNull F z H) = H :=
  Subtype.ext (ContinuousMap.ext fun v => untwistSphere_twistSphere F z (H.1 v))

theorem twistNull_untwistNull (z : TopComb.Examples.Sphere d) (H : NullSpace p b k) :
    twistNull F z (untwistNull F z H) = H :=
  Subtype.ext (ContinuousMap.ext fun v => twistSphere_untwistSphere F z (H.1 v))

/-- The untwisting is invariant under the simultaneous involutions of the sphere and the
nullhomotopy family. -/
theorem untwistNull_neg_flip (z : TopComb.Examples.Sphere d) (H : NullSpace p b k) :
    untwistNull F (-z) (flip H) = untwistNull F z H :=
  Subtype.ext (ContinuousMap.ext fun v => untwistSphere_neg_reflect F z (H.1 v))

/-- The untwisting commutes with precomposition on the circle. -/
theorem untwist_precompose (u : C(FixedCircle, FixedCircle)) (hu : u p = p)
    (z : TopComb.Examples.Sphere d) (H : NullSpace p b k) :
    untwistNull F z (precomposeNull p u b hu H) = precomposeNull p u b hu (untwistNull F z H) :=
  rfl

end TopComb.Hedetniemi.Height.SignLines

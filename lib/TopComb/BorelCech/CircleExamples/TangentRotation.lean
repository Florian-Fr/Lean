module

public import TopComb.BorelCech.CircleExamples.OrthogonalSphereBundle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Circle actions on products with a sphere, with a sphere bundle as fixed set

Let `f : B → Sⁿ` be a map to the unit sphere of `ℝⁿ⁺¹`. The sum of the pullback of the tangent
bundle of `Sⁿ` along `f` and of a trivial plane bundle is the trivial bundle with fibre `ℝⁿ⁺²`: over
`b ∈ B` the plane is spanned by `(f(b), 0)` and the last basis vector `e` of `ℝⁿ⁺²`. The circle acts
on this bundle by rotations of the plane, and thus on the unit sphere bundle `B × Sⁿ⁺¹`.

* `Cech.RotatedProduct f`: the space `B × Sⁿ⁺¹` with this action, which is continuous;
* `RotatedProduct.forall_smul_eq_iff`: an element `z ≠ 1` of the circle fixes `(b, v)` if and only
  if `v` is orthogonal to `(f(b), 0)` and to `e`; so the action is free outside the fixed set;
* `RotatedProduct.fixedHomeomorph`: the fixed set is homeomorphic to
  `Cech.OrthogonalSphereBundle f`, the unit sphere bundle of the pullback of the tangent bundle.
-/

@[expose] public section

noncomputable section

open Set Metric Module Topology

namespace TopComb.Cech

section Rotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (N e : E)

/-- **The rotation of the plane** spanned by the orthonormal vectors `N` and `e` through the angle
of `z ∈ S¹`, on an inner product space. -/
def planeRotation (z : Circle) (v : E) : E :=
  v + (((z : ℂ).re - 1) * inner ℝ v N - (z : ℂ).im * inner ℝ v e) • N +
    ((z : ℂ).im * inner ℝ v N + ((z : ℂ).re - 1) * inner ℝ v e) • e

theorem planeRotation_one (v : E) : planeRotation N e 1 v = v := by
  simp [planeRotation]

variable {N e} (hN : ‖N‖ = 1) (he : ‖e‖ = 1) (h : inner ℝ N e = 0) (z w : Circle) (v : E)

include hN h in
theorem inner_planeRotation_left : inner ℝ (planeRotation N e z v) N =
    (z : ℂ).re * inner ℝ v N - (z : ℂ).im * inner ℝ v e := by
  rw [planeRotation, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
    real_inner_self_eq_norm_sq, hN, real_inner_comm, real_inner_comm N e, h]
  simp only [conj_trivial]
  ring

include he h in
theorem inner_planeRotation_right : inner ℝ (planeRotation N e z v) e =
    (z : ℂ).im * inner ℝ v N + (z : ℂ).re * inner ℝ v e := by
  rw [planeRotation, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
    real_inner_self_eq_norm_sq, he, h]
  simp only [conj_trivial]
  ring

include hN he h in
theorem planeRotation_mul :
    planeRotation N e (z * w) v = planeRotation N e z (planeRotation N e w v) := by
  rw [planeRotation, planeRotation, inner_planeRotation_left hN h, inner_planeRotation_right he h,
    planeRotation, Circle.coe_mul, Complex.mul_re, Complex.mul_im]
  module

include hN he h in
theorem norm_planeRotation : ‖planeRotation N e z v‖ = ‖v‖ := by
  have hz : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have key : ∀ (u : E) (a b : ℝ), u = v + a • N + b • e →
      (inner ℝ u u : ℝ) = inner ℝ u v + a * inner ℝ u N + b * inner ℝ u e := fun u a b hu => by
    conv_lhs => arg 3; rw [hu]
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
  have h₁ : inner ℝ (planeRotation N e z v) v = ‖v‖ ^ 2 +
      (((z : ℂ).re - 1) * inner ℝ v N - (z : ℂ).im * inner ℝ v e) * inner ℝ v N +
        ((z : ℂ).im * inner ℝ v N + ((z : ℂ).re - 1) * inner ℝ v e) * inner ℝ v e := by
    rw [planeRotation, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm N v, real_inner_comm e v]
    simp only [conj_trivial]
  rw [← real_inner_self_eq_norm_sq, key (planeRotation N e z v) _ _ rfl, h₁,
    inner_planeRotation_left hN h,
    inner_planeRotation_right he h]
  linear_combination (inner ℝ v N ^ 2 + inner ℝ v e ^ 2) * hz

include hN he h in
/-- A rotation through an angle different from zero fixes exactly the vectors orthogonal to the
plane. -/
theorem planeRotation_eq_self_iff (hz : z ≠ 1) :
    planeRotation N e z v = v ↔ inner ℝ v N = 0 ∧ inner ℝ v e = 0 := by
  constructor
  · intro hv
    have h₁ := inner_planeRotation_left hN h z v
    have h₂ := inner_planeRotation_right he h z v
    rw [hv] at h₁ h₂
    have hre : (z : ℂ).re ≠ 1 := fun h₀ => hz (Circle.ext (Complex.ext h₀ (by
      have := Circle.normSq_coe z
      rw [Complex.normSq_apply, h₀] at this
      simpa using this)))
    have hz' : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    have h₃ : (2 * (1 - (z : ℂ).re)) ≠ 0 := by
      intro h₀
      exact hre (by linarith)
    constructor
    · refine (mul_eq_zero.1 ?_).resolve_left h₃
      linear_combination (1 - (z : ℂ).re) * h₁ - (z : ℂ).im * h₂ - inner ℝ v N * hz'
    · refine (mul_eq_zero.1 ?_).resolve_left h₃
      linear_combination (1 - (z : ℂ).re) * h₂ + (z : ℂ).im * h₁ - inner ℝ v e * hz'
  · rintro ⟨h₁, h₂⟩
    simp [planeRotation, h₁, h₂]

end Rotation

section Embedding

variable (n : ℕ)

/-- The vector `(w, 0) ∈ ℝⁿ⁺²` for `w ∈ ℝⁿ⁺¹`. -/
def addZero (w : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 (Fin.snoc w.ofLp 0)

/-- The first `n + 1` coordinates of a vector of `ℝⁿ⁺²`. -/
def dropLast (v : EuclideanSpace ℝ (Fin (n + 2))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun i => v.ofLp i.castSucc

/-- The last basis vector of `ℝⁿ⁺²`. -/
def lastVector : EuclideanSpace ℝ (Fin (n + 2)) := EuclideanSpace.single (Fin.last (n + 1)) 1

variable {n}

theorem inner_addZero (v : EuclideanSpace ℝ (Fin (n + 2))) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ v (addZero n w) = inner ℝ (dropLast n v) w := by
  simp [PiLp.inner_apply, Fin.sum_univ_castSucc, addZero, dropLast]

theorem inner_lastVector (v : EuclideanSpace ℝ (Fin (n + 2))) :
    inner ℝ v (lastVector n) = v (Fin.last (n + 1)) := by
  simp [lastVector]

theorem dropLast_addZero (w : EuclideanSpace ℝ (Fin (n + 1))) :
    dropLast n (addZero n w) = w := by
  refine PiLp.ext fun i => ?_
  simp [addZero, dropLast]

theorem addZero_dropLast {v : EuclideanSpace ℝ (Fin (n + 2))} (h : v (Fin.last (n + 1)) = 0) :
    addZero n (dropLast n v) = v := by
  refine PiLp.ext fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [addZero, h]
  · simp [addZero, dropLast]

theorem norm_addZero (w : EuclideanSpace ℝ (Fin (n + 1))) : ‖addZero n w‖ = ‖w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, inner_addZero, dropLast_addZero, real_inner_self_eq_norm_sq]

theorem norm_lastVector : ‖lastVector n‖ = 1 := by
  simp [lastVector]

theorem inner_addZero_lastVector (w : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ (addZero n w) (lastVector n) = 0 := by
  rw [inner_lastVector]
  simp [addZero]

theorem continuous_addZero : Continuous (addZero n) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa using continuous_const
  · simpa using (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin (n + 1)) => w.ofLp i)

theorem continuous_dropLast : Continuous (dropLast n) :=
  (PiLp.continuous_toLp 2 _).comp (by fun_prop)

end Embedding

variable {n : ℕ} {B : Type} [TopologicalSpace B]

local notation "𝕊" n => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- **The product** `B × Sⁿ⁺¹` **with the circle action defined by** `f : B → Sⁿ`: over `b ∈ B` the
circle rotates the plane of `ℝⁿ⁺²` spanned by `(f(b), 0)` and the last basis vector. -/
def RotatedProduct (_ : C(B, 𝕊 n)) : Type := B × 𝕊 (n + 1)

namespace RotatedProduct

variable (f : C(B, 𝕊 n))

instance : TopologicalSpace (RotatedProduct f) := inferInstanceAs (TopologicalSpace (B × 𝕊 (n + 1)))

instance [T2Space B] : T2Space (RotatedProduct f) := inferInstanceAs (T2Space (B × 𝕊 (n + 1)))

instance [CompactSpace B] : CompactSpace (RotatedProduct f) :=
  inferInstanceAs (CompactSpace (B × 𝕊 (n + 1)))

/-- As a space, `RotatedProduct f` is `B × Sⁿ⁺¹`. -/
def homeomorph : RotatedProduct f ≃ₜ B × 𝕊 (n + 1) := Homeomorph.refl _

variable {f}

theorem norm_normal (b : B) : ‖addZero n (f b).1‖ = 1 :=
  (norm_addZero _).trans (mem_sphere_zero_iff_norm.1 (f b).2)

variable (f) in
/-- **The circle action** `z (b, v) = (b, R_z v)`, where `R_z` rotates the plane spanned by
`(f(b), 0)` and the last basis vector `e`: with `z = c + i s`,
`R_z v = v + ((c - 1) ⟨v, f(b)⟩ - s ⟨v, e⟩) f(b) + (s ⟨v, f(b)⟩ + (c - 1) ⟨v, e⟩) e`. -/
instance : MulAction Circle (RotatedProduct f) where
  smul z x := (x.1, ⟨planeRotation (addZero n (f x.1).1) (lastVector n) z x.2.1, by
    rw [mem_sphere_zero_iff_norm, norm_planeRotation (norm_normal x.1) norm_lastVector
      (inner_addZero_lastVector _)]
    exact mem_sphere_zero_iff_norm.1 x.2.2⟩)
  one_smul x := Prod.ext rfl (Subtype.ext (planeRotation_one _ _ _))
  mul_smul z w x := Prod.ext rfl (Subtype.ext (planeRotation_mul (norm_normal x.1) norm_lastVector
    (inner_addZero_lastVector _) z w x.2.1))

theorem smul_eq (z : Circle) (x : RotatedProduct f) : homeomorph f (z • x) =
    (x.1, ⟨planeRotation (addZero n (f x.1).1) (lastVector n) z x.2.1, (z • x).2.2⟩) := rfl

instance : ContinuousSMul Circle (RotatedProduct f) where
  continuous_smul := by
    have h₁ : Continuous fun q : Circle × RotatedProduct f => q.2.1 :=
      continuous_fst.comp continuous_snd
    have h₂ : Continuous fun q : Circle × RotatedProduct f => q.2.2.1 :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    have h₃ : Continuous fun q : Circle × RotatedProduct f => addZero n (f q.2.1).1 :=
      continuous_addZero.comp (continuous_subtype_val.comp (f.continuous.comp h₁))
    have h₄ : Continuous fun q : Circle × RotatedProduct f => (q.1 : ℂ) :=
      continuous_subtype_val.comp continuous_fst
    refine h₁.prodMk (Continuous.subtype_mk ?_ _)
    unfold planeRotation
    fun_prop

/-- **The points fixed by one element**: `z ≠ 1` fixes `(b, v)` if and only if `v` is orthogonal to
`(f(b), 0)` and its last coordinate is zero. In particular the action is free outside the fixed
set. -/
theorem smul_eq_iff {z : Circle} (hz : z ≠ 1) (x : RotatedProduct f) :
    z • x = x ↔ inner ℝ (dropLast n x.2.1) (f x.1).1 = 0 ∧ x.2.1 (Fin.last (n + 1)) = 0 := by
  rw [← inner_addZero, ← inner_lastVector, ← planeRotation_eq_self_iff (norm_normal x.1)
    norm_lastVector (inner_addZero_lastVector _) z x.2.1 hz]
  exact ⟨fun h => congrArg (fun y : RotatedProduct f => y.2.1) h,
    fun h => Prod.ext rfl (Subtype.ext h)⟩

theorem mem_fixedPoints_iff (x : RotatedProduct f) : x ∈ MulAction.fixedPoints Circle
    (RotatedProduct f) ↔
      inner ℝ (dropLast n x.2.1) (f x.1).1 = 0 ∧ x.2.1 (Fin.last (n + 1)) = 0 := by
  have hz : (-1 : Circle) ≠ 1 := fun h => by
    have h₁ := congrArg (fun w : Circle => (w : ℂ).re) h
    norm_num at h₁
  refine ⟨fun h => (smul_eq_iff hz x).1 (h (-1)), fun h z => ?_⟩
  by_cases h₁ : z = 1
  · rw [h₁, one_smul]
  · exact (smul_eq_iff h₁ x).2 h

theorem free_of_notMem {x : RotatedProduct f}
    (hx : x ∉ MulAction.fixedPoints Circle (RotatedProduct f)) {z : Circle} (h : z • x = x) :
    z = 1 := by
  by_contra hz
  exact hx ((mem_fixedPoints_iff x).2 ((smul_eq_iff hz x).1 h))

variable (f) in
/-- **The fixed set** is the unit sphere bundle of the pullback of the tangent bundle of `Sⁿ`. -/
def fixedHomeomorph :
    MulAction.fixedPoints Circle (RotatedProduct f) ≃ₜ OrthogonalSphereBundle f where
  toFun x := ⟨(⟨dropLast n x.1.2.1, by
      rw [mem_sphere_zero_iff_norm, ← norm_addZero,
        addZero_dropLast ((mem_fixedPoints_iff x.1).1 x.2).2]
      exact mem_sphere_zero_iff_norm.1 x.1.2.2⟩, x.1.1), ((mem_fixedPoints_iff x.1).1 x.2).1⟩
  invFun p := ⟨(p.1.2, ⟨addZero n p.1.1.1, by
      rw [mem_sphere_zero_iff_norm, norm_addZero]
      exact mem_sphere_zero_iff_norm.1 p.1.1.2⟩), (mem_fixedPoints_iff _).2 ⟨by
        rw [dropLast_addZero]
        exact p.2, by
          rw [← inner_lastVector]
          exact inner_addZero_lastVector _⟩⟩
  left_inv x := Subtype.ext (Prod.ext rfl (Subtype.ext
    (addZero_dropLast ((mem_fixedPoints_iff x.1).1 x.2).2)))
  right_inv p := Subtype.ext (Prod.ext (Subtype.ext (dropLast_addZero _)) rfl)
  continuous_toFun := by
    have h₁ : Continuous fun x : MulAction.fixedPoints Circle (RotatedProduct f) => x.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have h₂ : Continuous fun x : MulAction.fixedPoints Circle (RotatedProduct f) => x.1.2.1 :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    exact (((continuous_dropLast.comp h₂).subtype_mk _).prodMk h₁).subtype_mk _
  continuous_invFun := by
    have h₁ : Continuous fun p : OrthogonalSphereBundle f => p.1.2 :=
      continuous_snd.comp continuous_subtype_val
    have h₂ : Continuous fun p : OrthogonalSphereBundle f => p.1.1.1 :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    exact (h₁.prodMk ((continuous_addZero.comp h₂).subtype_mk _)).subtype_mk _

end RotatedProduct

end TopComb.Cech

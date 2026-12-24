module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TopComb.TransformationGroups.FoundationExercises.LorentzSphere

/-!
# Similarities in stereographic coordinates come from the Lorentz group

Let `e` and `e'` be points of the sphere `Sᵐ⁻¹`, and let `σ : e^⊥ → Sᵐ⁻¹ ∖ {e}` and
`σ' : e'^⊥ → Sᵐ⁻¹ ∖ {e'}` be the inverse stereographic projections. For each similarity
`w ↦ r A w + a` from `e^⊥` to `e'^⊥`, where `r > 0` and `A` is a linear isometry, there is an
element `B` of `O(m, 1)⁺` with `B • σ(w) = σ'(r A w + a)` for all `w`
(`TopComb.exists_orthochronous_smul_stereoInvFun`).

The point `σ(w)` corresponds to the null vector `4 w + |w|² p + 4 q` with `p = (e, 1)` and
`q = (-e, 1)`, and `B` is the linear map with
`w ↦ A w + ½ ⟨A w, a⟩ p'`, `p ↦ r p'`, `q ↦ r⁻¹ (q' + a + ¼ |a|² p')`
(`TopComb.lorentzSimilarity`).
-/

@[expose] public section

noncomputable section

open Matrix Metric Module

namespace TopComb

variable {m : ℕ}

/-- The linear map `ℝᵐ⁺¹ → ℝᵐ⁺¹` with `w ↦ A w + ½ ⟨A w, a⟩ p'` for `w` orthogonal to `e`, and with
`p ↦ r p'` and `q ↦ r⁻¹ (q' + a + ¼ |a|² p')`, where `p = (e, 1)`, `q = (-e, 1)`, `p' = (e', 1)`
and `q' = (-e', 1)`. -/
def lorentzSimilarity (e e' : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (A : (ℝ ∙ e)ᗮ →ₗᵢ[ℝ] (ℝ ∙ e')ᗮ) (a : (ℝ ∙ e')ᗮ) :
    (Fin m ⊕ Unit → ℝ) →ₗ[ℝ] (Fin m ⊕ Unit → ℝ) where
  toFun v :=
    let h := inner ℝ e (lorentzSpatialPart m v)
    let w := A ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto (lorentzSpatialPart m v))
    let t := (v (.inr ()) - h) / 2 / r
    let s := inner ℝ w a / 2 + r * ((v (.inr ()) + h) / 2) + t * ‖a‖ ^ 2 / 4
    lorentzVector ((w : EuclideanSpace ℝ (Fin m)) + t • (a : EuclideanSpace ℝ (Fin m)) +
      (s - t) • e') (s + t)
  map_add' v v' := by
    simp only [map_add, inner_add_right, inner_add_left, Pi.add_apply]
    rw [← lorentzVector_add]
    congr 1
    · push_cast
      module
    · ring
  map_smul' c v := by
    simp only [map_smul, real_inner_smul_right, real_inner_smul_left, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [smul_lorentzVector]
    congr 1
    · push_cast
      module
    · ring

variable {e e' : EuclideanSpace ℝ (Fin m)} {r : ℝ} (A : (ℝ ∙ e)ᗮ →ₗᵢ[ℝ] (ℝ ∙ e')ᗮ)
  (a : (ℝ ∙ e')ᗮ)

theorem lorentzSimilarity_apply (v : Fin m ⊕ Unit → ℝ) :
    lorentzSimilarity e e' r A a v =
      let h := inner ℝ e (lorentzSpatialPart m v)
      let w := A ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto (lorentzSpatialPart m v))
      let t := (v (.inr ()) - h) / 2 / r
      let s := inner ℝ w a / 2 + r * ((v (.inr ()) + h) / 2) + t * ‖a‖ ^ 2 / 4
      lorentzVector ((w : EuclideanSpace ℝ (Fin m)) + t • (a : EuclideanSpace ℝ (Fin m)) +
        (s - t) • e') (s + t) := rfl

/-- The map `TopComb.lorentzSimilarity` leaves the quadratic form invariant. -/
theorem lorentzSq_lorentzSimilarity (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (hr : r ≠ 0)
    (v : Fin m ⊕ Unit → ℝ) : lorentzSq (lorentzSimilarity e e' r A a v) = lorentzSq v := by
  rw [lorentzSimilarity_apply, lorentzSq_eq_norm v]
  dsimp only
  generalize lorentzSpatialPart m v = x
  generalize v (.inr ()) = τ
  have hx : ‖x‖ ^ 2 = inner ℝ e x ^ 2 + ‖(ℝ ∙ e)ᗮ.orthogonalProjectionOnto x‖ ^ 2 := by
    have h := Submodule.norm_sq_eq_add_norm_sq_projection x (ℝ ∙ e)
    have h1 : ‖(ℝ ∙ e).orthogonalProjectionOnto x‖ ^ 2 = inner ℝ e x ^ 2 := by
      rw [← Submodule.norm_coe]
      change ‖(ℝ ∙ e).starProjection x‖ ^ 2 = _
      rw [Submodule.starProjection_unit_singleton ℝ he, norm_smul, he, mul_one, Real.norm_eq_abs,
        sq_abs]
    rw [h, h1]
  rw [lorentzSq_lorentzVector, hx, ← A.norm_map]
  generalize A ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto x) = w
  generalize inner ℝ e x = h
  have hw : inner ℝ (w : EuclideanSpace ℝ (Fin m)) e' = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.2
  have ha : inner ℝ (a : EuclideanSpace ℝ (Fin m)) e' = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.1 a.2
  have hwa : inner ℝ (w : EuclideanSpace ℝ (Fin m)) (a : EuclideanSpace ℝ (Fin m)) =
    inner ℝ w a := rfl
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]
  simp only [real_inner_smul_left, real_inner_smul_right, hw, ha, hwa, norm_smul, mul_pow, he',
    Real.norm_eq_abs, sq_abs, Submodule.norm_coe]
  field_simp
  ring

/-- The map `TopComb.lorentzSimilarity` sends the null vector of `σ(w)` to a multiple of the null
vector of `σ'(r A w + a)`. -/
theorem lorentzSimilarity_stereoInvFun (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (hr : r ≠ 0)
    (w : (ℝ ∙ e)ᗮ) :
    lorentzSimilarity e e' r A a (lorentzVector (stereoInvFun he w).1 1) =
      ((‖w‖ ^ 2 + 4)⁻¹ * r⁻¹ * (‖r • A w + a‖ ^ 2 + 4)) •
        lorentzVector (stereoInvFun he' (r • A w + a)).1 1 := by
  have h0 : ‖w‖ ^ 2 + 4 ≠ 0 := by positivity
  have h0' : ‖r • A w + a‖ ^ 2 + 4 ≠ 0 := by positivity
  have h1 : lorentzVector (stereoInvFun he w).1 1 = (‖w‖ ^ 2 + 4)⁻¹ • lorentzVector
      ((4 : ℝ) • (w : EuclideanSpace ℝ (Fin m)) + (‖w‖ ^ 2 - 4) • e) (‖w‖ ^ 2 + 4) := by
    rw [smul_lorentzVector, inv_mul_cancel₀ h0]
    rfl
  have h2 : lorentzVector (stereoInvFun he' (r • A w + a)).1 1 =
      (‖r • A w + a‖ ^ 2 + 4)⁻¹ • lorentzVector
      ((4 : ℝ) • ((r • A w + a : (ℝ ∙ e')ᗮ) : EuclideanSpace ℝ (Fin m)) +
        (‖r • A w + a‖ ^ 2 - 4) • e') (‖r • A w + a‖ ^ 2 + 4) := by
    rw [smul_lorentzVector, inv_mul_cancel₀ h0']
    rfl
  rw [h1, h2, map_smul, smul_smul, mul_assoc _ (_ + _) _, mul_inv_cancel₀ h0', mul_one,
    ← smul_smul]
  congr 1
  rw [lorentzSimilarity_apply]
  dsimp only
  have hin : inner ℝ e ((4 : ℝ) • (w : EuclideanSpace ℝ (Fin m)) + (‖w‖ ^ 2 - 4) • e) =
      ‖w‖ ^ 2 - 4 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2, real_inner_self_eq_norm_sq, he]
    ring
  have hpr : (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
      ((4 : ℝ) • (w : EuclideanSpace ℝ (Fin m)) + (‖w‖ ^ 2 - 4) • e) = (4 : ℝ) • w := by
    rw [map_add, map_smul, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero,
      add_zero]
  have hn : ‖r • A w + a‖ ^ 2 = r ^ 2 * ‖w‖ ^ 2 + 2 * r * inner ℝ (A w) a + ‖a‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, A.norm_map,
      real_inner_smul_left]
    ring
  rw [lorentzSpatialPart_lorentzVector, lorentzVector_time, hin, hpr, hn, map_smul,
    real_inner_smul_left, smul_lorentzVector]
  congr 1
  · push_cast
    match_scalars <;> field_simp <;> ring
  · field_simp
    ring

/-- The last coordinate of the image of `(0, …, 0, 1)` is positive. -/
theorem lorentzSimilarity_basePoint_pos (hr : 0 < r) :
    0 < lorentzSimilarity e e' r A a (lorentzBasePoint m) (.inr ()) := by
  have h1 : lorentzBasePoint m = lorentzVector 0 1 := by
    ext (i | ⟨⟩) <;> simp [lorentzBasePoint, lorentzVector]
  rw [h1, lorentzSimilarity_apply]
  simp only [lorentzSpatialPart_lorentzVector, lorentzVector_time, inner_zero_right, map_zero,
    inner_zero_left]
  positivity

/-- **Similarities in stereographic coordinates come from the Lorentz group.** For points `e` and
`e'` of the sphere, `r > 0`, a linear isometry `A` and a vector `a` there is an element `B` of
`O(m, 1)⁺` with `B • σ(w) = σ'(r A w + a)` for all `w`, where `σ` and `σ'` are the inverse
stereographic projections from `e` and `e'`. -/
theorem exists_orthochronous_smul_stereoInvFun (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (hr : 0 < r) :
    ∃ B : orthochronousGroup m, ∀ w : (ℝ ∙ e)ᗮ,
      B • stereoInvFun he w = stereoInvFun he' (r • A w + a) := by
  let L := lorentzSimilarity e e' r A a
  let M := LinearMap.toMatrix' L
  have hM : ∀ v, M *ᵥ v = L v := fun v => LinearMap.toMatrix'_mulVec L v
  have hq : ∀ v, lorentzSq (M *ᵥ v) = lorentzSq v := fun v => by
    rw [hM]
    exact lorentzSq_lorentzSimilarity A a he he' hr.ne' v
  have hinj : Function.Injective M.mulVec := by
    refine (injective_iff_map_eq_zero M.mulVecLin).2 fun v hv => ?_
    have hv' : M *ᵥ v = 0 := hv
    have h1 : ∀ u, lorentzForm v u = 0 := fun u => by
      have h2 := hq (u + (1 : ℝ) • v)
      rw [mulVec_add, mulVec_smul, hv', smul_zero, add_zero, hq, lorentzSq_add_smul,
        ← hq v, hv'] at h2
      have h3 : lorentzSq (0 : Fin m ⊕ Unit → ℝ) = 0 := by simp [lorentzSq]
      have h4 : lorentzForm u v = lorentzForm v u := by
        rw [lorentzForm_eq_inner, lorentzForm_eq_inner, real_inner_comm, mul_comm (u _)]
      rw [h3] at h2
      linarith
    have h5 := h1 (lorentzVector (lorentzSpatialPart m v) (-v (.inr ())))
    rw [lorentzForm_eq_inner, lorentzSpatialPart_lorentzVector, lorentzVector_time,
      real_inner_self_eq_norm_sq] at h5
    have h8 := sq_nonneg ‖lorentzSpatialPart m v‖
    have h9 := sq_nonneg (v (.inr ()))
    have h6 : ‖lorentzSpatialPart m v‖ = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 (by linarith)
    have h7 : v (.inr ()) = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 (by linarith)
    rw [← lorentzVector_eta v, norm_eq_zero.1 h6, h7]
    ext (i | ⟨⟩) <;> rfl
  let U : GL (Fin m ⊕ Unit) ℝ := (mulVec_injective_iff_isUnit.1 hinj).unit
  have hUm : U ∈ orthochronousGroup m := by
    refine ⟨fun v => hq v, ?_⟩
    refine (lorentzSimilarity_basePoint_pos A a hr).trans_eq ?_
    exact (congrFun (hM (lorentzBasePoint m)) (.inr ())).symm.trans
      (mulVec_lorentzBasePoint M (.inr ()))
  refine ⟨⟨U, hUm⟩, fun w => ?_⟩
  rw [orthochronousSphere_smul_def, lorentzSphere_smul_eq_iff]
  exact ⟨_, (hM _).trans (lorentzSimilarity_stereoInvFun A a he he' hr.ne' w)⟩

end TopComb

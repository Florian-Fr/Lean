module

public import TopComb.KTheory.Clutching.TwistedPull

@[expose] public section

/-!
# Riesz projections of single pencils

Atiyah–Bott, *On the periodicity theorem for complex vector bundles* (1964), §2; Atiyah,
*K-Theory*, §2.2. For square matrices `a`, `b` such that `z a + b` is invertible on the unit
circle, `rieszPt a b = (2πi)⁻¹ ∮_{|z| = 1} (z a + b)⁻¹ a dz`. We record the elementary rules for
computing it.

* `TopComb.KTheory.rieszProj_map`: Riesz projections are preserved by continuous unital algebra
  homomorphisms;
* `TopComb.KTheory.rieszPt_mul_left`: multiplying the pencil on the left by an invertible matrix
  does not change the Riesz projection;
* `TopComb.KTheory.rieszPt_fromBlocks`: the Riesz projection of a block diagonal pencil is block
  diagonal;
* `TopComb.KTheory.rieszPt_idem`: the Riesz projection of `z e + (1 - e)` is `e` for an
  idempotent `e`; `TopComb.KTheory.rieszPt_zero_left`: that of a constant invertible pencil is
  zero;
* `TopComb.KTheory.rieszPt_mul_self`: Riesz projections are idempotent.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Complex Metric Set
open scoped Real

attribute [local instance] completeSpace_euclideanEnd

section Banach

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormedRing B]
  [NormedAlgebra ℂ B] [CompleteSpace B]

/-- Riesz projections are preserved by continuous unital algebra homomorphisms. -/
theorem rieszProj_map (φ : A →ₐ[ℂ] B) (hφ : Continuous φ) {a b : A}
    (hP : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (z • a + b)) :
    φ (rieszProj a b 1) = rieszProj (φ a) (φ b) 1 := by
  have hU : PencilUnitOn a b 1 1 := fun w h₁ h₂ => hP w (le_antisymm h₂ h₁)
  let L : A →L[ℂ] B := ⟨φ.toLinearMap, hφ⟩
  have hint := circleIntegrable_pencilInv_mul hU zero_le_one le_rfl le_rfl a
  unfold rieszProj
  rw [map_smul]
  congr 1
  rw [← show L (∮ z in C(0, 1), pencilInv a b z * a) = φ (∮ z in C(0, 1), pencilInv a b z * a)
    from rfl, ← circleIntegral_clm_comm L hint]
  refine circleIntegral.integral_congr zero_le_one fun z hz => ?_
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  change φ (Ring.inverse (z • a + b) * a) = Ring.inverse (z • φ a + φ b) * φ a
  rw [map_mul, (hP z hz1).map_ringInverse φ, map_add, map_smul]

omit [CompleteSpace A] in
/-- Multiplying a pencil on the left by a unit does not change its Riesz projection. -/
theorem rieszProj_mul_left {a b g : A} (hg : IsUnit g)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (z • a + b)) :
    rieszProj (g * a) (g * b) 1 = rieszProj a b 1 := by
  have := rieszProj_rotate hg (c := 1) (by simp) hP
  rwa [one_smul] at this

/-- The Riesz projection of `z e + (1 - e)` is `e`. -/
theorem rieszProj_idem {e : A} (he : e * e = e) : rieszProj e (1 - e) 1 = e := by
  have h1 : EqOn (fun z => pencilInv e (1 - e) z * e) (fun z => (z - 0)⁻¹ • e) (sphere 0 1) := by
    intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
    have hu : (z • e + (1 - e)) * (z⁻¹ • e + (1 - e)) = 1 := by
      simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_smul, he, mul_sub,
        sub_mul, mul_one, one_mul, sub_self, add_zero, inv_mul_cancel₀ hz0, one_smul]
      abel
    have hu' : (z⁻¹ • e + (1 - e)) * (z • e + (1 - e)) = 1 := by
      simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_smul, he, mul_sub,
        sub_mul, mul_one, one_mul, sub_self, add_zero, mul_inv_cancel₀ hz0, one_smul]
      abel
    have hinv : Ring.inverse (z • e + (1 - e)) = z⁻¹ • e + (1 - e) := by
      rw [show z • e + (1 - e) = ((⟨_, _, hu, hu'⟩ : Aˣ) : A) from rfl, Ring.inverse_unit]
      rfl
    change Ring.inverse (z • e + (1 - e)) * e = (z - 0)⁻¹ • e
    rw [hinv, add_mul, smul_mul_assoc, he, sub_mul, one_mul, he, sub_self, add_zero, sub_zero]
  unfold rieszProj
  rw [circleIntegral.integral_congr zero_le_one h1, circleIntegral.integral_smul_const,
    circleIntegral.integral_sub_inv_of_mem_ball (by simp), smul_smul,
    inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]

omit [CompleteSpace A] in
/-- The Riesz projection of a pencil with zero leading coefficient is zero. -/
theorem rieszProj_zero_left (b : A) : rieszProj 0 b 1 = 0 := by
  simp [rieszProj, circleIntegral]

end Banach

section Matrices

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The Riesz projection `(2πi)⁻¹ ∮_{|z| = 1} (z a + b)⁻¹ a dz` of a single pencil of matrices. -/
def rieszPt (a b : Matrix α α ℂ) : Matrix α α ℂ :=
  (matToEnd α).symm (rieszProj (matToEnd α a) (matToEnd α b) 1)

theorem rieszMat_eq_rieszPt {X : Type} [TopologicalSpace X] (a b : C(X, Matrix α α ℂ)) (x : X) :
    rieszMat a b x = rieszPt (a x) (b x) := rfl

theorem isUnit_matToEnd_pencil {a b : Matrix α α ℂ}
    (hP : ∀ z : ℂ, ‖z‖ = 1 → (z • a + b).det ≠ 0) (z : ℂ) (hz : ‖z‖ = 1) :
    IsUnit (z • matToEnd α a + matToEnd α b) := by
  rw [← matToEnd_pencil]
  exact isUnit_matToEnd (hP z hz)

/-- Riesz projections of pencils of matrices are preserved by unital algebra homomorphisms. -/
theorem rieszPt_map (φ : Matrix α α ℂ →ₐ[ℂ] Matrix β β ℂ) {a b : Matrix α α ℂ}
    (hP : ∀ z : ℂ, ‖z‖ = 1 → (z • a + b).det ≠ 0) :
    rieszPt (φ a) (φ b) = φ (rieszPt a b) := by
  let ψ : (EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α) →ₐ[ℂ]
      (EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ β) :=
    ((matToEnd β).toAlgEquiv.toAlgHom.comp φ).comp (matToEnd α).symm.toAlgEquiv.toAlgHom
  have hψ : Continuous ψ := LinearMap.continuous_of_finiteDimensional ψ.toLinearMap
  have e := rieszProj_map ψ hψ (isUnit_matToEnd_pencil hP)
  have h1 : ∀ m, ψ (matToEnd α m) = matToEnd β (φ m) := fun m => by
    change matToEnd β (φ ((matToEnd α).symm (matToEnd α m))) = _
    rw [StarAlgEquiv.symm_apply_apply]
  rw [h1, h1] at e
  rw [rieszPt, rieszPt, ← e]
  change (matToEnd β).symm (matToEnd β (φ ((matToEnd α).symm _))) = _
  rw [StarAlgEquiv.symm_apply_apply]

/-- Multiplying a pencil of matrices on the left by an invertible matrix does not change its
Riesz projection. -/
theorem rieszPt_mul_left {a b g : Matrix α α ℂ} (hg : g.det ≠ 0)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → (z • a + b).det ≠ 0) :
    rieszPt (g * a) (g * b) = rieszPt a b := by
  rw [rieszPt, rieszPt, map_mul, map_mul, rieszProj_mul_left (isUnit_matToEnd hg)
    (isUnit_matToEnd_pencil hP)]

/-- The Riesz projection of `z e + (1 - e)` is `e`. -/
theorem rieszPt_idem {e : Matrix α α ℂ} (he : e * e = e) : rieszPt e (1 - e) = e := by
  rw [rieszPt, map_sub, map_one, rieszProj_idem (by rw [← map_mul, he]),
    StarAlgEquiv.symm_apply_apply]

/-- The Riesz projection of a constant pencil is zero. -/
theorem rieszPt_zero_left (b : Matrix α α ℂ) : rieszPt 0 b = 0 := by
  rw [rieszPt, map_zero, rieszProj_zero_left, map_zero]

/-- Riesz projections are idempotent. -/
theorem rieszPt_mul_self {a b : Matrix α α ℂ} (hP : ∀ z : ℂ, ‖z‖ = 1 → (z • a + b).det ≠ 0) :
    rieszPt a b * rieszPt a b = rieszPt a b := by
  have hP' : ∀ (x : Unit) (z : Circle), ((z : ℂ) • (ContinuousMap.const Unit a) x +
      (ContinuousMap.const Unit b) x).det ≠ 0 := fun _ z => hP z (Circle.norm_coe z)
  obtain ⟨r₁, r₂, h₀, h₁, h₂, h⟩ := exists_pencil_annulus _ _ hP'
  exact rieszMat_mul_self _ _ h₀ h₁ h₂ h ()

/-- The block diagonal embedding `(x, y) ↦ diag(x, y)` as an algebra homomorphism. -/
def blockDiagHom (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    Matrix α α ℂ × Matrix β β ℂ →ₐ[ℂ] Matrix (α ⊕ β) (α ⊕ β) ℂ where
  toFun p := fromBlocks p.1 0 0 p.2
  map_one' := fromBlocks_one
  map_mul' p q := by
    change fromBlocks (p.1 * q.1) 0 0 (p.2 * q.2) = _
    rw [fromBlocks_multiply]; simp
  map_zero' := fromBlocks_zero
  map_add' p q := by
    change fromBlocks (p.1 + q.1) 0 0 (p.2 + q.2) = _
    rw [fromBlocks_add]; simp
  commutes' c := by
    change fromBlocks (algebraMap ℂ _ c) 0 0 (algebraMap ℂ _ c) = algebraMap ℂ _ c
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]

/-- The Riesz projection of a block diagonal pencil is block diagonal. -/
theorem rieszPt_fromBlocks {a b : Matrix α α ℂ} {a' b' : Matrix β β ℂ}
    (hP : ∀ z : ℂ, ‖z‖ = 1 → (z • a + b).det ≠ 0)
    (hP' : ∀ z : ℂ, ‖z‖ = 1 → (z • a' + b').det ≠ 0) :
    rieszPt (fromBlocks a 0 0 a') (fromBlocks b 0 0 b') =
      fromBlocks (rieszPt a b) 0 0 (rieszPt a' b') := by
  let E := EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α
  let F := EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ β
  -- the operator version of the block diagonal embedding
  let ψ : E × F →ₐ[ℂ] (EuclideanSpace ℂ (α ⊕ β) →L[ℂ] EuclideanSpace ℂ (α ⊕ β)) :=
    ((matToEnd (α ⊕ β)).toAlgEquiv.toAlgHom.comp (blockDiagHom α β)).comp
      ((matToEnd α).symm.toAlgEquiv.toAlgHom.prodMap (matToEnd β).symm.toAlgEquiv.toAlgHom)
  have hψ : Continuous ψ := LinearMap.continuous_of_finiteDimensional ψ.toLinearMap
  have hψa : ∀ (x : Matrix α α ℂ) (y : Matrix β β ℂ),
      ψ (matToEnd α x, matToEnd β y) = matToEnd (α ⊕ β) (fromBlocks x 0 0 y) := fun x y => by
    change matToEnd (α ⊕ β) (fromBlocks ((matToEnd α).symm (matToEnd α x)) 0 0
      ((matToEnd β).symm (matToEnd β y))) = _
    rw [StarAlgEquiv.symm_apply_apply, StarAlgEquiv.symm_apply_apply]
  have hU : ∀ z : ℂ, ‖z‖ = 1 →
      IsUnit (z • (matToEnd α a, matToEnd β a') + (matToEnd α b, matToEnd β b')) := by
    intro z hz
    rw [Prod.smul_mk, Prod.mk_add_mk, Prod.isUnit_iff]
    exact ⟨isUnit_matToEnd_pencil hP z hz, isUnit_matToEnd_pencil hP' z hz⟩
  have e := rieszProj_map (A := E × F) ψ hψ hU
  have e1 := rieszProj_map (A := E × F) (AlgHom.fst ℂ E F) continuous_fst hU
  have e2 := rieszProj_map (A := E × F) (AlgHom.snd ℂ E F) continuous_snd hU
  set R := rieszProj (matToEnd α a, matToEnd β a') (matToEnd α b, matToEnd β b') 1 with hR
  have hR' : R = (matToEnd α (rieszPt a b), matToEnd β (rieszPt a' b')) := by
    refine Prod.ext ?_ ?_
    · change AlgHom.fst ℂ E F R = _
      rw [e1]
      change _ = matToEnd α (rieszPt a b)
      rw [rieszPt, StarAlgEquiv.apply_symm_apply]; rfl
    · change AlgHom.snd ℂ E F R = _
      rw [e2]
      change _ = matToEnd β (rieszPt a' b')
      rw [rieszPt, StarAlgEquiv.apply_symm_apply]; rfl
  rw [hψa, hψa, hR', hψa] at e
  rw [rieszPt, ← e, StarAlgEquiv.symm_apply_apply]

end Matrices

end TopComb.KTheory

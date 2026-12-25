module

public import TopComb.StageTangent.CircleBundles
public import TopComb.TransformationGroups.OrthogonalAction
public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Matrix.Normal

/-!
# Weights of real representations of the circle

An orthogonal representation `ρ` of the circle on `ℝⁿ` is diagonal over the complex numbers: there
is an injective real linear map `S : ℝⁿ → ℂⁿ` with `S(ρ(g) v) = diag(g^{k_i}) S(v)` for integers
`k_1, …, k_n`. The image of `S` is the fixed space of a conjugate linear involution `J` of `ℂⁿ` that
commutes with the action.

* `TopComb.StageTangent.exists_diagonalization`.
-/

@[expose] public section

noncomputable section

open Set Function Module Matrix

open scoped ComplexConjugate

namespace TopComb.StageTangent

variable {n : ℕ}

/-- **Weights of a real representation of the circle.** -/
theorem exists_diagonalization (ρ : Circle →* Matrix.orthogonalGroup (Fin n) ℝ)
    (hρ : Continuous ρ) :
    ∃ (k : Fin n → ℤ) (S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n))
      (J : EuclideanSpace ℂ (Fin n) →ₗ⋆[ℂ] EuclideanSpace ℂ (Fin n)),
      Injective S ∧ (∀ g v, S (orthogonalOp ρ g v) = weightOp k g (S v)) ∧
        (∀ v, J (J v) = v) ∧ (∀ g v, J (weightOp k g v) = weightOp k g (J v)) ∧
          ∀ v, J (S v) = S v := by
  let A (g : Circle) := (ρ g : Matrix (Fin n) (Fin n) ℝ).map Complex.ofRealHom
  have hA (g : Circle) : A g ∈ unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    unfold A
    rw [← Matrix.conjTranspose_map _ (fun z => by simp), ← Matrix.map_mul,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp (ρ g).2,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have ha (g h : Circle) : A (g * h) = A g * A h := by
    unfold A
    rw [map_mul, Submonoid.coe_mul, Matrix.map_mul]
  have h1 : A 1 = 1 := by
    unfold A
    rw [map_one, Submonoid.coe_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have hnormal (g : Circle) : IsStarNormal (A g) :=
    ⟨(Matrix.mem_unitaryGroup_iff'.mp (hA g)).trans (Matrix.mem_unitaryGroup_iff.mp (hA g)).symm⟩
  obtain ⟨U, hU, d, hd⟩ := TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal A
    hnormal (fun g h _ => (ha g h).symm.trans ((congrArg A (mul_comm g h)).trans (ha h g)))
  have hU₁ : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU₂ : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have unit (g : Circle) (i : Fin n) : d g i ∈ unitary ℂ := by
    apply Pi.mem_unitary_iff.mp
    apply Matrix.diagonal_mem_unitary.mp
    rw [← hd]
    exact (unitary _).mul_mem ((unitary _).mul_mem (Unitary.star_mem hU) (hA g)) hU
  have hd1 : d 1 = fun _ => 1 := by
    apply Matrix.diagonal_injective
    rw [← hd, h1, mul_one, hU₂, Matrix.diagonal_one]
  have hdm (g h : Circle) : d (g * h) = fun i => d g i * d h i := by
    apply Matrix.diagonal_injective
    rw [← Matrix.diagonal_mul_diagonal, ← hd, ← hd, ← hd, ha,
      mul_assoc (star U * A g) U, ← mul_assoc U, ← mul_assoc U, hU₁, one_mul, mul_assoc, mul_assoc,
      mul_assoc]
  have hc : Continuous A := by
    refine continuous_matrix fun i j => ?_
    exact Complex.continuous_ofReal.comp <|
      (continuous_subtype_val.comp hρ).matrix_elem i j
  have hdc (i : Fin n) : Continuous fun g => d g i := by
    have he : (fun g => d g i) = fun g => (star U * A g * U) i i := by
      funext g
      rw [hd, diagonal_apply_eq]
    rw [he]
    exact ((continuous_const.mul hc).mul continuous_const).matrix_elem i i
  let χ (i : Fin n) : Circle →ₜ* Circle :=
    { toFun := fun g => ⟨d g i, mem_sphere_zero_iff_norm.mpr
        (CStarRing.norm_of_mem_unitary (unit g i))⟩
      map_one' := Subtype.ext (congrFun hd1 i)
      map_mul' := fun g h => Subtype.ext (congrFun (hdm g h) i)
      continuous_toFun := (hdc i).subtype_mk _ }
  choose k hk using fun i ↦ (χ i).existsUnique_circle_eq_zpow.exists
  have hk' (g : Circle) (i : Fin n) : d g i = ((g ^ k i : Circle) : ℂ) :=
    congrArg Circle.coeHom (hk i g)
  have hw (g : Circle) (w : EuclideanSpace ℂ (Fin n)) :
      weightOp k g w = WithLp.toLp 2 (Matrix.diagonal (d g) *ᵥ w.ofLp) := by
    ext i
    rw [weightOp_apply, ← hk']
    exact (Matrix.mulVec_diagonal _ _ _).symm
  have h₁ (g : Circle) : star U * A g = Matrix.diagonal (d g) * star U := by
    rw [← hd, mul_assoc, hU₁, mul_one]
  have h₂ (g : Circle) : U * Matrix.diagonal (d g) = A g * U := by
    rw [← hd, ← mul_assoc, ← mul_assoc, hU₁, one_mul]
  have h₃ (g : Circle) (x : Fin n → ℂ) : star (A g *ᵥ x) = A g *ᵥ star x := by
    ext i
    simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul']
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (· * _) (Complex.conj_ofReal _)
  have hr (g : Circle) (v : EuclideanSpace ℝ (Fin n)) :
      (fun j ↦ ((orthogonalOp ρ g v) j : ℂ)) = A g *ᵥ fun j ↦ (v j : ℂ) :=
    funext fun i ↦ RingHom.map_mulVec Complex.ofRealHom (ρ g : Matrix (Fin n) (Fin n) ℝ) v i
  refine ⟨k, LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (star U *ᵥ fun j ↦ (v j : ℂ))
      map_add' := fun v w ↦ ?_
      map_smul' := fun c v ↦ ?_ },
    { toFun := fun w ↦ WithLp.toLp 2 (star U *ᵥ star (U *ᵥ w.ofLp))
      map_add' := fun v w ↦ ?_
      map_smul' := fun c v ↦ ?_ }, fun v w h ↦ ?_, fun g v ↦ ?_, fun w ↦ ?_, fun g w ↦ ?_,
    fun v ↦ ?_⟩
  · refine Eq.trans ?_ (congrArg (WithLp.toLp 2) (Matrix.mulVec_add (star U) _ _))
    congr 2
    funext j
    exact Complex.ofReal_add _ _
  · refine Eq.trans ?_ (congrArg (WithLp.toLp 2) (Matrix.mulVec_smul (star U) c _))
    congr 2
    funext j
    exact (Complex.ofReal_mul _ _).trans (Complex.real_smul (x := c)).symm
  · refine Eq.trans ?_ (congrArg (WithLp.toLp 2) (Matrix.mulVec_add (star U) _ _))
    rw [← star_add, ← Matrix.mulVec_add]
    rfl
  · refine Eq.trans ?_ (congrArg (WithLp.toLp 2) (Matrix.mulVec_smul (star U) (star c) _))
    rw [← star_smul, ← Matrix.mulVec_smul]
    rfl
  · have h₄ := congrArg (fun x : EuclideanSpace ℂ (Fin n) ↦ U *ᵥ x.ofLp) h
    change U *ᵥ (star U *ᵥ _) = U *ᵥ (star U *ᵥ _) at h₄
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hU₁, Matrix.one_mulVec, Matrix.one_mulVec] at h₄
    exact PiLp.ext fun j ↦ Complex.ofReal_injective (congrFun h₄ j)
  · rw [hw]
    refine congrArg (WithLp.toLp 2) ?_
    change star U *ᵥ (fun j ↦ ((orthogonalOp ρ g v) j : ℂ)) = _ *ᵥ (star U *ᵥ _)
    rw [hr, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h₁]
  · refine congrArg (WithLp.toLp 2) ?_
    change star U *ᵥ star (U *ᵥ (star U *ᵥ star (U *ᵥ w.ofLp))) = w.ofLp
    rw [Matrix.mulVec_mulVec, hU₁, Matrix.one_mulVec, star_star, Matrix.mulVec_mulVec, hU₂,
      Matrix.one_mulVec]
  · rw [hw, hw]
    refine congrArg (WithLp.toLp 2) ?_
    change star U *ᵥ star (U *ᵥ (_ *ᵥ w.ofLp)) = _ *ᵥ (star U *ᵥ star (U *ᵥ w.ofLp))
    rw [Matrix.mulVec_mulVec, h₂, ← Matrix.mulVec_mulVec, h₃, Matrix.mulVec_mulVec, h₁,
      Matrix.mulVec_mulVec]
  · refine congrArg (WithLp.toLp 2) ?_
    change star U *ᵥ star (U *ᵥ (star U *ᵥ fun j ↦ (v j : ℂ))) = star U *ᵥ fun j ↦ (v j : ℂ)
    rw [Matrix.mulVec_mulVec, hU₁, Matrix.one_mulVec]
    congr 1
    exact funext fun j ↦ Complex.conj_ofReal _

end TopComb.StageTangent

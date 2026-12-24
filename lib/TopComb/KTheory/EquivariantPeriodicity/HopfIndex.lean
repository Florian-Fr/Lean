module

public import TopComb.KTheory.EquivariantPairs.TrivialActions
public import TopComb.KTheory.EquivariantPeriodicity.IndexOperations
public import TopComb.KTheory.EquivariantPeriodicity.OperatorKernels

/-!
# The Hopf bundle and its index sequence

The Hopf bundle over the 2-sphere is the image of the idempotent matrix
`½ (1 + x₀ σ₀ + x₁ σ₁ + x₂ σ₂)` with the Pauli matrices `σᵢ`
(`TopComb.BurnsideRing.hopfBundle`). In the parametrization of the sphere by unit vectors `s` of
`ℂ²` this is the projection onto the line spanned by the conjugate of `s`.

* `TopComb.BurnsideRing.isIndex_unit`: the product bundles with fibre `ℂⁿ⁺¹` form an index sequence
  of the unit bundle over `X × S²`.
* `TopComb.BurnsideRing.isIndex_hopf`: the product bundles with fibre `ℂⁿ⁺²` form an index sequence
  of the pullback of the Hopf bundle.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology MeasureTheory
open scoped Classical MonoidalCategory ComplexConjugate

namespace TopComb.BurnsideRing

open _root_.TopComb.SphereKernel ContinuousBundle
open KTheory (Sphere2)

universe u v w

/-! ### Trivial representations -/

section TrivialRepresentation

variable (G : Type u) [Group G]

/-- The space `ℂᵐ` with the trivial action. -/
def trivialRep (m : ℕ) : FDRep ℂ G := FDRep.of (V := Fin m → ℂ) 1

variable {G} in
theorem actionHom_trivialRep (m : ℕ) (g : G) : actionHom (trivialRep G m) g = 𝟙 _ := rfl

/-- The linear map `ℂᵐ → ℂᵏ` as a homomorphism of trivial representations. -/
def trivialRepHom {m k : ℕ} (T : (Fin m → ℂ) →L[ℂ] (Fin k → ℂ)) :
    trivialRep G m ⟶ trivialRep G k where
  hom := ofOp T
  comm _ := (Category.id_comp _).trans (Category.comp_id _).symm

end TrivialRepresentation

/-! ### The Hopf bundle -/

section Hopf

/-- The idempotent matrix `½ (1 + x · σ)` for a point `x` of the 2-sphere. -/
def hopfMatrix (y : Sphere2) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + (y.1 2 : ℂ)) / 2, ((y.1 0 : ℂ) - Complex.I * (y.1 1 : ℂ)) / 2;
    ((y.1 0 : ℂ) + Complex.I * (y.1 1 : ℂ)) / 2, (1 - (y.1 2 : ℂ)) / 2]

theorem sum_sq_sphere (y : Sphere2) : (y.1 0 : ℂ) ^ 2 + (y.1 1 : ℂ) ^ 2 + (y.1 2 : ℂ) ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq y.1
  rw [mem_sphere_zero_iff_norm.1 y.2, Fin.sum_univ_three] at h
  norm_num at h
  exact_mod_cast h.symm

theorem hopfMatrix_mul_self (y : Sphere2) : hopfMatrix y * hopfMatrix y = hopfMatrix y := by
  have h := sum_sq_sphere y
  have hI := Complex.I_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [hopfMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one, Fin.isValue]
  · linear_combination h / 4 - (y.1 1 : ℂ) ^ 2 * hI / 4
  · ring
  · ring
  · linear_combination h / 4 - (y.1 1 : ℂ) ^ 2 * hI / 4

theorem continuous_hopfMatrix : Continuous hopfMatrix := by
  have h (i : Fin 3) : Continuous fun y : Sphere2 ↦ (y.1 i : ℂ) :=
    Complex.continuous_ofReal.comp
      ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact (continuous_const.add (h 2)).div_const 2
  · exact ((h 0).sub (continuous_const.mul (h 1))).div_const 2
  · exact ((h 0).add (continuous_const.mul (h 1))).div_const 2
  · exact (continuous_const.sub (h 2)).div_const 2

/-- The unit vector `(s₀, s₁)` of a parameter. -/
def unitVec (s : Param) : Fin 2 → ℂ := ![coordZero s, coordOne s]

theorem continuous_unitVec : Continuous unitVec :=
  continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_coordZero
    · exact continuous_coordOne

/-- The matrix of the Hopf bundle at the point given by a unit vector `s` has the entries
`conj sₐ s_b`. -/
theorem hopfMatrix_toSphere (s : Param) (i j : Fin 2) :
    hopfMatrix (toSphere s) i j = conj (unitVec s i) * unitVec s j := by
  have h1 : conj (coordZero s) * coordZero s + conj (coordOne s) * coordOne s = 1 := by
    have := pairing_self s
    rw [pairing] at this
    linear_combination this
  have h2 : ((toSphere s).1 2 : ℂ) =
      conj (coordZero s) * coordZero s - conj (coordOne s) * coordOne s := by
    change ((Complex.normSq (coordZero s) - Complex.normSq (coordOne s) : ℝ) : ℂ) = _
    rw [Complex.ofReal_sub, Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  have h3 : ((toSphere s).1 0 : ℂ) + Complex.I * ((toSphere s).1 1 : ℂ) =
      2 * (coordZero s * conj (coordOne s)) := by
    change ((2 * (coordZero s * conj (coordOne s)).re : ℝ) : ℂ) +
      Complex.I * ((2 * (coordZero s * conj (coordOne s)).im : ℝ) : ℂ) = _
    conv_rhs => rw [← Complex.re_add_im (coordZero s * conj (coordOne s))]
    push_cast
    ring
  have h4 : ((toSphere s).1 0 : ℂ) - Complex.I * ((toSphere s).1 1 : ℂ) =
      2 * (conj (coordZero s) * coordOne s) := by
    have h5 := congrArg conj h3
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj,
      Complex.conj_ofNat] at h5
    linear_combination h5
  fin_cases i <;> fin_cases j
  · change (1 + ((toSphere s).1 2 : ℂ)) / 2 = conj (coordZero s) * coordZero s
    rw [h2]
    linear_combination -h1 / 2
  · change (((toSphere s).1 0 : ℂ) - Complex.I * ((toSphere s).1 1 : ℂ)) / 2 =
      conj (coordZero s) * coordOne s
    rw [h4]
    ring
  · change (((toSphere s).1 0 : ℂ) + Complex.I * ((toSphere s).1 1 : ℂ)) / 2 =
      conj (coordOne s) * coordZero s
    rw [h3]
    ring
  · change (1 - ((toSphere s).1 2 : ℂ)) / 2 = conj (coordOne s) * coordOne s
    rw [h2]
    linear_combination -h1 / 2

/-- The operator of the matrix `hopfMatrix y`. -/
def hopfOp (y : Sphere2) : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (hopfMatrix y))

theorem hopfOp_comp_self (y : Sphere2) : hopfOp y ∘L hopfOp y = hopfOp y := by
  ext1 v
  change Matrix.toLin' (hopfMatrix y) (Matrix.toLin' (hopfMatrix y) v) =
    Matrix.toLin' (hopfMatrix y) v
  rw [← Matrix.toLin'_mul_apply, hopfMatrix_mul_self]

theorem continuous_hopfOp : Continuous hopfOp := by
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) :=
    { toFun M := LinearMap.toContinuousLinearMap (Matrix.toLin' M)
      map_add' M N := by rw [map_add, map_add]
      map_smul' c M := by rw [map_smul, map_smul, RingHom.id_apply] }
  exact L.continuous_of_finiteDimensional.comp continuous_hopfMatrix

/-- The linear form `v ↦ s₀ v₀ + s₁ v₁`. -/
def unitForm (s : Param) : (Fin 2 → ℂ) →L[ℂ] ℂ := ∑ i, unitVec s i • .proj i

theorem unitForm_apply (s : Param) (v : Fin 2 → ℂ) : unitForm s v = ∑ i, unitVec s i * v i := by
  rw [unitForm, _root_.sum_apply]
  rfl

theorem continuous_unitForm : Continuous unitForm :=
  continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp continuous_unitVec).smul
    continuous_const

/-- The vector `(conj s₀, conj s₁)`. -/
def conjVec (s : Param) : Fin 2 → ℂ := fun i ↦ conj (unitVec s i)

theorem continuous_conjVec : Continuous conjVec :=
  continuous_pi fun i ↦ Complex.continuous_conj.comp ((continuous_apply i).comp continuous_unitVec)

theorem unitForm_conjVec (s t : Param) : unitForm s (conjVec t) = pairing s t := by
  rw [unitForm_apply, Fin.sum_univ_two]
  rfl

/-- The multiplication with the vector `(conj s₀, conj s₁)`. -/
def conjLine (s : Param) : ℂ →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.toSpanSingleton ℂ (conjVec s)

theorem conjLine_apply (s : Param) (c : ℂ) : conjLine s c = c • conjVec s := rfl

theorem continuous_conjLine : Continuous conjLine :=
  (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := Fin 2 → ℂ)).continuous.comp
    continuous_conjVec

theorem hopfOp_toSphere (s : Param) : hopfOp (toSphere s) = conjLine s ∘L unitForm s := by
  ext1 v
  funext i
  change Matrix.toLin' (hopfMatrix (toSphere s)) v i = unitForm s v * conj (unitVec s i)
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, unitForm_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hopfMatrix_toSphere]
  ring

theorem unitForm_comp_conjLine (s t : Param) :
    unitForm s ∘L conjLine t = pairing s t • .id ℂ ℂ := by
  ext1
  change unitForm s ((1 : ℂ) • conjVec t) = pairing s t * 1
  rw [one_smul, mul_one, unitForm_conjVec]

theorem hopfOp_comp_hopfOp (s t : Param) : hopfOp (toSphere s) ∘L hopfOp (toSphere t) =
    pairing s t • (conjLine s ∘L unitForm t) := by
  rw [hopfOp_toSphere, hopfOp_toSphere]
  calc _ = conjLine s ∘L (unitForm s ∘L conjLine t) ∘L unitForm t := rfl
    _ = _ := by
      rw [unitForm_comp_conjLine]
      ext1 v
      exact map_smul (conjLine s) _ _

/-- A bundle over the 2-sphere with a presentation as the image of the idempotent
`½ (1 + x · σ)` on the product bundle with fibre `ℂ²`. -/
structure HopfPresentation where
  /-- The bundle. -/
  bundle : ContinuousBundle Unit (TrivialGSpace Unit Sphere2)
  /-- The inclusion into the product bundle. -/
  incl : Sphere2 → (bundle.ambient.V ⟶ FGModuleCat.of ℂ (Fin 2 → ℂ))
  /-- The projection of the product bundle. -/
  proj : Sphere2 → (FGModuleCat.of ℂ (Fin 2 → ℂ) ⟶ bundle.ambient.V)
  continuous_incl : MatrixContinuous incl
  continuous_proj : MatrixContinuous proj
  idem_incl : ∀ y : Sphere2, idemFun bundle y ≫ incl y = incl y
  proj_idem : ∀ y : Sphere2, proj y ≫ idemFun bundle y = proj y
  incl_proj : ∀ y : Sphere2, incl y ≫ proj y = idemFun bundle y
  proj_incl : ∀ y : Sphere2, proj y ≫ incl y = ofOp (hopfOp y)

instance : Nonempty HopfPresentation := by
  let T : ContinuousBundle Unit (TrivialGSpace Unit Sphere2) := (trivial _ _).obj (trivialRep _ 2)
  have hT (y) : idemFun T y = 𝟙 _ := by
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.id_comp]
    rfl
  let e : T ⟶ T := homOfAmbientFun (E := T) (F := T) (fun y ↦ ofOp (hopfOp y))
    (fun _ _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm)
    (matrixContinuous_ofOp (Y := TrivialGSpace Unit Sphere2) continuous_hopfOp)
  have he (y) : ambientFun e y = ofOp (hopfOp y) :=
    ambientFun_homOfAmbientFun _ _ _ (fun x ↦ by rw [hT]; exact Category.id_comp _)
      (fun x ↦ by rw [hT]; exact Category.comp_id _) y
  have hee : e ≫ e = e := ambientFun_injective fun y ↦ by
    rw [ambientFun_comp_apply, he]
    exact congrArg ofOp (hopfOp_comp_self y)
  obtain ⟨F, ι, π, h1, h2⟩ := IsIdempotentComplete.idempotents_split T e hee
  exact ⟨F, ambientFun ι, ambientFun π, matrixContinuous_ambientFun ι,
    matrixContinuous_ambientFun π, idemFun_comp_ambientFun ι, ambientFun_comp_idemFun π,
    fun y ↦ (ambientFun_comp_apply ι π y).symm.trans (congrArg (ambientFun · y) h1),
    fun y ↦ (ambientFun_comp_apply π ι y).symm.trans
      ((congrArg (ambientFun · y) h2).trans (he y))⟩

/-- The presentation of the Hopf bundle. -/
def hopfPresentation : HopfPresentation := Classical.arbitrary _

/-- The **Hopf bundle** over the 2-sphere, the image of the idempotent `½ (1 + x · σ)`. -/
def hopfBundle : ContinuousBundle Unit (TrivialGSpace Unit Sphere2) := hopfPresentation.bundle

/-- The inclusion of the Hopf bundle into the product bundle with fibre `ℂ²`. -/
def hopfIncl (y : Sphere2) : hopfBundle.ambient.V ⟶ FGModuleCat.of ℂ (Fin 2 → ℂ) :=
  hopfPresentation.incl y

/-- The projection of the product bundle with fibre `ℂ²` onto the Hopf bundle. -/
def hopfProj (y : Sphere2) : FGModuleCat.of ℂ (Fin 2 → ℂ) ⟶ hopfBundle.ambient.V :=
  hopfPresentation.proj y

theorem hopfIncl_comp_hopfOp (y : Sphere2) : hopfIncl y ≫ ofOp (hopfOp y) = hopfIncl y :=
  (congrArg (hopfIncl y ≫ ·) (hopfPresentation.proj_incl y).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hopfIncl y)
      (hopfPresentation.incl_proj y)).trans (hopfPresentation.idem_incl y)))

theorem hopfOp_comp_hopfProj (y : Sphere2) : ofOp (hopfOp y) ≫ hopfProj y = hopfProj y :=
  (congrArg (· ≫ hopfProj y) (hopfPresentation.proj_incl y).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (hopfProj y ≫ ·)
      (hopfPresentation.incl_proj y)).trans (hopfPresentation.proj_idem y)))

theorem hopf_integrand (m : ℕ) (s : Param) :
    (ofOp (conjLine s ∘L evalAt ℂ m s) ≫ hopfProj (toSphere s)) ≫
      hopfIncl (toSphere s) ≫ ofOp (coeffAt ℂ m s ∘L unitForm s) =
        ofOp (coeffAt ℂ m s ∘L evalAt ℂ m s) := by
  have h : hopfProj (toSphere s) ≫ hopfIncl (toSphere s) = ofOp (hopfOp (toSphere s)) :=
    hopfPresentation.proj_incl _
  rw [Category.assoc, ← Category.assoc (hopfProj _), h, ofOp_comp, ofOp_comp, hopfOp_toSphere]
  congr 1
  calc _ = coeffAt ℂ m s ∘L (unitForm s ∘L conjLine s) ∘L (unitForm s ∘L conjLine s) ∘L
        evalAt ℂ m s := rfl
    _ = _ := by
      rw [unitForm_comp_conjLine, pairing_self, one_smul]
      rfl

theorem hopf_integral (m : ℕ) :
    fibreIntegral (fun s ↦ (ofOp (conjLine s ∘L evalAt ℂ m s) ≫ hopfProj (toSphere s)) ≫
      hopfIncl (toSphere s) ≫ ofOp (coeffAt ℂ m s ∘L unitForm s)) =
        𝟙 (FGModuleCat.of ℂ (Fin (m + 1) → ℂ)) := by
  simp only [hopf_integrand]
  rw [fibreIntegral_linear (continuous_coeffAt_comp_evalAt (U := ℂ) m) ofOp,
    integral_coeffAt_comp_evalAt]
  rfl

theorem hopf_kernel (m : ℕ) (s t : Param) :
    (hopfIncl (toSphere t) ≫ ofOp (coeffAt ℂ m t ∘L unitForm t)) ≫
      ofOp (conjLine s ∘L evalAt ℂ m s) ≫ hopfProj (toSphere s) = SphereKernel.kernel m s t •
        (hopfIncl (toSphere t) ≫ ofOp (conjLine s ∘L unitForm t) ≫ hopfProj (toSphere s)) := by
  rw [← Linear.comp_smul, ← Linear.smul_comp, ← map_smul, Category.assoc,
    ← Category.assoc (ofOp _), ofOp_comp]
  congr 3
  calc _ = conjLine s ∘L (evalAt ℂ m s ∘L coeffAt ℂ m t) ∘L unitForm t := rfl
    _ = _ := by
      rw [evalAt_comp_coeffAt]
      ext1 v
      exact map_smul (conjLine s) _ _

theorem hopf_diagonal {s t : Param} (h : toSphere s = toSphere t) : pairing s t •
    (hopfIncl (toSphere t) ≫ ofOp (conjLine s ∘L unitForm t) ≫ hopfProj (toSphere s)) =
      idemFun hopfBundle (toSphere s) := by
  rw [← Linear.comp_smul, ← Linear.smul_comp, ← map_smul, ← hopfOp_comp_hopfOp, h,
    hopfOp_comp_self, hopfOp_comp_hopfProj]
  exact hopfPresentation.incl_proj _

end Hopf

/-! ### Index sequences of the unit bundle and of the Hopf bundle -/

section Index

variable (G : Type u) [Group G] (X : Type v) [TopologicalSpace X] [MulAction G X]

/-- The projection `X × S² → S²`, along the homomorphism from `G` to the trivial group. -/
def sphereSnd : SphereProd G X →ₑ[(1 : G →* Unit)] TrivialGSpace Unit Sphere2 where
  toFun p := p.2
  map_smul' _ _ := rfl

omit [MulAction G X] in
theorem continuous_sphereSnd [MulAction G X] : Continuous (sphereSnd G X) := continuous_snd

/-- The pullback of the Hopf bundle to `X × S²`. -/
def hopfPull : ContinuousBundle G (SphereProd G X) :=
  (resPull (sphereSnd G X) (continuous_sphereSnd G X)).obj hopfBundle

variable {G X}

theorem idemFun_trivial (V : FDRep ℂ G) (x : X) : idemFun ((trivial G X).obj V) x = 𝟙 V.V := by
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.id_comp]
  rfl

theorem idemFun_hopfPull (x : X) (s : Param) :
    idemFun (hopfPull G X) (spherePt G x s) = idemFun hopfBundle (toSphere s) := rfl

theorem actionHom_hopfPull (g : G) : actionHom (hopfPull G X).ambient g = 𝟙 _ :=
  actionHom_one hopfBundle.ambient

theorem comp_trivialAction {A B : FDRep ℂ G} {g : G} (hA : actionHom A g = 𝟙 _)
    (hB : actionHom B g = 𝟙 _) (f : A.V ⟶ B.V) : actionHom A g ≫ f = f ≫ actionHom B g := by
  rw [hA, hB, Category.id_comp, Category.comp_id]

/-- The index presentation of the unit bundle by the homogeneous polynomials of degree `n`. -/
def unitDatum (n : ℕ) : IndexDatum (𝟙_ (ContinuousBundle G (SphereProd G X)))
    ((trivial G X).obj (trivialRep G (n + 1))) where
  incl _ s := ofOp (evalAt ℂ n s)
  retr _ s := ofOp (coeffAt ℂ n s)
  continuous_incl := (matrixContinuous_ofOp (continuous_evalAt n)).pull continuous_snd
  continuous_retr := (matrixContinuous_ofOp (continuous_coeffAt n)).pull continuous_snd
  smul_incl g _ _ := comp_trivialAction (A := trivialRep G (n + 1)) (B := 𝟙_ (FDRep ℂ G)) rfl rfl _
  smul_retr g _ _ := comp_trivialAction (A := 𝟙_ (FDRep ℂ G)) (B := trivialRep G (n + 1)) rfl rfl _
  idem_incl _ _ := (congrArg (· ≫ _) (idemFun_trivial _ _)).trans (Category.id_comp _)
  incl_idem _ _ := (congrArg (_ ≫ ·) (idemFun_trivial (𝟙_ _) _)).trans (Category.comp_id _)
  idem_retr _ _ := (congrArg (· ≫ _) (idemFun_trivial (𝟙_ _) _)).trans (Category.id_comp _)
  retr_idem _ _ := (congrArg (_ ≫ ·) (idemFun_trivial _ _)).trans (Category.comp_id _)
  integral_eq x := by
    refine (fibreIntegral_linear (continuous_coeffAt_comp_evalAt (U := ℂ) n) ofOp).trans ?_
    rw [integral_coeffAt_comp_evalAt, idemFun_trivial]
    rfl

/-- The bundles with fibre `ℂⁿ⁺¹` form an index sequence of the unit bundle. -/
theorem isIndex_unit : IsIndex (𝟙_ (ContinuousBundle G (SphereProd G X)))
    fun n ↦ (trivial G X).obj (trivialRep G (n + 1)) := by
  refine ⟨unitDatum, continuous_indexDefect _, fun l ε hε ↦ .of_forall fun n x s ↦ ?_⟩
  have h (t : Param) : indexDefect (unitDatum (G := G) (X := X)) n x s t = 0 := by
    have h1 : (unitDatum (G := G) (X := X) n).kernelFun x s t =
        kernel n s t • ofOp (.id ℂ ℂ) :=
      (congrArg ofOp (evalAt_comp_coeffAt (U := ℂ) n s t)).trans (map_smul ofOp _ _)
    have h2 : IndexMaps.modelFun (𝟙_ (ContinuousBundle G (SphereProd G X))) x s t =
        ofOp (.id ℂ ℂ) :=
      (congrArg₂ (· ≫ ·) (idemFun_trivial (𝟙_ _) _) (idemFun_trivial (𝟙_ _) _)).trans
        (Category.id_comp _)
    rw [indexDefect]
    exact (congrArg₂ (fun a b ↦ a - kernel n s t • b) h1 h2).trans (sub_self _)
  simp only [h, map_zero, norm_zero, integral_zero]
  exact hε.le

/-- The index presentation of the Hopf bundle by the homogeneous polynomials of degree `n + 1`. -/
def hopfDatum (n : ℕ) : IndexDatum (hopfPull G X)
    ((trivial G X).obj (trivialRep G (n + 1 + 1))) where
  incl _ s := ofOp (conjLine s ∘L evalAt ℂ (n + 1) s) ≫ hopfProj (toSphere s)
  retr _ s := hopfIncl (toSphere s) ≫ ofOp (coeffAt ℂ (n + 1) s ∘L unitForm s)
  continuous_incl := MatrixContinuous.comp ((matrixContinuous_ofOp (continuous_conjLine.clm_comp
      (continuous_evalAt (n + 1)))).pull continuous_snd)
    (hopfPresentation.continuous_proj.pull (continuous_toSphere.comp continuous_snd))
  continuous_retr := MatrixContinuous.comp
    (hopfPresentation.continuous_incl.pull (continuous_toSphere.comp continuous_snd))
    ((matrixContinuous_ofOp ((continuous_coeffAt (n + 1)).clm_comp continuous_unitForm)).pull
      continuous_snd)
  smul_incl g _ _ := comp_trivialAction (A := trivialRep G (n + 1 + 1))
    (B := (hopfPull G X).ambient) rfl (actionHom_hopfPull g) _
  smul_retr g _ _ := comp_trivialAction (A := (hopfPull G X).ambient)
    (B := trivialRep G (n + 1 + 1)) (actionHom_hopfPull g) rfl _
  idem_incl _ _ := (congrArg (· ≫ _) (idemFun_trivial _ _)).trans (Category.id_comp _)
  incl_idem _ s := (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (hopfPresentation.proj_idem (toSphere s)))
  idem_retr _ s := (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (hopfPresentation.idem_incl (toSphere s)))
  retr_idem _ _ := (congrArg (_ ≫ ·) (idemFun_trivial _ _)).trans (Category.comp_id _)
  integral_eq x := (hopf_integral (n + 1)).trans (idemFun_trivial (trivialRep G (n + 1 + 1)) x).symm

omit [TopologicalSpace X] in
theorem kernelNull_pairing_pow :
    KernelNull fun (n : ℕ) (_ : X) s t ↦ pairing s t ^ (n + 1) := by
  refine ⟨fun n x s l ↦ ?_, fun l ε hε ↦ ?_⟩
  · exact l.continuous_of_finiteDimensional.comp
      ((continuous_pairing.comp (Continuous.prodMk_right s)).pow (n + 1))
  have h : Filter.Tendsto (fun n : ℕ ↦ 2 * ‖l 1‖ / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.const_div_atTop (Filter.tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop) _
  filter_upwards [h.eventually_le_const hε] with n hn x s
  have h1 (t : Param) : ‖l (pairing s t ^ (n + 1))‖ = ‖pairing s t‖ ^ (n + 1) * ‖l 1‖ := by
    rw [← norm_pow, ← norm_mul]
    congr 1
    conv_lhs => rw [← mul_one (pairing s t ^ (n + 1)), ← smul_eq_mul, map_smul, smul_eq_mul]
  simp only [h1]
  rw [integral_mul_const]
  refine le_trans ?_ hn
  have h2 := integral_norm_pairing_pow_le (n + 1) s
  push_cast at h2
  rw [le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (l 1), mul_le_mul_of_nonneg_right h2 (norm_nonneg (l 1))]

/-- The bundles with fibre `ℂⁿ⁺²` form an index sequence of the pullback of the Hopf bundle. -/
theorem isIndex_hopf [CompactSpace X] : IsIndex (hopfPull G X)
    fun n ↦ (trivial G X).obj (trivialRep G (n + 1 + 1)) := by
  refine ⟨hopfDatum, ?_⟩
  -- the kernels `e(t) (s̄ tᵀ) e(s)`
  let B (_ : X) (s t : Param) : (hopfPull G X).ambient.V ⟶ (hopfPull G X).ambient.V :=
    hopfIncl (toSphere t) ≫ ofOp (conjLine s ∘L unitForm t) ≫ hopfProj (toSphere s)
  have hB : MatrixContinuous fun p : X × Param × Param ↦ B p.1 p.2.1 p.2.2 :=
    (hopfPresentation.continuous_incl.pull (continuous_toSphere.comp
      (continuous_snd.comp continuous_snd))).comp
      ((matrixContinuous_ofOp ((continuous_conjLine.comp (continuous_fst.comp
        continuous_snd)).clm_comp (continuous_unitForm.comp (continuous_snd.comp
          continuous_snd)))).comp
        (hopfPresentation.continuous_proj.pull (continuous_toSphere.comp (continuous_fst.comp
          continuous_snd))))
  have h1 := (kernelNull_pairing_pow (X := X)).family
    (fun x s t ↦ LinearMap.toSpanSingleton ℂ _ (B x s t)) fun c ↦ hB.linear (c • LinearMap.id)
  have hA : MatrixContinuous fun p : X × Param × Param ↦
      pairing p.2.1 p.2.2 • B p.1 p.2.1 p.2.2 := fun l ↦ by
    simp only [map_smul]
    exact (continuous_pairing.comp continuous_snd).smul (hB l)
  have h2 := kernelNull_model (E := hopfPull G X) (A := fun x s t ↦ pairing s t • B x s t) hA
    fun x s t hst ↦ hopf_diagonal (congrArg Prod.snd hst)
  refine (h1.add h2).congr fun n x s t ↦ ?_
  have h3 : ((hopfDatum (G := G) (X := X) n).kernelFun x s t) =
      SphereKernel.kernel (n + 1) s t • B x s t := hopf_kernel (n + 1) s t
  rw [indexDefect, h3, LinearMap.toSpanSingleton_apply, smul_sub, smul_smul, ← add_sub_assoc,
    ← add_smul]
  congr 2
  rw [SphereKernel.kernel, SphereKernel.kernel]
  push_cast
  ring

end Index

end TopComb.BurnsideRing

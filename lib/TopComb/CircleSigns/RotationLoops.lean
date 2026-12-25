module

public import TopComb.Homotopy.GLPos
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Rotation
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Covering
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-!
# Loops of rotations that are null-homotopic

Let `F` be a finite-dimensional real vector space. The linear maps
`v ↦ (e^{2πi n₁ t} v₁, …, e^{2πi n_q t} v_q)` of `ℂ^q`, extended by the identity of `F`, form a loop
in the general linear group of the real vector space `ℂ^q ⊕ F`.

* `TopComb.CircleSigns.even_sum_of_rotation_homotopy`: if this loop is null-homotopic, then
  `n₁ + … + n_q` is even.

The proof lifts the loop to the double covering `Spin(n) → SO(n)`. The lift is a product of paths in
the circle subgroups of the coordinate planes and ends at `(-1)^{n₁ + … + n_q}`.
-/

noncomputable section

open Module Matrix unitInterval TauCeti
open _root_.CliffordAlgebra

namespace TopComb.CircleSigns

/-! ### Gram–Schmidt on orthogonal matrices -/

/-- The Gram–Schmidt process does not change an orthogonal matrix. -/
theorem gsQ_of_mem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ * A = 1) :
    GLPos.gsQ A = A := by
  have h1 (i j : Fin n) : inner ℝ (GLPos.colVec A i) (GLPos.colVec A j) =
      if i = j then 1 else 0 := by
    rw [GLPos.inner_eq_sum, ← Matrix.one_apply, ← hA, Matrix.mul_apply]
    rfl
  ext i j
  have h2 : ‖GLPos.colVec A j‖ = 1 := by
    have h3 := h1 j j
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  have h4 := InnerProductSpace.gramSchmidtNormed_eq_self_of_inner_eq_zero (𝕜 := ℝ)
    (f := GLPos.colVec A) (i := j) (fun k hk ↦ by rw [h1, ite_eq_right hk.ne]) h2
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h4

/-! ### Coordinates of `ℂ^q ⊕ F` -/

section Coordinates

variable {q : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The multiplication by complex numbers `z j` on the summand `ℂ^q` of `ℂ^q ⊕ F`. -/
def planeMul (z : Fin q → ℂ) : ((Fin q → ℂ) × F) →ₗ[ℝ] ((Fin q → ℂ) × F) where
  toFun v := (fun j ↦ z j * v.1 j, v.2)
  map_add' v w := by ext <;> simp [mul_add]
  map_smul' c v := by ext <;> simp [mul_left_comm]

theorem planeMul_apply (z : Fin q → ℂ) (v : (Fin q → ℂ) × F) :
    planeMul z v = (fun j ↦ z j * v.1 j, v.2) := rfl

theorem planeMul_mul (z w : Fin q → ℂ) :
    (planeMul z ∘ₗ planeMul w : _ →ₗ[ℝ] ((Fin q → ℂ) × F)) = planeMul (z * w) := by
  refine LinearMap.ext fun v ↦ ?_
  simp [planeMul_apply, mul_assoc]

theorem planeMul_one : (planeMul 1 : _ →ₗ[ℝ] ((Fin q → ℂ) × F)) = .id := by
  refine LinearMap.ext fun v ↦ ?_
  simp [planeMul_apply]

/-- The numbering of the coordinates of `ℂ^q ⊕ ℝ^f`. -/
def coordIndex (q f : ℕ) : (Fin q × Fin 2) ⊕ Fin f ≃ Fin (q * 2 + f) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

variable {f : ℕ} (b : Basis (Fin f) ℝ F)

/-- The real coordinates of `ℂ^q ⊕ F`: real parts, imaginary parts and the coordinates in a basis
of `F`. -/
def realCoord (q : ℕ) : ((Fin q → ℂ) × F) ≃ₗ[ℝ] (Fin (q * 2 + f) → ℝ) :=
  (LinearEquiv.prodCongr
    ((LinearEquiv.piCongrRight fun _ ↦ Complex.basisOneI.equivFun).trans
      (LinearEquiv.curry ℝ ℝ (Fin q) (Fin 2)).symm) b.equivFun).trans
    ((LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.trans
      (LinearEquiv.funCongrLeft ℝ ℝ (coordIndex q f).symm))

theorem realCoord_re (v : (Fin q → ℂ) × F) (j : Fin q) :
    realCoord b q v (coordIndex q f (.inl (j, 0))) = (v.1 j).re := by
  simp [realCoord, LinearEquiv.funCongrLeft_apply]

theorem realCoord_im (v : (Fin q → ℂ) × F) (j : Fin q) :
    realCoord b q v (coordIndex q f (.inl (j, 1))) = (v.1 j).im := by
  simp [realCoord, LinearEquiv.funCongrLeft_apply]

theorem realCoord_inr (v : (Fin q → ℂ) × F) (j : Fin f) :
    realCoord b q v (coordIndex q f (.inr j)) = b.repr v.2 j := by
  simp [realCoord, LinearEquiv.funCongrLeft_apply]

/-- Two vectors of `ℝ^n` agree if their coordinates in the numbering of `ℂ^q ⊕ ℝ^f` do. -/
theorem ext_coord {x y : Fin (q * 2 + f) → ℝ}
    (h0 : ∀ j, x (coordIndex q f (.inl (j, 0))) = y (coordIndex q f (.inl (j, 0))))
    (h1 : ∀ j, x (coordIndex q f (.inl (j, 1))) = y (coordIndex q f (.inl (j, 1))))
    (h2 : ∀ j, x (coordIndex q f (.inr j)) = y (coordIndex q f (.inr j))) : x = y := by
  funext i
  obtain ⟨k, rfl⟩ := (coordIndex q f).surjective i
  rcases k with ⟨j, k⟩ | j
  · fin_cases k
    · exact h0 j
    · exact h1 j
  · exact h2 j

/-- Unit complex numbers act by isometries. -/
theorem sum_sq_planeMul {z : Fin q → ℂ} (hz : ∀ j, ‖z j‖ = 1) (v : (Fin q → ℂ) × F) :
    ∑ i, realCoord b q (planeMul z v) i ^ 2 = ∑ i, realCoord b q v i ^ 2 := by
  rw [← (coordIndex q f).sum_comp, ← (coordIndex q f).sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, realCoord_re, realCoord_im, realCoord_inr]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : (z j).re ^ 2 + (z j).im ^ 2 = 1 := by
    rw [← Complex.normSq_add_mul_I, Complex.re_add_im, Complex.normSq_eq_norm_sq, hz, one_pow]
  simp only [planeMul_apply, Complex.mul_re, Complex.mul_im]
  linear_combination ((v.1 j).re ^ 2 + (v.1 j).im ^ 2) * h

/-- The matrix of a linear map of `ℂ^q ⊕ F` in the real coordinates. -/
def coordMatrix (q : ℕ) (L : ((Fin q → ℂ) × F) →ₗ[ℝ] ((Fin q → ℂ) × F)) :
    Matrix (Fin (q * 2 + f)) (Fin (q * 2 + f)) ℝ :=
  LinearMap.toMatrix' ((realCoord b q).toLinearMap ∘ₗ L ∘ₗ (realCoord b q).symm.toLinearMap)

theorem coordMatrix_mulVec (L : ((Fin q → ℂ) × F) →ₗ[ℝ] ((Fin q → ℂ) × F))
    (v : (Fin q → ℂ) × F) :
    coordMatrix b q L *ᵥ realCoord b q v = realCoord b q (L v) := by
  rw [← Matrix.toLin'_apply, coordMatrix, Matrix.toLin'_toMatrix']
  simp

theorem coordMatrix_id : coordMatrix b q (.id : _ →ₗ[ℝ] ((Fin q → ℂ) × F)) = 1 := by
  rw [coordMatrix, LinearMap.id_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
    LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]

theorem isUnit_coordMatrix {L : ((Fin q → ℂ) × F) →ₗ[ℝ] ((Fin q → ℂ) × F)}
    (hL : Function.Bijective L) : (coordMatrix b q L).det ≠ 0 := by
  rw [coordMatrix, LinearMap.det_toMatrix', LinearMap.det_conj]
  exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective L hL)).ne_zero

/-- The matrix of a unitary diagonal map is orthogonal. -/
theorem coordMatrix_planeMul_orthogonal {z : Fin q → ℂ} (hz : ∀ j, ‖z j‖ = 1) :
    (coordMatrix b q (planeMul z))ᵀ * coordMatrix b q (planeMul z) = 1 := by
  set A := coordMatrix b q (planeMul z)
  have h1 (x : Fin (q * 2 + f) → ℝ) : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ x := by
    obtain ⟨v, rfl⟩ := (realCoord b q).surjective x
    rw [coordMatrix_mulVec]
    simpa only [dotProduct, sq] using sum_sq_planeMul b hz v
  have h2 (x y : Fin (q * 2 + f) → ℝ) : (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
    have h3 := h1 (x + y)
    rw [Matrix.mulVec_add, add_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_add, dotProduct_add, h1, h1, dotProduct_comm (A *ᵥ y) (A *ᵥ x),
      dotProduct_comm y x] at h3
    linarith
  refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  refine dotProduct_eq _ _ fun y ↦ ?_
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec, h2]

end Coordinates

/-! ### The lift to the spin group -/

section Lift

variable {q f : ℕ}

local notation "Q" => realCliffordForm (q * 2 + f) 0

/-- The unit vectors of the plane `j`. -/
def planeVec (q f : ℕ) (j : Fin q) (k : Fin 2) : Fin (q * 2 + f + 0) → ℝ :=
  Pi.single (coordIndex q f (.inl (j, k))) 1

theorem form_planeVec (j : Fin q) (k : Fin 2) : Q (planeVec q f j k) = 1 :=
  realCliffordForm_zero_single_one _ _

/-- The positive form is the sum of the squares of the coordinates. -/
theorem form_eq_sum (x : Fin (q * 2 + f + 0) → ℝ) : Q x = ∑ i, x i * x i := by
  rw [realCliffordForm_zero_eq_weightedSumSquares_one, QuadraticMap.weightedSumSquares_apply]
  simp

/-- A unit coordinate vector is orthogonal to the vectors with vanishing coordinate. -/
theorem isOrtho_single {i : Fin (q * 2 + f + 0)} {x : Fin (q * 2 + f + 0) → ℝ} (h : x i = 0) :
    (Q).IsOrtho (Pi.single i 1) x := by
  rw [QuadraticMap.isOrtho_def, form_eq_sum, form_eq_sum, form_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases eq_or_ne k i with rfl | hk
  · simp [h]
  · simp [hk]

theorem coordIndex_ne (j : Fin q) :
    coordIndex q f (.inl (j, 0)) ≠ coordIndex q f (.inl (j, 1)) := fun h ↦ by
  simpa using (coordIndex q f).injective h

theorem planeVec_isOrtho (j : Fin q) :
    (Q).IsOrtho (planeVec q f j 0) (planeVec q f j 1) :=
  isOrtho_single (Pi.single_eq_of_ne (coordIndex_ne j) _)

/-- The circle subgroup of the spin group that belongs to the plane `j`. -/
def planeCircle (q f : ℕ) (j : Fin q) : Circle →* spinGroup (realCliffordForm (q * 2 + f) 0) :=
  spinCircle _ (planeVec q f j 0) (planeVec q f j 1) (planeVec_isOrtho j)
    (by rw [form_planeVec, form_planeVec, one_mul])

theorem continuous_planeCircle (j : Fin q) : Continuous (planeCircle q f j) := by
  refine continuous_induced_rng.2 ?_
  have h : (Subtype.val ∘ planeCircle q f j) = fun z : Circle ↦
      algebraMap ℝ (CliffordAlgebra Q) (z : ℂ).re +
        (z : ℂ).im • (ι Q (planeVec q f j 0) * ι Q (planeVec q f j 1)) :=
    funext fun z ↦ coe_spinCircle _ _ z
  rw [h]
  simp only [Algebra.algebraMap_eq_smul_one]
  have h1 : Continuous fun z : Circle ↦ (z : ℂ) := by fun_prop
  have h2 : Continuous fun z : Circle ↦ (z : ℂ).re := Complex.continuous_re.comp h1
  have h3 : Continuous fun z : Circle ↦ (z : ℂ).im := Complex.continuous_im.comp h1
  have h4 (x : CliffordAlgebra Q) : Continuous fun z : Circle ↦ (z : ℂ).re • x :=
    h2.smul continuous_const
  have h5 (x : CliffordAlgebra Q) : Continuous fun z : Circle ↦ (z : ℂ).im • x :=
    h3.smul continuous_const
  exact (h4 1).add (h5 _)

variable {F : Type*} [AddCommGroup F] [Module ℝ F] (b : Basis (Fin f) ℝ F)

/-- The circle element `z` acts as multiplication by `z⁻²` on the plane `j`. -/
theorem action_planeCircle (j : Fin q) (z : Circle) (v : (Fin q → ℂ) × F) :
    spinVectorAction Q (planeCircle q f j z) (realCoord b q v) =
      realCoord b q (planeMul (Function.update 1 j ((z⁻¹ ^ 2 : Circle) : ℂ)) v) := by
  let e0 := planeVec q f j 0
  let e1 := planeVec q f j 1
  let x : Fin (q * 2 + f + 0) → ℝ := realCoord b q v
  let r : Fin (q * 2 + f + 0) → ℝ := x - (v.1 j).re • e0 - (v.1 j).im • e1
  have hx : x = (v.1 j).re • e0 + (v.1 j).im • e1 + r := by
    simp only [r]; abel
  have hij := coordIndex_ne (f := f) j
  have h0 : (Q).IsOrtho e0 r := isOrtho_single (by
    have h1 : x (coordIndex q f (.inl (j, 0))) = _ := realCoord_re b v j
    simp only [r, Pi.sub_apply, Pi.smul_apply, h1, e0, e1, planeVec]
    simp [hij])
  have h1 : (Q).IsOrtho e1 r := isOrtho_single (by
    have h1 : x (coordIndex q f (.inl (j, 1))) = _ := realCoord_im b v j
    simp only [r, Pi.sub_apply, Pi.smul_apply, h1, e0, e1, planeVec]
    simp [hij.symm])
  have hq := form_planeVec (f := f) j
  change spinVectorAction Q (planeCircle q f j z) x = _
  rw [hx, map_add, map_add, map_smul, map_smul, planeCircle, spinVectorAction_spinCircle_left,
    spinVectorAction_spinCircle_right, spinVectorAction_spinCircle_of_isOrtho _ _ h0 h1,
    hq, hq, mul_one]
  have key (i : (Fin q × Fin 2) ⊕ Fin f) : r (coordIndex q f i) = x (coordIndex q f i) -
      (v.1 j).re * (if i = .inl (j, 0) then 1 else 0) -
      (v.1 j).im * (if i = .inl (j, 1) then 1 else 0) := by
    simp [r, e0, e1, planeVec, Pi.single_apply]
  have k0 (i : (Fin q × Fin 2) ⊕ Fin f) : planeVec q f j 0 (coordIndex q f i) =
      if i = .inl (j, 0) then 1 else 0 := by simp [planeVec, Pi.single_apply]
  have k1 (i : (Fin q × Fin 2) ⊕ Fin f) : planeVec q f j 1 (coordIndex q f i) =
      if i = .inl (j, 1) then 1 else 0 := by simp [planeVec, Pi.single_apply]
  refine ext_coord (fun k ↦ ?_) (fun k ↦ ?_) fun k ↦ ?_
  · rw [realCoord_re]
    have hx0 : x (coordIndex q f (.inl (k, 0))) = _ := realCoord_re b v k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, key, k0, k1, hx0]
    rcases eq_or_ne k j with rfl | hk
    · simp [planeMul_apply]; ring
    · simp [planeMul_apply, hk]
  · rw [realCoord_im]
    have hx0 : x (coordIndex q f (.inl (k, 1))) = _ := realCoord_im b v k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, key, k0, k1, hx0]
    rcases eq_or_ne k j with rfl | hk
    · simp [planeMul_apply]; ring
    · simp [planeMul_apply, hk]
  · rw [realCoord_inr]
    have hx0 : x (coordIndex q f (.inr k)) = _ := realCoord_inr b v k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, key, k0, k1, hx0]
    simp [planeMul_apply]

/-- Products of circle elements over different planes act by the product of the multiplications. -/
theorem action_list_prod (z : Fin q → Circle) (l : List (Fin q)) (hl : l.Nodup)
    (v : (Fin q → ℂ) × F) :
    spinVectorAction Q (l.map fun j ↦ planeCircle q f j (z j)).prod (realCoord b q v) =
      realCoord b q (planeMul (fun j ↦ if j ∈ l then (((z j)⁻¹ ^ 2 : Circle) : ℂ) else 1) v) := by
  induction l with
  | nil =>
    have h : (fun j : Fin q ↦ if j ∈ ([] : List (Fin q)) then
        (((z j)⁻¹ ^ 2 : Circle) : ℂ) else 1) = 1 := funext fun j ↦ by simp
    rw [h, planeMul_one, List.map_nil, List.prod_nil, spinVectorAction_one]
    rfl
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    rw [List.map_cons, List.prod_cons, spinVectorAction_mul]
    change spinVectorAction Q _ (spinVectorAction Q _ (realCoord b q v)) = _
    rw [ih hl', action_planeCircle, ← LinearMap.comp_apply, planeMul_mul]
    congr 2
    refine congrArg _ (funext fun j ↦ ?_)
    rcases eq_or_ne j a with rfl | hj
    · simp [ha]
    · simp [hj]

/-- The product of the circle subgroups of all planes. -/
def spinTorus (z : Fin q → Circle) : spinGroup (realCliffordForm (q * 2 + f) 0) :=
  ((List.finRange q).map fun j ↦ planeCircle q f j (z j)).prod

theorem continuous_spinTorus {X : Type*} [TopologicalSpace X] {z : X → Fin q → Circle}
    (hz : Continuous z) : Continuous fun x ↦ spinTorus (f := f) (z x) :=
  continuous_list_prod _ fun j _ ↦
    (continuous_planeCircle j).comp ((continuous_apply j).comp hz)

theorem spinTorus_one : spinTorus (f := f) (1 : Fin q → Circle) = 1 := by
  simp [spinTorus]

theorem action_spinTorus (z : Fin q → Circle) (v : (Fin q → ℂ) × F) :
    spinVectorAction Q (spinTorus z) (realCoord b q v) =
      realCoord b q (planeMul (fun j ↦ (((z j)⁻¹ ^ 2 : Circle) : ℂ)) v) := by
  rw [spinTorus, action_list_prod b z _ (List.nodup_finRange q)]
  simp

/-- At points of order two of the torus the lift is a power of the central element `-1`. -/
theorem spinTorus_neg_one (n : Fin q → ℤ) (h : Q ≠ 0) :
    spinTorus (f := f) (fun j ↦ (-1 : Circle) ^ n j) = spinGroup.negOne Q h ^ ∑ j, n j := by
  have h1 (l : List (Fin q)) : (l.map fun j ↦ planeCircle q f j ((-1 : Circle) ^ n j)).prod =
      spinGroup.negOne Q h ^ (l.map n).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih, map_zpow, planeCircle, spinCircle_neg_one,
        List.map_cons, List.sum_cons, _root_.zpow_add]
  rw [spinTorus, h1, ← List.ofFn_eq_map, List.sum_ofFn]

end Lift

/-! ### The theorem -/

variable {q : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The rotation of the plane `j` by `n j` turns at the time `t`. -/
def turns (n : Fin q → ℤ) (t : ℝ) (j : Fin q) : Circle := Circle.exp (2 * Real.pi * (n j * t))

/-- **Null-homotopic loops of rotations.** Let `L` be a homotopy of loops in the general linear
group of the real vector space `ℂ^q ⊕ F` from the constant loop to the loop which at the time `t`
multiplies the `j`-th coordinate by `e^{2πi n_j t}`. Then the sum of the `n_j` is even. -/
theorem even_sum_of_rotation_homotopy (n : Fin q → ℤ)
    (L : I × I → ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)) (hL : Continuous L)
    (hb : ∀ p, Function.Bijective (L p)) (h0 : ∀ t, L (0, t) = .id ℝ _)
    (hs0 : ∀ s, L (s, 0) = .id ℝ _) (hs1 : ∀ s, L (s, 1) = .id ℝ _)
    (h1 : ∀ (t : I) v, L (1, t) v = (fun j ↦ (turns n t j : ℂ) * v.1 j, v.2)) :
    Even (∑ j, n j) := by
  obtain rfl | hq := Nat.eq_zero_or_pos q
  · simp
  let f := finrank ℝ F
  let b : Basis (Fin f) ℝ F := finBasis ℝ F
  have : NeZero (q * 2 + f) := ⟨by omega⟩
  let N := q * 2 + f
  -- the homotopy in matrices with positive determinant
  let A : I × I → Matrix (Fin N) (Fin N) ℝ := fun p ↦ coordMatrix b q (L p : _ →ₗ[ℝ] _)
  have hA : Continuous A := by
    let c : (((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ :=
      { toFun := fun L ↦ coordMatrix b q (L : _ →ₗ[ℝ] _)
        map_add' := fun L M ↦ by
          simp only [coordMatrix, ContinuousLinearMap.toLinearMap_add, LinearMap.add_comp,
            LinearMap.comp_add, map_add]
        map_smul' := fun r L ↦ by
          simp only [coordMatrix, ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_comp,
            LinearMap.comp_smul, map_smul, RingHom.id_apply] }
    exact c.continuous_of_finiteDimensional.comp hL
  have hAid {p : I × I} (h : L p = .id ℝ _) : A p = 1 := by
    simp only [A, h]
    exact coordMatrix_id b
  have hdet (p : I × I) : 0 < (A p).det := by
    by_contra h
    have h2 : Continuous fun p ↦ (A p).det := hA.matrix_det
    obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge h2 ⟨p, not_lt.1 h⟩
      ⟨(0, 0), by rw [hAid (h0 0), det_one]; exact zero_le_one⟩
    exact isUnit_coordMatrix b (hb r) hr
  have hturn (t : I) : A (1, t) = coordMatrix b q (planeMul fun j ↦ (turns n t j : ℂ)) := by
    simp only [A]
    exact congrArg _ (LinearMap.ext fun v ↦ h1 t v)
  -- the homotopy in the special orthogonal group of the form
  let e := QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm N
  let H : C(I × I, QuadraticMap.specialOrthogonalGroup (realCliffordForm N 0)) :=
    (e : C(_, _)).comp (GLPos.gsRetract.comp ⟨fun p ↦ ⟨A p, hdet p⟩, hA.subtype_mk _⟩)
  have hHid {p : I × I} (h : L p = .id ℝ _) : H p = 1 := by
    have h2 : GLPos.gsRetract ⟨A p, hdet p⟩ = 1 := Subtype.ext (by
      change GLPos.gsQ (A p) = 1
      rw [hAid h, gsQ_of_mem (by rw [transpose_one, one_mul])])
    exact (congrArg e h2).trans (map_one e)
  let p := realCliffordSpinProjectionZero N
  have cov : IsCoveringMap p := isCoveringMap_realCliffordSpinProjectionZero N
  let z (t : I) (j : Fin q) : Circle := Circle.exp (-(Real.pi * (n j * t)))
  have hz : Continuous z := continuous_pi fun j ↦ by fun_prop
  let Γ : C(I, realCliffordSpinGroupZero N) := ⟨fun t ↦ spinTorus (f := f) (z t),
    continuous_spinTorus hz⟩
  have hzsq (t : I) (j : Fin q) : (z t j)⁻¹ ^ 2 = turns n t j := by
    rw [← Circle.exp_neg, ← Circle.exp_nsmul, turns]
    congr 1
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hΓ (t : I) : p (Γ t) = H (1, t) := by
    refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
    obtain ⟨v, rfl⟩ := (realCoord b q).surjective x
    have h2 : (GLPos.gsRetract ⟨A (1, t), hdet _⟩ : Matrix (Fin N) (Fin N) ℝ) =
        coordMatrix b q (planeMul fun j ↦ (turns n t j : ℂ)) := by
      change GLPos.gsQ (A (1, t)) = _
      rw [hturn, gsQ_of_mem (coordMatrix_planeMul_orthogonal b fun j ↦ Circle.norm_coe _)]
    have h3 := (QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm_apply
      N (GLPos.gsRetract ⟨A (1, t), hdet _⟩) (realCoord b q v)).trans
      (congrArg (fun M ↦ Matrix.toLin' M (realCoord b q v)) h2)
    refine Eq.trans ?_ h3.symm
    rw [Matrix.toLin'_apply, coordMatrix_mulVec]
    refine Eq.trans ?_ ((action_spinTorus b (z t) v).trans ?_)
    · rw [show p (Γ t) = spinToSpecialOrthogonal (realCliffordForm N 0) (Γ t) from
        (realCliffordSpinProjectionZero_apply N (Γ t)).trans
          (DFunLike.congr_fun (realCliffordSpinDoubleCoverZero_rightHom N) (Γ t))]
      exact coe_spinToSpecialOrthogonal_apply _ _ _
    · simp only [hzsq]
  have hΓ0 : Γ 0 = 1 := by
    have : z 0 = 1 := funext fun j ↦ by simp [z]
    change spinTorus (z 0) = 1
    rw [this, spinTorus_one]
  let H1 : C(I, QuadraticMap.specialOrthogonalGroup (realCliffordForm N 0)) :=
    ⟨fun t ↦ H (1, t), by fun_prop⟩
  have hhom : (ContinuousMap.const I (1 : QuadraticMap.specialOrthogonalGroup
      (realCliffordForm N 0))).HomotopicRel H1 {0, 1} :=
    ⟨{ toFun := H
       map_zero_left := fun t ↦ hHid (h0 t)
       map_one_left := fun t ↦ rfl
       prop' := by
        rintro s t (rfl | rfl)
        · exact hHid (hs0 s)
        · exact hHid (hs1 s) }⟩
  have hend := cov.liftPath_apply_one_eq_of_homotopicRel hhom 1 (map_one p).symm
    ((hHid (hs0 1)).trans (map_one p).symm)
  have hcomp : p ∘ Γ = H1 := funext hΓ
  rw [← (cov.eq_liftPath_iff'
      ((hHid (hs0 1)).trans (map_one p).symm) (Γ := Γ)).2 ⟨hcomp, hΓ0⟩,
    cov.liftPath_const (map_one p).symm] at hend
  have hne : realCliffordForm N 0 ≠ 0 := (nondegenerate_realCliffordForm N 0).ne_zero
  have hz1 : z 1 = fun j ↦ (-1 : Circle) ^ n j := funext fun j ↦ by
    have h : Circle.exp Real.pi = -1 := Circle.ext (by simp)
    have h2 : Circle.exp ((n j : ℝ) * Real.pi) = Circle.exp Real.pi ^ n j := by
      rw [← zsmul_eq_mul]
      exact map_zsmul Circle.expHom (n j) Real.pi
    simp only [z, Set.Icc.coe_one, mul_one]
    rw [Circle.exp_neg, mul_comm, h2, h, ← _root_.inv_zpow, inv_neg, inv_one]
  have h3 : spinGroup.negOne _ hne ^ ∑ j, n j = 1 := by
    rw [← spinTorus_neg_one n hne, ← hz1]
    exact hend.symm
  rcases Int.even_or_odd (∑ j, n j) with h4 | ⟨k, hk⟩
  · exact h4
  · refine absurd ?_ (spinGroup.negOne_ne_one _ hne)
    rw [hk, _root_.zpow_add, _root_.zpow_mul, zpow_ofNat, pow_two, spinGroup.negOne_mul_self,
      _root_.one_zpow, one_mul, zpow_one] at h3
    exact h3

end TopComb.CircleSigns

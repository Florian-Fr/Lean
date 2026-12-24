module

public import TopComb.KTheory.EquivariantPeriodicity.IndexExistence
public import TopComb.KTheory.EquivariantThom.Compressions
public import TopComb.KTheory.EquivariantThom.IndexOperations
public import TopComb.KTheory.EquivariantThom.OperatorKernels

/-!
# Existence of index sequences for a quantized space

Let `X` be a compact `G`-space. Each `G`-bundle `E` over `X × S` has an index sequence
(`TopComb.EquivariantThom.exists_isIndex`).

Let `V` be the ambient representation of `E`, and let `Pₙ` be the projection of the continuous
functions on `P` with values in `V` onto the functions of degree `n`. The idempotent `e(x, ·)` of
the bundle acts on these functions and almost commutes with `Pₙ`, for large `n` and uniformly in
`x`. The bundle `Fₙ` is the image of the idempotent which is close to the compression
`Pₙ e(x, ·) Pₙ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology MeasureTheory
open scoped Classical MonoidalCategory

namespace TopComb.EquivariantThom

open BurnsideRing ContinuousBundle Quantization

open SphereKernel (continuous_linear_comp)

universe u v w

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]
  {P S : Type} [TopologicalSpace P] [MeasureSpace P] [TopologicalSpace S] [Quantization P S]
  [CompactProbabilitySpace P] [MulAction G P] [MulAction G S] [Invariant G P]

theorem norm_apply_le_of_opNorm {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {R : C(P, U) →L[ℂ] C(P, U)} {c : ℝ} (h : ‖R‖ ≤ c) (φ : C(P, U)) (s : P) :
    ‖R φ s‖ ≤ c * ‖φ‖ :=
  ((R φ).norm_coe_le_norm s).trans ((R.le_opNorm φ).trans (by gcongr))

/-! ### The representation on the functions of degree `n` -/

section Representation

variable (V : FDRep ℂ G) (n : ℕ)

variable (P) in
/-- The action of `g` on the functions of degree `n` with coefficients in a representation. -/
def polyAction (g : G) :
    (Idx P n → CoordSpace V.V) →L[ℂ] (Idx P n → CoordSpace V.V) :=
  .pi fun j ↦ ∑ k, repMat P n g j k • (coordAction V g ∘L .proj k)

omit [CompactProbabilitySpace P] [MulAction G S] [Invariant G P] in
theorem polyAction_apply (g : G) (h : Idx P n → CoordSpace V.V) (j : Idx P n) :
    polyAction P V n g h j = ∑ k, repMat P n g j k • coordAction V g (h k) := by
  change (∑ k, repMat P n g j k • (coordAction V g ∘L .proj k) :
    (Idx P n → CoordSpace V.V) →L[ℂ] CoordSpace V.V) h = _
  rw [_root_.sum_apply]
  rfl

theorem polyAction_mul (g h : G) :
    polyAction P V n (g * h) = polyAction P V n g * polyAction P V n h := by
  ext1 v
  funext j
  change _ = polyAction P V n g (polyAction P V n h v) j
  have h1 (k : Idx P n) : coordAction V (g * h) (v k) = coordAction V g (coordAction V h (v k)) :=
    DFunLike.congr_fun (coordAction_mul V g h) (v k)
  simp only [polyAction_apply, map_sum, map_smul, repMat_mul, Finset.sum_smul, Finset.smul_sum, h1,
    smul_smul]
  exact Finset.sum_comm

omit [CompactProbabilitySpace P] [MulAction G S] [Invariant G P] in
theorem polyAction_one : polyAction P V n 1 = 1 := by
  ext1 v
  funext j
  have h1 (k : Idx P n) : coordAction V 1 (v k) = v k := DFunLike.congr_fun (coordAction_one V) _
  rw [polyAction_apply]
  simp only [repMat_one, h1, ite_smul, one_smul, zero_smul]
  exact (Finset.sum_ite_eq _ _ _).trans (ite_eq_left (Finset.mem_univ j))

variable (P) in
/-- The representation on the functions of degree `n` with coefficients in `V`. -/
def polyRep : FDRep ℂ G := FDRep.of (V := Idx P n → CoordSpace V.V)
  { toFun g := (polyAction P V n g).toLinearMap
    map_one' := by rw [polyAction_one]; rfl
    map_mul' g h := by rw [polyAction_mul]; rfl }

theorem actionHom_polyRep (g : G) : actionHom (polyRep P V n) g = ofOp (polyAction P V n g) := rfl

/-- The operator `φ ↦ (s ↦ φ (g • s))` on the continuous functions. -/
def translation {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] (g : G) :
    C(P, U) →L[ℂ] C(P, U) :=
  LinearMap.mkContinuous
    { toFun φ := φ.comp ⟨fun s ↦ g • s, continuous_const_smul g⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } 1 fun φ ↦ by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg φ)).2 fun s ↦ φ.norm_coe_le_norm (g • s)

variable (P) in
/-- The action of `g` on the functions with values in `V`. -/
def functionAction (g : G) : C(P, CoordSpace V.V) →L[ℂ] C(P, CoordSpace V.V) :=
  mulOp (.const _ (coordAction V g)) ∘L
    translation g⁻¹

theorem functionAction_apply (g : G) (φ : C(P, CoordSpace V.V)) (s : P) :
    functionAction P V g φ s = coordAction V g (φ (g⁻¹ • s)) := rfl

theorem functionAction_mul (g h : G) :
    functionAction P V (g * h) = functionAction P V g * functionAction P V h := by
  ext1 φ
  ext1 s
  change _ = coordAction V g (coordAction V h (φ (h⁻¹ • g⁻¹ • s)))
  rw [functionAction_apply, mul_inv_rev, mul_smul]
  exact DFunLike.congr_fun (coordAction_mul V g h) _

theorem functionAction_one : functionAction P V 1 = 1 := by
  ext1 φ
  ext1 s
  rw [functionAction_apply, inv_one, one_smul]
  exact DFunLike.congr_fun (coordAction_one V) (φ s)

theorem functionAction_comp_evalPoly (g : G) :
    functionAction P V g ∘L evalPoly P _ n = evalPoly P _ n ∘L polyAction P V n g := by
  ext1 h
  ext1 s
  change coordAction V g (evalPoly P _ n h (g⁻¹ • s)) = evalPoly P _ n (polyAction P V n g h) s
  simp only [evalPoly_apply, map_sum, map_smul, polyAction_apply, mon_inv_smul, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]

theorem polyAction_comp_coeffPoly (g : G) :
    polyAction P V n g ∘L coeffPoly P _ n = coeffPoly P _ n ∘L functionAction P V g := by
  ext1 φ
  funext j
  change polyAction P V n g (coeffPoly P _ n φ) j =
    ∫ s, dual n j s • coordAction V g (φ (g⁻¹ • s))
  have hc (k : Idx P n) : Continuous fun s ↦ dual n k s • φ s :=
    (continuous_dual n k).smul φ.continuous
  have hc' (k : Idx P n) : Continuous fun s ↦
      repMat P n g j k • dual n k s • coordAction V g (φ s) :=
    ((continuous_dual n k).smul ((coordAction V g).continuous.comp φ.continuous)).const_smul
      (repMat P n g j k)
  rw [polyAction_apply, ← integral_smul_action g]
  simp only [inv_smul_smul, dual_smul, Finset.sum_smul, mul_smul]
  rw [integral_finsetSum (f := fun k s ↦ repMat P n g j k • dual n k s • coordAction V g (φ s)) _
    fun k _ ↦ integrable_of_continuous (hc' k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul, coeffPoly_apply]
  congr 1
  refine (ContinuousLinearMap.integral_comp_comm (coordAction V g)
    (integrable_of_continuous (hc k))).symm.trans ?_
  simp only [map_smul]

theorem evalAt_naturality (g : G) (s : P) :
    evalAt P _ n (g • s) ∘L polyAction P V n g = coordAction V g ∘L evalAt P _ n s := by
  ext1 h
  change evalAt P _ n (g • s) (polyAction P V n g h) = coordAction V g (evalAt P _ n s h)
  simp only [evalAt_apply, evalPoly_apply, map_sum, map_smul, polyAction_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul, sum_mon_smul_repMat]

theorem coeffAt_naturality (g : G) (s : P) :
    coeffAt P _ n (g • s) ∘L coordAction V g = polyAction P V n g ∘L coeffAt P _ n s := by
  ext1 u
  funext j
  change dual n j (g • s) • coordAction V g u = polyAction P V n g (coeffAt P _ n s u) j
  rw [polyAction_apply, dual_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeffAt_apply, map_smul, smul_smul]

theorem ofOp_evalAt_naturality (g : G) (s : P) : ofOp (polyAction P V n g) ≫
    ofOp (evalAt P _ n (g • s)) = ofOp (evalAt P _ n s) ≫ ofOp (coordAction V g) :=
  congrArg ofOp (evalAt_naturality V n g s)

theorem ofOp_coeffAt_naturality (g : G) (s : P) : ofOp (coordAction V g) ≫
    ofOp (coeffAt P _ n (g • s)) = ofOp (coeffAt P _ n s) ≫ ofOp (polyAction P V n g) :=
  congrArg ofOp (coeffAt_naturality V n g s)

end Representation


/-! ### The multiplication operators of a bundle -/

section Existence

variable (E : ContinuousBundle G (X × S))

variable (P) in
/-- The idempotent of the bundle `E` in coordinates, as a function on `X × P`. -/
def idemOp : C(X × P, CoordSpace E.ambient.V →L[ℂ] CoordSpace E.ambient.V) :=
  ⟨fun p ↦ homOp _ _ (idemFun E (basePt p.1 p.2)),
    continuous_linear_comp ((matrixContinuous_idemFun E).pull continuous_basePt) _⟩

omit [CompactProbabilitySpace P] [MulAction G P] [Invariant G P] in
theorem idemOp_apply (x : X) (s : P) :
    idemOp P E (x, s) = homOp _ _ (idemFun E (basePt x s)) := rfl

omit [MulAction G P] [Invariant G P] in
theorem familyOp_idemOp_mul_self (x : X) :
    familyOp (idemOp P E) x * familyOp (idemOp P E) x = familyOp (idemOp P E) x := by
  ext1 φ
  ext1 s
  change (idemOp P E (x, s) ∘L idemOp P E (x, s)) (φ s) = idemOp P E (x, s) (φ s)
  rw [idemOp_apply, ← homOp_comp, idemFun_idem]

theorem familyOp_idemOp_naturality (g : G) (x : X) :
    familyOp (idemOp P E) (g • x) * functionAction P E.ambient g =
      functionAction P E.ambient g * familyOp (idemOp P E) x := by
  ext1 φ
  ext1 s
  change (idemOp P E (g • x, s) ∘L coordAction E.ambient g) (φ (g⁻¹ • s)) =
    (coordAction E.ambient g ∘L idemOp P E (x, g⁻¹ • s)) (φ (g⁻¹ • s))
  have h := ambientFun_naturality (𝟙 E) g (basePt x (g⁻¹ • s))
  rw [smul_basePt, smul_inv_smul] at h
  rw [idemOp_apply, idemOp_apply, coordAction, ← homOp_comp, ← homOp_comp]
  exact congrArg (fun m ↦ homOp _ _ m (φ (g⁻¹ • s))) h

variable (P) in
/-- The commutator of the projection onto the functions of degree `n` and the idempotent. -/
def idemCommutator (n : ℕ) (x : X) :
    C(P, CoordSpace E.ambient.V) →L[ℂ] C(P, CoordSpace E.ambient.V) :=
  (evalPoly P _ n ∘L coeffPoly P _ n) * familyOp (idemOp P E) x -
    familyOp (idemOp P E) x * (evalPoly P _ n ∘L coeffPoly P _ n)

variable (P) in
/-- The idempotent on the functions of degree `n` which defines the index bundle. -/
def polyIdem (n : ℕ) (x : X) : (Idx P n → CoordSpace E.ambient.V) →L[ℂ]
    (Idx P n → CoordSpace E.ambient.V) :=
  compressedIdem (evalPoly P _ n) (coeffPoly P _ n) (familyOp (idemOp P E) x)

variable (P) in
/-- The inverse of the compression of the idempotent of `E` on the range of `polyIdem`. -/
def polyInv (n : ℕ) (x : X) : (Idx P n → CoordSpace E.ambient.V) →L[ℂ]
    (Idx P n → CoordSpace E.ambient.V) :=
  compressedInv (evalPoly P _ n) (coeffPoly P _ n) (familyOp (idemOp P E) x)

variable [CompactSpace X]

variable (P) in
/-- A bound of the norms of the multiplication operators of the idempotent of `E` and of the
projections. -/
def idemBound : ℝ := ‖idemOp P E‖ + |bound P| + 1

variable (P) in
omit [MulAction G P] [Invariant G P] in
theorem one_le_idemBound : 1 ≤ idemBound P E := by
  rw [idemBound]
  linarith [norm_nonneg (idemOp P E), abs_nonneg (bound P)]

variable (P) in
omit [MulAction G P] [Invariant G P] in
theorem norm_evalPoly_comp_coeffPoly_le_idemBound (n : ℕ) :
    ‖evalPoly P (CoordSpace E.ambient.V) n ∘L coeffPoly P _ n‖ ≤ idemBound P E := by
  refine (norm_evalPoly_comp_coeffPoly_le n).trans ?_
  rw [idemBound]
  linarith [norm_nonneg (idemOp P E), le_abs_self (bound P)]

omit [MulAction G P] [Invariant G P] in
theorem norm_familyOp_idemOp_le (x : X) : ‖familyOp (idemOp P E) x‖ ≤ idemBound P E :=
  (norm_familyOp_le (idemOp P E) x).trans (by
    rw [idemBound]
    linarith [abs_nonneg (bound P)])

section Small

variable {E} {n : ℕ} {δ : ℝ} (hδ : ∀ x, ‖idemCommutator P E n x‖ ≤ δ)
  (hs : 100 * idemBound P E ^ 11 * δ ≤ 1)

include hδ hs

omit [MulAction G P] [Invariant G P] in
theorem polyIdem_comp_self (x : X) : polyIdem P E n x ∘L polyIdem P E n x = polyIdem P E n x :=
  BoundedCompression.compressedIdem_comp_self (coeffPoly_comp_evalPoly n)
      (familyOp_idemOp_mul_self E x)
    (one_le_idemBound P E) (norm_evalPoly_comp_coeffPoly_le_idemBound P E n)
    (norm_familyOp_idemOp_le E x) (hδ x)
    (BoundedCompression.compression_bounds (coeffPoly_comp_evalPoly n)
      (familyOp_idemOp_mul_self E x)
      (one_le_idemBound P E) (norm_evalPoly_comp_coeffPoly_le_idemBound P E n)
      (norm_familyOp_idemOp_le E x) (hδ x) hs).1

omit [MulAction G P] [Invariant G P] in
theorem polyIdem_comp_polyInv (x : X) : polyIdem P E n x ∘L polyInv P E n x = polyInv P E n x :=
  BoundedCompression.idem_mul_compressedInv (coeffPoly_comp_evalPoly n)
      (familyOp_idemOp_mul_self E x)
    (one_le_idemBound P E) (norm_evalPoly_comp_coeffPoly_le_idemBound P E n)
    (norm_familyOp_idemOp_le E x) (hδ x) hs

omit [MulAction G P] [Invariant G P] in
theorem polyInv_comp_compression (x : X) : polyIdem P E n x ∘L polyInv P E n x ∘L
    (coeffPoly P _ n ∘L familyOp (idemOp P E) x ∘L evalPoly P _ n) ∘L polyIdem P E n x =
      polyIdem P E n x := by
  have h1 := BoundedCompression.compressedInv_mul_compression (coeffPoly_comp_evalPoly n)
    (familyOp_idemOp_mul_self E x) (one_le_idemBound P E)
    (norm_evalPoly_comp_coeffPoly_le_idemBound P E n)
    (norm_familyOp_idemOp_le E x) (hδ x) hs
  have h2 := BoundedCompression.compressedInv_mul_idem (coeffPoly_comp_evalPoly n)
    (familyOp_idemOp_mul_self E x) (one_le_idemBound P E)
    (norm_evalPoly_comp_coeffPoly_le_idemBound P E n)
    (norm_familyOp_idemOp_le E x) (hδ x) hs
  rw [← mul_assoc, h2] at h1
  calc _ = (polyIdem P E n x ∘L polyInv P E n x) ∘L
        (coeffPoly P _ n ∘L familyOp (idemOp P E) x ∘L evalPoly P _ n) ∘L polyIdem P E n x := rfl
    _ = _ := by rw [polyIdem_comp_polyInv hδ hs]; exact h1

omit [MulAction G P] [Invariant G P] in
theorem compression_defect_lt (x : X) :
    ‖(evalPoly P _ n ∘L coeffPoly P _ n) * familyOp (idemOp P E) x *
        (evalPoly P _ n ∘L coeffPoly P _ n) *
      ((evalPoly P _ n ∘L coeffPoly P _ n) * familyOp (idemOp P E) x *
        (evalPoly P _ n ∘L coeffPoly P _ n)) -
      (evalPoly P _ n ∘L coeffPoly P _ n) * familyOp (idemOp P E) x *
        (evalPoly P _ n ∘L coeffPoly P _ n)‖ < 1 / 6 := by
  have h1 := BoundedCompression.norm_compression_defect_le (coeffPoly_comp_evalPoly n)
      (familyOp_idemOp_mul_self E x)
    (one_le_idemBound P E) (norm_evalPoly_comp_coeffPoly_le_idemBound P E n)
    (norm_familyOp_idemOp_le E x) (hδ x)
  have h2 := (BoundedCompression.compression_bounds (coeffPoly_comp_evalPoly n)
      (familyOp_idemOp_mul_self E x)
    (one_le_idemBound P E) (norm_evalPoly_comp_coeffPoly_le_idemBound P E n)
    (norm_familyOp_idemOp_le E x) (hδ x) hs).1
  exact h1.trans_lt (by linarith)

omit [MulAction G P] [Invariant G P] in
theorem continuous_polyIdem : Continuous (polyIdem P E n) :=
  continuous_compressedIdem (continuous_familyOp _) (compression_defect_lt hδ hs)

omit [MulAction G P] [Invariant G P] in
theorem continuous_polyInv : Continuous (polyInv P E n) :=
  continuous_compressedInv (continuous_familyOp _) (continuous_polyIdem hδ hs) fun x ↦
    BoundedCompression.isUnit_compressedUnit (coeffPoly_comp_evalPoly n)
      (familyOp_idemOp_mul_self E x)
      (one_le_idemBound P E) (norm_evalPoly_comp_coeffPoly_le_idemBound P E n)
      (norm_familyOp_idemOp_le E x) (hδ x) hs

theorem polyIdem_naturality (g : G) (x : X) :
    polyIdem P E n (g • x) * polyAction P E.ambient n g =
      polyAction P E.ambient n g * polyIdem P E n x := by
  refine compressedIdem_natural (a := functionAction P E.ambient g)
    (a' := functionAction P E.ambient g⁻¹) ?_ ?_ (functionAction_comp_evalPoly _ n g)
    (polyAction_comp_coeffPoly _ n g) (familyOp_idemOp_naturality E g x)
    (compression_defect_lt hδ hs x)
  · rw [← functionAction_mul, mul_inv_cancel, functionAction_one]
  · rw [← functionAction_mul, inv_mul_cancel, functionAction_one]

theorem polyInv_naturality (g : G) (x : X) :
    polyInv P E n (g • x) * polyAction P E.ambient n g =
      polyAction P E.ambient n g * polyInv P E n x := by
  refine compressedInv_natural (a := functionAction P E.ambient g)
    (r' := polyAction P E.ambient n g⁻¹) ?_ ?_ (functionAction_comp_evalPoly _ n g)
    (polyAction_comp_coeffPoly _ n g) (familyOp_idemOp_naturality E g x)
    (polyIdem_naturality hδ hs g x)
  · rw [← polyAction_mul, mul_inv_cancel, polyAction_one]
  · rw [← polyAction_mul, inv_mul_cancel, polyAction_one]

/-! ### The index bundle -/

omit [CompactSpace X] hδ hs [MulAction G P] [Invariant G P] in
theorem coeffPoly_familyOp_evalPoly (x : X) :
    coeffPoly P _ n ∘L familyOp (idemOp P E) x ∘L evalPoly P _ n =
      ∫ s, coeffAt P _ n s ∘L idemOp P E (x, s) ∘L evalAt P _ n s := by
  have hc : Continuous fun s ↦ coeffAt P _ n s ∘L idemOp P E (x, s) ∘L evalAt P _ n s :=
    (continuous_coeffAt n).clm_comp (((idemOp P E).continuous.comp
      (Continuous.prodMk_right x)).clm_comp (continuous_evalAt n))
  ext1 h
  rw [ContinuousLinearMap.integral_apply (integrable_of_continuous hc)]
  refine (coeffPoly_eq_integral n _).trans (integral_congr_ae (.of_forall fun s ↦ ?_))
  change coeffAt P _ n s (idemOp P E (x, s) (evalPoly P _ n h s)) =
    coeffAt P _ n s (idemOp P E (x, s) (evalAt P _ n s h))
  rw [evalAt_apply]

/-- The bundle which is the image of the idempotent `polyIdem P E n`. -/
theorem exists_image_polyIdem : ∃ (F : ContinuousBundle G X)
    (ι : X → (F.ambient.V ⟶ FGModuleCat.of ℂ (Idx P n → CoordSpace E.ambient.V)))
    (π : X → (FGModuleCat.of ℂ (Idx P n → CoordSpace E.ambient.V) ⟶ F.ambient.V)),
    MatrixContinuous ι ∧ MatrixContinuous π ∧
    (∀ g x, actionHom F.ambient g ≫ ι (g • x) = ι x ≫ ofOp (polyAction P E.ambient n g)) ∧
    (∀ g x, ofOp (polyAction P E.ambient n g) ≫ π (g • x) = π x ≫ actionHom F.ambient g) ∧
    (∀ x, idemFun F x ≫ ι x = ι x) ∧ (∀ x, π x ≫ idemFun F x = π x) ∧
    (∀ x, ι x ≫ π x = idemFun F x) ∧ ∀ x, π x ≫ ι x = ofOp (polyIdem P E n x) := by
  let T : ContinuousBundle G X := (trivial G X).obj (polyRep P E.ambient n)
  have hT (x : X) : idemFun T x = 𝟙 _ := by
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.id_comp]
    rfl
  let e : T ⟶ T := homOfAmbientFun (E := T) (F := T) (fun x ↦ ofOp (polyIdem P E n x))
    (fun g x ↦ congrArg ofOp (polyIdem_naturality hδ hs g x))
    (matrixContinuous_ofOp (continuous_polyIdem hδ hs))
  have he (x : X) : ambientFun e x = ofOp (polyIdem P E n x) :=
    ambientFun_homOfAmbientFun _ _ _ (fun x ↦ by rw [hT]; exact Category.id_comp _)
      (fun x ↦ by rw [hT]; exact Category.comp_id _) x
  have hee : e ≫ e = e := ambientFun_injective fun x ↦ by
    rw [ambientFun_comp_apply, he]
    exact congrArg ofOp (polyIdem_comp_self hδ hs x)
  obtain ⟨F, ι, π, h1, h2⟩ := IsIdempotentComplete.idempotents_split T e hee
  refine ⟨F, ambientFun ι, ambientFun π, matrixContinuous_ambientFun ι,
    matrixContinuous_ambientFun π, ambientFun_naturality ι, ambientFun_naturality π,
    idemFun_comp_ambientFun ι, ambientFun_comp_idemFun π, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (ambientFun_comp_apply ι π x).symm.trans (congrArg (ambientFun · x) h1)
  · exact (ambientFun_comp_apply π ι x).symm.trans ((congrArg (ambientFun · x) h2).trans (he x))

theorem ofOp_polyInv_naturality (g : G) (x : X) : ofOp (polyAction P E.ambient n g) ≫
    ofOp (polyInv P E n (g • x)) = ofOp (polyInv P E n x) ≫ ofOp (polyAction P E.ambient n g) :=
  congrArg ofOp (polyInv_naturality hδ hs g x)

end Small

section Maps

variable {F : ContinuousBundle G X} {n : ℕ}

omit [CompactSpace X] [MulAction G P] [Invariant G P] in
theorem integral_evalAt_coeffAt (x : X) {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] (b : (Idx P n → CoordSpace E.ambient.V) →L[ℂ] B)
    (ι : F.ambient.V ⟶ FGModuleCat.of ℂ (Idx P n → CoordSpace E.ambient.V))
    (π : FGModuleCat.of ℂ B ⟶ F.ambient.V) :
    fibreIntegral (fun s ↦ (ι ≫ ofOp (evalAt P _ n s) ≫ coordInv E.ambient.V ≫
      idemFun E (basePt x s)) ≫ idemFun E (basePt x s) ≫ coordHom E.ambient.V ≫
        ofOp (coeffAt P _ n s) ≫ ofOp b ≫ π) =
      ι ≫ ofOp (coeffPoly P _ n ∘L familyOp (idemOp P E) x ∘L evalPoly P _ n) ≫ ofOp b ≫ π := by
  let A (s : P) := coeffAt P _ n s ∘L idemOp P E (x, s) ∘L evalAt P _ n s
  have hA : Continuous A := (continuous_coeffAt n).clm_comp (((idemOp P E).continuous.comp
    (Continuous.prodMk_right x)).clm_comp (continuous_evalAt n))
  have h1 (s : P) : (ι ≫ ofOp (evalAt P _ n s) ≫ coordInv E.ambient.V ≫
      idemFun E (basePt x s)) ≫ idemFun E (basePt x s) ≫ coordHom E.ambient.V ≫
        ofOp (coeffAt P _ n s) ≫ ofOp b ≫ π = (sandwich ι (ofOp b ≫ π) ∘ₗ ofOp) (A s) := by
    change _ = ι ≫ (ofOp (evalAt P _ n s) ≫ (coordInv E.ambient.V ≫ idemFun E (basePt x s) ≫
      coordHom E.ambient.V) ≫ ofOp (coeffAt P _ n s)) ≫ ofOp b ≫ π
    simp only [Category.assoc]
    rw [← Category.assoc (idemFun E _) (idemFun E _), idemFun_idem]
  rw [show (fun s ↦ _) = _ from funext h1, fibreIntegral_linear hA, coeffPoly_familyOp_evalPoly]
  rfl

omit [CompactSpace X] [CompactProbabilitySpace P] [MulAction G P] [Invariant G P] in
theorem homOp_kernel (x : X) (s t : P)
    (b q : (Idx P n → CoordSpace E.ambient.V) →L[ℂ] (Idx P n → CoordSpace E.ambient.V))
    (ι : F.ambient.V ⟶ FGModuleCat.of ℂ (Idx P n → CoordSpace E.ambient.V))
    (π : FGModuleCat.of ℂ (Idx P n → CoordSpace E.ambient.V) ⟶ F.ambient.V)
    (h : π ≫ ι = ofOp q) :
    homOp _ _ ((idemFun E (basePt x t) ≫ coordHom E.ambient.V ≫ ofOp (coeffAt P _ n t) ≫
        ofOp b ≫ π) ≫
      ι ≫ ofOp (evalAt P _ n s) ≫ coordInv E.ambient.V ≫ idemFun E (basePt x s)) =
      idemOp P E (x, s) ∘L evalAt P _ n s ∘L (q ∘L b) ∘L coeffAt P _ n t ∘L idemOp P E (x, t) := by
  have h1 : (idemFun E (basePt x t) ≫ coordHom E.ambient.V ≫ ofOp (coeffAt P _ n t) ≫
        ofOp b ≫ π) ≫
      ι ≫ ofOp (evalAt P _ n s) ≫ coordInv E.ambient.V ≫ idemFun E (basePt x s) =
        idemFun E (basePt x t) ≫ (coordHom E.ambient.V ≫
          ofOp (evalAt P _ n s ∘L (q ∘L b) ∘L coeffAt P _ n t) ≫ coordInv E.ambient.V) ≫
            idemFun E (basePt x s) := by
    change _ = idemFun E (basePt x t) ≫ (coordHom E.ambient.V ≫ ((ofOp (coeffAt P _ n t) ≫
          ofOp b ≫ ofOp q) ≫ ofOp (evalAt P _ n s)) ≫
            coordInv E.ambient.V) ≫ idemFun E (basePt x s)
    rw [← h]
    simp only [Category.assoc]
  rw [h1, homOp_comp, homOp_comp, homOp_coordHom_comp]
  rfl

end Maps

section Small

variable {E} {n : ℕ} {δ : ℝ} (hδ : ∀ x, ‖idemCommutator P E n x‖ ≤ δ)
  (hs : 100 * idemBound P E ^ 11 * δ ≤ 1)

include hδ hs

/-- If the commutator is small, there is an index presentation of `E` with the kernel
`e(x, s) b(x) e(x, t)`, where `b(x)` is the operator `polyInv P E n x`. -/
theorem exists_indexDatum_of_small : ∃ (F : ContinuousBundle G X) (D : IndexDatum P E F),
    ∀ x s t, homOp _ _ (D.kernelFun x s t) = idemOp P E (x, s) ∘L evalAt P _ n s ∘L
      polyInv P E n x ∘L coeffAt P _ n t ∘L idemOp P E (x, t) := by
  obtain ⟨F, ι, π, hιc, hπc, hιg, hπg, hι, hπ, hιπ, hπι⟩ := exists_image_polyIdem hδ hs
  have hcE : MatrixContinuous fun p : X × P ↦ idemFun E (basePt p.1 p.2) :=
    (matrixContinuous_idemFun E).pull continuous_basePt
  have hE (g : G) (x : X) (s : P) : actionHom E.ambient g ≫ idemFun E (basePt (g • x) (g • s)) =
      idemFun E (basePt x s) ≫ actionHom E.ambient g := by
    rw [← smul_basePt]
    exact ambientFun_naturality (𝟙 E) g (basePt x s)
  let D : IndexDatum P E F :=
    { incl := fun x s ↦ ι x ≫ ofOp (evalAt P _ n s) ≫ coordInv E.ambient.V ≫
        idemFun E (basePt x s)
      retr := fun x s ↦ idemFun E (basePt x s) ≫ coordHom E.ambient.V ≫
        ofOp (coeffAt P _ n s) ≫ ofOp (polyInv P E n x) ≫ π x
      continuous_incl := (hιc.pull continuous_fst).comp
        (((matrixContinuous_ofOp (continuous_evalAt n)).pull continuous_snd).comp
          ((MatrixContinuous.const (coordInv E.ambient.V)).comp hcE))
      continuous_retr := hcE.comp ((MatrixContinuous.const (coordHom E.ambient.V)).comp
        (((matrixContinuous_ofOp (continuous_coeffAt n)).pull continuous_snd).comp
          (((matrixContinuous_ofOp (continuous_polyInv hδ hs)).pull continuous_fst).comp
            (hπc.pull continuous_fst))))
      smul_incl := fun g x s ↦ by
        have h1 := comp_squares (hιg g x) (ofOp_evalAt_naturality E.ambient n g s)
          (ofOp_comp_coordInv E.ambient g) (hE g x s)
          ((Category.comp_id _).trans (Category.id_comp _).symm)
        simp only [Category.comp_id] at h1
        exact h1
      smul_retr := fun g x s ↦ comp_squares (hE g x s)
        (actionHom_comp_coordHom E.ambient g) (ofOp_coeffAt_naturality E.ambient n g s)
        (ofOp_polyInv_naturality hδ hs g x) (hπg g x)
      idem_incl := fun x s ↦ by rw [← Category.assoc, hι]
      incl_idem := fun x s ↦ by simp only [Category.assoc, idemFun_idem]
      idem_retr := fun x s ↦ by rw [← Category.assoc, idemFun_idem]
      retr_idem := fun x s ↦ by simp only [Category.assoc, hπ]
      integral_eq := fun x ↦ by
        have hιp : ι x ≫ ofOp (polyIdem P E n x) = ι x := by
          rw [← hπι, ← Category.assoc, hιπ, hι]
        have hpπ : ofOp (polyIdem P E n x) ≫ π x = π x := by
          rw [← hπι, Category.assoc, hιπ, hπ]
        rw [integral_evalAt_coeffAt, ← hιπ x]
        exact ofOp_compression (polyInv_comp_compression hδ hs x) hιp hpπ }
  refine ⟨F, D, fun x s t ↦ ?_⟩
  refine (homOp_kernel E x s t (polyInv P E n x) (polyIdem P E n x) (ι x) (π x) (hπι x)).trans ?_
  rw [polyIdem_comp_polyInv hδ hs]

omit [MulAction G P] [Invariant G P] in
theorem norm_integral_defect_le (x : X) (s : P) (φ : C(P, CoordSpace E.ambient.V))
    {K : P → (E.ambient.V ⟶ E.ambient.V)}
    (hK : ∀ t, homOp _ _ (K t) = idemOp P E (x, s) ∘L evalAt P _ n s ∘L
      polyInv P E n x ∘L coeffAt P _ n t ∘L idemOp P E (x, t)) :
    ‖∫ t, homOp _ _ (K t - kernel n s t • IndexMaps.modelFun E x s t) (φ t)‖ ≤
      300 * idemBound P E ^ 16 * δ * ‖φ‖ := by
  have h1 (t : P) : homOp _ _ (K t - kernel n s t • IndexMaps.modelFun E x s t) =
      idemOp P E (x, s) ∘L evalAt P _ n s ∘L polyInv P E n x ∘L coeffAt P _ n t ∘L
        idemOp P E (x, t) -
        kernel n s t • (idemOp P E (x, s) ∘L idemOp P E (x, t)) := by
    have h3 : homOp _ _ (IndexMaps.modelFun E x s t) = idemOp P E (x, s) ∘L idemOp P E (x, t) :=
      homOp_comp _ _
    rw [← h3, ← hK]
    exact (map_sub (homOp _ _) _ _).trans
      (congrArg (homOp _ _ (K t) - ·) (map_smul (homOp _ _) (kernel n s t) _))
  simp only [h1]
  have h3 := integral_kernel_sub_apply n ((idemOp P E).curry x) (polyInv P E n x) φ s
  simp only [ContinuousMap.curry_apply] at h3
  rw [h3]
  have h2 := BoundedCompression.norm_compressedInv_sub_le (coeffPoly_comp_evalPoly n)
      (familyOp_idemOp_mul_self E x)
    (one_le_idemBound P E) (norm_evalPoly_comp_coeffPoly_le_idemBound P E n)
    (norm_familyOp_idemOp_le E x)
    (hδ x) hs
  rw [show mulOp ((idemOp P E).curry x) = familyOp (idemOp P E) x from rfl]
  rw [show compressedInv _ _ (familyOp (idemOp P E) x) = polyInv P E n x from rfl] at h2
  exact norm_apply_le_of_opNorm h2 φ s

end Small

/-- The index presentation by the zero bundle, with zero maps. -/
def zeroDatum {F : ContinuousBundle G X} (hF : IsZero F) : IndexDatum P E F where
  incl _ _ := 0
  retr _ _ := 0
  continuous_incl := MatrixContinuous.const 0
  continuous_retr := MatrixContinuous.const 0
  smul_incl _ _ _ := by rw [comp_zero, zero_comp]
  smul_retr _ _ _ := by rw [comp_zero, zero_comp]
  idem_incl _ _ := comp_zero
  incl_idem _ _ := zero_comp
  idem_retr _ _ := comp_zero
  retr_idem _ _ := zero_comp
  integral_eq x := by
    have h : idemFun F x = 0 := by
      rw [idemFun, hF.eq_of_src (𝟙 F) 0, ambientFun_zero_apply]
    rw [h]
    exact (congrArg fibreIntegral (funext fun _ ↦ zero_comp)).trans (fibreIntegral_const 0)

variable (P) in
theorem exists_indexDatum (n : ℕ) : ∃ (F : ContinuousBundle G X) (D : IndexDatum P E F),
    ∀ δ : ℝ, (∀ x, ‖idemCommutator P E n x‖ ≤ δ) → 100 * idemBound P E ^ 11 * δ ≤ 1 →
      ∀ x s t, homOp _ _ (D.kernelFun x s t) = idemOp P E (x, s) ∘L evalAt P _ n s ∘L
        polyInv P E n x ∘L coeffAt P _ n t ∘L idemOp P E (x, t) := by
  by_cases h : ∃ δ : ℝ, (∀ x, ‖idemCommutator P E n x‖ ≤ δ) ∧ 100 * idemBound P E ^ 11 * δ ≤ 1
  · obtain ⟨δ, h1, h2⟩ := h
    obtain ⟨F, D, hD⟩ := exists_indexDatum_of_small h1 h2
    exact ⟨F, D, fun _ _ _ ↦ hD⟩
  · obtain ⟨F, hF⟩ := (inferInstance : HasZeroObject (ContinuousBundle G X)).zero
    exact ⟨F, zeroDatum E hF, fun δ h1 h2 ↦ (h ⟨δ, h1, h2⟩).elim⟩

variable (P) in
/-- **Existence of index sequences.** Each bundle over `X × S`, `X` compact, has an index
sequence. -/
theorem exists_isIndex : ∃ F : ℕ → ContinuousBundle G X, IsIndex P E F := by
  choose F D hD using exists_indexDatum P E
  refine ⟨F, D, continuous_indexDefect D, fun l ε hε ↦ ?_⟩
  obtain ⟨c, hc, hl⟩ := exists_bound_linearForm l
  let d := (Module.finrank ℂ E.ambient.V : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hC : 0 < idemBound P E := one_pos.trans_le (one_le_idemBound P E)
  -- a bound for the commutators for which the defect is at most `ε`
  let δ := min (1 / (100 * idemBound P E ^ 11)) (ε / (300 * idemBound P E ^ 16 * (c * (d * d) + 1)))
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have h1 : 100 * idemBound P E ^ 11 * δ ≤ 1 := by
    have h2 : δ ≤ 1 / (100 * idemBound P E ^ 11) := min_le_left _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at h2
  have h2 : c * (d * (d * (300 * idemBound P E ^ 16 * δ))) ≤ ε := by
    have h3 : δ ≤ ε / (300 * idemBound P E ^ 16 * (c * (d * d) + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    have h4 : 0 ≤ 300 * idemBound P E ^ 16 * δ := by positivity
    nlinarith
  have hinv (x : X) (s t : P) (h : proj s = proj t) :
      idemOp P E (x, s) = idemOp P E (x, t) := by
    rw [idemOp_apply, idemOp_apply, basePt_eq h x]
  filter_upwards [eventually_norm_commutator_le (idemOp P E) hinv hδ0] with n hn x s
  exact (integral_norm_linearForm_le (continuous_indexDefect D n x s) hc (by positivity) hl
    fun φ ↦ norm_integral_defect_le hn h1 x s φ
      (hD n δ hn h1 x s)).trans h2

end Existence

end TopComb.EquivariantThom

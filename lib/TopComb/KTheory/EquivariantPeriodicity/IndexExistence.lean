module

public import TopComb.KTheory.EquivariantPeriodicity.CompressedInverse
public import TopComb.KTheory.EquivariantPeriodicity.IndexOperations
public import TopComb.KTheory.EquivariantPeriodicity.OperatorKernels

/-!
# Existence of index sequences

Let `X` be a compact `G`-space. Each `G`-bundle `E` over `X × S²` has an index sequence
(`TopComb.BurnsideRing.exists_isIndex`).

Let `V` be the ambient representation of `E`, and let `Pₙ` be the projection of the continuous
functions on the parameter space with values in `V` onto the homogeneous polynomials of degree `n`.
The idempotent `e(x, ·)` of the bundle acts on these functions and almost commutes with `Pₙ`, for
large `n` and uniformly in `x`. The bundle `Fₙ` is the image of the idempotent which is close to the
compression `Pₙ e(x, ·) Pₙ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology MeasureTheory
open scoped Classical MonoidalCategory

namespace TopComb.BurnsideRing

open _root_.TopComb.SphereKernel ContinuousBundle

universe u v

variable {G : Type u} [Group G]

/-- The composite of five commutative squares. -/
theorem comp_squares {C : Type*} [Category* C] {A₀ A₁ A₂ A₃ A₄ A₅ B₀ B₁ B₂ B₃ B₄ B₅ : C}
    {a₀ : A₀ ⟶ B₀} {a₁ : A₁ ⟶ B₁} {a₂ : A₂ ⟶ B₂} {a₃ : A₃ ⟶ B₃} {a₄ : A₄ ⟶ B₄} {a₅ : A₅ ⟶ B₅}
    {f₁ : A₀ ⟶ A₁} {f₂ : A₁ ⟶ A₂} {f₃ : A₂ ⟶ A₃} {f₄ : A₃ ⟶ A₄} {f₅ : A₄ ⟶ A₅}
    {g₁ : B₀ ⟶ B₁} {g₂ : B₁ ⟶ B₂} {g₃ : B₂ ⟶ B₃} {g₄ : B₃ ⟶ B₄} {g₅ : B₄ ⟶ B₅}
    (h₁ : a₀ ≫ g₁ = f₁ ≫ a₁) (h₂ : a₁ ≫ g₂ = f₂ ≫ a₂) (h₃ : a₂ ≫ g₃ = f₃ ≫ a₃)
    (h₄ : a₃ ≫ g₄ = f₄ ≫ a₄) (h₅ : a₄ ≫ g₅ = f₅ ≫ a₅) :
    a₀ ≫ g₁ ≫ g₂ ≫ g₃ ≫ g₄ ≫ g₅ = (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅) ≫ a₅ := by
  simp only [Category.assoc]
  rw [← h₅, ← Category.assoc f₄, ← h₄, Category.assoc, ← Category.assoc f₃, ← h₃, Category.assoc,
    ← Category.assoc f₂, ← h₂, Category.assoc, ← Category.assoc f₁, ← h₁, Category.assoc]

theorem ofOp_compression {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [FiniteDimensional ℂ H] {p b c : H →L[ℂ] H} (h : p ∘L b ∘L c ∘L p = p) {A B : FGModuleCat.{0} ℂ}
    {ι : A ⟶ FGModuleCat.of ℂ H} {π : FGModuleCat.of ℂ H ⟶ B} (hι : ι ≫ ofOp p = ι)
    (hπ : ofOp p ≫ π = π) : ι ≫ ofOp c ≫ ofOp b ≫ π = ι ≫ π := by
  have h1 : ofOp p ≫ ofOp c ≫ ofOp b ≫ ofOp p = ofOp p := congrArg ofOp h
  have h2 := congrArg (fun m ↦ ι ≫ m ≫ π) h1
  simp only [Category.assoc, hπ] at h2
  rwa [← Category.assoc, hι] at h2

theorem norm_apply_le_of_opNorm {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {R : C(Param, U) →L[ℂ] C(Param, U)} {c : ℝ} (h : ‖R‖ ≤ c) (φ : C(Param, U)) (s : Param) :
    ‖R φ s‖ ≤ c * ‖φ‖ :=
  ((R φ).norm_coe_le_norm s).trans ((R.le_opNorm φ).trans (by gcongr))

/-! ### The representation on the polynomials -/

section Representation

variable (V : FDRep ℂ G) (n : ℕ)

/-- The action of `g` on the coordinate space of a representation. -/
def coordAction (g : G) : CoordSpace V.V →L[ℂ] CoordSpace V.V := homOp V.V V.V (actionHom V g)

theorem coordAction_mul (g h : G) : coordAction V (g * h) = coordAction V g ∘L coordAction V h := by
  rw [coordAction, actionHom_mul, homOp_comp]
  rfl

theorem coordAction_one : coordAction V 1 = .id ℂ _ := by
  rw [coordAction, actionHom_one, homOp_id]

/-- The action of `g` on the homogeneous polynomials with coefficients in a representation. -/
def polyAction (g : G) :
    (Fin (n + 1) → CoordSpace V.V) →L[ℂ] (Fin (n + 1) → CoordSpace V.V) :=
  .pi fun k ↦ coordAction V g ∘L .proj k

theorem polyAction_apply (g : G) (h : Fin (n + 1) → CoordSpace V.V) (k : Fin (n + 1)) :
    polyAction V n g h k = coordAction V g (h k) := rfl

theorem polyAction_mul (g h : G) :
    polyAction V n (g * h) = polyAction V n g * polyAction V n h := by
  ext1 v
  funext k
  exact DFunLike.congr_fun (coordAction_mul V g h) (v k)

theorem polyAction_one : polyAction V n 1 = 1 := by
  ext1 v
  funext k
  exact DFunLike.congr_fun (coordAction_one V) (v k)

/-- The representation on the homogeneous polynomials of degree `n` with coefficients in `V`. -/
def polyRep : FDRep ℂ G := FDRep.of (V := Fin (n + 1) → CoordSpace V.V)
  { toFun g := (polyAction V n g).toLinearMap
    map_one' := by rw [polyAction_one]; rfl
    map_mul' g h := by rw [polyAction_mul]; rfl }

theorem actionHom_polyRep (g : G) : actionHom (polyRep V n) g = ofOp (polyAction V n g) := rfl

/-- The action of `g` on the functions with values in `V`. -/
def functionAction (g : G) : C(Param, CoordSpace V.V) →L[ℂ] C(Param, CoordSpace V.V) :=
  mulOp (.const _ (coordAction V g))

theorem functionAction_mul (g h : G) :
    functionAction V (g * h) = functionAction V g * functionAction V h := by
  ext1 φ
  ext1 s
  exact DFunLike.congr_fun (coordAction_mul V g h) (φ s)

theorem functionAction_one : functionAction V 1 = 1 := by
  ext1 φ
  ext1 s
  exact DFunLike.congr_fun (coordAction_one V) (φ s)

theorem functionAction_comp_evalPoly (g : G) :
    functionAction V g ∘L evalPoly _ n = evalPoly _ n ∘L polyAction V n g := by
  ext1 h
  ext1 s
  change coordAction V g (evalPoly _ n h s) = evalPoly _ n (polyAction V n g h) s
  rw [evalPoly_apply, evalPoly_apply, map_sum]
  simp only [map_smul, polyAction_apply]

theorem polyAction_comp_coeffPoly (g : G) :
    polyAction V n g ∘L coeffPoly _ n = coeffPoly _ n ∘L functionAction V g := by
  ext1 φ
  funext k
  change coordAction V g (∫ s, dualMonomial n k s • φ s) =
    ∫ s, dualMonomial n k s • coordAction V g (φ s)
  refine (ContinuousLinearMap.integral_comp_comm (coordAction V g)
    (φ := fun s ↦ dualMonomial n k s • φ s) (integrable_of_continuous
      ((continuous_dualMonomial n k).smul φ.continuous))).symm.trans ?_
  simp only [map_smul]

theorem evalAt_naturality (g : G) (s : Param) :
    evalAt _ n s ∘L polyAction V n g = coordAction V g ∘L evalAt _ n s := by
  ext1 h
  change evalAt _ n s (polyAction V n g h) = coordAction V g (evalAt _ n s h)
  rw [evalAt_apply, evalAt_apply, evalPoly_apply, evalPoly_apply, map_sum]
  simp only [map_smul, polyAction_apply]

theorem coeffAt_naturality (g : G) (s : Param) :
    coeffAt _ n s ∘L coordAction V g = polyAction V n g ∘L coeffAt _ n s := by
  ext1 u
  funext k
  exact (map_smul (coordAction V g) _ _).symm

theorem ofOp_evalAt_naturality (g : G) (s : Param) :
    ofOp (polyAction V n g) ≫ ofOp (evalAt _ n s) = ofOp (evalAt _ n s) ≫ ofOp (coordAction V g) :=
  congrArg ofOp (evalAt_naturality V n g s)

theorem ofOp_coeffAt_naturality (g : G) (s : Param) : ofOp (coordAction V g) ≫
    ofOp (coeffAt _ n s) = ofOp (coeffAt _ n s) ≫ ofOp (polyAction V n g) :=
  congrArg ofOp (coeffAt_naturality V n g s)

theorem actionHom_comp_coordHom (g : G) :
    actionHom V g ≫ coordHom V.V = coordHom V.V ≫ ofOp (coordAction V g) := by
  refine FGModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
  exact (homOp_apply (actionHom V g) v).symm

theorem ofOp_comp_coordInv (g : G) :
    ofOp (coordAction V g) ≫ coordInv V.V = coordInv V.V ≫ actionHom V g := by
  refine FGModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
  exact (coordEquiv V.V).symm_apply_apply _

end Representation

variable {X : Type v} [TopologicalSpace X] [MulAction G X]

/-! ### The multiplication operators of a bundle -/

section Existence

variable (E : ContinuousBundle G (SphereProd G X))

/-- The idempotent of the bundle `E` in coordinates, as a function on `X × [0,1]²`. -/
def idemOp : C(X × Param, CoordSpace E.ambient.V →L[ℂ] CoordSpace E.ambient.V) :=
  ⟨fun p ↦ homOp _ _ (idemFun E (spherePt G p.1 p.2)),
    continuous_linear_comp ((matrixContinuous_idemFun E).pull continuous_spherePt) _⟩

theorem idemOp_apply (x : X) (s : Param) :
    idemOp E (x, s) = homOp _ _ (idemFun E (spherePt G x s)) := rfl

theorem familyOp_idemOp_mul_self (x : X) :
    familyOp (idemOp E) x * familyOp (idemOp E) x = familyOp (idemOp E) x := by
  ext1 φ
  ext1 s
  change (idemOp E (x, s) ∘L idemOp E (x, s)) (φ s) = idemOp E (x, s) (φ s)
  rw [idemOp_apply, ← homOp_comp, idemFun_idem]

theorem familyOp_idemOp_naturality (g : G) (x : X) :
    familyOp (idemOp E) (g • x) * functionAction E.ambient g =
      functionAction E.ambient g * familyOp (idemOp E) x := by
  ext1 φ
  ext1 s
  change (idemOp E (g • x, s) ∘L coordAction E.ambient g) (φ s) =
    (coordAction E.ambient g ∘L idemOp E (x, s)) (φ s)
  rw [idemOp_apply, idemOp_apply, coordAction, ← homOp_comp, ← homOp_comp, ← smul_spherePt]
  exact congrArg (fun m ↦ homOp _ _ m (φ s)) (ambientFun_naturality (𝟙 E) g (spherePt G x s))

/-- The commutator of the projection onto the polynomials of degree `n` and the idempotent. -/
def idemCommutator (n : ℕ) (x : X) :
    C(Param, CoordSpace E.ambient.V) →L[ℂ] C(Param, CoordSpace E.ambient.V) :=
  (evalPoly _ n ∘L coeffPoly _ n) * familyOp (idemOp E) x -
    familyOp (idemOp E) x * (evalPoly _ n ∘L coeffPoly _ n)

/-- The idempotent on the polynomials of degree `n` which defines the index bundle. -/
def polyIdem (n : ℕ) (x : X) : (Fin (n + 1) → CoordSpace E.ambient.V) →L[ℂ]
    (Fin (n + 1) → CoordSpace E.ambient.V) :=
  compressedIdem (evalPoly _ n) (coeffPoly _ n) (familyOp (idemOp E) x)

/-- The inverse of the compression of the idempotent of `E` on the range of `polyIdem`. -/
def polyInv (n : ℕ) (x : X) : (Fin (n + 1) → CoordSpace E.ambient.V) →L[ℂ]
    (Fin (n + 1) → CoordSpace E.ambient.V) :=
  compressedInv (evalPoly _ n) (coeffPoly _ n) (familyOp (idemOp E) x)

variable [CompactSpace X]

/-- A bound of the norms of the multiplication operators of the idempotent of `E`. -/
def idemBound : ℝ := ‖idemOp E‖ + 1

theorem one_le_idemBound : 1 ≤ idemBound E := le_add_of_nonneg_left (norm_nonneg (idemOp E))

theorem norm_familyOp_idemOp_le (x : X) : ‖familyOp (idemOp E) x‖ ≤ idemBound E :=
  (norm_familyOp_le (idemOp E) x).trans (le_add_of_nonneg_right zero_le_one)

section Small

variable {E} {n : ℕ} {δ : ℝ} (hδ : ∀ x, ‖idemCommutator E n x‖ ≤ δ)
  (hs : 57600 * idemBound E ^ 4 * δ ≤ 1)

include hδ hs

theorem polyIdem_comp_self (x : X) : polyIdem E n x ∘L polyIdem E n x = polyIdem E n x :=
  compressedIdem_comp_self (coeffPoly_comp_evalPoly n) (familyOp_idemOp_mul_self E x)
    (one_le_idemBound E) (norm_evalPoly_comp_coeffPoly_le n)
    (norm_familyOp_idemOp_le E x) (hδ x)
    (compression_bounds (coeffPoly_comp_evalPoly n) (familyOp_idemOp_mul_self E x)
      (one_le_idemBound E) (norm_evalPoly_comp_coeffPoly_le n)
      (norm_familyOp_idemOp_le E x) (hδ x) hs).1

theorem polyIdem_comp_polyInv (x : X) : polyIdem E n x ∘L polyInv E n x = polyInv E n x :=
  idem_mul_compressedInv (coeffPoly_comp_evalPoly n) (familyOp_idemOp_mul_self E x)
    (one_le_idemBound E) (norm_evalPoly_comp_coeffPoly_le n)
    (norm_familyOp_idemOp_le E x) (hδ x) hs

theorem polyInv_comp_compression (x : X) : polyIdem E n x ∘L polyInv E n x ∘L
    (coeffPoly _ n ∘L familyOp (idemOp E) x ∘L evalPoly _ n) ∘L polyIdem E n x =
      polyIdem E n x := by
  have h1 := compressedInv_mul_compression (coeffPoly_comp_evalPoly n)
    (familyOp_idemOp_mul_self E x) (one_le_idemBound E)
    (norm_evalPoly_comp_coeffPoly_le n)
    (norm_familyOp_idemOp_le E x) (hδ x) hs
  have h2 := compressedInv_mul_idem (coeffPoly_comp_evalPoly n)
    (familyOp_idemOp_mul_self E x) (one_le_idemBound E)
    (norm_evalPoly_comp_coeffPoly_le n)
    (norm_familyOp_idemOp_le E x) (hδ x) hs
  rw [← mul_assoc, h2] at h1
  calc _ = (polyIdem E n x ∘L polyInv E n x) ∘L
        (coeffPoly _ n ∘L familyOp (idemOp E) x ∘L evalPoly _ n) ∘L polyIdem E n x := rfl
    _ = _ := by rw [polyIdem_comp_polyInv hδ hs]; exact h1

theorem compression_defect_lt (x : X) :
    ‖(evalPoly _ n ∘L coeffPoly _ n) * familyOp (idemOp E) x * (evalPoly _ n ∘L coeffPoly _ n) *
      ((evalPoly _ n ∘L coeffPoly _ n) * familyOp (idemOp E) x *
        (evalPoly _ n ∘L coeffPoly _ n)) -
      (evalPoly _ n ∘L coeffPoly _ n) * familyOp (idemOp E) x *
        (evalPoly _ n ∘L coeffPoly _ n)‖ < 1 / 6 := by
  have h1 := norm_compression_defect_le (coeffPoly_comp_evalPoly n) (familyOp_idemOp_mul_self E x)
    (one_le_idemBound E) (norm_evalPoly_comp_coeffPoly_le n)
    (norm_familyOp_idemOp_le E x) (hδ x)
  have h2 := (compression_bounds (coeffPoly_comp_evalPoly n) (familyOp_idemOp_mul_self E x)
    (one_le_idemBound E) (norm_evalPoly_comp_coeffPoly_le n)
    (norm_familyOp_idemOp_le E x) (hδ x) hs).1
  exact h1.trans_lt (by linarith)

theorem continuous_polyIdem : Continuous (polyIdem E n) :=
  continuous_compressedIdem (continuous_familyOp _) (compression_defect_lt hδ hs)

theorem continuous_polyInv : Continuous (polyInv E n) :=
  continuous_compressedInv (continuous_familyOp _) (continuous_polyIdem hδ hs) fun x ↦
    isUnit_compressedUnit (coeffPoly_comp_evalPoly n) (familyOp_idemOp_mul_self E x)
      (one_le_idemBound E) (norm_evalPoly_comp_coeffPoly_le n)
      (norm_familyOp_idemOp_le E x) (hδ x) hs

theorem polyIdem_naturality (g : G) (x : X) :
    polyIdem E n (g • x) * polyAction E.ambient n g =
      polyAction E.ambient n g * polyIdem E n x := by
  refine compressedIdem_natural (a := functionAction E.ambient g)
    (a' := functionAction E.ambient g⁻¹) ?_ ?_ (functionAction_comp_evalPoly _ n g)
    (polyAction_comp_coeffPoly _ n g) (familyOp_idemOp_naturality E g x)
    (compression_defect_lt hδ hs x)
  · rw [← functionAction_mul, mul_inv_cancel, functionAction_one]
  · rw [← functionAction_mul, inv_mul_cancel, functionAction_one]

theorem polyInv_naturality (g : G) (x : X) :
    polyInv E n (g • x) * polyAction E.ambient n g =
      polyAction E.ambient n g * polyInv E n x := by
  refine compressedInv_natural (a := functionAction E.ambient g)
    (r' := polyAction E.ambient n g⁻¹) ?_ ?_ (functionAction_comp_evalPoly _ n g)
    (polyAction_comp_coeffPoly _ n g) (familyOp_idemOp_naturality E g x)
    (polyIdem_naturality hδ hs g x)
  · rw [← polyAction_mul, mul_inv_cancel, polyAction_one]
  · rw [← polyAction_mul, inv_mul_cancel, polyAction_one]

/-! ### The index bundle -/

omit [CompactSpace X] hδ hs in
theorem coeffPoly_familyOp_evalPoly (x : X) :
    coeffPoly _ n ∘L familyOp (idemOp E) x ∘L evalPoly _ n =
      ∫ s, coeffAt _ n s ∘L idemOp E (x, s) ∘L evalAt _ n s := by
  have hc : Continuous fun s ↦ coeffAt _ n s ∘L idemOp E (x, s) ∘L evalAt _ n s :=
    (continuous_coeffAt n).clm_comp (((idemOp E).continuous.comp
      (Continuous.prodMk_right x)).clm_comp (continuous_evalAt n))
  ext1 h
  rw [ContinuousLinearMap.integral_apply (integrable_of_continuous hc)]
  refine (coeffPoly_eq_integral n _).trans (integral_congr_ae (.of_forall fun s ↦ ?_))
  change coeffAt _ n s (idemOp E (x, s) (evalPoly _ n h s)) =
    coeffAt _ n s (idemOp E (x, s) (evalAt _ n s h))
  rw [evalAt_apply]

/-- The bundle which is the image of the idempotent `polyIdem E n`. -/
theorem exists_image_polyIdem : ∃ (F : ContinuousBundle G X)
    (ι : X → (F.ambient.V ⟶ FGModuleCat.of ℂ (Fin (n + 1) → CoordSpace E.ambient.V)))
    (π : X → (FGModuleCat.of ℂ (Fin (n + 1) → CoordSpace E.ambient.V) ⟶ F.ambient.V)),
    MatrixContinuous ι ∧ MatrixContinuous π ∧
    (∀ g x, actionHom F.ambient g ≫ ι (g • x) = ι x ≫ ofOp (polyAction E.ambient n g)) ∧
    (∀ g x, ofOp (polyAction E.ambient n g) ≫ π (g • x) = π x ≫ actionHom F.ambient g) ∧
    (∀ x, idemFun F x ≫ ι x = ι x) ∧ (∀ x, π x ≫ idemFun F x = π x) ∧
    (∀ x, ι x ≫ π x = idemFun F x) ∧ ∀ x, π x ≫ ι x = ofOp (polyIdem E n x) := by
  let T : ContinuousBundle G X := (trivial G X).obj (polyRep E.ambient n)
  have hT (x : X) : idemFun T x = 𝟙 _ := by
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.id_comp]
    rfl
  let e : T ⟶ T := homOfAmbientFun (E := T) (F := T) (fun x ↦ ofOp (polyIdem E n x))
    (fun g x ↦ congrArg ofOp (polyIdem_naturality hδ hs g x))
    (matrixContinuous_ofOp (continuous_polyIdem hδ hs))
  have he (x : X) : ambientFun e x = ofOp (polyIdem E n x) :=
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

theorem ofOp_polyInv_naturality (g : G) (x : X) : ofOp (polyAction E.ambient n g) ≫
    ofOp (polyInv E n (g • x)) = ofOp (polyInv E n x) ≫ ofOp (polyAction E.ambient n g) :=
  congrArg ofOp (polyInv_naturality hδ hs g x)

end Small

section Maps

variable {F : ContinuousBundle G X} {n : ℕ}

omit [CompactSpace X] in
theorem integral_evalAt_coeffAt (x : X) {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] (b : (Fin (n + 1) → CoordSpace E.ambient.V) →L[ℂ] B)
    (ι : F.ambient.V ⟶ FGModuleCat.of ℂ (Fin (n + 1) → CoordSpace E.ambient.V))
    (π : FGModuleCat.of ℂ B ⟶ F.ambient.V) :
    fibreIntegral (fun s ↦ (ι ≫ ofOp (evalAt _ n s) ≫ coordInv E.ambient.V ≫
      idemFun E (spherePt G x s)) ≫ idemFun E (spherePt G x s) ≫ coordHom E.ambient.V ≫
        ofOp (coeffAt _ n s) ≫ ofOp b ≫ π) =
      ι ≫ ofOp (coeffPoly _ n ∘L familyOp (idemOp E) x ∘L evalPoly _ n) ≫ ofOp b ≫ π := by
  let A (s : Param) := coeffAt _ n s ∘L idemOp E (x, s) ∘L evalAt _ n s
  have hA : Continuous A := (continuous_coeffAt n).clm_comp (((idemOp E).continuous.comp
    (Continuous.prodMk_right x)).clm_comp (continuous_evalAt n))
  have h1 (s : Param) : (ι ≫ ofOp (evalAt _ n s) ≫ coordInv E.ambient.V ≫
      idemFun E (spherePt G x s)) ≫ idemFun E (spherePt G x s) ≫ coordHom E.ambient.V ≫
        ofOp (coeffAt _ n s) ≫ ofOp b ≫ π = (sandwich ι (ofOp b ≫ π) ∘ₗ ofOp) (A s) := by
    change _ = ι ≫ (ofOp (evalAt _ n s) ≫ (coordInv E.ambient.V ≫ idemFun E (spherePt G x s) ≫
      coordHom E.ambient.V) ≫ ofOp (coeffAt _ n s)) ≫ ofOp b ≫ π
    simp only [Category.assoc]
    rw [← Category.assoc (idemFun E _) (idemFun E _), idemFun_idem]
  rw [show (fun s ↦ _) = _ from funext h1, fibreIntegral_linear hA, coeffPoly_familyOp_evalPoly]
  rfl

omit [CompactSpace X] in
theorem homOp_kernel (x : X) (s t : Param)
    (b q : (Fin (n + 1) → CoordSpace E.ambient.V) →L[ℂ] (Fin (n + 1) → CoordSpace E.ambient.V))
    (ι : F.ambient.V ⟶ FGModuleCat.of ℂ (Fin (n + 1) → CoordSpace E.ambient.V))
    (π : FGModuleCat.of ℂ (Fin (n + 1) → CoordSpace E.ambient.V) ⟶ F.ambient.V)
    (h : π ≫ ι = ofOp q) :
    homOp _ _ ((idemFun E (spherePt G x t) ≫ coordHom E.ambient.V ≫ ofOp (coeffAt _ n t) ≫
        ofOp b ≫ π) ≫
      ι ≫ ofOp (evalAt _ n s) ≫ coordInv E.ambient.V ≫ idemFun E (spherePt G x s)) =
      idemOp E (x, s) ∘L evalAt _ n s ∘L (q ∘L b) ∘L coeffAt _ n t ∘L idemOp E (x, t) := by
  have h1 : (idemFun E (spherePt G x t) ≫ coordHom E.ambient.V ≫ ofOp (coeffAt _ n t) ≫
        ofOp b ≫ π) ≫
      ι ≫ ofOp (evalAt _ n s) ≫ coordInv E.ambient.V ≫ idemFun E (spherePt G x s) =
        idemFun E (spherePt G x t) ≫ (coordHom E.ambient.V ≫
          ofOp (evalAt _ n s ∘L (q ∘L b) ∘L coeffAt _ n t) ≫ coordInv E.ambient.V) ≫
            idemFun E (spherePt G x s) := by
    change _ = idemFun E (spherePt G x t) ≫ (coordHom E.ambient.V ≫ ((ofOp (coeffAt _ n t) ≫
          ofOp b ≫ ofOp q) ≫ ofOp (evalAt _ n s)) ≫
            coordInv E.ambient.V) ≫ idemFun E (spherePt G x s)
    rw [← h]
    simp only [Category.assoc]
  rw [h1, homOp_comp, homOp_comp, homOp_coordHom_comp]
  rfl

end Maps

section Small

variable {E} {n : ℕ} {δ : ℝ} (hδ : ∀ x, ‖idemCommutator E n x‖ ≤ δ)
  (hs : 57600 * idemBound E ^ 4 * δ ≤ 1)

include hδ hs

/-- If the commutator is small, there is an index presentation of `E` with the kernel
`e(x, s) b(x) e(x, t)`, where `b(x)` is the operator `polyInv E n x` between the polynomials. -/
theorem exists_indexDatum_of_small : ∃ (F : ContinuousBundle G X) (D : IndexDatum E F),
    ∀ x s t, homOp _ _ (D.kernelFun x s t) = idemOp E (x, s) ∘L evalAt _ n s ∘L
      polyInv E n x ∘L coeffAt _ n t ∘L idemOp E (x, t) := by
  obtain ⟨F, ι, π, hιc, hπc, hιg, hπg, hι, hπ, hιπ, hπι⟩ := exists_image_polyIdem hδ hs
  have hcE : MatrixContinuous fun p : X × Param ↦ idemFun E (spherePt G p.1 p.2) :=
    (matrixContinuous_idemFun E).pull continuous_spherePt
  let D : IndexDatum E F :=
    { incl := fun x s ↦ ι x ≫ ofOp (evalAt _ n s) ≫ coordInv E.ambient.V ≫
        idemFun E (spherePt G x s)
      retr := fun x s ↦ idemFun E (spherePt G x s) ≫ coordHom E.ambient.V ≫
        ofOp (coeffAt _ n s) ≫ ofOp (polyInv E n x) ≫ π x
      continuous_incl := (hιc.pull continuous_fst).comp
        (((matrixContinuous_ofOp (continuous_evalAt n)).pull continuous_snd).comp
          ((MatrixContinuous.const (coordInv E.ambient.V)).comp hcE))
      continuous_retr := hcE.comp ((MatrixContinuous.const (coordHom E.ambient.V)).comp
        (((matrixContinuous_ofOp (continuous_coeffAt n)).pull continuous_snd).comp
          (((matrixContinuous_ofOp (continuous_polyInv hδ hs)).pull continuous_fst).comp
            (hπc.pull continuous_fst))))
      smul_incl := fun g x s ↦ by
        have h1 := comp_squares (hιg g x) (ofOp_evalAt_naturality E.ambient n g s)
          (ofOp_comp_coordInv E.ambient g) (ambientFun_naturality (𝟙 E) g (spherePt G x s))
          ((Category.comp_id _).trans (Category.id_comp _).symm)
        simp only [Category.comp_id] at h1
        exact h1
      smul_retr := fun g x s ↦ comp_squares (ambientFun_naturality (𝟙 E) g (spherePt G x s))
        (actionHom_comp_coordHom E.ambient g) (ofOp_coeffAt_naturality E.ambient n g s)
        (ofOp_polyInv_naturality hδ hs g x) (hπg g x)
      idem_incl := fun x s ↦ by rw [← Category.assoc, hι]
      incl_idem := fun x s ↦ by simp only [Category.assoc, idemFun_idem]
      idem_retr := fun x s ↦ by rw [← Category.assoc, idemFun_idem]
      retr_idem := fun x s ↦ by simp only [Category.assoc, hπ]
      integral_eq := fun x ↦ by
        have hιp : ι x ≫ ofOp (polyIdem E n x) = ι x := by
          rw [← hπι, ← Category.assoc, hιπ, hι]
        have hpπ : ofOp (polyIdem E n x) ≫ π x = π x := by
          rw [← hπι, Category.assoc, hιπ, hπ]
        rw [integral_evalAt_coeffAt, ← hιπ x]
        exact ofOp_compression (polyInv_comp_compression hδ hs x) hιp hpπ }
  refine ⟨F, D, fun x s t ↦ ?_⟩
  refine (homOp_kernel E x s t (polyInv E n x) (polyIdem E n x) (ι x) (π x) (hπι x)).trans ?_
  rw [polyIdem_comp_polyInv hδ hs]

theorem norm_integral_defect_le (x : X) (s : Param) (φ : C(Param, CoordSpace E.ambient.V))
    {K : Param → (E.ambient.V ⟶ E.ambient.V)}
    (hK : ∀ t, homOp _ _ (K t) = idemOp E (x, s) ∘L evalAt _ n s ∘L
      polyInv E n x ∘L coeffAt _ n t ∘L idemOp E (x, t)) :
    ‖∫ t, homOp _ _ (K t - kernel n s t • IndexMaps.modelFun E x s t) (φ t)‖ ≤
      60000 * idemBound E ^ 6 * δ * ‖φ‖ := by
  have h1 (t : Param) : homOp _ _ (K t - kernel n s t • IndexMaps.modelFun E x s t) =
      idemOp E (x, s) ∘L evalAt _ n s ∘L polyInv E n x ∘L coeffAt _ n t ∘L idemOp E (x, t) -
        kernel n s t • (idemOp E (x, s) ∘L idemOp E (x, t)) := by
    have h3 : homOp _ _ (IndexMaps.modelFun E x s t) = idemOp E (x, s) ∘L idemOp E (x, t) :=
      homOp_comp _ _
    rw [← h3, ← hK]
    exact (map_sub (homOp _ _) _ _).trans
      (congrArg (homOp _ _ (K t) - ·) (map_smul (homOp _ _) (kernel n s t) _))
  simp only [h1]
  have h3 := integral_kernel_sub_apply n ((idemOp E).curry x) (polyInv E n x) φ s
  simp only [ContinuousMap.curry_apply] at h3
  rw [h3]
  have h2 := norm_compressedInv_sub_le (coeffPoly_comp_evalPoly n) (familyOp_idemOp_mul_self E x)
    (one_le_idemBound E) (norm_evalPoly_comp_coeffPoly_le n) (norm_familyOp_idemOp_le E x)
    (hδ x) hs
  rw [show mulOp ((idemOp E).curry x) = familyOp (idemOp E) x from rfl]
  rw [show compressedInv _ _ (familyOp (idemOp E) x) = polyInv E n x from rfl] at h2
  exact norm_apply_le_of_opNorm h2 φ s

end Small

/-- The index presentation by the zero bundle, with zero maps. -/
def zeroDatum {F : ContinuousBundle G X} (hF : IsZero F) : IndexDatum E F where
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

theorem exists_indexDatum (n : ℕ) : ∃ (F : ContinuousBundle G X) (D : IndexDatum E F),
    ∀ δ : ℝ, (∀ x, ‖idemCommutator E n x‖ ≤ δ) → 57600 * idemBound E ^ 4 * δ ≤ 1 →
      ∀ x s t, homOp _ _ (D.kernelFun x s t) = idemOp E (x, s) ∘L evalAt _ n s ∘L
        polyInv E n x ∘L coeffAt _ n t ∘L idemOp E (x, t) := by
  by_cases h : ∃ δ : ℝ, (∀ x, ‖idemCommutator E n x‖ ≤ δ) ∧ 57600 * idemBound E ^ 4 * δ ≤ 1
  · obtain ⟨δ, h1, h2⟩ := h
    obtain ⟨F, D, hD⟩ := exists_indexDatum_of_small h1 h2
    exact ⟨F, D, fun _ _ _ ↦ hD⟩
  · obtain ⟨F, hF⟩ := (inferInstance : HasZeroObject (ContinuousBundle G X)).zero
    exact ⟨F, zeroDatum E hF, fun δ h1 h2 ↦ (h ⟨δ, h1, h2⟩).elim⟩

/-- **Existence of index sequences.** Each bundle over `X × S²`, `X` compact, has an index
sequence. -/
theorem exists_isIndex : ∃ F : ℕ → ContinuousBundle G X, IsIndex E F := by
  choose F D hD using exists_indexDatum E
  refine ⟨F, D, continuous_indexDefect D, fun l ε hε ↦ ?_⟩
  obtain ⟨c, hc, hl⟩ := exists_bound_linearForm l
  let d := (Module.finrank ℂ E.ambient.V : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hC : 0 < idemBound E := one_pos.trans_le (one_le_idemBound E)
  -- a bound for the commutators for which the defect is at most `ε`
  let δ := min (1 / (57600 * idemBound E ^ 4)) (ε / (60000 * idemBound E ^ 6 * (c * (d * d) + 1)))
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have h1 : 57600 * idemBound E ^ 4 * δ ≤ 1 := by
    have h2 : δ ≤ 1 / (57600 * idemBound E ^ 4) := min_le_left _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at h2
  have h2 : c * (d * (d * (60000 * idemBound E ^ 6 * δ))) ≤ ε := by
    have h3 : δ ≤ ε / (60000 * idemBound E ^ 6 * (c * (d * d) + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    have h4 : 0 ≤ 60000 * idemBound E ^ 6 * δ := by positivity
    nlinarith
  have hinv (x : X) (s t : Param) (h : ‖pairing s t‖ = 1) :
      idemOp E (x, s) = idemOp E (x, t) := by
    rw [idemOp_apply, idemOp_apply, spherePt_eq h x]
  filter_upwards [eventually_norm_commutator_le (idemOp E) hinv hδ0] with n hn x s
  exact (integral_norm_linearForm_le (continuous_indexDefect D n x s) hc (by positivity) hl
    fun φ ↦ norm_integral_defect_le hn h1 x s φ
      (hD n δ hn h1 x s)).trans h2

end Existence

end TopComb.BurnsideRing

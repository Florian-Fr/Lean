module

public import TopComb.TransformationGroups.SigmaSpaceOrbit

/-!
# Rotations of `ℝⁿ⁺¹` attached to the points of `S^{n-1} × Dⁿ`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Exercise V.7
(p. 295). Let `O(n) ⊆ O(n + 1)` be the isotropy group of `e₀` (acting on the last `n`
coordinates, `TopComb.stabilizerSphereMulEquiv`), and regard `ℝⁿ` as `e₀^⊥ ⊆ ℝⁿ⁺¹`
(`TopComb.zeroCons`). To a point `(x, y) ∈ S^{n-1} × Dⁿ` with `a = x · y` and
`c = √(1 - |y|²)` we attach the rotation

  `R(x, y) v = v - 2 s₀ x + (4 a s₀ - 2 s₁ + 2 c s₂) y + (-4 a c s₀ + 2 c s₁ - 2 c² s₂) e₀`,

`s₀ = x · v`, `s₁ = y · v`, `s₂ = e₀ · v` (`TopComb.crossTwistMap`). In the frame `x`, `u`,
`e₀`, where `y = a x + b u`, it is the rotation of the unit quaternion `(a, (0, c, b))`.

* `TopComb.isometryOrth`: the orthogonal matrix of a linear isometry of `ℝᵐ`, continuous in
  continuous families (`TopComb.continuous_isometryOrth`).
* `TopComb.twistRotation`: `R(x, y) ∈ O(n + 1)`, continuous on `S^{n-1} × Dⁿ`
  (`TopComb.continuous_twistRotation`) and equivariant: `R(h(x, y)) = h R(x, y) h⁻¹` for `h` in
  `O(n) ⊆ O(n + 1)` (`TopComb.twistRotation_smul`).
* On the torus `S^{n-1} × S^{n-1}` (`c = 0`), `R(x, y)` lies in `O(n)` and acts on `(x, y)` as the
  rotation by twice the angle from `x` to `y` in their plane, that is, as `φ⁻²`, where
  `φ(x, y) = (θ_x(y), x)` (`TopComb.twistRotation_mem_stabilizer`,
  `TopComb.stabilizerSphereMulEquiv_twistRotation_smul`), and `R(x, y)⁻¹` acts as `φ²`
  (`TopComb.stabilizerSphereMulEquiv_twistRotation_inv_smul`).
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

open scoped RealInnerProductSpace

namespace TopComb

/-! ### Orthogonal matrices of linear isometries -/

section IsometryMatrix

variable {m : ℕ}

/-- **The orthogonal matrix of a linear isometry of `ℝᵐ`.** -/
def isometryOrth (L : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    orthogonalGroup (Fin m) ℝ :=
  (exists_orthogonalGroup_smul_eq (L.toLinearIsometryEquiv rfl)).choose

theorem isometryOrth_smul (L : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) : isometryOrth L • v = L v :=
  (exists_orthogonalGroup_smul_eq (L.toLinearIsometryEquiv rfl)).choose_spec v

theorem isometryOrth_apply (L : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (i j : Fin m) :
    (isometryOrth L : Matrix (Fin m) (Fin m) ℝ) i j = (L (EuclideanSpace.single j 1)).ofLp i := by
  rw [← isometryOrth_smul, ofLp_orthogonalGroup_smul]
  change _ = ((isometryOrth L : Matrix (Fin m) (Fin m) ℝ) *ᵥ (Pi.single j 1 : Fin m → ℝ)) i
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

/-- **A continuous family of linear isometries gives a continuous family of orthogonal
matrices.** -/
theorem continuous_isometryOrth {Z : Type*} [TopologicalSpace Z]
    {L : Z → EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)}
    (hL : ∀ v, Continuous fun z => L z v) : Continuous fun z => isometryOrth (L z) := by
  refine continuous_induced_rng.2 (continuous_matrix fun i j => ?_)
  change Continuous fun z => (isometryOrth (L z) : Matrix (Fin m) (Fin m) ℝ) i j
  simp only [isometryOrth_apply]
  exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp (hL _))

end IsometryMatrix

/-! ### The map `R(x, y)` on an inner product space -/

section TwistMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The rotation of the unit quaternion `(a, (0, c, b))`** in the frame `X`, `u`, `E`, where
`Y = a X + b u`: `v ↦ v - 2 s₀ X + (4 a s₀ - 2 s₁ + 2 c s₂) Y + (-4 a c s₀ + 2 c s₁ - 2 c² s₂) E`
with `s₀ = X · v`, `s₁ = Y · v`, `s₂ = E · v`. -/
def crossTwistMap (X Y E : V) (a c : ℝ) (v : V) : V :=
  v + (-2 * ⟪X, v⟫) • X + (4 * a * ⟪X, v⟫ - 2 * ⟪Y, v⟫ + 2 * c * ⟪E, v⟫) • Y +
    (-4 * a * c * ⟪X, v⟫ + 2 * c * ⟪Y, v⟫ - 2 * c ^ 2 * ⟪E, v⟫) • E

theorem crossTwistMap_add (X Y E : V) (a c : ℝ) (v w : V) :
    crossTwistMap X Y E a c (v + w) = crossTwistMap X Y E a c v + crossTwistMap X Y E a c w := by
  simp only [crossTwistMap, inner_add_right]
  module

theorem crossTwistMap_smul (X Y E : V) (a c t : ℝ) (v : V) :
    crossTwistMap X Y E a c (t • v) = t • crossTwistMap X Y E a c v := by
  simp only [crossTwistMap, real_inner_smul_right]
  module

variable {X Y E : V} {a c : ℝ}

/-- **`R(x, y)` is an isometry** when `|X| = 1`, `X · Y = a`, `|Y|² = 1 - c²`, and `E` is a unit
vector orthogonal to `X` and `Y`. -/
theorem inner_crossTwistMap_self (hXX : ⟪X, X⟫ = 1) (hXY : ⟪X, Y⟫ = a) (hYY : ⟪Y, Y⟫ = 1 - c ^ 2)
    (hEX : ⟪E, X⟫ = 0) (hEY : ⟪E, Y⟫ = 0) (hEE : ⟪E, E⟫ = 1) (v : V) :
    ⟪crossTwistMap X Y E a c v, crossTwistMap X Y E a c v⟫ = ⟪v, v⟫ := by
  have hYX : ⟪Y, X⟫ = a := by rw [real_inner_comm, hXY]
  have hXE : ⟪X, E⟫ = 0 := by rw [real_inner_comm, hEX]
  have hYE : ⟪Y, E⟫ = 0 := by rw [real_inner_comm, hEY]
  have hvX : ⟪v, X⟫ = ⟪X, v⟫ := real_inner_comm _ _
  have hvY : ⟪v, Y⟫ = ⟪Y, v⟫ := real_inner_comm _ _
  have hvE : ⟪v, E⟫ = ⟪E, v⟫ := real_inner_comm _ _
  simp only [crossTwistMap, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hXX, hXY, hYX, hYY, hEX, hEY, hXE, hYE, hEE, hvX, hvY, hvE]
  ring

theorem norm_crossTwistMap (hXX : ⟪X, X⟫ = 1) (hXY : ⟪X, Y⟫ = a) (hYY : ⟪Y, Y⟫ = 1 - c ^ 2)
    (hEX : ⟪E, X⟫ = 0) (hEY : ⟪E, Y⟫ = 0) (hEE : ⟪E, E⟫ = 1) (v : V) :
    ‖crossTwistMap X Y E a c v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
    inner_crossTwistMap_self hXX hXY hYY hEX hEY hEE]

/-- On the torus (`c = 0`), `R(x, y)` fixes `E`. -/
theorem crossTwistMap_E (hEX : ⟪E, X⟫ = 0) (hEY : ⟪E, Y⟫ = 0) (hEE : ⟪E, E⟫ = 1) :
    crossTwistMap X Y E a 0 E = E := by
  have hXE : ⟪X, E⟫ = 0 := by rw [real_inner_comm, hEX]
  have hYE : ⟪Y, E⟫ = 0 := by rw [real_inner_comm, hEY]
  simp only [crossTwistMap, hXE, hYE, hEE]
  module

/-- On the torus, `R(x, y) x = θ_y(x) = 2 a y - x`. -/
theorem crossTwistMap_X (hXX : ⟪X, X⟫ = 1) (hYX : ⟪Y, X⟫ = a) (hEX : ⟪E, X⟫ = 0) :
    crossTwistMap X Y E a 0 X = (2 * a) • Y - X := by
  simp only [crossTwistMap, hXX, hYX, hEX]
  module

/-- On the torus, `R(x, y) y = θ_{θ_y(x)}(y) = 2 a (2 a y - x) - y`. -/
theorem crossTwistMap_Y (hXY : ⟪X, Y⟫ = a) (hYY : ⟪Y, Y⟫ = 1) (hEY : ⟪E, Y⟫ = 0) :
    crossTwistMap X Y E a 0 Y = (2 * a) • ((2 * a) • Y - X) - Y := by
  simp only [crossTwistMap, hXY, hYY, hEY]
  module

/-- On the torus, `R(x, y)` maps `θ_x(y) = 2 a x - y` to `y`. -/
theorem crossTwistMap_thetaX (hXX : ⟪X, X⟫ = 1) (hXY : ⟪X, Y⟫ = a) (hYX : ⟪Y, X⟫ = a)
    (hYY : ⟪Y, Y⟫ = 1) (hEX : ⟪E, X⟫ = 0) (hEY : ⟪E, Y⟫ = 0) :
    crossTwistMap X Y E a 0 ((2 * a) • X - Y) = Y := by
  simp only [crossTwistMap, inner_sub_right, real_inner_smul_right, hXX, hXY, hYX, hYY, hEX, hEY]
  module

/-- On the torus, `R(x, y)` maps `θ_{θ_x(y)}(x) = 2 a (2 a x - y) - x` to `x`. -/
theorem crossTwistMap_thetaThetaX (hXX : ⟪X, X⟫ = 1) (hXY : ⟪X, Y⟫ = a) (hYX : ⟪Y, X⟫ = a)
    (hYY : ⟪Y, Y⟫ = 1) (hEX : ⟪E, X⟫ = 0) (hEY : ⟪E, Y⟫ = 0) :
    crossTwistMap X Y E a 0 ((2 * a) • ((2 * a) • X - Y) - X) = X := by
  simp only [crossTwistMap, inner_sub_right, real_inner_smul_right, hXX, hXY, hYX, hYY, hEX, hEY]
  module

end TwistMap

theorem orthogonalGroup_smul_crossTwistMap {m : ℕ} (A : orthogonalGroup (Fin m) ℝ)
    (X Y E : EuclideanSpace ℝ (Fin m)) (a c : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    A • crossTwistMap X Y E a c v = crossTwistMap (A • X) (A • Y) (A • E) a c (A • v) := by
  simp only [crossTwistMap, inner_orthogonalGroup_smul, smul_add]
  rw [smul_comm A _ X, smul_comm A _ Y, smul_comm A _ E]

/-- Elements of `O(m)` with the same action are equal. -/
theorem orthogonalGroup_eq_of_smul {m : ℕ} {A B : orthogonalGroup (Fin m) ℝ}
    (h : ∀ v : EuclideanSpace ℝ (Fin m), A • v = B • v) : A = B :=
  inv_mul_eq_one.1 (orthogonalGroup_eq_one_of_smul fun v => by rw [mul_smul, ← h, inv_smul_smul])

/-! ### `ℝⁿ` as `e₀^⊥ ⊆ ℝⁿ⁺¹` -/

section ConsZero

variable {n : ℕ}

/-- The vector `(0, v) ∈ ℝⁿ⁺¹` of `v ∈ ℝⁿ`. -/
def zeroCons (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons (0 : ℝ) v.ofLp)

@[simp] theorem zeroCons_zero_apply (v : EuclideanSpace ℝ (Fin n)) : (zeroCons v).ofLp 0 = 0 :=
  rfl

@[simp] theorem zeroCons_succ_apply (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (zeroCons v).ofLp i.succ = v.ofLp i :=
  rfl

theorem zeroCons_injective : Function.Injective (zeroCons (n := n)) := fun u v h =>
  (WithLp.ofLp_injective 2) (funext fun i => by
    rw [← zeroCons_succ_apply u, ← zeroCons_succ_apply v, h])

theorem zeroCons_add (u v : EuclideanSpace ℝ (Fin n)) :
    zeroCons (u + v) = zeroCons u + zeroCons v :=
  (WithLp.ofLp_injective 2) (funext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [zeroCons])

theorem zeroCons_smul (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    zeroCons (t • v) = t • zeroCons v :=
  (WithLp.ofLp_injective 2) (funext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [zeroCons])

theorem zeroCons_sub (u v : EuclideanSpace ℝ (Fin n)) :
    zeroCons (u - v) = zeroCons u - zeroCons v := by
  rw [sub_eq_add_neg, zeroCons_add, ← neg_one_smul ℝ v, zeroCons_smul, neg_one_smul,
    ← sub_eq_add_neg]

theorem continuous_zeroCons : Continuous (zeroCons (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact continuous_const
    · exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

theorem inner_zeroCons (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪zeroCons u, zeroCons v⟫ = ⟪u, v⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_succ, zeroCons_zero_apply, zeroCons_succ_apply,
    inner_zero_left, zero_add]

theorem inner_sphereBasePoint_zeroCons (v : EuclideanSpace ℝ (Fin n)) :
    ⟪sphereBasePoint n, zeroCons v⟫ = 0 := by
  rw [sphereBasePoint, EuclideanSpace.inner_single_left, zeroCons_zero_apply, mul_zero]

theorem inner_sphereBasePoint_self : ⟪sphereBasePoint n, sphereBasePoint n⟫ = 1 := by
  rw [sphereBasePoint, EuclideanSpace.inner_single_left]
  simp

/-- **`O(n) ⊆ O(n + 1)` acts on `e₀^⊥` as on `ℝⁿ`.** -/
theorem stabilizer_smul_zeroCons
    (h : stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n))
    (v : EuclideanSpace ℝ (Fin n)) :
    (h : orthogonalGroup (Fin (n + 1)) ℝ) • zeroCons v =
      zeroCons (stabilizerSphereMulEquiv h • v) := by
  refine (WithLp.ofLp_injective 2) (funext fun i => ?_)
  rw [ofLp_orthogonalGroup_smul]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, zeroCons_zero_apply,
      zeroCons_succ_apply, mul_zero, zero_add, stabilizer_row_zero h.2, zero_mul,
      Finset.sum_const_zero]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, zeroCons_zero_apply,
      zeroCons_succ_apply, mul_zero, zero_add, ofLp_orthogonalGroup_smul,
      coe_stabilizerSphereMulEquiv_apply]

theorem stabilizer_smul_sphereBasePoint
    (h : stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n)) :
    (h : orthogonalGroup (Fin (n + 1)) ℝ) • sphereBasePoint n = sphereBasePoint n :=
  h.2

end ConsZero

/-! ### The rotations `R(x, y) ∈ O(n + 1)` -/

section TwistRotation

variable {n : ℕ}

/-- The number `c = √(1 - |y|²)` of a point `(x, y) ∈ S^{n-1} × Dⁿ`. -/
def SigmaPiece.depth (p : SigmaPiece n) : ℝ :=
  √(1 - ‖p.snd‖ ^ 2)

theorem SigmaPiece.depth_sq (p : SigmaPiece n) : p.depth ^ 2 = 1 - ‖p.snd‖ ^ 2 :=
  Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) p.norm_snd_le))

theorem SigmaPiece.continuous_depth : Continuous (SigmaPiece.depth (n := n)) :=
  (continuous_const.sub ((continuous_norm.comp SigmaPiece.continuous_snd).pow 2)).sqrt

theorem SigmaPiece.depth_smul (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    (A • p).depth = p.depth := by
  rw [SigmaPiece.depth, SigmaPiece.depth, SigmaPiece.smul_snd, norm_orthogonalGroup_smul]

theorem SigmaPiece.depth_eq_zero {p : SigmaPiece n} (hp : p ∈ sigmaTorus n) : p.depth = 0 := by
  rw [SigmaPiece.depth, show ‖p.snd‖ = 1 from hp]
  simp

/-- The linear isometry `R(x, y)` of `ℝⁿ⁺¹`. -/
def twistIsometry (p : SigmaPiece n) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun := crossTwistMap (zeroCons p.fst) (zeroCons p.snd) (sphereBasePoint n)
    ⟪p.fst, p.snd⟫ p.depth
  map_add' := crossTwistMap_add _ _ _ _ _
  map_smul' := crossTwistMap_smul _ _ _ _ _
  norm_map' := norm_crossTwistMap
    (by rw [inner_zeroCons, real_inner_self_eq_norm_sq, p.norm_fst, one_pow])
    (by rw [inner_zeroCons])
    (by rw [inner_zeroCons, real_inner_self_eq_norm_sq, p.depth_sq]; ring)
    (inner_sphereBasePoint_zeroCons _) (inner_sphereBasePoint_zeroCons _)
    inner_sphereBasePoint_self

/-- **The rotation `R(x, y) ∈ O(n + 1)`** attached to `(x, y) ∈ S^{n-1} × Dⁿ`. -/
def twistRotation (p : SigmaPiece n) : orthogonalGroup (Fin (n + 1)) ℝ :=
  isometryOrth (twistIsometry p)

theorem twistRotation_smul_apply (p : SigmaPiece n) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    twistRotation p • v =
      crossTwistMap (zeroCons p.fst) (zeroCons p.snd) (sphereBasePoint n)
        ⟪p.fst, p.snd⟫ p.depth v :=
  isometryOrth_smul _ v

theorem continuous_twistRotation : Continuous (twistRotation (n := n)) := by
  refine continuous_isometryOrth fun v => ?_
  change Continuous fun p : SigmaPiece n =>
    crossTwistMap (zeroCons p.fst) (zeroCons p.snd) (sphereBasePoint n) ⟪p.fst, p.snd⟫ p.depth v
  have hX : Continuous fun p : SigmaPiece n => zeroCons p.fst :=
    continuous_zeroCons.comp SigmaPiece.continuous_fst
  have hY : Continuous fun p : SigmaPiece n => zeroCons p.snd :=
    continuous_zeroCons.comp SigmaPiece.continuous_snd
  have ha : Continuous fun p : SigmaPiece n => ⟪p.fst, p.snd⟫ :=
    SigmaPiece.continuous_fst.inner SigmaPiece.continuous_snd
  have hc := SigmaPiece.continuous_depth (n := n)
  unfold crossTwistMap
  fun_prop

/-- **`R(x, y)` is equivariant**: for `h ∈ O(n) ⊆ O(n + 1)`, `R(h(x, y)) = h R(x, y) h⁻¹`. -/
theorem twistRotation_smul (h : stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n))
    (p : SigmaPiece n) :
    twistRotation (stabilizerSphereMulEquiv h • p) =
      (h : orthogonalGroup (Fin (n + 1)) ℝ) * twistRotation p *
        (h : orthogonalGroup (Fin (n + 1)) ℝ)⁻¹ := by
  refine orthogonalGroup_eq_of_smul fun v => ?_
  rw [mul_smul, mul_smul, twistRotation_smul_apply, twistRotation_smul_apply,
    SigmaPiece.smul_fst, SigmaPiece.smul_snd, SigmaPiece.depth_smul,
    inner_orthogonalGroup_smul, ← stabilizer_smul_zeroCons, ← stabilizer_smul_zeroCons,
    orthogonalGroup_smul_crossTwistMap, smul_inv_smul, stabilizer_smul_sphereBasePoint h]

/-! ### `R(x, y)` on the torus -/

variable {p : SigmaPiece n} (hp : p ∈ sigmaTorus n)

include hp in
/-- **On the torus, `R(x, y)` lies in `O(n) ⊆ O(n + 1)`.** -/
theorem twistRotation_mem_stabilizer :
    twistRotation p ∈ stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n) := by
  rw [mem_stabilizer_iff, twistRotation_smul_apply, SigmaPiece.depth_eq_zero hp]
  exact crossTwistMap_E (inner_sphereBasePoint_zeroCons _) (inner_sphereBasePoint_zeroCons _)
    inner_sphereBasePoint_self

/-- `R(x, y)` as an element of `O(n) ⊆ O(n + 1)`, for `(x, y)` on the torus. -/
def twistRotationStab : stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n) :=
  ⟨twistRotation p, twistRotation_mem_stabilizer hp⟩

omit hp in
theorem inner_fst_fst_one (p : SigmaPiece n) : ⟪p.fst, p.fst⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, p.norm_fst, one_pow]

include hp in
theorem inner_snd_snd_one : ⟪p.snd, p.snd⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, show ‖p.snd‖ = 1 from hp, one_pow]

include hp in
/-- **On the torus, `R(x, y)` acts on `(x, y)` as `φ⁻²`**: it maps `x` to `θ_y(x)` and `y` to
`θ_{θ_y(x)}(y)`. -/
theorem stabilizerSphereMulEquiv_twistRotation_smul :
    stabilizerSphereMulEquiv (twistRotationStab hp) • p =
      (((sigmaPhi n)⁻¹ * (sigmaPhi n)⁻¹) (SigmaTorus.ofMem p hp)).val := by
  have hXX := inner_fst_fst_one p
  have hYY := inner_snd_snd_one hp
  have hYX : ⟪p.snd, p.fst⟫ = ⟪p.fst, p.snd⟫ := real_inner_comm _ _
  have h1 : sigmaTheta p.snd p.fst = (2 * ⟪p.fst, p.snd⟫) • p.snd - p.fst := by
    rw [sigmaTheta_def, hYX]
  have h2 : sigmaTheta (sigmaTheta p.snd p.fst) p.snd =
      (2 * ⟪p.fst, p.snd⟫) • ((2 * ⟪p.fst, p.snd⟫) • p.snd - p.fst) - p.snd := by
    rw [sigmaTheta_def, real_inner_comm, inner_sigmaTheta (show ‖p.snd‖ = 1 from hp), hYX, h1]
  refine SigmaPiece.ext (zeroCons_injective ?_) (zeroCons_injective ?_)
  · rw [SigmaPiece.smul_fst, ← stabilizer_smul_zeroCons]
    change twistRotation p • _ = zeroCons (sigmaTheta p.snd p.fst)
    rw [twistRotation_smul_apply, SigmaPiece.depth_eq_zero hp,
      crossTwistMap_X (by rw [inner_zeroCons, hXX]) (by rw [inner_zeroCons, hYX])
        (inner_sphereBasePoint_zeroCons _), h1, zeroCons_sub, zeroCons_smul]
  · rw [SigmaPiece.smul_snd, ← stabilizer_smul_zeroCons]
    change twistRotation p • _ = zeroCons (sigmaTheta (sigmaTheta p.snd p.fst) p.snd)
    rw [twistRotation_smul_apply, SigmaPiece.depth_eq_zero hp,
      crossTwistMap_Y (by rw [inner_zeroCons]) (by rw [inner_zeroCons, hYY])
        (inner_sphereBasePoint_zeroCons _), h2]
    simp only [zeroCons_sub, zeroCons_smul]

include hp in
/-- **On the torus, `R(x, y)⁻¹` acts on `(x, y)` as `φ²`.** -/
theorem stabilizerSphereMulEquiv_twistRotation_inv_smul :
    (stabilizerSphereMulEquiv (twistRotationStab hp))⁻¹ • p =
      ((sigmaPhi n * sigmaPhi n) (SigmaTorus.ofMem p hp)).val := by
  have hXX := inner_fst_fst_one p
  have hYY := inner_snd_snd_one hp
  have hYX : ⟪p.snd, p.fst⟫ = ⟪p.fst, p.snd⟫ := real_inner_comm _ _
  have h1 : sigmaTheta p.fst p.snd = (2 * ⟪p.fst, p.snd⟫) • p.fst - p.snd :=
    sigmaTheta_def _ _
  have h2 : sigmaTheta (sigmaTheta p.fst p.snd) p.fst =
      (2 * ⟪p.fst, p.snd⟫) • ((2 * ⟪p.fst, p.snd⟫) • p.fst - p.snd) - p.fst := by
    rw [sigmaTheta_def, real_inner_comm, inner_sigmaTheta p.norm_fst, h1]
  rw [inv_smul_eq_iff]
  refine SigmaPiece.ext (zeroCons_injective ?_) (zeroCons_injective ?_)
  · rw [SigmaPiece.smul_fst, ← stabilizer_smul_zeroCons]
    change _ = twistRotation p • zeroCons (sigmaTheta (sigmaTheta p.fst p.snd) p.fst)
    rw [twistRotation_smul_apply, SigmaPiece.depth_eq_zero hp, h2, zeroCons_sub, zeroCons_smul,
      zeroCons_sub, zeroCons_smul,
      crossTwistMap_thetaThetaX (by rw [inner_zeroCons, hXX]) (by rw [inner_zeroCons])
        (by rw [inner_zeroCons, hYX]) (by rw [inner_zeroCons, hYY])
        (inner_sphereBasePoint_zeroCons _) (inner_sphereBasePoint_zeroCons _)]
  · rw [SigmaPiece.smul_snd, ← stabilizer_smul_zeroCons]
    change _ = twistRotation p • zeroCons (sigmaTheta p.fst p.snd)
    rw [twistRotation_smul_apply, SigmaPiece.depth_eq_zero hp, h1, zeroCons_sub, zeroCons_smul,
      crossTwistMap_thetaX (by rw [inner_zeroCons, hXX]) (by rw [inner_zeroCons])
        (by rw [inner_zeroCons, hYX]) (by rw [inner_zeroCons, hYY])
        (inner_sphereBasePoint_zeroCons _) (inner_sphereBasePoint_zeroCons _)]

end TwistRotation

end TopComb

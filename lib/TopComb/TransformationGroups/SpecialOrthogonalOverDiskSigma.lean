module

public import TopComb.TransformationGroups.SpecialOrthogonalOverDiskCross
public import TopComb.TransformationGroups.SpecialOrthogonalOverDiskTwisted
public import TopComb.TransformationGroups.SigmaSpaceSpheres
public import TopComb.TransformationGroups.SigmaSpaceDisk

/-!
# The `SO(3)`-spaces `Σ_k^5`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Exercise V.2
(p. 294): on the `O(3)`-spaces `Σ_k^5` of Chapter I, Section 7, the subgroup `SO(3)` is transitive
on each `O(3)`-orbit, so that its orbit space is that of `O(3)`, the disk `D²`; for odd `k` the
`SO(3)`-actions are all equivalent to the linear action of `SO(3)` on `Σ_1^5 = S⁵`.

* `TopComb.exists_specialOrthogonal_smul_eq`, `TopComb.orbit_specialOrthogonal_sigmaSpace`:
  `SO(3)` is transitive on the `O(3)`-orbits (for every `k`); each point is fixed by an element of
  determinant `-1`, conjugate to `diag(1, 1, -1)`.
* `TopComb.specialOrbitHomeomorph`: `Σ_k^5/SO(3) ≈ D²`.
* `TopComb.spinRotation`: for `(x, y) ∈ S² × D³` the rotation of the unit quaternion
  `⟨x, y⟩ + (c x + x × y)`, `c = √(1 - |y|²)`; it is `SO(3)`-equivariant and on the torus
  `|y| = 1` it acts on `(x, y)` as `φ⁻²` (the rotation by twice the angle from `x` to `y` in their
  plane).
* `TopComb.specialSigmaShift`: `(x, y) ↦ R(x, y)(x, y)` on the first copy and the identity on the
  second copy give an equivalence `Σ_k^5 ≅ Σ_{k+2}^5` of `SO(3)`-spaces.
* `TopComb.nonempty_equivariantHomeomorph_sigmaSpace_roundSphere`: for odd `k`, `Σ_k^5` is
  equivalent to the `SO(3)`-space `S⁵ ⊆ ℝ³ × ℝ³` with the diagonal linear action.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

open scoped RealInnerProductSpace

namespace TopComb

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "SO3" => specialOrthogonalGroup (Fin 3) ℝ
local notation "O3" => orthogonalGroup (Fin 3) ℝ

/-! ### `SO(n)` acting on `Σ_k^{2n-1}` and on `S^{2n-1}` -/

section Action

variable {n : ℕ} {k : ℤ}

/-- `SO(n) ⊆ O(n)` acts on `Σ_k^{2n-1}`. -/
instance specialMulActionSigmaSpace : MulAction (specialOrthogonalGroup (Fin n) ℝ)
    (SigmaSpace n k) :=
  MulAction.compHom _ (specialToOrthogonal n)

theorem special_smul_sigmaSpace (g : specialOrthogonalGroup (Fin n) ℝ) (z : SigmaSpace n k) :
    g • z = specialToOrthogonal n g • z :=
  rfl

instance : ContinuousSMul (specialOrthogonalGroup (Fin n) ℝ) (SigmaSpace n k) :=
  ⟨(continuous_smul (M := orthogonalGroup (Fin n) ℝ) (X := SigmaSpace n k)).comp
    ((continuous_specialToOrthogonal.comp continuous_fst).prodMk continuous_snd)⟩

/-- `SO(n) ⊆ O(n)` acts on `S^{2n-1} ⊆ ℝⁿ × ℝⁿ`. -/
instance specialMulActionRoundSphere : MulAction (specialOrthogonalGroup (Fin n) ℝ)
    (RoundSphere n) :=
  MulAction.compHom _ (specialToOrthogonal n)

end Action

/-! ### Transitivity on the `O(3)`-orbits -/

section Transitive

variable {k : ℤ}

/-- The reflection `diag(1, 1, -1)`. -/
def reflectTwo : O3 :=
  ⟨diagonal ![1, 1, -1], (mem_orthogonalGroup_iff _ _).2 (by
    rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    fin_cases i <;> simp)⟩

theorem det_reflectTwo : (reflectTwo : Matrix (Fin 3) (Fin 3) ℝ).det = -1 := by
  simp [reflectTwo, det_diagonal, Fin.prod_univ_three]

theorem reflectTwo_smul_single (i : Fin 3) (hi : i ≠ 2) :
    reflectTwo • EuclideanSpace.single i (1 : ℝ) = EuclideanSpace.single i 1 := by
  refine (WithLp.ofLp_injective 2) ?_
  rw [ofLp_orthogonalGroup_smul]
  ext j
  fin_cases i <;> fin_cases j <;> simp_all [reflectTwo, mulVec_diagonal]

theorem two_le_sigmaThree : 2 ≤ 3 := by norm_num

/-- **Every point of `S² × D³` is fixed by an element of `O(3)` of determinant `-1`.** -/
theorem exists_det_neg_smul_eq (p : SigmaPiece 3) :
    ∃ d : O3, (d : Matrix (Fin 3) (Fin 3) ℝ).det = -1 ∧ d • p = p := by
  obtain ⟨A, hA⟩ := exists_smul_eq_sigmaCrossSection two_le_sigmaThree p
  have h0 : reflectTwo • sigmaE0 two_le_sigmaThree = sigmaE0 two_le_sigmaThree :=
    reflectTwo_smul_single _ (by decide)
  have h1 : reflectTwo • sigmaE1 two_le_sigmaThree = sigmaE1 two_le_sigmaThree :=
    reflectTwo_smul_single _ (by decide)
  have hD : reflectTwo ∈ stabilizer O3
      (sigmaCrossSection two_le_sigmaThree p.halfDiskCoord p.halfDiskCoord_mem.1) := by
    rw [stabilizer_sigmaCrossSection]
    split_ifs
    · exact (mem_orthogonalStabilizer_one_iff two_le_sigmaThree).2 h0
    · exact (mem_orthogonalStabilizer_two_iff two_le_sigmaThree).2 ⟨h0, h1⟩
  have hAA : ((A⁻¹ : O3) : Matrix (Fin 3) (Fin 3) ℝ).det * (A : Matrix (Fin 3) (Fin 3) ℝ).det =
      1 := by
    rw [← det_mul, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, det_one]
  refine ⟨A⁻¹ * reflectTwo * A, ?_, ?_⟩
  · rw [Submonoid.coe_mul, Submonoid.coe_mul, det_mul, det_mul, det_reflectTwo]
    linear_combination (-1 : ℝ) * hAA
  · rw [mul_smul, mul_smul, hA, mem_stabilizer_iff.1 hD, ← hA, inv_smul_smul]

/-- Every point of `Σ_k^5` is fixed by an element of `O(3)` of determinant `-1`. -/
theorem exists_det_neg_smul_eq_sigmaSpace (z : SigmaSpace 3 k) :
    ∃ d : O3, (d : Matrix (Fin 3) (Fin 3) ℝ).det = -1 ∧ d • z = z := by
  rcases SigmaSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · obtain ⟨d, hd, hdp⟩ := exists_det_neg_smul_eq p
    exact ⟨d, hd, by rw [SigmaSpace.smul_inl, hdp]⟩
  · obtain ⟨d, hd, hdp⟩ := exists_det_neg_smul_eq p
    exact ⟨d, hd, by rw [SigmaSpace.smul_inr, hdp]⟩

/-- **`SO(3)` is transitive on each `O(3)`-orbit of `Σ_k^5`** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise V.2 (p. 294)). -/
theorem exists_specialOrthogonal_smul_eq (z : SigmaSpace 3 k) (A : O3) :
    ∃ g : SO3, g • z = A • z := by
  obtain ⟨d, hd, hdz⟩ := exists_det_neg_smul_eq_sigmaSpace z
  rcases det_orthogonalGroup A with h | h
  · exact ⟨toSpecialOrthogonal A h, rfl⟩
  · refine ⟨toSpecialOrthogonal (A * d) (by rw [Submonoid.coe_mul, det_mul, h, hd]; norm_num),
      ?_⟩
    rw [special_smul_sigmaSpace, specialToOrthogonal_toSpecialOrthogonal, mul_smul, hdz]

/-- **The `SO(3)`-orbits of `Σ_k^5` are the `O(3)`-orbits.** -/
theorem orbit_specialOrthogonal_sigmaSpace (z : SigmaSpace 3 k) :
    orbit SO3 z = orbit O3 z := by
  ext w
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨specialToOrthogonal 3 g, rfl⟩
  · rintro ⟨A, rfl⟩
    obtain ⟨g, hg⟩ := exists_specialOrthogonal_smul_eq z A
    exact ⟨g, hg⟩

open SigmaSpace in
variable (k) in
/-- **`Σ_k^5/SO(3) ≈ D²`**, by the projection `TopComb.SigmaSpace.diskMap` of `Σ_k^5/O(3)`. -/
def specialOrbitHomeomorph : orbitRel.Quotient SO3 (SigmaSpace 3 k) ≃ₜ closedBall (0 : ℂ) 1 :=
  orbitHomeomorphOfFibers (diskMap 3 k)
    (fun g z => Subtype.ext (diskCoord_smul (specialToOrthogonal 3 g) z))
    (fun z z' h => by
      obtain ⟨A, rfl⟩ := exists_smul_eq_of_diskCoord_eq (congrArg Subtype.val h)
      exact exists_specialOrthogonal_smul_eq z A)
    fun z => by
      obtain ⟨w, hw⟩ := exists_diskCoord_eq (k := k)
          two_le_sigmaThree (mem_closedBall_zero_iff.1 z.2)
      exact ⟨w, Subtype.ext hw⟩

open SigmaSpace in
theorem specialOrbitHomeomorph_mk (z : SigmaSpace 3 k) :
    specialOrbitHomeomorph k (Quotient.mk _ z) = diskMap 3 k z :=
  rfl

end Transitive

/-! ### The rotations `R(x, y) ∈ SO(3)` -/

section Spin

/-- The axis `c x + x × y`, `c = √(1 - |y|²)`, of `(x, y) ∈ S² × D³`. -/
def spinAxis (p : SigmaPiece 3) : E3 :=
  p.depth • p.fst + cross3 p.fst p.snd

theorem spinAxis_norm (p : SigmaPiece 3) :
    ⟪p.fst, p.snd⟫ ^ 2 + ⟪spinAxis p, spinAxis p⟫ = 1 := by
  have h1 : ⟪cross3 p.fst p.snd, p.fst⟫ = 0 := by rw [real_inner_comm, inner_cross3_self_left]
  have e : ⟪spinAxis p, spinAxis p⟫ =
      p.depth ^ 2 * ⟪p.fst, p.fst⟫ + ⟪cross3 p.fst p.snd, cross3 p.fst p.snd⟫ := by
    simp only [spinAxis, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, inner_cross3_self_left, h1]
    ring
  rw [e, inner_cross3_cross3, inner_fst_fst_one, p.depth_sq, real_inner_self_eq_norm_sq p.snd]
  ring

/-- **The rotation `R(x, y) ∈ SO(3)`** of the unit quaternion `⟨x, y⟩ + (c x + x × y)`. -/
def spinRotation (p : SigmaPiece 3) : SO3 :=
  quatRotation (spinAxis_norm p)

theorem spinRotation_smul_apply (p : SigmaPiece 3) (v : E3) :
    specialToOrthogonal 3 (spinRotation p) • v =
      (⟪p.fst, p.snd⟫ ^ 2 - ⟪spinAxis p, spinAxis p⟫) • v + (2 * ⟪spinAxis p, v⟫) • spinAxis p +
        (2 * ⟪p.fst, p.snd⟫) • cross3 (spinAxis p) v :=
  quatRotation_smul _ v

theorem continuous_spinRotation : Continuous spinRotation := by
  have ha : Continuous fun p : SigmaPiece 3 => ⟪p.fst, p.snd⟫ :=
    SigmaPiece.continuous_fst.inner SigmaPiece.continuous_snd
  have hw : Continuous spinAxis :=
    (SigmaPiece.continuous_depth.smul SigmaPiece.continuous_fst).add
      (continuous_cross3.comp (SigmaPiece.continuous_fst.prodMk SigmaPiece.continuous_snd))
  exact continuous_induced_rng.2
    (continuous_quatMat ha ((PiLp.continuous_ofLp 2 _).comp hw))

theorem quatRotation_congr {a a' : ℝ} {w w' : E3} (h : a ^ 2 + ⟪w, w⟫ = 1)
    (h' : a' ^ 2 + ⟪w', w'⟫ = 1) (ha : a = a') (hw : w = w') :
    quatRotation h = quatRotation h' := by
  subst ha hw
  rfl

theorem spinAxis_smul (g : SO3) (p : SigmaPiece 3) :
    spinAxis (specialToOrthogonal 3 g • p) = specialToOrthogonal 3 g • spinAxis p := by
  rw [spinAxis, spinAxis, SigmaPiece.smul_fst, SigmaPiece.smul_snd, SigmaPiece.depth_smul,
    ← specialOrthogonal_smul_cross3, smul_add, smul_comm]

/-- **`R` is `SO(3)`-equivariant**: `R(g(x, y)) = g R(x, y) g⁻¹`. -/
theorem spinRotation_conj (g : SO3) (p : SigmaPiece 3) :
    spinRotation (specialToOrthogonal 3 g • p) = g * spinRotation p * g⁻¹ := by
  have ha : ⟪(specialToOrthogonal 3 g • p).fst, (specialToOrthogonal 3 g • p).snd⟫ =
      ⟪p.fst, p.snd⟫ := by
    rw [SigmaPiece.smul_fst, SigmaPiece.smul_snd, inner_orthogonalGroup_smul]
  have h' : ⟪p.fst, p.snd⟫ ^ 2 +
      ⟪specialToOrthogonal 3 g • spinAxis p, specialToOrthogonal 3 g • spinAxis p⟫ = 1 := by
    rw [inner_orthogonalGroup_smul]
    exact spinAxis_norm p
  exact (quatRotation_congr _ h' ha (spinAxis_smul g p)).trans
    (quatRotation_conj (spinAxis_norm p) g h')

/-- `(x, y) ↦ R(x, y)(x, y)`. -/
def spinMap (p : SigmaPiece 3) : SigmaPiece 3 :=
  specialToOrthogonal 3 (spinRotation p) • p

/-- `(x, y) ↦ R(x, y)⁻¹(x, y)`. -/
def spinInvMap (p : SigmaPiece 3) : SigmaPiece 3 :=
  specialToOrthogonal 3 (spinRotation p)⁻¹ • p

theorem spinRotation_spinMap (p : SigmaPiece 3) : spinRotation (spinMap p) = spinRotation p := by
  rw [spinMap, spinRotation_conj, mul_inv_cancel_right]

theorem spinRotation_spinInvMap (p : SigmaPiece 3) :
    spinRotation (spinInvMap p) = spinRotation p := by
  rw [spinInvMap, spinRotation_conj, inv_inv, inv_mul_cancel, one_mul]

theorem spinInvMap_spinMap (p : SigmaPiece 3) : spinInvMap (spinMap p) = p := by
  rw [spinInvMap, spinRotation_spinMap, spinMap, ← mul_smul, ← map_mul, inv_mul_cancel, map_one,
    one_smul]

theorem spinMap_spinInvMap (p : SigmaPiece 3) : spinMap (spinInvMap p) = p := by
  rw [spinMap, spinRotation_spinInvMap, spinInvMap, ← mul_smul, ← map_mul, mul_inv_cancel,
    map_one, one_smul]

theorem spinMap_smul (g : SO3) (p : SigmaPiece 3) :
    spinMap (specialToOrthogonal 3 g • p) = specialToOrthogonal 3 g • spinMap p := by
  rw [spinMap, spinRotation_conj, map_mul, map_mul, mul_smul, mul_smul, map_inv, inv_smul_smul,
    spinMap]

theorem continuous_spinMap : Continuous spinMap :=
  (continuous_smul (M := O3) (X := SigmaPiece 3)).comp
    ((continuous_specialToOrthogonal.comp continuous_spinRotation).prodMk continuous_id)

theorem continuous_spinInvMap : Continuous spinInvMap :=
  (continuous_smul (M := O3) (X := SigmaPiece 3)).comp
    ((continuous_specialToOrthogonal.comp continuous_spinRotation.inv).prodMk continuous_id)

/-- **On the torus, `(x, y) ↦ R(x, y)(x, y)` is `φ⁻²`.** -/
theorem spinMap_torus {p : SigmaPiece 3} (hp : p ∈ sigmaTorus 3) :
    spinMap p = (((sigmaPhi 3)⁻¹ * (sigmaPhi 3)⁻¹) (SigmaTorus.ofMem p hp)).val := by
  have hxx := inner_fst_fst_one p
  have hyy := inner_snd_snd_one hp
  have hYX : ⟪p.snd, p.fst⟫ = ⟪p.fst, p.snd⟫ := real_inner_comm _ _
  have hw : spinAxis p = cross3 p.fst p.snd := by
    rw [spinAxis, SigmaPiece.depth_eq_zero hp, zero_smul, zero_add]
  have hww : ⟪cross3 p.fst p.snd, cross3 p.fst p.snd⟫ = 1 - ⟪p.fst, p.snd⟫ ^ 2 := by
    rw [inner_cross3_cross3, hxx, hyy, one_mul]
  have hwx : ⟪cross3 p.fst p.snd, p.fst⟫ = 0 := by rw [real_inner_comm, inner_cross3_self_left]
  have hwy : ⟪cross3 p.fst p.snd, p.snd⟫ = 0 := by rw [real_inner_comm, inner_cross3_self_right]
  have hcx : cross3 (cross3 p.fst p.snd) p.fst = p.snd - ⟪p.fst, p.snd⟫ • p.fst := by
    rw [cross3_cross3, hxx, one_smul, hYX]
  have hcy : cross3 (cross3 p.fst p.snd) p.snd = ⟪p.fst, p.snd⟫ • p.snd - p.fst := by
    rw [cross3_cross3, hyy, one_smul]
  have h1 : sigmaTheta p.snd p.fst = (2 * ⟪p.fst, p.snd⟫) • p.snd - p.fst := by
    rw [sigmaTheta_def, hYX]
  have h2 : sigmaTheta (sigmaTheta p.snd p.fst) p.snd =
      (2 * ⟪p.fst, p.snd⟫) • ((2 * ⟪p.fst, p.snd⟫) • p.snd - p.fst) - p.snd := by
    rw [sigmaTheta_def, real_inner_comm, inner_sigmaTheta (show ‖p.snd‖ = 1 from hp), hYX, h1]
  refine SigmaPiece.ext ?_ ?_
  · rw [spinMap, SigmaPiece.smul_fst]
    change _ = sigmaTheta p.snd p.fst
    rw [spinRotation_smul_apply, hw, hww, hwx, hcx, h1]
    module
  · rw [spinMap, SigmaPiece.smul_snd]
    change _ = sigmaTheta (sigmaTheta p.snd p.fst) p.snd
    rw [spinRotation_smul_apply, hw, hww, hwy, hcy, h2]
    module

/-- **On the torus, `(x, y) ↦ R(x, y)⁻¹(x, y)` is `φ²`.** -/
theorem spinInvMap_torus {p : SigmaPiece 3} (hp : p ∈ sigmaTorus 3) :
    spinInvMap p = ((sigmaPhi 3 * sigmaPhi 3) (SigmaTorus.ofMem p hp)).val := by
  set b := (sigmaPhi 3 * sigmaPhi 3) (SigmaTorus.ofMem p hp)
  have hb : spinMap b.val = p := by
    rw [spinMap_torus b.val_mem]
    have : SigmaTorus.ofMem b.val b.val_mem = b := SigmaTorus.val_injective rfl
    rw [this, ← Homeomorph.mul_apply, mul_assoc, inv_mul_cancel_left, inv_mul_cancel]
    rfl
  rw [← hb, spinInvMap_spinMap]

end Spin

/-! ### The equivalences `Σ_k^5 ≅ Σ_{k+2}^5` of `SO(3)`-spaces -/

section Shift

variable {k : ℤ}

/-- The first copy: `(x, y) ↦ R(x, y)(x, y)`. -/
def spinInl (k : ℤ) : C(SigmaPiece 3, SigmaSpace 3 (k + 2)) :=
  ⟨fun p => SigmaSpace.inl (spinMap p), SigmaSpace.continuous_inl.comp continuous_spinMap⟩

/-- The first copy, backwards: `(x, y) ↦ R(x, y)⁻¹(x, y)`. -/
def spinInvInl (k : ℤ) : C(SigmaPiece 3, SigmaSpace 3 k) :=
  ⟨fun p => SigmaSpace.inl (spinInvMap p), SigmaSpace.continuous_inl.comp continuous_spinInvMap⟩

/-- The second copy: the identity. -/
def sigmaInr (k : ℤ) : C(SigmaPiece 3, SigmaSpace 3 k) :=
  ⟨SigmaSpace.inr, SigmaSpace.continuous_inr⟩

theorem spinInl_torus (a : SigmaTorus 3) :
    spinInl k a.val = sigmaInr (k + 2) ((sigmaPhi 3 ^ k) a).val := by
  change SigmaSpace.inl (spinMap a.val) = SigmaSpace.inr ((sigmaPhi 3 ^ k) a).val
  rw [spinMap_torus a.val_mem, SigmaSpace.inl_torus, ← sigmaPhi_zpow_add_two_mul k a]
  rfl

theorem spinInvInl_torus (a : SigmaTorus 3) :
    spinInvInl k a.val = sigmaInr k ((sigmaPhi 3 ^ (k + 2)) a).val := by
  change SigmaSpace.inl (spinInvMap a.val) = SigmaSpace.inr ((sigmaPhi 3 ^ (k + 2)) a).val
  rw [spinInvMap_torus a.val_mem, SigmaSpace.inl_torus, ← sigmaPhi_zpow_mul_two k a]
  rfl

variable (k) in
/-- The map `Σ_k^5 → Σ_{k+2}^5`. -/
def spinShift : C(SigmaSpace 3 k, SigmaSpace 3 (k + 2)) :=
  SigmaSpace.desc (spinInl k) (sigmaInr (k + 2)) spinInl_torus

variable (k) in
/-- The map `Σ_{k+2}^5 → Σ_k^5`. -/
def spinUnshift : C(SigmaSpace 3 (k + 2), SigmaSpace 3 k) :=
  SigmaSpace.desc (spinInvInl k) (sigmaInr k) spinInvInl_torus

theorem spinShift_inl (p : SigmaPiece 3) :
    spinShift k (SigmaSpace.inl p) = SigmaSpace.inl (spinMap p) :=
  rfl

theorem spinShift_inr (p : SigmaPiece 3) :
    spinShift k (SigmaSpace.inr p) = SigmaSpace.inr p :=
  rfl

theorem spinUnshift_inl (p : SigmaPiece 3) :
    spinUnshift k (SigmaSpace.inl p) = SigmaSpace.inl (spinInvMap p) :=
  rfl

theorem spinUnshift_inr (p : SigmaPiece 3) :
    spinUnshift k (SigmaSpace.inr p) = SigmaSpace.inr p :=
  rfl

variable (k) in
/-- **`Σ_k^5 ≅ Σ_{k+2}^5` as `SO(3)`-spaces** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise V.2 (p. 294)). -/
def specialSigmaShift :
    EquivariantHomeomorph SO3 (SigmaSpace 3 k) (SigmaSpace 3 (k + 2)) where
  toFun := spinShift k
  invFun := spinUnshift k
  left_inv z := by
    rcases SigmaSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [spinShift_inl, spinUnshift_inl, spinInvMap_spinMap]
    · rw [spinShift_inr, spinUnshift_inr]
  right_inv z := by
    rcases SigmaSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [spinUnshift_inl, spinShift_inl, spinMap_spinInvMap]
    · rw [spinUnshift_inr, spinShift_inr]
  continuous_toFun := (spinShift k).continuous
  continuous_invFun := (spinUnshift k).continuous
  map_smul' g z := by
    change spinShift k (g • z) = g • spinShift k z
    rcases SigmaSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [special_smul_sigmaSpace, SigmaSpace.smul_inl, spinShift_inl, spinShift_inl,
        spinMap_smul, special_smul_sigmaSpace, SigmaSpace.smul_inl]
    · rw [special_smul_sigmaSpace, SigmaSpace.smul_inr, spinShift_inr, spinShift_inr,
        special_smul_sigmaSpace, SigmaSpace.smul_inr]

/-- **The `SO(3)`-spaces `Σ_k^5` depend only on the parity of `k`.** -/
theorem nonempty_equivariantHomeomorph_sigmaSpace_special {k l : ℤ} (h : Even (l - k)) :
    Nonempty (EquivariantHomeomorph SO3 (SigmaSpace 3 k) (SigmaSpace 3 l)) := by
  obtain ⟨m, hm⟩ := h
  obtain rfl : l = k + 2 * m := by linarith
  induction m using Int.induction_on with
  | zero => rw [mul_zero, add_zero]; exact ⟨EquivariantHomeomorph.refl _ _⟩
  | succ m ih =>
    obtain ⟨e⟩ := ih (by ring)
    rw [show k + 2 * (m + 1) = k + 2 * m + 2 by ring]
    exact ⟨e.trans (specialSigmaShift _)⟩
  | pred m ih =>
    obtain ⟨e⟩ := ih (by ring)
    have e' := specialSigmaShift (k + 2 * (-m - 1))
    rw [show k + 2 * (-m - 1) + 2 = k + 2 * -m by ring] at e'
    exact ⟨e.trans e'.symm⟩

/-- `Σ_1^5 ≈ S⁵` as `SO(3)`-spaces. -/
def specialOneEquiv : EquivariantHomeomorph SO3 (SigmaSpace 3 1) (RoundSphere 3) where
  toHomeomorph := (SigmaSpace.oneEquiv (n := 3)).toHomeomorph
  map_smul' g z := (SigmaSpace.oneEquiv (n := 3)).map_smul' (specialToOrthogonal 3 g) z

/-- **For odd `k`, the `SO(3)`-space `Σ_k^5` is equivalent to the linear action of `SO(3)` on
`S⁵ ⊆ ℝ³ × ℝ³`** (Bredon, *Introduction to Compact Transformation Groups*, Exercise V.2
(p. 294)). -/
theorem nonempty_equivariantHomeomorph_sigmaSpace_roundSphere {k : ℤ} (hk : Odd k) :
    Nonempty (EquivariantHomeomorph SO3 (SigmaSpace 3 k) (RoundSphere 3)) := by
  obtain ⟨e⟩ := nonempty_equivariantHomeomorph_sigmaSpace_special (k := k) (l := 1) (by
    obtain ⟨m, rfl⟩ := hk
    exact ⟨-m, by ring⟩)
  exact ⟨e.trans specialOneEquiv⟩

end Shift

end TopComb

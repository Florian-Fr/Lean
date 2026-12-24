module

public import TopComb.TransformationGroups.OverHigherDisksDiagonal
public import TopComb.TransformationGroups.UnitaryOverDiskClutching
public import TopComb.TransformationGroups.BrieskornRoundSphere

/-!
# The linear action of `U(n)` on `S^{4n-1}` over `D³`

Example V.5.2 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 251: the diagonal action of `U(n)` on `S^{4n-1} ⊆ ℂⁿ × ℂⁿ`, `n = m + 2`, has orbit types
`U(n)/U(n - 1)` and `U(n)/U(n - 2)`, and its orbit space is `D³` with the orbits of type
`U(n)/U(n - 1)` over `S²`.

* `TopComb.UnitarySphere m`: the sphere `S^{4n-1}` of pairs `(u, v)`, `|u|² + |v|² = 1`, as
  `n × 2` matrices with columns `u` and `v`, with the action `g (u, v) = (g u, g v)`.
* `TopComb.UnitarySphere.homeomorphSphere`: it is the unit sphere of the space `ℂ^{n × 2}` of real
  dimension `4n`, hence an integral Čech cohomology `(4n - 1)`-sphere.
* `TopComb.unitarySphereSpaceOver m`: `S^{4n-1}` as a `U(n)`-space over `D³` by
  `(u, v) ↦ (2 Re ⟨u, v⟩, -2 Im ⟨u, v⟩, |u|² - |v|²)`.
* `TopComb.clutchingDegree_unitarySphere`: the clutching degree of its singular bundle, the
  principal `S¹`-bundle `S³ → S²`, is `1`.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric Topology Module
open scoped ComplexConjugate

namespace TopComb

variable {m : ℕ}

variable (m) in
/-- **The sphere `S^{4n-1} ⊆ ℂⁿ × ℂⁿ`**, `n = m + 2`: the pairs `(u, v)` with `|u|² + |v|² = 1`, as
`n × 2` matrices with columns `u` and `v`. -/
def UnitarySphere : Type :=
  {A : Matrix (Fin 2 ⊕ Fin m) (Fin 2) ℂ // ∑ i, ‖A i 0‖ ^ 2 + ∑ i, ‖A i 1‖ ^ 2 = 1}

namespace UnitarySphere

instance : TopologicalSpace (UnitarySphere m) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

instance : T2Space (UnitarySphere m) :=
  inferInstanceAs (T2Space (Subtype _))

/-- The matrix with columns `u` and `v`. -/
def val (A : UnitarySphere m) : Matrix (Fin 2 ⊕ Fin m) (Fin 2) ℂ := Subtype.val A

theorem val_injective : Function.Injective (val : UnitarySphere m → _) := Subtype.val_injective

theorem continuous_val : Continuous (val : UnitarySphere m → _) := continuous_subtype_val

/-- The matrix `A` with its rows numbered by `0, …, n - 1`. -/
def toDiagonal (A : UnitarySphere m) : DiagonalSphere (2 + m) :=
  ⟨A.val.submatrix finSumFinEquiv.symm id, by
    have h (j : Fin 2) : ∑ i, ‖A.val.submatrix finSumFinEquiv.symm id i j‖ ^ 2 =
        ∑ i, ‖A.val i j‖ ^ 2 :=
      Equiv.sum_comp (finSumFinEquiv (m := 2) (n := m)).symm fun i => ‖A.val i j‖ ^ 2
    rw [h, h]
    exact Subtype.prop A⟩

theorem toDiagonal_val (A : UnitarySphere m) :
    A.toDiagonal.1 = A.val.submatrix finSumFinEquiv.symm id :=
  rfl

theorem conjTranspose_toDiagonal_mul (A : UnitarySphere m) :
    A.toDiagonal.1ᴴ * A.toDiagonal.1 = A.valᴴ * A.val := by
  rw [toDiagonal_val, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]

theorem mem_iff (A : Matrix (Fin 2 ⊕ Fin m) (Fin 2) ℂ) :
    ∑ i, ‖A i 0‖ ^ 2 + ∑ i, ‖A i 1‖ ^ 2 = 1 ↔ (Aᴴ * A).trace = 1 := by
  have h : (Aᴴ * A).trace = ((∑ i, ‖A i 0‖ ^ 2 + ∑ i, ‖A i 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply]
    push_cast
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' _
  rw [h]
  exact ⟨fun h => by rw [h, Complex.ofReal_one], fun h => Complex.ofReal_injective h⟩

theorem conjTranspose_mul_smul (g : unitaryGroup (Fin 2 ⊕ Fin m) ℂ)
    (A : Matrix (Fin 2 ⊕ Fin m) (Fin 2) ℂ) : (g.1 * A)ᴴ * (g.1 * A) = Aᴴ * A := by
  have h : g.1ᴴ * g.1 = 1 := mem_unitaryGroup_iff'.1 g.2
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g.1ᴴ, h, Matrix.one_mul]

/-- **The diagonal action of `U(n)`** on `S^{4n-1} ⊆ ℂⁿ × ℂⁿ`: `g (u, v) = (g u, g v)`. -/
instance : MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (UnitarySphere m) where
  smul g A := ⟨g.1 * A.val, (mem_iff _).2 (by
    rw [conjTranspose_mul_smul]
    exact (mem_iff _).1 (Subtype.prop A))⟩
  one_smul A := val_injective (Matrix.one_mul A.val)
  mul_smul g h A := val_injective (Matrix.mul_assoc g.1 h.1 A.val)

theorem val_smul (g : unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (A : UnitarySphere m) :
    (g • A).val = g.1 * A.val :=
  rfl

instance : ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (UnitarySphere m) :=
  ⟨((continuous_subtype_val.comp continuous_fst).matrix_mul
    (continuous_val.comp continuous_snd)).subtype_mk _⟩

/-- **`S^{4n-1}` is the unit sphere of the space `ℂ^{n × 2} = ℂⁿ × ℂⁿ`.** -/
def homeomorphSphere :
    UnitarySphere m ≃ₜ sphere (0 : EuclideanSpace ℂ ((Fin 2 ⊕ Fin m) × Fin 2)) 1 where
  toFun A := ⟨WithLp.toLp 2 fun p => A.val p.1 p.2, by
    have h := Subtype.prop A
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
      Fintype.sum_prod_type_right, Fin.sum_univ_two]
    exact h⟩
  invFun x := ⟨fun i j => (x : EuclideanSpace ℂ ((Fin 2 ⊕ Fin m) × Fin 2)) (i, j), by
    have h := x.2
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
      Fintype.sum_prod_type_right, Fin.sum_univ_two] at h
    exact h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)).subtype_mk _
    exact continuous_val.matrix_elem p.1 p.2
  continuous_invFun := by
    refine (continuous_matrix fun i j => ?_).subtype_mk _
    exact ((continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val

theorem finrank_pairs :
    finrank ℝ (EuclideanSpace ℂ ((Fin 2 ⊕ Fin m) × Fin 2)) = 4 * (m + 2) := by
  rw [← finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace,
    Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  ring

instance : CompactSpace (UnitarySphere m) :=
  have : CompactSpace (sphere (0 : EuclideanSpace ℂ ((Fin 2 ⊕ Fin m) × Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  homeomorphSphere.symm.compactSpace

variable (m) in
/-- **`S^{4n-1}` is an integral Čech cohomology `(4n - 1)`-sphere.** -/
theorem isIntCohomologySphere :
    Cech.IsIntCohomologySphere (UnitarySphere m) (4 * (m + 2) - 1) :=
  (Cech.isIntCohomologySphere_sphere (by omega) (by rw [finrank_pairs]; omega)).of_homeomorph
    homeomorphSphere.symm

/-! ### The orbit map -/

/-- **The orbit map `S^{4n-1} → D³`**,
`(u, v) ↦ (2 Re ⟨u, v⟩, -2 Im ⟨u, v⟩, |u|² - |v|²)`. -/
def base (A : UnitarySphere m) : DiskThree := A.toDiagonal.base

theorem coe_base (A : UnitarySphere m) :
    (A.base : EuclideanSpace ℝ (Fin 3)) = DiagonalSphere.bloch (A.valᴴ * A.val) := by
  rw [← conjTranspose_toDiagonal_mul]
  rfl

theorem base_eq_iff {A : UnitarySphere m} {x : DiskThree} :
    A.base = x ↔ A.valᴴ * A.val = density x.1 := by
  rw [← conjTranspose_toDiagonal_mul]
  exact DiagonalSphere.base_eq_iff

theorem continuous_base : Continuous (base (m := m)) :=
  DiagonalSphere.continuous_base.comp ((continuous_val.matrix_submatrix _ _).subtype_mk _)

theorem base_smul (g : unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (A : UnitarySphere m) :
    (g • A).base = A.base := by
  rw [base_eq_iff, val_smul, conjTranspose_mul_smul, ← base_eq_iff]

/-- **Pairs with the same image in `D³` lie in one orbit.** -/
theorem exists_smul_eq {A B : UnitarySphere m} (h : A.base = B.base) :
    ∃ g : unitaryGroup (Fin 2 ⊕ Fin m) ℂ, g • A = B := by
  obtain ⟨g, hg⟩ := DiagonalSphere.exists_smul_eq (A := A.toDiagonal) (B := B.toDiagonal) h
  have hg' := congrArg Subtype.val hg
  rw [DiagonalSphere.coe_smul, toDiagonal_val, toDiagonal_val] at hg'
  refine ⟨⟨g.1.submatrix finSumFinEquiv finSumFinEquiv, ?_⟩, val_injective ?_⟩
  · have h1 : g.1 * g.1ᴴ = 1 := mem_unitaryGroup_iff.1 g.2
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix,
      submatrix_mul_equiv, h1, submatrix_one_equiv]
  · have h2 (C : UnitarySphere m) :
        C.val = (C.val.submatrix finSumFinEquiv.symm id).submatrix finSumFinEquiv id := by
      rw [submatrix_submatrix, Equiv.symm_comp_self, Function.id_comp, submatrix_id_id]
    rw [val_smul, h2 A, h2 B, ← hg']
    exact submatrix_mul_equiv g.1 _ finSumFinEquiv finSumFinEquiv id

/-! ### Points over `S²` -/

/-- The `n × 2` matrix with the row `(a, b)` at `e₀` and zeros elsewhere: the pair
`(a e₀, b e₀)`. -/
def rowMat (a b : ℂ) : Matrix (Fin 2 ⊕ Fin m) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = Sum.inl 0 then ![a, b] j else 0

theorem rowMat_apply (a b : ℂ) (i : Fin 2 ⊕ Fin m) (j : Fin 2) :
    rowMat a b i j = if i = Sum.inl 0 then ![a, b] j else 0 :=
  rfl

theorem mul_rowMat_apply (M : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ) (a b : ℂ)
    (i : Fin 2 ⊕ Fin m) (j : Fin 2) :
    (M * rowMat a b : Matrix (Fin 2 ⊕ Fin m) (Fin 2) ℂ) i j = M i (Sum.inl 0) * ![a, b] j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl 0)]
  · rw [rowMat_apply, ite_eq_left rfl]
  · intro k _ hk
    rw [rowMat_apply, ite_eq_right hk, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem conjTranspose_rowMat_mul_apply (a b : ℂ) (i j : Fin 2) :
    ((rowMat (m := m) a b)ᴴ * rowMat a b : Matrix (Fin 2) (Fin 2) ℂ) i j =
      conj (![a, b] i) * ![a, b] j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl 0)]
  · rw [conjTranspose_apply, rowMat_apply, rowMat_apply, ite_eq_left rfl, ite_eq_left rfl]
    rfl
  · intro k _ hk
    rw [rowMat_apply, ite_eq_right hk, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The point `(a e₀, b e₀)` of `S^{4n-1}`, `|a|² + |b|² = 1`. -/
def row (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : UnitarySphere m :=
  ⟨rowMat a b, by
    rw [Finset.sum_eq_single (Sum.inl 0), Finset.sum_eq_single (Sum.inl 0)]
    · rw [rowMat_apply, rowMat_apply, ite_eq_left rfl, ite_eq_left rfl]
      exact h
    · intro k _ hk
      rw [rowMat_apply, ite_eq_right hk, norm_zero, zero_pow two_ne_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
    · intro k _ hk
      rw [rowMat_apply, ite_eq_right hk, norm_zero, zero_pow two_ne_zero]
    · exact fun h => absurd (Finset.mem_univ _) h⟩

theorem val_row (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    (row (m := m) a b h).val = rowMat a b :=
  rfl

/-- **The isotropy group of `(a e₀, b e₀)` is `U(n - 1)`.** -/
theorem stabilizer_row (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (row (m := m) a b h) = unitaryStabOne m := by
  ext g
  have hc : ∃ j : Fin 2, ![a, b] j ≠ 0 := by
    by_contra! hc
    have h0 : a = 0 := hc 0
    have h1 : b = 0 := hc 1
    rw [h0, h1] at h
    simp at h
  rw [mem_stabilizer_iff, ← val_injective.eq_iff, val_smul, val_row, unitaryStabOne,
    mem_unitaryVecStab, mulVec_single_one]
  constructor
  · intro hg
    obtain ⟨j, hj⟩ := hc
    funext i
    have h1 := congrFun (congrFun hg i) j
    rw [mul_rowMat_apply, rowMat_apply] at h1
    rw [col_apply]
    apply mul_right_cancel₀ hj
    rw [h1]
    by_cases hi : i = Sum.inl 0
    · subst hi; simp
    · simp [hi]
  · intro hg
    ext i j
    have h1 := congrFun hg i
    rw [col_apply] at h1
    rw [mul_rowMat_apply, rowMat_apply, h1]
    by_cases hi : i = Sum.inl 0
    · subst hi; simp
    · simp [hi]

theorem circleU_smul_row (z : Circle) (a b a' b' : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (h' : ‖a'‖ ^ 2 + ‖b'‖ ^ 2 = 1) (ha : z * a = a') (hb : z * b = b') :
    circleU (m := m) z • row (m := m) a b h = row a' b' h' := by
  apply val_injective
  rw [val_smul, circleU_val, val_row, val_row]
  ext i j
  rw [mul_rowMat_apply, circleMat, diagonal_apply, rowMat_apply, ← ha, ← hb]
  by_cases hi : i = Sum.inl 0
  · subst hi
    fin_cases j <;> simp
  · simp [hi]

theorem coe_base_row (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    ((row (m := m) a b h).base : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![2 * (conj a * b).re, -2 * (conj a * b).im, ‖a‖ ^ 2 - ‖b‖ ^ 2] := by
  rw [coe_base, val_row, DiagonalSphere.bloch]
  simp only [conjTranspose_rowMat_mul_apply]
  congr 2
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

/-- The number `√((1 + √(1 - |z|²))/2)`. -/
def rowCoeff (z : ℂ) : ℝ := Real.sqrt ((1 + diskHeight z) / 2)

theorem diskHeight_nonneg (z : ℂ) : 0 ≤ diskHeight z := Real.sqrt_nonneg _

theorem rowCoeff_sq (z : ℂ) : rowCoeff z ^ 2 = (1 + diskHeight z) / 2 :=
  Real.sq_sqrt (by linarith [diskHeight_nonneg z])

theorem rowCoeff_pos (z : ℂ) : 0 < rowCoeff z :=
  Real.sqrt_pos.2 (by linarith [diskHeight_nonneg z])

theorem continuous_rowCoeff : Continuous rowCoeff := by
  unfold rowCoeff diskHeight
  fun_prop

/-- `|z / (2 r)|² = (1 - √(1 - |z|²))/2` for `r = √((1 + √(1 - |z|²))/2)`. -/
theorem norm_div_rowCoeff_sq {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z / (2 * rowCoeff z : ℝ)‖ ^ 2 = (1 - diskHeight z) / 2 := by
  have hr := rowCoeff_pos z
  have hr2 := rowCoeff_sq z
  have hh := diskHeight_sq hz
  have h0 := diskHeight_nonneg z
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, mul_pow, hr2,
    div_eq_iff (by positivity)]
  linarith

theorem norm_rowCoeff_sq (z : ℂ) : ‖(rowCoeff z : ℂ)‖ ^ 2 = (1 + diskHeight z) / 2 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (rowCoeff_pos z).le, rowCoeff_sq]

theorem norm_upSection {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(rowCoeff z : ℂ)‖ ^ 2 + ‖conj (z / (2 * rowCoeff z : ℝ))‖ ^ 2 = 1 := by
  rw [Complex.norm_conj, norm_rowCoeff_sq, norm_div_rowCoeff_sq hz]
  ring

theorem norm_downSection {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z / (2 * rowCoeff z : ℝ)‖ ^ 2 + ‖(rowCoeff z : ℂ)‖ ^ 2 = 1 := by
  rw [norm_rowCoeff_sq, norm_div_rowCoeff_sq hz]
  ring

variable (m) in
/-- **The section over the upper hemisphere**: `z ↦ (r e₀, (z̄ / 2r) e₀)` with
`r² = (1 + √(1 - |z|²))/2`. -/
def upSection : C(DiskTwo, UnitarySphere m) :=
  ⟨fun z => row (rowCoeff z) (conj ((z : ℂ) / (2 * rowCoeff z : ℝ)))
      (norm_upSection (norm_le_one_diskTwo z)), by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    have hr : Continuous fun z : DiskTwo => rowCoeff (z : ℂ) :=
      continuous_rowCoeff.comp continuous_subtype_val
    simp only [rowMat_apply]
    split_ifs
    · fin_cases j
      · exact Complex.continuous_ofReal.comp hr
      · exact Complex.continuous_conj.comp (continuous_subtype_val.div
          (Complex.continuous_ofReal.comp (continuous_const.mul hr)) fun z => by
            exact_mod_cast (mul_pos two_pos (rowCoeff_pos z)).ne')
    · exact continuous_const⟩

variable (m) in
/-- **The section over the lower hemisphere**: `z ↦ ((z / 2r) e₀, r e₀)`. -/
def downSection : C(DiskTwo, UnitarySphere m) :=
  ⟨fun z => row ((z : ℂ) / (2 * rowCoeff z : ℝ)) (rowCoeff z)
      (norm_downSection (norm_le_one_diskTwo z)), by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    have hr : Continuous fun z : DiskTwo => rowCoeff (z : ℂ) :=
      continuous_rowCoeff.comp continuous_subtype_val
    simp only [rowMat_apply]
    split_ifs
    · fin_cases j
      · exact continuous_subtype_val.div
          (Complex.continuous_ofReal.comp (continuous_const.mul hr)) fun z => by
            exact_mod_cast (mul_pos two_pos (rowCoeff_pos z)).ne'
      · exact Complex.continuous_ofReal.comp hr
    · exact continuous_const⟩

theorem stabilizer_upSection (z : DiskTwo) :
    stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (upSection m z) = unitaryStabOne m :=
  stabilizer_row _ _ (norm_upSection (norm_le_one_diskTwo z))

theorem stabilizer_downSection (z : DiskTwo) :
    stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (downSection m z) = unitaryStabOne m :=
  stabilizer_row _ _ (norm_downSection (norm_le_one_diskTwo z))

theorem conj_div_mul_rowCoeff (z : ℂ) :
    conj (z / (2 * rowCoeff z : ℝ)) * rowCoeff z = conj z / 2 := by
  have h : (rowCoeff z : ℂ) ≠ 0 := by exact_mod_cast (rowCoeff_pos z).ne'
  rw [map_div₀, Complex.conj_ofReal]
  push_cast
  field_simp

theorem coe_base_upSection (z : DiskTwo) :
    ((upSection m z).base : EuclideanSpace ℝ (Fin 3)) = hemispherePoint 1 z := by
  refine (coe_base_row _ _ (norm_upSection (norm_le_one_diskTwo z))).trans ?_
  rw [Complex.norm_conj, norm_rowCoeff_sq, norm_div_rowCoeff_sq (norm_le_one_diskTwo z),
    Complex.conj_ofReal, mul_comm (rowCoeff (z : ℂ) : ℂ), conj_div_mul_rowCoeff, hemispherePoint]
  congr 1
  funext i
  fin_cases i
  · simp; ring
  · simp; ring
  · simp; ring

theorem coe_base_downSection (z : DiskTwo) :
    ((downSection m z).base : EuclideanSpace ℝ (Fin 3)) = hemispherePoint (-1) z := by
  refine (coe_base_row _ _ (norm_downSection (norm_le_one_diskTwo z))).trans ?_
  rw [norm_rowCoeff_sq, norm_div_rowCoeff_sq (norm_le_one_diskTwo z), conj_div_mul_rowCoeff,
    hemispherePoint]
  congr 1
  funext i
  fin_cases i
  · simp; ring
  · simp; ring
  · simp; ring

/-- **On the equator the two sections differ by `diag(z, 1, …, 1)`.** -/
theorem circleU_smul_upSection (z : Circle) :
    circleU (m := m) z • upSection m (circleToDisk z) = downSection m (circleToDisk z) := by
  have hh : diskHeight (z : ℂ) = 0 := by simp [diskHeight]
  have hr := rowCoeff_sq (z : ℂ)
  rw [hh, add_zero] at hr
  have h0 : (rowCoeff (z : ℂ) : ℂ) ≠ 0 := by exact_mod_cast (rowCoeff_pos (z : ℂ)).ne'
  have hr' : (rowCoeff (z : ℂ) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, hr]
    push_cast
    rfl
  refine circleU_smul_row z _ _ _ _ (norm_upSection (norm_le_one_diskTwo _))
    (norm_downSection (norm_le_one_diskTwo _)) ?_ ?_
  · change (z : ℂ) * rowCoeff (z : ℂ) = (z : ℂ) / (2 * rowCoeff (z : ℂ) : ℝ)
    push_cast
    rw [eq_div_iff (mul_ne_zero two_ne_zero h0)]
    linear_combination 2 * (z : ℂ) * hr'
  · change (z : ℂ) * conj ((z : ℂ) / (2 * rowCoeff (z : ℂ) : ℝ)) = rowCoeff (z : ℂ)
    have hz : (z : ℂ) * conj (z : ℂ) = 1 := by
      rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, hz]
    push_cast
    rw [div_eq_iff (mul_ne_zero two_ne_zero h0)]
    linear_combination -2 * hr'

/-! ### Points over the interior -/

variable (m) in
/-- The `n × 2` matrix with columns `e₀` and `e₁`. -/
def pairMat : Matrix (Fin 2 ⊕ Fin m) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = Sum.inl j then 1 else 0

theorem mul_pairMat_apply (M : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ) (i : Fin 2 ⊕ Fin m)
    (j : Fin 2) :
    (M * pairMat m : Matrix (Fin 2 ⊕ Fin m) (Fin 2) ℂ) i j = M i (Sum.inl j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl j)]
  · simp [pairMat]
  · intro k _ hk
    simp [pairMat, hk]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem conjTranspose_pairMat_mul : (pairMat m)ᴴ * pairMat m = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl i)]
  · by_cases h : i = j
    · subst h; simp [pairMat]
    · simp [pairMat, h]
  · intro k _ hk
    simp [pairMat, hk]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem conjTranspose_pairMat_mul_mul (R : Matrix (Fin 2) (Fin 2) ℂ) :
    (pairMat m * R)ᴴ * (pairMat m * R) = Rᴴ * R := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pairMat m)ᴴ,
    conjTranspose_pairMat_mul, Matrix.one_mul]

variable (m) in
/-- **A point over `x ∈ D³`**: the pair of the columns of the positive square root of
`½ (1 + x·σ)` in `ℂ² ⊆ ℂⁿ`. -/
def center (x : DiskThree) : UnitarySphere m :=
  ⟨pairMat m * densityRoot x.1, (mem_iff _).2 (by
    rw [conjTranspose_pairMat_mul_mul, DiagonalSphere.conjTranspose_densityRoot_mul,
      trace_density])⟩

theorem base_center (x : DiskThree) : (center m x).base = x :=
  base_eq_iff.2 ((conjTranspose_pairMat_mul_mul _).trans
    (DiagonalSphere.conjTranspose_densityRoot_mul x))

/-- **The isotropy group of a pair of independent vectors of `ℂ²` is `U(n - 2)`.** -/
theorem stabilizer_center {x : DiskThree} (hx : ‖x.1‖ < 1) :
    stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (center m x) = unitaryStabTwo m := by
  have hdet : IsUnit (densityRoot x.1).det := by
    rw [det_densityRoot hx.le, isUnit_iff_ne_zero, Complex.ofReal_ne_zero]
    have : 0 < √(1 - ‖x.1‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg x.1])
    positivity
  ext g
  have h₁ : g ∈ stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (center m x) ↔
      g.1 * pairMat m = pairMat m := by
    rw [mem_stabilizer_iff, ← val_injective.eq_iff, val_smul]
    change g.1 * (pairMat m * densityRoot x.1) = pairMat m * densityRoot x.1 ↔ _
    rw [← Matrix.mul_assoc]
    constructor
    · intro h
      have h2 := congrArg (· * (densityRoot x.1)⁻¹) h
      simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one] using h2
    · exact fun h => by rw [h]
  have h₂ (j : Fin 2) : g ∈ unitaryVecStab (unitVec (Sum.inl j)) ↔
      ∀ i, g.1 i (Sum.inl j) = pairMat m i j := by
    rw [mem_unitaryVecStab, mulVec_single_one, funext_iff]
    refine forall_congr' fun i => ?_
    rw [col_apply]
    have : unitVec (Sum.inl j) i = pairMat m i j := by simp [pairMat, Pi.single_apply]
    rw [this]
  rw [h₁, unitaryStabTwo, Subgroup.mem_inf, h₂, h₂, ← Matrix.ext_iff]
  simp only [mul_pairMat_apply]
  constructor
  · exact fun h => ⟨fun i => h i 0, fun i => h i 1⟩
  · rintro ⟨h0, h1⟩ i j
    fin_cases j
    · exact h0 i
    · exact h1 i

/-- **The orbit types of the linear action**: `U(n)/U(n - 1)` over `S²` and `U(n)/U(n - 2)` over
the interior of `D³`. -/
theorem orbitTypeOf_eq (A : UnitarySphere m) :
    orbitTypeOf (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) A = diskOrbitType m A.base := by
  have key {B : UnitarySphere m} (h : B.base = A.base) :
      orbitTypeOf (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) A = OrbitType.mk (stabilizer _ B) := by
    obtain ⟨g, rfl⟩ := exists_smul_eq h
    exact orbitTypeOf_smul _ g B
  rw [diskOrbitType]
  split_ifs with hx
  · have hs : (⟨A.base.1, mem_sphere_zero_iff_norm.2 hx⟩ : SphereTwo) ∈
        range (diskHemisphere hemisphereSign_one) ∪
          range (diskHemisphere hemisphereSign_neg_one) := by
      rw [range_hemisphere_union]
      exact mem_univ _
    rcases hs with ⟨z, hz⟩ | ⟨z, hz⟩
    · rw [key (B := upSection m z) (Subtype.ext ((coe_base_upSection z).trans
        (congrArg Subtype.val hz))), stabilizer_upSection]
    · rw [key (B := downSection m z) (Subtype.ext ((coe_base_downSection z).trans
        (congrArg Subtype.val hz))), stabilizer_downSection]
  · rw [key (base_center A.base), stabilizer_center
      (lt_of_le_of_ne (mem_closedBall_zero_iff.1 A.base.2) hx)]

end UnitarySphere

variable (m) in
/-- **The linear action of `U(n)` on `S^{4n-1}` as a `U(n)`-space over `D³`** (Bredon,
*Introduction to Compact Transformation Groups*, Example V.5.2 (p. 251)), `n = m + 2`: the orbit
map is `(u, v) ↦ (2 Re ⟨u, v⟩, -2 Im ⟨u, v⟩, |u|² - |v|²)`. -/
def unitarySphereSpaceOver : SpaceOver (diskOrbitType m) (UnitarySphere m) where
  homeo := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (Quotient.lift (UnitarySphere.base (m := m)) fun A B hAB => by
        obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hAB)
        exact UnitarySphere.base_smul g B)
      ⟨fun a b hab => by
        induction a using Quotient.inductionOn with
        | h A =>
        induction b using Quotient.inductionOn with
        | h B =>
        obtain ⟨g, hg⟩ := UnitarySphere.exists_smul_eq (A := B) (B := A) hab.symm
        exact Quotient.sound (orbitRel_apply.2 ⟨g, hg⟩),
      fun x => ⟨Quotient.mk _ (UnitarySphere.center m x), UnitarySphere.base_center x⟩⟩)
    (UnitarySphere.continuous_base.quotient_lift _)
  orbitStructure_homeo q := by
    induction q using Quotient.inductionOn with
    | h A => exact (UnitarySphere.orbitTypeOf_eq A).symm

theorem unitarySphereSpaceOver_proj (A : UnitarySphere m) :
    (unitarySphereSpaceOver m).proj A = A.base :=
  rfl

/-! ### Sections of the singular part from sections of the space -/

section Hemispheres

variable {W : Type*} [TopologicalSpace W] [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W]
  [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W]
  {s : SpaceOver (diskOrbitType m) W}

/-- The points `b ∈ S²` as points of the bottom of the collar of `D³`. -/
theorem onI_zero_eq_iff {b : SphereTwo} {x : DiskThree} :
    diskThreeCollar.onI (b, 0) = x ↔ (x : EuclideanSpace ℝ (Fin 3)) = b := by
  rw [Subtype.ext_iff]
  exact ⟨fun h => h.symm.trans (diskThreeCollar_bottom b), fun h =>
    (diskThreeCollar_bottom b).trans h.symm⟩

/-- **Hemisphere sections of the singular bundle** from maps `D² → W` over the hemispheres. -/
def hemisphereSectionsOf (a b : C(DiskTwo, W))
    (ha : ∀ z, (s.proj (a z) : EuclideanSpace ℝ (Fin 3)) = hemispherePoint 1 z)
    (hb : ∀ z, (s.proj (b z) : EuclideanSpace ℝ (Fin 3)) = hemispherePoint (-1) z)
    (ha' : ∀ z, stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (a z) = unitaryStabOne m)
    (hb' : ∀ z, stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (b z) = unitaryStabOne m) :
    HemisphereSections (s.singularPart diskThreeCollar) where
  up := ⟨fun z => ⟨a z, diskHemisphere hemisphereSign_one z,
    onI_zero_eq_iff.2 (ha z)⟩, a.continuous.subtype_mk _⟩
  down := ⟨fun z => ⟨b z, diskHemisphere hemisphereSign_neg_one z,
    onI_zero_eq_iff.2 (hb z)⟩, b.continuous.subtype_mk _⟩
  proj_up z := s.singularPart_proj_eq diskThreeCollar (onI_zero_eq_iff.2 (ha z))
  proj_down z := s.singularPart_proj_eq diskThreeCollar (onI_zero_eq_iff.2 (hb z))
  stabilizer_up z := (SubMulAction.stabilizer_of_subMul _).trans (ha' z)
  stabilizer_down z := (SubMulAction.stabilizer_of_subMul _).trans (hb' z)

end Hemispheres

variable (m) in
/-- The sections of `S^{4n-1}` over the hemispheres. -/
def unitarySphereSections :
    HemisphereSections ((unitarySphereSpaceOver m).singularPart diskThreeCollar) :=
  hemisphereSectionsOf (s := unitarySphereSpaceOver m)
    (UnitarySphere.upSection m) (UnitarySphere.downSection m)
    UnitarySphere.coe_base_upSection UnitarySphere.coe_base_downSection
    UnitarySphere.stabilizer_upSection UnitarySphere.stabilizer_downSection

theorem clutching_unitarySphereSections : (unitarySphereSections m).clutching = .id Circle :=
  ContinuousMap.ext fun z => ((unitarySphereSections m).clutching_eq_iff z z).2
    (Subtype.ext (UnitarySphere.circleU_smul_upSection z))

/-- **The linear action has the class `1`**: the clutching degree of the singular bundle of
`S^{4n-1}`, whose principal `S¹`-bundle is the Hopf bundle `S³ → S²`, is `1`. -/
theorem clutchingDegree_unitarySphere :
    clutchingDegree ((unitarySphereSpaceOver m).singularPart diskThreeCollar)
      (diskOrbitType_onI_zero m) = 1 := by
  rw [clutchingDegree_eq _ (unitarySphereSections m), clutching_unitarySphereSections]
  have h : (ContinuousMap.id Circle) = ⟨fun z => z ^ (1 : ℤ), continuous_zpow 1⟩ :=
    ContinuousMap.ext fun z => (zpow_one z).symm
  rw [h, ContinuousMap.circleDegree_zpow]

end TopComb

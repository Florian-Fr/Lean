module

public import TopComb.MiddleDimension.HasseMinkowski
public import TopComb.FramedManifolds.Signature
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Isotropic vectors of even unimodular forms

An even unimodular integral form of index `0` on a nonzero free abelian group has a primitive
isotropic vector. In at least five variables this is the theorem of Hasse and Minkowski; in two and
four variables Minkowski's theorem on convex bodies gives a vector `x ≠ 0` with `|β(x, x)| < 2`.

* `TopComb.MiddleDimension.exists_isotropic_matrix`: the statement for matrices;
* `TopComb.MiddleDimension.exists_primitive_isotropic`: the statement for free abelian groups.
-/

noncomputable section

open QuadraticMap QuadraticForm TauCeti Module Matrix Set MeasureTheory
open TopComb.FramedManifolds

namespace TopComb.MiddleDimension

section MatrixForm

variable (K : Type) [Field K] {r : ℕ}

/-- The quadratic form `x ↦ ∑ xᵢ Gᵢⱼ xⱼ` over a field `K` of an integral matrix `G`. -/
def matrixForm (G : Matrix (Fin r) (Fin r) ℤ) : QuadraticForm K (Fin r → K) :=
  (G.map (Int.cast : ℤ → K)).toQuadraticForm'

variable {K} {G : Matrix (Fin r) (Fin r) ℤ}

theorem matrixForm_apply (x : Fin r → K) :
    matrixForm K G x = x ⬝ᵥ (G.map (Int.cast : ℤ → K)) *ᵥ x := by
  rw [matrixForm, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']

/-- A change of the field. -/
theorem matrixForm_map {F : Type} [Field F] (i : K →+* F) (x : Fin r → K) :
    matrixForm F G (i ∘ x) = i (matrixForm K G x) := by
  have h : i ∘ (G.map (Int.cast : ℤ → K) *ᵥ x) = G.map (Int.cast : ℤ → F) *ᵥ (i ∘ x) := by
    refine funext fun k ↦ (RingHom.map_mulVec i _ x k).trans ?_
    refine congrArg (fun N : Matrix (Fin r) (Fin r) F ↦ (N *ᵥ (i ∘ x)) k) ?_
    ext a b
    simp
  rw [matrixForm_apply, matrixForm_apply, RingHom.map_dotProduct, h]

theorem matrixForm_intCast (x : Fin r → ℤ) :
    matrixForm K G (fun j ↦ (x j : K)) = ((x ⬝ᵥ G *ᵥ x : ℤ) : K) := by
  have h1 := RingHom.map_dotProduct (Int.castRingHom K) x (G *ᵥ x)
  rw [show (Int.castRingHom K) ∘ (G *ᵥ x) = G.map (Int.cast : ℤ → K) *ᵥ fun j ↦ (x j : K) from
    funext fun k ↦ RingHom.map_mulVec (Int.castRingHom K) G x k] at h1
  rw [matrixForm_apply]
  exact h1.symm

variable [Invertible (2 : K)]

theorem associated_toQuadraticForm' {M : Matrix (Fin r) (Fin r) K} (hM : M.IsSymm) :
    M.toQuadraticForm'.associated = Matrix.toLinearMap₂' K M := by
  refine associated_left_inverse K fun x y ↦ ?_
  rw [Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply', dotProduct_comm,
    ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, hM.eq]

theorem discr'_toQuadraticForm' {M : Matrix (Fin r) (Fin r) K} (hM : M.IsSymm) :
    M.toQuadraticForm'.discr' = M.det := by
  rw [QuadraticForm.discr', QuadraticForm.toMatrix', associated_toQuadraticForm' hM,
    LinearMap.toMatrix'_toLinearMap₂']

theorem discr'_weightedSumSquares (w : Fin r → K) :
    QuadraticForm.discr' (weightedSumSquares K w) = ∏ i, w i := by
  have h : weightedSumSquares K w = (Matrix.diagonal w).toQuadraticForm' := by
    refine QuadraticMap.ext fun x ↦ ?_
    rw [weightedSumSquares_apply, Matrix.toQuadraticForm',
      LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply', dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_diagonal, smul_eq_mul]
    ring
  rw [h, discr'_toQuadraticForm' (Matrix.isSymm_diagonal w), Matrix.det_diagonal]

theorem discr'_matrixForm (hG : G.IsSymm) : (matrixForm K G).discr' = (G.det : K) := by
  rw [matrixForm, discr'_toQuadraticForm' (hG.map _)]
  exact (Int.cast_det G).symm

theorem nondegenerate_matrixForm [CharZero K] (hG : G.IsSymm) (hu : IsUnit G.det) :
    (matrixForm K G).Nondegenerate := by
  rw [← nondegenerate_associated_iff, matrixForm, associated_toQuadraticForm' (hG.map _),
    LinearMap.nondegenerate_toLinearMap₂'_iff_det_ne_zero]
  have h : (G.map (Int.cast : ℤ → K)).det = (G.det : K) := (Int.cast_det G).symm
  rw [h]
  exact Int.cast_ne_zero.2 hu.ne_zero

end MatrixForm

section Minkowski

variable {r : ℕ} {G : Matrix (Fin r) (Fin r) ℤ}

/-- **Minkowski's bound**: an integral form in two or four variables whose determinant is a unit
takes a value `|q(x)| < 2`, `x ≠ 0`. -/
theorem exists_abs_lt_two {k : ℕ} (hr : r = 2 * k) (hk : k = 1 ∨ k = 2) (hG : G.IsSymm)
    (hu : IsUnit G.det) : ∃ x : Fin r → ℤ, x ≠ 0 ∧ |x ⬝ᵥ G *ᵥ x| < 2 := by
  have hr0 : 0 < r := by omega
  have h1 := equivalent_one_neg_one_weighted_sum_squared (matrixForm ℝ G)
    (nondegenerate_associated_iff.2 (nondegenerate_matrixForm hG hu)).1
  rw [finrank_fin_fun] at h1
  obtain ⟨w, hw, ⟨e⟩⟩ := h1
  let A : (Fin r → ℝ) →ₗ[ℝ] Fin r → ℝ := e.toLinearEquiv
  have hA (x) : ∑ i, w i * (A x i * A x i) = matrixForm ℝ G x := by
    rw [← e.map_app x, weightedSumSquares_apply]
    rfl
  -- The determinant of `A` is `±1`.
  have hdet : |LinearMap.det A| = 1 := by
    have h3 : matrixForm ℝ G = (weightedSumSquares ℝ w).comp A := QuadraticMap.ext fun x ↦
      (e.map_app x).symm
    have h4 := discr'_matrixForm (K := ℝ) hG
    rw [h3, QuadraticForm.discr'_comp, discr'_weightedSumSquares, LinearMap.det_toMatrix'] at h4
    have h5 : |∏ i, w i| = 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one fun i _ ↦ by rcases hw i with h | h <;> simp [h]
    have h6 : |((G.det : ℤ) : ℝ)| = 1 := by
      rw [← Int.cast_abs, Int.isUnit_iff_abs_eq.1 hu, Int.cast_one]
    have h7 := congrArg abs h4
    rw [abs_mul, abs_mul, h5, h6, mul_one] at h7
    nlinarith [abs_nonneg (LinearMap.det A)]
  have hdet0 : LinearMap.det A ≠ 0 := fun h ↦ by simp [h] at hdet
  -- The convex body.
  let B : Set (Fin r → ℝ) := A ⁻¹' (WithLp.toLp 2 ⁻¹'
    Metric.ball (0 : EuclideanSpace ℝ (Fin r)) √(19 / 10))
  have hB (x) : x ∈ B ↔ ∑ i, A x i * A x i < 19 / 10 := by
    change WithLp.toLp 2 (A x) ∈ Metric.ball _ _ ↔ _
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt_sqrt_iff
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [pow_two]
  have hvol : volume B = ENNReal.ofReal √(19 / 10) ^ r *
      ENNReal.ofReal (Real.pi ^ k / (k.factorial : ℝ)) := by
    have : Nonempty (Fin r) := ⟨⟨0, hr0⟩⟩
    rw [Measure.addHaar_preimage_linearMap volume hdet0, abs_inv, hdet, inv_one,
      ENNReal.ofReal_one, one_mul,
      (PiLp.volume_preserving_toLp (Fin r)).measure_preimage
        Metric.isOpen_ball.measurableSet.nullMeasurableSet,
      InnerProductSpace.volume_ball_of_dim_even (k := k) (by simp [hr]), finrank_euclideanSpace_fin]
  have : Countable (Submodule.span ℤ (range (Pi.basisFun ℝ (Fin r)))).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (range (Pi.basisFun ℝ (Fin r)))))
  have hconv : Convex ℝ B := ((convex_ball _ _).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toLinearMap).linear_preimage A
  have hsymm : ∀ x ∈ B, -x ∈ B := fun x hx ↦ by
    rw [hB] at hx ⊢
    simpa using hx
  have hlt : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin r))) *
      2 ^ finrank ℝ (Fin r → ℝ) < volume B := by
    rw [hvol, ZSpan.volume_fundamentalDomain, finrank_fin_fun]
    have h3 : (Matrix.of (Pi.basisFun ℝ (Fin r))).det = 1 := by
      rw [← Matrix.det_one (n := Fin r)]
      congr 1
      ext i j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    have h4 : (0 : ℝ) ≤ √(19 / 10) ^ r := by positivity
    rw [h3, abs_one, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul h4, show (2 : ENNReal) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_pow two_pos.le, hr, pow_mul, pow_mul, Real.sq_sqrt (by norm_num)]
    have h5 := Real.pi_gt_three
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    rcases hk with rfl | rfl
    · norm_num [Nat.factorial]
      linarith
    · norm_num [Nat.factorial]
      nlinarith
  obtain ⟨⟨x, hx⟩, hx0, hxB⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin r)) volume) hsymm hconv hlt
  · have hx1 := ((Pi.basisFun ℝ (Fin r)).mem_span_iff_repr_mem ℤ x).1 hx
    choose z hz using hx1
    have hz' : x = fun i ↦ (z i : ℝ) := funext fun i ↦ (hz i).symm
    refine ⟨z, fun h ↦ hx0 (Subtype.ext ?_), ?_⟩
    · refine hz'.trans ?_
      rw [h]
      exact funext fun _ ↦ Int.cast_zero
    · have h3 := (hB x).1 hxB
      have h4 : |matrixForm ℝ G x| ≤ ∑ i, A x i * A x i := by
        rw [← hA]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul, abs_mul_self]
        rcases hw i with h | h <;> simp [h]
      rw [hz', matrixForm_intCast] at h4
      have h5 : ((|z ⬝ᵥ G *ᵥ z| : ℤ) : ℝ) < (2 : ℤ) := by
        rw [Int.cast_abs]
        refine h4.trans_lt ?_
        rw [← hz']
        exact h3.trans (by norm_num)
      exact Int.cast_lt.1 h5

/-- **Isotropic vectors, for matrices**: an even symmetric integral matrix of size `r > 0` with
determinant `±1` whose real form has index `0` has an isotropic vector. -/
theorem exists_isotropic_matrix (hr : 0 < r) (hG : G.IsSymm) (hu : IsUnit G.det)
    (he : ∀ x : Fin r → ℤ, Even (x ⬝ᵥ G *ᵥ x)) (hi : quadIndex (matrixForm ℝ G) = 0) :
    ∃ x : Fin r → ℤ, x ≠ 0 ∧ x ⬝ᵥ G *ᵥ x = 0 := by
  have hR := nondegenerate_matrixForm (K := ℝ) hG hu
  have h1 := sigPos_add_sigNeg_add_radical (Q := matrixForm ℝ G)
  rw [hR.radical_eq_bot, finrank_bot, add_zero, finrank_fin_fun] at h1
  have h2 : sigPos (matrixForm ℝ G) = sigNeg (matrixForm ℝ G) := by
    rw [quadIndex] at hi
    omega
  by_cases h5 : 5 ≤ r
  · have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
    -- Rational vectors on which the form is positive and negative.
    have hcont : Continuous (matrixForm ℝ G) := by
      simp only [funext (matrixForm_apply (K := ℝ) (G := G)), dotProduct, mulVec]
      fun_prop
    have hdense : DenseRange fun x : Fin r → ℚ ↦ (algebraMap ℚ ℝ) ∘ x :=
      DenseRange.piMap fun _ ↦ Rat.denseRange_cast
    have key (P : ℝ → Prop) (hP : IsOpen {t | P t}) (hx : ∃ x, P (matrixForm ℝ G x)) :
        ∃ x : Fin r → ℚ, P ((matrixForm ℚ G x : ℚ) : ℝ) := by
      obtain ⟨_, hy, x, rfl⟩ := hdense.inter_open_nonempty _ (hP.preimage hcont) hx
      refine ⟨x, ?_⟩
      have h3 := matrixForm_map (G := G) (algebraMap ℚ ℝ) x
      rw [eq_ratCast] at h3
      exact h3 ▸ hy
    have hpos : ∃ x : Fin r → ℚ, 0 < matrixForm ℚ G x := by
      obtain ⟨x, hx⟩ := key (0 < ·) isOpen_Ioi (by
        by_contra! h
        have h3 := sigPos_add_finrank_le_of_nonpos (Q := matrixForm ℝ G) (V := ⊤) fun x _ ↦ h x
        rw [finrank_top, finrank_fin_fun] at h3
        omega)
      exact ⟨x, Rat.cast_pos.1 hx⟩
    have hneg : ∃ x : Fin r → ℚ, matrixForm ℚ G x < 0 := by
      obtain ⟨x, hx⟩ := key (· < 0) isOpen_Iio (by
        by_contra! h
        have h3 := sigPos_add_finrank_le_of_nonpos (Q := -matrixForm ℝ G) (V := ⊤) fun x _ ↦ by
          rw [_root_.neg_apply]
          exact neg_nonpos.2 (h x)
        rw [finrank_top, finrank_fin_fun, sigPos_neg] at h3
        omega)
      exact ⟨x, Rat.cast_lt_zero.1 hx⟩
    obtain ⟨x, hx⟩ := hpos
    obtain ⟨y, hy⟩ := hneg
    obtain ⟨v, hv, hv0⟩ := (not_anisotropic_iff_exists _).1
      (not_anisotropic_of_indefinite (nondegenerate_matrixForm (K := ℚ) hG hu)
        (by rwa [finrank_fin_fun]) hx hy)
    -- Clear the denominators.
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
    choose z hz using hd
    have hd0 : ((d : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero d)
    have hz' : (fun i ↦ (z i : ℚ)) = ((d : ℤ) : ℚ) • v := funext fun i ↦ by
      have h3 := hz i
      rw [zsmul_eq_mul] at h3
      exact h3
    refine ⟨z, fun h ↦ hv ?_, ?_⟩
    · refine (smul_eq_zero.1 (hz'.symm.trans ?_)).resolve_left hd0
      rw [h]
      exact funext fun _ ↦ Int.cast_zero
    · have h3 := matrixForm_intCast (K := ℚ) (G := G) z
      rw [hz', QuadraticMap.map_smul, hv0, smul_zero] at h3
      exact Int.cast_eq_zero.1 h3.symm
  · obtain ⟨k, hk, hk'⟩ : ∃ k, r = 2 * k ∧ (k = 1 ∨ k = 2) :=
      ⟨sigPos (matrixForm ℝ G), by omega, by omega⟩
    obtain ⟨x, hx, hx'⟩ := exists_abs_lt_two hk hk' hG hu
    obtain ⟨m, hm⟩ := he x
    exact ⟨x, hx, by rw [abs_lt] at hx'; omega⟩

end Minkowski

section Modules

/-- **Primitive isotropic vectors of even unimodular forms.** Let `β` be an even symmetric bilinear
form on a nonzero finitely generated free abelian group `H` such that each homomorphism `H → ℤ` is
`β(x, ·)` for some `x`, and let `Q` be a real quadratic form that extends `x ↦ β(x, x)` along a
homomorphism `j : H → V` that carries a basis to a basis. If the index of `Q` is `0`, then there is
a primitive `x ∈ H` with `β(x, x) = 0`. -/
theorem exists_primitive_isotropic {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℝ V]
    {r : ℕ} (hr : 0 < r) (b : Basis (Fin r) ℤ H) (c : Basis (Fin r) ℝ V) (j : H →+ V)
    (hj : ∀ i, j (b i) = c i) (β : H →ₗ[ℤ] H →ₗ[ℤ] ℤ) (hs : ∀ x y, β x y = β y x)
    (he : ∀ x, Even (β x x)) (hu : ∀ l : H →ₗ[ℤ] ℤ, ∃ x, β x = l) (Q : QuadraticForm ℝ V)
    (hQ : ∀ x, Q (j x) = β x x) (hi : quadIndex Q = 0) :
    ∃ x, β x x = 0 ∧ ∀ (m : ℤ) y, x = m • y → IsUnit m := by
  let G : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i k ↦ β (b i) (b k)
  have hG (x : Fin r → ℤ) : x ⬝ᵥ G *ᵥ x = β (b.equivFun.symm x) (b.equivFun.symm x) := by
    rw [b.equivFun_symm_apply]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, dotProduct, mulVec,
      smul_eq_mul, G, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hdet : IsUnit G.det := by
    choose y hy using fun k ↦ hu (b.coord k)
    have h1 : (Matrix.of fun k i ↦ b.repr (y k) i) * G = 1 := by
      ext k l
      have h2 : β (y k) (b l) = ∑ i, b.repr (y k) i * β (b i) (b l) := by
        conv_lhs => rw [← b.sum_repr (y k)]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [Matrix.mul_apply, Matrix.one_apply]
      refine h2.symm.trans ?_
      rw [hy, Basis.coord_apply, b.repr_self, Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    have h3 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one] at h3
    exact IsUnit.of_mul_eq_one_right _ h3
  have hQ' : quadIndex (matrixForm ℝ G) = 0 := by
    have h2 : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    have h3 (x y : H) : Q.associated (j x) (j y) = β x y := by
      have h4 : (β (x + y) (x + y) : ℝ) - β x x - β y y = 2 * β x y := by
        rw [LinearMap.map_add₂, map_add, map_add, hs y x]
        push_cast
        ring
      rw [QuadraticMap.associated_apply, ← map_add, hQ, hQ, hQ, h4]
      change ⅟(2 : ℝ) * (2 * _) = _
      rw [invOf_mul_cancel_left']
    rw [← hi]
    refine quadIndex_eq_of_linearEquiv c.equivFun.symm fun x ↦ ?_
    rw [← QuadraticMap.associated_eq_self_apply ℝ Q, c.equivFun_symm_apply, matrixForm_apply]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, dotProduct, mulVec,
      smul_eq_mul, G, Matrix.map_apply, Matrix.of_apply, Finset.mul_sum, ← hj, h3]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  obtain ⟨x, hx0, hx⟩ := exists_isotropic_matrix hr (Matrix.IsSymm.ext fun i k ↦ hs _ _) hdet
    (fun x ↦ hG x ▸ he _) hQ'
  -- Divide by the greatest common divisor of the coordinates.
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
  obtain ⟨a, ha, hg⟩ := Finset.extract_gcd x ⟨i, Finset.mem_univ i⟩
  have hd : Finset.univ.gcd x ≠ 0 := fun h ↦
    hi (Finset.gcd_eq_zero_iff.1 h i (Finset.mem_univ i))
  have hxa : x = Finset.univ.gcd x • a := funext fun i ↦ ha i (Finset.mem_univ i)
  refine ⟨b.equivFun.symm a, ?_, fun m y hy ↦ ?_⟩
  · replace hx := (hG x).symm.trans hx
    rw [hxa, map_smul, LinearMap.map_smul₂, map_smul, smul_eq_zero, smul_eq_zero] at hx
    exact (hx.resolve_left hd).resolve_left hd
  · have h4 : a = m • b.equivFun y := by
      rw [← map_smul, ← hy, LinearEquiv.apply_symm_apply]
    exact isUnit_of_dvd_one (hg ▸ Finset.dvd_gcd fun i _ ↦ ⟨b.equivFun y i, congrFun h4 i⟩)

end Modules

end TopComb.MiddleDimension

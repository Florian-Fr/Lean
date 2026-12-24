module

public import TopComb.KTheory.StructuredIndex.SymmetricFamilies

/-!
# Real coordinates for symmetric families

Let `J` be a conjugate-linear map with `J² = 1` on a finite-dimensional complex space `H`. There
are coordinates `H ≃ ℂⁿ` for which `J` is the complex conjugation of the coordinates
(`TopComb.exists_real_coordinates`). Hence a symmetric family of type `1` is given by idempotent
real matrices (`TopComb.SymmetricFamily.exists_real_matrices`), and each family of idempotent real
matrices gives a symmetric family of type `1` (`TopComb.SymmetricFamily.ofReal`). If `J² = -1`,
then the dimension of `H` is even (`TopComb.even_finrank_of_struct`).
-/

@[expose] public section

noncomputable section

open Module Matrix
open scoped ComplexConjugate

namespace TopComb

section Structure

variable {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]

/-- **Real coordinates.** A conjugate-linear map with square one is the conjugation of the
coordinates for a basis. -/
theorem exists_real_coordinates (J : H →ₗ⋆[ℂ] H) (hJ : ∀ v, J (J v) = v) :
    ∃ T : H ≃ₗ[ℂ] (Fin (finrank ℂ H) → ℂ), ∀ v i, T (J v) i = conj (T v i) := by
  let _ : Module ℝ H := Module.complexToReal H
  have hr (r : ℝ) (v : H) : J (r • v) = r • J v := by
    rw [← Complex.coe_smul, J.map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
  let R : Submodule ℝ H :=
    { carrier := {v | J v = v}
      add_mem' := fun {a b} ha hb ↦ by
        change J (a + b) = a + b
        rw [map_add, ha, hb]
      zero_mem' := map_zero J
      smul_mem' := fun r v hv ↦ by
        change J (r • v) = r • v
        rw [hr, hv] }
  have : FiniteDimensional ℝ H := FiniteDimensional.complexToReal H
  let b := finBasis ℝ R
  have hb (i) : J (b i : H) = b i := (b i).2
  have hz (z : ℂ) (v : H) : z • v = z.re • v + z.im • (Complex.I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  have hsum (c : Fin (finrank ℝ R) → ℝ) (h : ∑ i, c i • (b i : H) = 0) : c = 0 := by
    have h1 : ∑ i, c i • b i = 0 := Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact h)
    exact funext (Fintype.linearIndependent_iff.1 b.linearIndependent c h1)
  have hli : LinearIndependent ℂ fun i ↦ (b i : H) := by
    refine Fintype.linearIndependent_iff.2 fun c hc ↦ ?_
    have h1 : ∑ i, conj (c i) • (b i : H) = 0 := by
      have h2 := congrArg J hc
      rw [map_sum, map_zero] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [J.map_smulₛₗ, hb]
    have h3 : ∑ i, (c i).re • (b i : H) = 0 := by
      have h4 : ∑ i, (c i).re • (b i : H) =
          (2 : ℂ)⁻¹ • (∑ i, c i • (b i : H) + ∑ i, conj (c i) • (b i : H)) := by
        rw [← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← add_smul, smul_smul, Complex.add_conj, ← Complex.coe_smul]
        congr 1
        push_cast
        ring
      rw [h4, hc, h1, add_zero, smul_zero]
    have h5 : ∑ i, (c i).im • (b i : H) = 0 := by
      have h4 : ∑ i, (c i).im • (b i : H) =
          (2 * Complex.I)⁻¹ • (∑ i, c i • (b i : H) - ∑ i, conj (c i) • (b i : H)) := by
        rw [← Finset.sum_sub_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← sub_smul, smul_smul, Complex.sub_conj, ← Complex.coe_smul]
        congr 1
        push_cast
        field_simp
      rw [h4, hc, h1, sub_zero, smul_zero]
    exact fun i ↦ Complex.ext (congrFun (hsum _ h3) i) (congrFun (hsum _ h5) i)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range fun i ↦ (b i : H)) := by
    have h1 (v : H) (hv : J v = v) : v ∈ Submodule.span ℂ (Set.range fun i ↦ (b i : H)) := by
      have h2 := congrArg (Subtype.val : R → H) (b.sum_repr ⟨v, hv⟩)
      rw [AddSubmonoidClass.coe_finsetSum] at h2
      rw [← show _ = v from h2]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have h3 : ((b.repr ⟨v, hv⟩ i • b i : R) : H) = ((b.repr ⟨v, hv⟩ i : ℝ) : ℂ) • (b i : H) :=
        (Complex.coe_smul _ _).symm
      rw [h3]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    intro v _
    have h2 : v = (2 : ℂ)⁻¹ • (v + J v) + (2 * Complex.I)⁻¹ • (Complex.I • (v - J v)) := by
      rw [smul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, mul_one]
      module
    rw [h2]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (h1 _ ?_))
      (Submodule.smul_mem _ _ (h1 _ ?_))
    · rw [map_add, hJ, add_comm]
    · rw [J.map_smulₛₗ, map_sub, hJ, Complex.conj_I]
      module
  let B := Basis.mk hli hspan
  have hBf : finrank ℝ R = finrank ℂ H := by
    rw [finrank_eq_card_basis B, Fintype.card_fin]
  let B' := B.reindex (finCongr hBf)
  have hB' (i) : J (B' i) = B' i := by
    rw [Basis.reindex_apply, Basis.mk_apply]
    exact hb _
  refine ⟨B'.equivFun, fun v i ↦ ?_⟩
  have h1 : J v = ∑ i, conj (B'.equivFun v i) • B' i := by
    conv_lhs => rw [← B'.sum_equivFun v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [J.map_smulₛₗ, hB']
  rw [h1]
  exact congrFun (B'.equivFun_symm_apply _ ▸
    B'.equivFun.apply_symm_apply fun i ↦ conj (B'.equivFun v i)) i

/-- **The dimension of a quaternionic space is even.** -/
theorem even_finrank_of_struct (J : H →ₗ⋆[ℂ] H) (hJ : ∀ v, J (J v) = -v) :
    Even (finrank ℂ H) := by
  -- the determinant of `J` in coordinates
  let b := finBasis ℂ H
  let M : Matrix _ _ ℂ := of fun i j ↦ b.repr (J (b j)) i
  have h1 : M * M.map conj = -1 := by
    ext i j
    have h2 : J (J (b j)) = ∑ k, conj (b.repr (J (b j)) k) • J (b k) := by
      conv_lhs => rw [← b.sum_repr (J (b j))]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ J.map_smulₛₗ _ _
    have h3 := congrArg (fun v ↦ b.repr v i) h2
    simp only [hJ, map_neg, map_sum, map_smul, Finsupp.neg_apply, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Basis.repr_self] at h3
    rw [Matrix.mul_apply, Matrix.neg_apply]
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _) (h3.symm.trans ?_)
    rw [Finsupp.single_apply, Matrix.one_apply]
    simp only [eq_comm]
  have h2 := congrArg det h1
  have h3 : (M.map conj).det = conj M.det := (RingHom.map_det (starRingEnd ℂ) M).symm
  rw [det_mul, h3, Complex.mul_conj, det_neg, det_one, mul_one, Fintype.card_fin] at h2
  by_contra h4
  rw [(Nat.not_even_iff_odd.1 h4).neg_one_pow] at h2
  have h5 : Complex.normSq M.det = -1 := by exact_mod_cast h2
  have h6 := Complex.normSq_nonneg M.det
  rw [h5] at h6
  norm_num at h6

end Structure

/-! ### Real matrices -/

section RealMatrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The operator on `ℂⁿ` given by a real matrix. -/
def realOp (M : Matrix ι ι ℝ) : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
  LinearMap.toContinuousLinearMap (toLin' (M.map Complex.ofReal))

theorem realOp_apply (M : Matrix ι ι ℝ) (v : ι → ℂ) :
    realOp M v = M.map Complex.ofReal *ᵥ v := rfl

theorem realOp_mul (M N : Matrix ι ι ℝ) (v : ι → ℂ) :
    realOp (M * N) v = realOp M (realOp N v) := by
  rw [realOp_apply, realOp_apply, realOp_apply, mulVec_mulVec]
  congr 1
  exact Matrix.map_mul (f := Complex.ofRealHom)

theorem realOp_one (v : ι → ℂ) : realOp (1 : Matrix ι ι ℝ) v = v := by
  rw [realOp_apply, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, one_mulVec]

theorem continuous_realOp : Continuous (realOp : Matrix ι ι ℝ → _) := by
  refine continuous_clm_apply.2 fun v ↦ continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦ ?_
  exact (Complex.continuous_ofReal.comp (continuous_id.matrix_elem i j)).mul continuous_const

theorem trace_realOp (M : Matrix ι ι ℝ) :
    LinearMap.trace ℂ (ι → ℂ) (realOp M).toLinearMap = (M.trace : ℂ) := by
  have h : (realOp M).toLinearMap = toLin' (M.map Complex.ofReal) := rfl
  rw [h, trace_toLin'_eq]
  exact (AddMonoidHom.map_trace Complex.ofRealHom.toAddMonoidHom M).symm

variable (ι) in
/-- The conjugation of the coordinates. -/
def conjCLM : (ι → ℂ) →L⋆[ℂ] (ι → ℂ) where
  toFun v i := conj (v i)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_mul _ _ _
  cont := continuous_pi fun i ↦ Complex.continuous_conj.comp (continuous_apply i)

omit [Fintype ι] [DecidableEq ι] in
theorem conjCLM_apply (v : ι → ℂ) (i : ι) : conjCLM ι v i = conj (v i) := rfl

theorem conjCLM_realOp (M : Matrix ι ι ℝ) (v : ι → ℂ) :
    conjCLM ι (realOp M v) = realOp M (conjCLM ι v) := by
  funext i
  change conj (∑ j, (M i j : ℂ) * v j) = ∑ j, (M i j : ℂ) * conj (v j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, Complex.conj_ofReal]

variable {X : Type*} [TopologicalSpace X] [MulAction TwoGroup X]

/-- The symmetric family of type `1` given by a family of idempotent real matrices. -/
def SymmetricFamily.ofReal (D : Matrix ι ι ℝ) (e : X → Matrix ι ι ℝ) (hD : D * D = 1)
    (hc : Continuous e) (he : ∀ x, e x * e x = e x)
    (hg : ∀ x, e (TwoGroup.gen • x) * D = D * e x) : SymmetricFamily X 1 where
  space := ι → ℂ
  invol := realOp D
  struct := conjCLM ι
  idem x := realOp (e x)
  invol_invol v := by rw [← realOp_mul, hD, realOp_one]
  struct_struct v := funext fun i ↦ by
    rw [conjCLM_apply, conjCLM_apply, Complex.conj_conj, one_smul]
  struct_invol v := conjCLM_realOp D v
  continuous_idem := continuous_realOp.comp hc
  idem_idem x v := by rw [← realOp_mul, he]
  idem_gen_smul x v := by rw [← realOp_mul, hg, realOp_mul]
  struct_idem x v := conjCLM_realOp (e x) v

theorem SymmetricFamily.fixedTrace_ofReal (D : Matrix ι ι ℝ) (e : X → Matrix ι ι ℝ) (hD : D * D = 1)
    (hc : Continuous e) (he : ∀ x, e x * e x = e x)
    (hg : ∀ x, e (TwoGroup.gen • x) * D = D * e x) (x : X) :
    (ofReal D e hD hc he hg).fixedTrace x = ((D * e x).trace : ℂ) := by
  rw [← trace_realOp]
  exact congrArg (LinearMap.trace ℂ (ι → ℂ)) (LinearMap.ext fun v ↦ (realOp_mul D (e x) v).symm)

/-- **A symmetric family of type `1` is given by real matrices.** -/
theorem SymmetricFamily.exists_real_matrices (A : SymmetricFamily X 1) :
    ∃ (n : ℕ) (D : Matrix (Fin n) (Fin n) ℝ) (e : X → Matrix (Fin n) (Fin n) ℝ), D * D = 1 ∧
      Continuous e ∧ (∀ x, e x * e x = e x) ∧ (∀ x, e (TwoGroup.gen • x) * D = D * e x) ∧
        ∀ x, A.fixedTrace x = ((D * e x).trace : ℂ) := by
  obtain ⟨T, hT⟩ := exists_real_coordinates A.struct.toLinearMap fun v ↦
    (A.struct_struct v).trans (one_smul ℂ v)
  let n := finrank ℂ A.space
  -- the real matrix of an operator which commutes with the conjugate-linear map
  let R (F : A.space →ₗ[ℂ] A.space) : Matrix (Fin n) (Fin n) ℝ :=
    of fun i j ↦ (T (F (T.symm (Pi.single j 1))) i).re
  have hR (F : A.space →ₗ[ℂ] A.space) (hF : ∀ v, A.struct (F v) = F (A.struct v)) (v : A.space) :
      realOp (R F) (T v) = T (F v) := by
    have h0 (j : Fin n) : A.struct (T.symm (Pi.single j 1)) = T.symm (Pi.single j 1) := by
      apply T.injective
      funext i
      refine (hT _ i).trans ?_
      rw [LinearEquiv.apply_symm_apply, Pi.single_apply]
      split_ifs <;> simp
    have h1 (i j) : ((R F i j : ℝ) : ℂ) = T (F (T.symm (Pi.single j 1))) i := by
      refine Complex.conj_eq_iff_re.1 ?_
      rw [← hT]
      exact congrFun (congrArg T ((hF _).trans (congrArg F (h0 j)))) i
    have h2 : toLin' ((R F).map Complex.ofReal) = T.toLinearMap ∘ₗ F ∘ₗ T.symm.toLinearMap := by
      refine LinearMap.toMatrix'.injective ?_
      rw [LinearMap.toMatrix'_toLin']
      ext i j
      rw [LinearMap.toMatrix'_apply]
      exact h1 i j
    refine (LinearMap.congr_fun h2 (T v)).trans ?_
    exact congrArg (fun w ↦ T (F w)) (T.symm_apply_apply v)
  have hinj {M N : Matrix (Fin n) (Fin n) ℝ} (h : ∀ v, realOp M (T v) = realOp N (T v)) :
      M = N := by
    have h1 : toLin' (M.map Complex.ofReal) = toLin' (N.map Complex.ofReal) :=
      LinearMap.ext fun w ↦ by
        obtain ⟨v, rfl⟩ := T.surjective w
        exact h v
    exact Matrix.map_injective Complex.ofReal_injective (toLin'.injective h1)
  have hγ := hR A.invol.toLinearMap A.struct_invol
  have he (x) := hR (A.idem x).toLinearMap (A.struct_idem x)
  refine ⟨n, R A.invol.toLinearMap, fun x ↦ R (A.idem x).toLinearMap, hinj fun v ↦ ?_, ?_,
    fun x ↦ hinj fun v ↦ ?_, fun x ↦ hinj fun v ↦ ?_, fun x ↦ ?_⟩
  · rw [realOp_mul, hγ, hγ, realOp_one]
    exact congrArg T (A.invol_invol v)
  · refine continuous_matrix fun i j ↦ Complex.continuous_re.comp ?_
    have hTc : Continuous T := T.toLinearMap.continuous_of_finiteDimensional
    exact (continuous_apply i).comp (hTc.comp
      (A.continuous_idem.clm_apply continuous_const))
  · rw [realOp_mul, he, he]
    exact congrArg T (A.idem_idem x v)
  · rw [realOp_mul, hγ, he, realOp_mul, he, hγ]
    exact congrArg T (A.idem_gen_smul x v)
  · rw [← trace_realOp, SymmetricFamily.fixedTrace, ← LinearMap.trace_conj' _ T]
    refine congrArg (LinearMap.trace ℂ _) (LinearMap.ext fun w ↦ ?_)
    obtain ⟨v, rfl⟩ := T.surjective w
    rw [LinearEquiv.conj_apply_apply, T.symm_apply_apply]
    exact ((realOp_mul _ _ _).trans ((congrArg _ (he x v)).trans (hγ _))).symm

end RealMatrix

end TopComb

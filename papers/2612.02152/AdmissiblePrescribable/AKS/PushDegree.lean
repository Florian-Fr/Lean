module

public import AdmissiblePrescribable.AKS.Push
public import PaperLib.Analysis.BrouwerDegree.Sphere

@[expose] public section

/-!
# The degree of the push map

* `det_id_add_smulRight`: `det (id + φ ⊗ x) = 1 + φ x`;
* `hasFDerivAt_psi_zero`, `hasFDerivAt_psi_pt`: the derivatives of `Ψ` at its zeros;
* `brouwerDegree_psi`: `deg(Ψ, B(0,2), 0) = 1 + ∑ᵢ (if tw i then 1 else -1)`.
-/

noncomputable section

open Finset Metric TauCeti

namespace AdmissiblePrescribable.AKS

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- **Matrix determinant lemma** for a rank-one update of the identity. -/
theorem det_id_add_smulRight [FiniteDimensional ℝ V] (φ : V →L[ℝ] ℝ) (x : V) :
    (ContinuousLinearMap.id ℝ V + φ.smulRight x).det = 1 + φ x := by
  classical
  let b := Module.finBasis ℝ V
  change LinearMap.det ((ContinuousLinearMap.id ℝ V + φ.smulRight x : V →L[ℝ] V) :
    V →ₗ[ℝ] V) = _
  rw [← LinearMap.det_toMatrix b]
  have hm : LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ V + φ.smulRight x : V →L[ℝ] V) :
      V →ₗ[ℝ] V) = 1 + Matrix.replicateCol Unit (b.repr x) *
        Matrix.replicateRow Unit (fun k => φ (b k)) := by
    rw [← Matrix.vecMulVec_eq]
    ext k l
    simp [LinearMap.toMatrix_apply, Matrix.one_apply, Matrix.vecMulVec_apply, mul_comm,
      Finsupp.single_apply, eq_comm]
  rw [hm, Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  simp only [dotProduct]
  conv_rhs => rw [← b.sum_repr x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- `P(u, c) = id + c ⟪u, ·⟫ u`. -/
def rankOne (u : V) (c : ℝ) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V + (c • innerSL ℝ u).smulRight u

theorem rankOne_apply (u : V) (c : ℝ) (h : V) : rankOne u c h = h + (c * ⟪u, h⟫) • u := by
  simp [rankOne]

theorem det_rankOne [FiniteDimensional ℝ V] (u : V) (c : ℝ) :
    (rankOne u c).det = 1 + c * ⟪u, u⟫ := by
  rw [rankOne, det_id_add_smulRight]
  simp


/-- The derivative of the norm away from `0`. -/
theorem hasFDerivAt_norm_of_ne {x₀ : V} (hx : x₀ ≠ 0) :
    HasFDerivAt (fun x : V => ‖x‖) (‖x₀‖⁻¹ • innerSL ℝ x₀) x₀ := by
  have hpos : 0 < ‖x₀‖ := norm_pos_iff.2 hx
  have h := (hasStrictFDerivAt_norm_sq x₀).hasFDerivAt.sqrt (by positivity)
  have hfun : (fun x : V => Real.sqrt (‖x‖ ^ 2)) = fun x => ‖x‖ := by
    funext x; exact Real.sqrt_sq (norm_nonneg x)
  rw [hfun] at h
  convert h using 1
  rw [Real.sqrt_sq hpos.le]
  ext v
  simp
  field_simp

/-- The local model of `Ψ` near `(4/3) y`: `x − ([tw] 2 ⟪J y, x⟫ J y + 4 (‖x‖ − 1) y)`. -/
def psiLoc (J : V →L[ℝ] V) (y : V) (tw : Bool) (x : V) : V :=
  x - ((if tw then 2 * ⟪J y, x⟫ else 0) • J y + (4 * (‖x‖ - 1)) • y)

/-- The derivative of the local model. -/
def psiLocD (J : V →L[ℝ] V) (y : V) (tw : Bool) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V -
    ((if tw then (2 : ℝ) • innerSL ℝ (J y) else 0).smulRight (J y) +
      ((4 : ℝ) • innerSL ℝ y).smulRight y)

theorem hasFDerivAt_psiLoc (J : V →L[ℝ] V) {y : V} (hy : ‖y‖ = 1) (tw : Bool) :
    HasFDerivAt (psiLoc J y tw) (psiLocD J y tw) ((4 / 3 : ℝ) • y) := by
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hx0 : (4 / 3 : ℝ) • y ≠ 0 := smul_ne_zero (by norm_num) hy0
  have hn := hasFDerivAt_norm_of_ne hx0
  have hnx : ‖(4 / 3 : ℝ) • y‖ = 4 / 3 := by rw [norm_smul, hy]; norm_num
  have hD : ‖(4 / 3 : ℝ) • y‖⁻¹ • innerSL ℝ ((4 / 3 : ℝ) • y) = innerSL ℝ y := by
    rw [hnx, map_smul, smul_smul]; norm_num
  rw [hD] at hn
  have h2 : HasFDerivAt (fun x : V => (4 * (‖x‖ - 1)) • y) (((4 : ℝ) • innerSL ℝ y).smulRight y)
      ((4 / 3 : ℝ) • y) := by
    have := ((hn.sub_const 1).const_mul 4).smul_const y
    convert this using 1
  have h1 : HasFDerivAt (fun x : V => (if tw then 2 * ⟪J y, x⟫ else 0) • J y)
      ((if tw then (2 : ℝ) • innerSL ℝ (J y) else 0).smulRight (J y)) ((4 / 3 : ℝ) • y) := by
    cases tw
    · simp only [Bool.false_eq_true, ite_false, zero_smul, ContinuousLinearMap.zero_smulRight]
      exact hasFDerivAt_const _ _
    · simp only [ite_true]
      have := (((innerSL ℝ (J y)).hasFDerivAt (x := (4 / 3 : ℝ) • y)).const_mul 2).smul_const (J y)
      convert this using 1
      funext z
      simp
  exact (hasFDerivAt_id _).sub (h1.add h2)

theorem psiLocD_eq (J : V →L[ℝ] V) {y : V} (hJy : ⟪J y, y⟫ = 0) (tw : Bool) :
    psiLocD J y tw = if tw then (rankOne (J y) (-2)).comp (rankOne y (-4)) else rankOne y (-4) := by
  ext h
  cases tw
  · simp [psiLocD, rankOne_apply, sub_eq_add_neg]
  · simp only [psiLocD, ite_true, ContinuousLinearMap.comp_apply, rankOne_apply]
    simp [inner_add_right, inner_smul_right, hJy, sub_eq_add_neg]
    abel

theorem det_psiLocD [FiniteDimensional ℝ V] (J : V →L[ℝ] V) {y : V} (hy : ‖y‖ = 1)
    (hJy : ⟪J y, y⟫ = 0) (hJ : ‖J y‖ = 1) (tw : Bool) :
    (psiLocD J y tw).det = if tw then 3 else -3 := by
  have hyy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have hJJ : ⟪J y, J y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hJ]; norm_num
  rw [psiLocD_eq J hJy]
  cases tw
  · simp [det_rankOne, hy]; norm_num
  · have h1 := det_rankOne (J y) (-2)
    have h2 := det_rankOne y (-4)
    simp only [ContinuousLinearMap.det] at h1 h2 ⊢
    simp only [ite_true]
    have hc : ((rankOne (J y) (-2)).comp (rankOne y (-4)) : V →ₗ[ℝ] V) =
        (rankOne (J y) (-2) : V →ₗ[ℝ] V).comp (rankOne y (-4) : V →ₗ[ℝ] V) := rfl
    rw [hc, LinearMap.det_comp, h1, h2, hyy, hJJ]; norm_num


/-! ## The degree -/

namespace PushHyp

variable {ι : Type*} [Fintype ι] {J : V →L[ℝ] V} {δ : ℝ} {pt : ι → V} {tw : ι → Bool}

omit [Fintype ι] in
theorem norm_smul_pt (h : PushHyp J δ pt) (i : ι) : ‖(4 / 3 : ℝ) • pt i‖ = 4 / 3 := by
  rw [norm_smul, h.norm_pt]; norm_num

omit [Fintype ι] in
theorem pt_injective (h : PushHyp J δ pt) : Function.Injective pt := by
  intro i j hij
  by_contra hne
  have := h.sep i j hne
  rw [hij, sub_self, norm_zero] at this
  linarith [h.delta_pos]

theorem psi_eventuallyEq_zero (_h : PushHyp J δ pt) :
    psi J δ pt tw =ᶠ[nhds 0] id := by
  filter_upwards [ball_mem_nhds (0 : V) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
  simp [psi, pushTerm_of_norm_lt _ _ _ _ (mem_ball_zero_iff.1 hx).le]

theorem psi_eventuallyEq_pt (h : PushHyp J δ pt) (i : ι) :
    psi J δ pt tw =ᶠ[nhds ((4 / 3 : ℝ) • pt i)] psiLoc J (pt i) (tw i) := by
  set x₀ := (4 / 3 : ℝ) • pt i with hx₀
  have hn : ‖x₀‖ = 4 / 3 := h.norm_smul_pt i
  have hx0 : x₀ ≠ 0 := by rw [← norm_ne_zero_iff, hn]; norm_num
  have hhat : ‖x₀‖⁻¹ • x₀ = pt i := by rw [hn, hx₀, smul_smul]; norm_num
  have hc : ContinuousAt (fun z : V => ‖‖z‖⁻¹ • z - pt i‖) x₀ :=
    (((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx0)).smul continuousAt_id).sub
      continuousAt_const).norm
  have h1 : ∀ᶠ z in nhds x₀, ‖‖z‖⁻¹ • z - pt i‖ < δ / 4 := by
    have ht := hc.tendsto
    simp only [hhat, sub_self, norm_zero] at ht
    exact ht.eventually (gt_mem_nhds (by linarith [h.delta_pos]))
  have h2 : ∀ᶠ z in nhds x₀, 1 < ‖z‖ := by
    have ht := continuous_norm.continuousAt.tendsto (x := x₀)
    rw [hn] at ht
    exact ht.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [h1, h2] with z hz1 hz2
  rw [h.psi_eq_of_near (by linarith [h.delta_pos] : ‖‖z‖⁻¹ • z - pt i‖ < δ)]
  unfold pushTerm psiLoc
  rw [bumpR_eq_one h.delta_pos hz1.le, bumpM_eq_one h.delta_pos (by linarith [h.delta_pos]),
    cutX_eq_one hz2.le, kap_of_one_le hz2.le, real_inner_comm]
  cases tw i <;> simp

theorem hasFDerivAt_psi_zero (h : PushHyp J δ pt) :
    HasFDerivAt (psi J δ pt tw) (ContinuousLinearMap.id ℝ V) 0 :=
  (hasFDerivAt_id (0 : V)).congr_of_eventuallyEq h.psi_eventuallyEq_zero

theorem hasFDerivAt_psi_pt (h : PushHyp J δ pt) (i : ι) :
    HasFDerivAt (psi J δ pt tw) (psiLocD J (pt i) (tw i)) ((4 / 3 : ℝ) • pt i) :=
  (hasFDerivAt_psiLoc J (h.norm_pt i) (tw i)).congr_of_eventuallyEq (h.psi_eventuallyEq_pt i)

theorem psi_ne_zero_of_norm_eq_two (h : PushHyp J δ pt) {x : V} (hx : ‖x‖ = 2) :
    psi J δ pt tw x ≠ 0 := by
  intro hx0
  rcases (h.psi_eq_zero_iff x).1 hx0 with rfl | ⟨i, rfl⟩
  · simp at hx
  · rw [h.norm_smul_pt] at hx; norm_num at hx

/-- **The degree of `Ψ`.** -/
theorem brouwerDegree_psi [FiniteDimensional ℝ V] (h : PushHyp J δ pt) :
    brouwerDegree (psi J δ pt tw) (ball 0 2) 0 = 1 + ∑ i, (if tw i then 1 else -1 : ℤ) := by
  classical
  have hderiv : ∀ x ∈ ball (0 : V) 2, psi J δ pt tw x = 0 →
      HasFDerivAt (psi J δ pt tw) (fderiv ℝ (psi J δ pt tw) x) x := by
    intro x _ hx
    rcases (h.psi_eq_zero_iff x).1 hx with rfl | ⟨i, rfl⟩
    · exact h.hasFDerivAt_psi_zero.differentiableAt.hasFDerivAt
    · exact (h.hasFDerivAt_psi_pt i).differentiableAt.hasFDerivAt
  have hD0 : fderiv ℝ (psi J δ pt tw) 0 = ContinuousLinearMap.id ℝ V :=
    h.hasFDerivAt_psi_zero.fderiv
  have hDi : ∀ i, fderiv ℝ (psi J δ pt tw) ((4 / 3 : ℝ) • pt i) = psiLocD J (pt i) (tw i) :=
    fun i => (h.hasFDerivAt_psi_pt i).fderiv
  have hdetI : ∀ i, (psiLocD J (pt i) (tw i)).det = if tw i then 3 else -3 := fun i =>
    det_psiLocD J (h.norm_pt i) (h.inner_J_self _) (by rw [h.norm_J, h.norm_pt]) (tw i)
  have hdet : ∀ x ∈ ball (0 : V) 2, psi J δ pt tw x = 0 →
      (fderiv ℝ (psi J δ pt tw) x).det ≠ 0 := by
    intro x _ hx
    rcases (h.psi_eq_zero_iff x).1 hx with rfl | ⟨i, rfl⟩
    · rw [hD0]; simp [ContinuousLinearMap.det]
    · rw [hDi, hdetI]; split_ifs <;> norm_num
  have hfront : (0 : V) ∉ psi J δ pt tw '' frontier (ball 0 2) := by
    rintro ⟨x, hx, hx0⟩
    rw [frontier_ball (0 : V) (by norm_num : (2 : ℝ) ≠ 0), mem_sphere_zero_iff_norm] at hx
    exact h.psi_ne_zero_of_norm_eq_two hx hx0
  rw [brouwerDegree_eq_sum_sign_det isOpen_ball isBounded_ball
    (continuous_psi J δ pt tw).continuousOn hfront hderiv hdet]
  set F : Finset V := insert 0 (univ.image fun i => (4 / 3 : ℝ) • pt i) with hF
  have key : ∀ hS : {x ∈ ball (0 : V) 2 | psi J δ pt tw x = 0}.Finite, hS.toFinset = F := by
    intro hS
    ext x
    rw [Set.Finite.mem_toFinset, hF]
    simp only [Set.mem_ofPred_eq, mem_ball_zero_iff, h.psi_eq_zero_iff, Finset.mem_insert,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, h0 | ⟨i, rfl⟩⟩
      · exact Or.inl h0
      · exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨by norm_num, Or.inl rfl⟩
      · exact ⟨by rw [h.norm_smul_pt]; norm_num, Or.inr ⟨i, rfl⟩⟩
  rw [key, hF, Finset.sum_insert, Finset.sum_image]
  · rw [hD0]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id,
      sign_one, SignType.coe_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hDi]
    have := hdetI i
    simp only [ContinuousLinearMap.det] at this
    rw [this]
    split_ifs <;> simp
  · intro i _ j _ hij
    exact h.pt_injective (smul_right_injective V (by norm_num : (4 / 3 : ℝ) ≠ 0) hij)
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have := h.norm_smul_pt i
    rw [hi, norm_zero] at this
    norm_num at this

end PushHyp

end AdmissiblePrescribable.AKS

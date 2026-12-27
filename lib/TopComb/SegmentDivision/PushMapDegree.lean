module

public import TopComb.SegmentDivision.PushMap
public import Mathlib.LinearAlgebra.Determinant
public import PaperLib.AlgebraicTopology.Sphere.HopfClassification
public import PaperLib.Analysis.BrouwerDegree.Sphere

/-!
# The degree of a push map

Let `Ψ` be the push map of admissible data `y i`, `U i`, `m i` on a real inner product space of
finite dimension, where `U i` is of odd dimension if `m i ≠ 0`.

* `det_id_add_starProjection`: for a unit vector `y` and a subspace `U` orthogonal to `y`, the
  linear map that is multiplication by `α` on `y`, by `β` on `U`, and the identity on the
  orthogonal complement of both has determinant `α β ^ dim U`;
* `PushData.IsAdmissible.hasFDerivAt_pushMap_zeroPt`: the derivative of `Ψ` at a zero on the ray
  through `y i` is of this form, and its determinant has the sign of `m i`;
* `PushData.IsAdmissible.brouwerDegree_pushMap`: the degree of `Ψ` on the ball of radius `2` over
  the origin is `1 + ∑ i, m i`.
-/

@[expose] public section

noncomputable section

open Finset Metric TauCeti

namespace TopComb

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- The linear map that is multiplication by `α` on `y`, by `β` on `U`, and the identity on the
orthogonal complement of both, if `y` is a unit vector orthogonal to `U`. -/
def lineSpaceScaling [FiniteDimensional ℝ V] (y : V) (U : Submodule ℝ V) (α β : ℝ) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V + ((α - 1) • (innerSL ℝ y).smulRight y + (β - 1) • U.starProjection)

/-- The determinant of the map that is multiplication by `β` on `U` and the identity on the
orthogonal complement. -/
theorem det_id_add_smul_starProjection [FiniteDimensional ℝ V] (U : Submodule ℝ V) (β : ℝ) :
    LinearMap.det (LinearMap.id + (β - 1) • (U.starProjection : V →ₗ[ℝ] V)) =
      β ^ Module.finrank ℝ U := by
  let e := Submodule.prodEquivOfIsCompl U Uᗮ U.isCompl_orthogonal
  have key : LinearMap.id + (β - 1) • (U.starProjection : V →ₗ[ℝ] V) =
      (e : (U × Uᗮ) →ₗ[ℝ] V) ∘ₗ
        ((β • LinearMap.id : U →ₗ[ℝ] U).prodMap (LinearMap.id : Uᗮ →ₗ[ℝ] Uᗮ)) ∘ₗ
          (e.symm : V →ₗ[ℝ] (U × Uᗮ)) := by
    ext x
    obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
    have h₁ : U.starProjection (u : V) = u := Submodule.starProjection_eq_self_iff.2 u.2
    have h₂ : U.starProjection (v : V) = 0 := (Submodule.starProjection_apply_eq_zero_iff _).2 v.2
    simp [e, h₁, h₂]
    module
  rw [key, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id,
    LinearMap.det_id, mul_one, mul_one]

theorem det_lineSpaceScaling [FiniteDimensional ℝ V] {y : V} (hy : ‖y‖ = 1) {U : Submodule ℝ V}
    (hU : ∀ u ∈ U, ⟪u, y⟫ = 0) (α β : ℝ) :
    (lineSpaceScaling y U α β).det = α * β ^ Module.finrank ℝ U := by
  have hyy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have hy0 : U.starProjection y = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).2 ((Submodule.mem_orthogonal _ _).2 hU)
  have hyP (x : V) : ⟪y, U.starProjection x⟫ = 0 := by
    rw [real_inner_comm]; exact hU _ (Submodule.starProjection_apply_mem _ _)
  have hL (x : V) : (ℝ ∙ y).starProjection x = ⟪y, x⟫ • y := by
    rw [Submodule.starProjection_singleton, hy]; simp
  have key : ((lineSpaceScaling y U α β : V →L[ℝ] V) : V →ₗ[ℝ] V) =
      (LinearMap.id + (α - 1) • ((ℝ ∙ y).starProjection : V →ₗ[ℝ] V)) ∘ₗ
        (LinearMap.id + (β - 1) • (U.starProjection : V →ₗ[ℝ] V)) := by
    ext x
    simp [lineSpaceScaling, hL, hyP, inner_add_right, real_inner_smul_right]
    module
  have hne : y ≠ 0 := by rintro rfl; simp at hy
  rw [ContinuousLinearMap.det, key, LinearMap.det_comp, det_id_add_smul_starProjection,
    det_id_add_smul_starProjection, finrank_span_singleton hne, pow_one]

/-! ## The derivative of the coefficients -/

/-- The derivative of the norm at a positive multiple of a unit vector. -/
theorem hasFDerivAt_norm_smul_unit {y : V} (hy : ‖y‖ = 1) {t : ℝ} (ht : 0 < t) :
    HasFDerivAt (fun x : V => ‖x‖) (innerSL ℝ y) (t • y) := by
  have hn : ‖t • y‖ = t := by rw [norm_smul, hy, mul_one, Real.norm_of_nonneg ht.le]
  have h := (hasStrictFDerivAt_norm_sq (t • y)).hasFDerivAt.sqrt (by rw [hn]; positivity)
  have hfun : (fun x : V => Real.sqrt (‖x‖ ^ 2)) = fun x => ‖x‖ := by
    funext x; exact Real.sqrt_sq (norm_nonneg x)
  rw [hfun] at h
  convert h using 1
  rw [hn, Real.sqrt_sq ht.le]
  ext v
  simp
  field_simp

/-- The coefficients at a point where `r = 0` and `g = 2 l + 1`. For at most `l` factors they are
differentiable and the first one is not zero. -/
theorem exists_hasFDerivAt_pushCoeff (e : ℝ) {g r : V → ℝ} {x₀ : V} {g' : V →L[ℝ] ℝ} {l : ℕ}
    (hg : HasFDerivAt g g' x₀) (hr : HasFDerivAt r (0 : V →L[ℝ] ℝ) x₀) (hg₀ : g x₀ = 2 * l + 1)
    {k : ℕ} (hk : k ≤ l) :
    (pushCoeff e (g x₀) 0 k).1 ≠ 0 ∧
      DifferentiableAt ℝ (fun x => (pushCoeff e (g x) (r x) k).1) x₀ ∧
      DifferentiableAt ℝ (fun x => (pushCoeff e (g x) (r x) k).2) x₀ := by
  induction k with
  | zero => simp [pushCoeff]
  | succ j ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (by omega)
    have hjl : (j : ℝ) + 1 ≤ l := by exact_mod_cast hk
    have hpos : 1 < g x₀ - 2 * j := by rw [hg₀]; linarith
    have hf : DifferentiableAt ℝ (fun x => max (g x - 2 * j) 0) x₀ := by
      refine (hg.differentiableAt.sub_const (2 * (j : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hg.continuousAt.sub_const (2 * (j : ℝ))).eventually
        (lt_mem_nhds (zero_lt_one.trans hpos))] with x hx
      exact max_eq_left hx.le
    refine ⟨?_, ?_, ?_⟩
    · simp only [pushCoeff, mul_zero, zero_mul, sub_zero]
      rw [max_eq_left (zero_lt_one.trans hpos).le]
      exact mul_ne_zero h₁ (by linarith)
    · exact (h₂.mul ((differentiableAt_const _).sub hf)).sub
        ((((differentiableAt_const _).mul hr.differentiableAt).mul h₃).mul hf)
    · exact (((differentiableAt_const _).mul h₂).mul hf).add
        (h₃.mul ((differentiableAt_const _).sub hf))

/-- The coefficients at a point where `r = 0` and `g = 2 l + 1`, for more than `l` factors: the
first one is zero with derivative `-α g'`, and the second one is `e α`, for some `α ≠ 0`. -/
theorem exists_hasFDerivAt_pushCoeff_of_lt (e : ℝ) {g r : V → ℝ} {x₀ : V} {g' : V →L[ℝ] ℝ}
    {l : ℕ} (hg : HasFDerivAt g g' x₀) (hr : HasFDerivAt r (0 : V →L[ℝ] ℝ) x₀)
    (hg₀ : g x₀ = 2 * l + 1) (hr₀ : r x₀ = 0) :
    ∃ α : ℝ, α ≠ 0 ∧ ∀ k, l < k →
      (pushCoeff e (g x₀) (r x₀) k).1 = 0 ∧ (pushCoeff e (g x₀) (r x₀) k).2 = e * α ∧
      HasFDerivAt (fun x => (pushCoeff e (g x) (r x) k).1) (-(α • g')) x₀ ∧
      DifferentiableAt ℝ (fun x => (pushCoeff e (g x) (r x) k).2) x₀ := by
  obtain ⟨h₁, h₂, h₃⟩ := exists_hasFDerivAt_pushCoeff e hg hr hg₀ le_rfl
  refine ⟨(pushCoeff e (g x₀) 0 l).1, h₁, fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base =>
    have hev : (fun x => max (g x - 2 * l) 0) =ᶠ[nhds x₀] fun x => g x - 2 * l := by
      have hpos : 0 < g x₀ - 2 * l := by rw [hg₀]; linarith
      filter_upwards [(hg.continuousAt.sub_const (2 * (l : ℝ))).eventually
        (lt_mem_nhds hpos)] with x hx
      exact max_eq_left hx.le
    have hval : max (g x₀ - 2 * l) 0 = 1 := by
      rw [hg₀, show 2 * (l : ℝ) + 1 - 2 * l = 1 by ring]; norm_num
    have hf : HasFDerivAt (fun x => max (g x - 2 * l) 0) g' x₀ :=
      (hg.sub_const (2 * (l : ℝ))).congr_of_eventuallyEq hev
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [pushCoeff, hval, hr₀]; ring
    · simp only [pushCoeff, hval, hr₀]; ring
    · have h := (h₂.hasFDerivAt.mul (hf.const_sub 1)).sub
        (((hr.const_mul e).mul h₃.hasFDerivAt).mul hf)
      refine h.congr_fderiv ?_
      ext v
      simp [hval, hr₀]
    · exact (((differentiableAt_const _).mul h₂).mul hf.differentiableAt).add
        (h₃.mul ((differentiableAt_const _).sub hf.differentiableAt))
  | succ k hk ih =>
    obtain ⟨i₁, i₂, i₃, i₄⟩ := ih
    have hkl : (l : ℝ) + 1 ≤ k := by exact_mod_cast hk
    have hneg : g x₀ - 2 * k < 0 := by rw [hg₀]; linarith
    have hev : ∀ᶠ x in nhds x₀, pushCoeff e (g x) (r x) (k + 1) = pushCoeff e (g x) (r x) k := by
      filter_upwards [(hg.continuousAt.sub_const (2 * (k : ℝ))).eventually
        (gt_mem_nhds hneg)] with x hx
      simp [pushCoeff, max_eq_right hx.le]
    rw [hev.self_of_nhds]
    exact ⟨i₁, i₂, i₃.congr_of_eventuallyEq (hev.mono fun x hx => congrArg Prod.fst hx),
      i₄.congr_of_eventuallyEq (hev.mono fun x hx => congrArg Prod.snd hx)⟩

/-! ## The derivative of the push map -/

namespace PushData

variable [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] {D : PushData V ι}

namespace IsAdmissible

theorem hasFDerivAt_pushMap_zero (h : D.IsAdmissible) :
    HasFDerivAt D.pushMap (ContinuousLinearMap.id ℝ V) 0 := by
  refine (hasFDerivAt_id (0 : V)).congr_of_eventuallyEq ?_
  have h₁ : ∀ᶠ x in nhds (0 : V), ∀ i, D.level i x < 0 := by
    rw [Filter.eventually_all]
    intro i
    refine (D.continuous_level i).continuousAt.eventually (gt_mem_nhds ?_)
    simp [level, h.speed_pos]
  filter_upwards [h₁] with x hx
  simp [pushMap, D.term_of_nonpos (hx _).le]

/-- **The derivative of the push map at a zero** on the ray through `y i`. -/
theorem hasFDerivAt_pushMap_zeroPt (h : D.IsAdmissible) {i : ι} {j : ℕ}
    (hj : j < (D.mult i).natAbs) : ∃ γ : ℝ, γ ≠ 0 ∧
      HasFDerivAt D.pushMap
        (lineSpaceScaling (D.pt i) (D.space i) (-(γ * D.speed)) (D.flip i * γ)) (D.zeroPt i j) := by
  set x₀ := D.zeroPt i j with hx₀
  set y := D.pt i with hy
  set P := (D.space i).starProjection with hPdef
  set t : ℝ := 1 + (2 * j + 1) / D.speed with htdef
  have ht : 0 < t := h.coord_pos j
  have hxt : x₀ = t • y := rfl
  have hP₀ : P x₀ = 0 := h.starProjection_zeroPt i j
  have hin₀ : ⟪x₀, y⟫ = t := h.inner_zeroPt i j
  have hin : HasFDerivAt (fun x : V => ⟪x, y⟫) (innerSL ℝ y) x₀ := by
    convert (innerSL ℝ y).hasFDerivAt (x := x₀) using 1
    funext x
    rw [innerSL_apply_apply, real_inner_comm]
  have hnorm : HasFDerivAt (fun x : V => ‖x‖) (innerSL ℝ y) x₀ :=
    hasFDerivAt_norm_smul_unit (h.norm_pt i) ht
  have hg : HasFDerivAt (D.level i) (D.speed • innerSL ℝ y) x₀ := by
    have := ((hin.sub_const 1).const_mul D.speed).sub ((hnorm.sub hin).const_mul D.steep)
    refine this.congr_fderiv ?_
    simp
  have hP : HasFDerivAt (fun x => P x) P x₀ := P.hasFDerivAt
  have hr : HasFDerivAt (fun x => ‖P x‖ ^ 2) (0 : V →L[ℝ] ℝ) x₀ := by
    refine hP.norm_sq.congr_fderiv ?_
    ext v
    simp [hP₀]
  obtain ⟨α, hα, hk⟩ := exists_hasFDerivAt_pushCoeff_of_lt (D.flip i) hg hr
    (h.level_zeroPt i j) (by rw [hP₀, norm_zero, zero_pow two_ne_zero])
  obtain ⟨a₀, c₀, ha, hc⟩ := hk _ hj
  refine ⟨α * t, mul_ne_zero hα ht.ne', ?_⟩
  have hev : D.pushMap =ᶠ[nhds x₀] fun x => x + D.term i x := by
    have hpos : 0 < D.level i x₀ := by rw [h.level_zeroPt]; positivity
    filter_upwards [(D.continuous_level i).continuousAt.eventually (lt_mem_nhds hpos)] with x hx
    exact h.pushMap_eq_of_pos hx
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  have hd := (hasFDerivAt_id x₀).add (((ha.sub_const 1).smul ((hin.smul_const y).add hP)).add
    (hc.hasFDerivAt.smul ((hin.smul hP).sub (hr.smul_const y))))
  refine hd.congr_fderiv ?_
  ext v
  simp only [lineSpaceScaling, add_apply, smul_apply, sub_apply, neg_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, zero_apply, hP₀,
    hin₀, norm_zero, innerSL_apply_apply, smul_eq_mul, zero_smul, smul_zero, add_zero, sub_zero,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply']
  rw [hP₀, norm_zero] at a₀ c₀
  rw [a₀, c₀]
  module

omit [FiniteDimensional ℝ V] [Fintype ι] in
theorem zeroPt_injective (h : D.IsAdmissible) :
    Function.Injective fun p : ι × ℕ => D.zeroPt p.1 p.2 := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ hp
  replace hp : D.zeroPt i j = D.zeroPt i' j' := hp
  have hpos (i : ι) (j : ℕ) : 0 < D.level i (D.zeroPt i j) := by rw [h.level_zeroPt]; positivity
  obtain rfl : i = i' := h.eq_of_pos i i' _ (hpos i j) (by rw [hp]; exact hpos i' j')
  have h₁ := congrArg (D.level i) hp
  rw [h.level_zeroPt, h.level_zeroPt] at h₁
  have : j = j' := by
    have : (j : ℝ) = j' := by linarith
    exact_mod_cast this
  rw [this]

omit [Fintype ι] in
/-- The sign of the determinant of the derivative at a zero on the ray through `y i`. -/
theorem sign_det_lineSpaceScaling (h : D.IsAdmissible) {i : ι} (hi : D.mult i ≠ 0)
    (hodd : Odd (Module.finrank ℝ (D.space i))) {γ : ℝ} (hγ : γ ≠ 0) :
    SignType.sign (lineSpaceScaling (D.pt i) (D.space i) (-(γ * D.speed)) (D.flip i * γ)).det =
      SignType.sign (D.mult i) := by
  rw [det_lineSpaceScaling (h.norm_pt i) (h.space_le i)]
  have hL := h.speed_pos
  have hpow : 0 < γ ^ (Module.finrank ℝ (D.space i) + 1) :=
    (hodd.add_one).pow_pos hγ
  have e : -(γ * D.speed) * (D.flip i * γ) ^ Module.finrank ℝ (D.space i) =
      -(D.flip i) ^ Module.finrank ℝ (D.space i) *
        (D.speed * γ ^ (Module.finrank ℝ (D.space i) + 1)) := by
    rw [mul_pow, pow_succ]; ring
  rw [e, sign_mul, sign_pos (mul_pos hL hpow), mul_one]
  unfold flip
  split_ifs with h₁
  · rw [hodd.neg_one_pow, neg_neg, sign_one, sign_pos h₁]
  · rw [one_pow, sign_neg (by norm_num : (-1 : ℝ) < 0), sign_neg (by omega)]

/-- **The degree of the push map** on the ball of radius `2` over the origin is `1 + ∑ i, m i`, if
all `U i` with `m i ≠ 0` are of odd dimension. -/
theorem brouwerDegree_pushMap (h : D.IsAdmissible)
    (hodd : ∀ i, D.mult i ≠ 0 → Odd (Module.finrank ℝ (D.space i))) :
    brouwerDegree D.pushMap (ball 0 2) 0 = 1 + ∑ i, D.mult i := by
  classical
  have hD0 : fderiv ℝ D.pushMap 0 = ContinuousLinearMap.id ℝ V := h.hasFDerivAt_pushMap_zero.fderiv
  have hne {i : ι} {j : ℕ} (hj : j < (D.mult i).natAbs) : D.mult i ≠ 0 := by
    intro h₀; simp [h₀] at hj
  have hderiv : ∀ x ∈ ball (0 : V) 2, D.pushMap x = 0 →
      HasFDerivAt D.pushMap (fderiv ℝ D.pushMap x) x := by
    intro x _ hx
    rcases (h.pushMap_eq_zero_iff x).1 hx with rfl | ⟨i, j, hj, rfl⟩
    · exact h.hasFDerivAt_pushMap_zero.differentiableAt.hasFDerivAt
    · obtain ⟨γ, -, hγ⟩ := h.hasFDerivAt_pushMap_zeroPt hj
      exact hγ.differentiableAt.hasFDerivAt
  have hsign {i : ι} {j : ℕ} (hj : j < (D.mult i).natAbs) :
      SignType.sign (fderiv ℝ D.pushMap (D.zeroPt i j)).det = SignType.sign (D.mult i) := by
    obtain ⟨γ, hγ₀, hγ⟩ := h.hasFDerivAt_pushMap_zeroPt hj
    rw [hγ.fderiv, h.sign_det_lineSpaceScaling (hne hj) (hodd i (hne hj)) hγ₀]
  have hdet : ∀ x ∈ ball (0 : V) 2, D.pushMap x = 0 → (fderiv ℝ D.pushMap x).det ≠ 0 := by
    intro x _ hx
    rcases (h.pushMap_eq_zero_iff x).1 hx with rfl | ⟨i, j, hj, rfl⟩
    · rw [hD0]; simp [ContinuousLinearMap.det]
    · rw [← sign_ne_zero, hsign hj, sign_ne_zero]
      exact hne hj
  have hfront : (0 : V) ∉ D.pushMap '' frontier (ball 0 2) := by
    rintro ⟨x, hx, hx0⟩
    rw [frontier_ball (0 : V) (by norm_num : (2 : ℝ) ≠ 0), mem_sphere_zero_iff_norm] at hx
    exact h.pushMap_ne_zero_of_norm_eq_two hx hx0
  rw [brouwerDegree_eq_sum_sign_det isOpen_ball isBounded_ball
    D.continuous_pushMap.continuousOn hfront hderiv hdet]
  set G : Finset (Σ _ : ι, ℕ) := univ.sigma fun i => range (D.mult i).natAbs with hG
  set F : Finset V := insert 0 (G.image fun p => D.zeroPt p.1 p.2) with hF
  have key : ∀ hS : {x ∈ ball (0 : V) 2 | D.pushMap x = 0}.Finite, hS.toFinset = F := by
    intro hS
    ext x
    rw [Set.Finite.mem_toFinset, hF]
    simp only [Set.mem_ofPred_eq, mem_ball_zero_iff, h.pushMap_eq_zero_iff, Finset.mem_insert,
      Finset.mem_image, hG, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨-, h0 | ⟨i, j, hj, rfl⟩⟩
      · exact Or.inl h0
      · exact Or.inr ⟨⟨i, j⟩, hj, rfl⟩
    · rintro (rfl | ⟨⟨i, j⟩, hj, rfl⟩)
      · exact ⟨by norm_num, Or.inl rfl⟩
      · exact ⟨h.norm_zeroPt_lt_two hj, Or.inr ⟨i, j, hj, rfl⟩⟩
  rw [key, hF, Finset.sum_insert, Finset.sum_image]
  · rw [hD0]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id,
      sign_one, SignType.coe_one]
    congr 1
    rw [hG, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : ∀ j ∈ range (D.mult i).natAbs,
        ((SignType.sign (fderiv ℝ D.pushMap (D.zeroPt i j)).det : SignType) : ℤ) =
          (SignType.sign (D.mult i) : SignType) :=
      fun j hj => by rw [hsign (Finset.mem_range.1 hj)]
    refine (Finset.sum_congr rfl hs).trans ?_
    rw [Finset.sum_const, card_range, nsmul_eq_mul, Int.natCast_natAbs, mul_comm]
    exact sign_mul_abs _
  · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ hp
    have := h.zeroPt_injective (a₁ := (i, j)) (a₂ := (i', j')) hp
    simpa using this
  · simp only [Finset.mem_image, not_exists, not_and]
    rintro ⟨i, j⟩ - h₀
    have := h.norm_zeroPt i j
    rw [h₀, norm_zero] at this
    exact (h.coord_pos j).ne this

end IsAdmissible

end PushData

end TopComb

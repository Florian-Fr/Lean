module

public import TopComb.TransformationGroups.HalfTurnPieces
public import TopComb.TransformationGroups.SelfEquivalenceBasic
public import TopComb.TransformationGroups.SecondClassificationSections

/-!
# The self-equivalences of `S^{n-1} × S^{n-1}` over `I` up to homotopy

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.7.4
(p. 263): the homotopy classes of self-equivalences of the `O(n)`-space `S^{n-1} × S^{n-1}` over
`I` correspond to `[I, ∂I; O(2), O(1) × O(1)]`.

A path `γ` in `O(2)` with ends in `O(1) × O(1)` acts on `(x, y)` in the frame of `x` and the unit
vector `u` along `y - (x · y) x`: with `t = arccos(x · y)/π`, so that
`y = cos(πt) x + sin(πt) u`, the first vector goes to `x' = γ₀₀(t) x + γ₁₀(t) u` and `y` to
`cos(πt) x' + sin(πt) (γ₀₁(t) x + γ₁₁(t) u)`. At `t = 0, 1`, where `u` is not defined, `γ(t)` is
diagonal.

* `TopComb.pairSelfEquiv`: this self-equivalence over `I`.
* `TopComb.pairClassesSelfEquiv`: the bijection
  `[I, ∂I; O(2), O(1) × O(1)] ≅ π₀Homeo_I(S^{n-1} × S^{n-1})`.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix unitInterval Filter Topology

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ}

/-! ### The matrix `A ∈ O(2)` in the frame of a point -/

/-- `f(z) u(z)` is continuous, `u` the unit vector along `y - (x · y) x`, if `f = 0` where
`y = ± x`. -/
theorem continuous_smul_unitPerp {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ} {g : Z → SigmaPiece n}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ z, (g z).perp = 0 → f z = 0) :
    Continuous fun z => f z • (g z).unitPerp := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  have hgp := SigmaPiece.continuous_perp.comp hg
  by_cases h₀ : (g z₀).perp = 0
  · change Tendsto (fun z => f z • (g z).unitPerp) (𝓝 z₀) (𝓝 (f z₀ • (g z₀).unitPerp))
    rw [h z₀ h₀, zero_smul]
    refine squeeze_zero_norm (a := fun z => |f z|) (fun z => ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (g z).norm_unitPerp_le
    · simpa [h z₀ h₀] using hf.abs.tendsto z₀
  · exact hf.continuousAt.smul
      ((hgp.norm.continuousAt.inv₀ (norm_ne_zero_iff.2 h₀)).smul hgp.continuousAt)

/-- `x' = a₀₀ x + a₁₀ u`. -/
def frameFst (A : O2) (p : SigmaPiece n) : EuclideanSpace ℝ (Fin n) :=
  A.ent 0 0 • p.fst + A.ent 1 0 • p.unitPerp

/-- `y' = (x · y) x' + |w| a₀₁ x + a₁₁ w`, `w = y - (x · y) x`. -/
def frameSnd (A : O2) (p : SigmaPiece n) : EuclideanSpace ℝ (Fin n) :=
  ⟪p.fst, p.snd⟫ • frameFst A p + ((‖p.perp‖ * A.ent 0 1) • p.fst + A.ent 1 1 • p.perp)

theorem inner_frame {A : O2} {p : SigmaPiece n} (h : p.perp = 0 → A ∈ axisSubgroup) :
    ⟪frameFst A p, frameFst A p⟫ = 1 ∧ ⟪frameFst A p, frameSnd A p⟫ = ⟪p.fst, p.snd⟫ ∧
      ⟪frameSnd A p, frameSnd A p⟫ = ‖p.snd‖ ^ 2 := by
  have hx := p.inner_fst_fst
  have hs := p.norm_perp_sq
  by_cases hw : p.perp = 0
  · have h₁ := h hw
    have hu : p.unitPerp = 0 := by rw [SigmaPiece.unitPerp, hw, smul_zero]
    have h₀ : ⟪p.fst, p.snd⟫ ^ 2 = ‖p.snd‖ ^ 2 := by
      rw [hw, norm_zero] at hs
      linarith
    simp only [frameFst, frameSnd, hw, hu, h₁.2, smul_zero, norm_zero, zero_mul, zero_smul,
      add_zero, real_inner_smul_left, real_inner_smul_right, hx, mul_one]
    have h₂ := O2.ent00_sq_of_mem h₁
    refine ⟨by linarith, by linear_combination ⟪p.fst, p.snd⟫ * h₂, ?_⟩
    linear_combination ⟪p.fst, p.snd⟫ ^ 2 * h₂ + h₀
  · have hu := SigmaPiece.inner_unitPerp_self hw
    have h₁ := p.inner_fst_unitPerp
    have h₂ := p.inner_unitPerp_fst
    have h₃ : frameSnd A p = ⟪p.fst, p.snd⟫ • frameFst A p +
        ‖p.perp‖ • (A.ent 0 1 • p.fst + A.ent 1 1 • p.unitPerp) := by
      rw [frameSnd, smul_add, smul_comm ‖p.perp‖ (A.ent 1 1), p.norm_perp_smul_unitPerp, smul_smul]
    have c₀ := A.col0
    have c₁ := A.col1
    have c₂ := A.col01
    rw [h₃]
    simp only [frameFst, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hx, hu, h₁, h₂]
    refine ⟨by linear_combination c₀, ?_, ?_⟩
    · linear_combination ⟪p.fst, p.snd⟫ * c₀ + ‖p.perp‖ * c₂
    · linear_combination ⟪p.fst, p.snd⟫ ^ 2 * c₀ + 2 * ⟪p.fst, p.snd⟫ * ‖p.perp‖ * c₂ +
        ‖p.perp‖ ^ 2 * c₁ + hs

theorem frameFst_smul (A : O2) (g : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    frameFst A (g • p) = g • frameFst A p := by
  rw [frameFst, frameFst, SigmaPiece.unitPerp_smul, SigmaPiece.smul_fst, smul_add,
    smul_comm g, smul_comm g]

theorem frameSnd_smul (A : O2) (g : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    frameSnd A (g • p) = g • frameSnd A p := by
  rw [frameSnd, frameSnd, frameFst_smul, SigmaPiece.perp_smul, SigmaPiece.smul_fst,
    SigmaPiece.smul_snd, inner_orthogonalGroup_smul, norm_orthogonalGroup_smul, smul_add, smul_add,
    smul_comm g, smul_comm g, smul_comm g]

/-! ### The parameter `t = arccos(x · y)/π` -/

/-- `t = arccos(x · y)/π ∈ I`. -/
def torusTime : C(SigmaTorus n, I) where
  toFun a := ⟨Real.arccos a.inner / Real.pi, div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    div_le_one_of_le₀ (Real.arccos_le_pi _) Real.pi_pos.le⟩
  continuous_toFun :=
    ((Real.continuous_arccos.comp SigmaTorus.continuous_inner).div_const _).subtype_mk _

theorem torusTime_eq_of_inner {a : SigmaTorus n} {t : I} (h : a.inner = Real.cos (Real.pi * t)) :
    torusTime a = t := by
  refine Subtype.ext ?_
  change Real.arccos a.inner / Real.pi = t
  rw [h, Real.arccos_cos (mul_nonneg Real.pi_pos.le t.2.1)
    (mul_le_of_le_one_right Real.pi_pos.le t.2.2), mul_div_cancel_left₀ _ Real.pi_ne_zero]

theorem torusTime_smul (g : orthogonalGroup (Fin n) ℝ) (a : SigmaTorus n) :
    torusTime (g • a) = torusTime a :=
  Subtype.ext (congrArg (fun c => Real.arccos c / Real.pi) (SigmaTorus.inner_smul g a))

theorem torusTime_of_perp {a : SigmaTorus n} (h : a.val.perp = 0) :
    torusTime a ∈ ({0, 1} : Set I) := by
  have h₁ := a.val.norm_perp_sq
  rw [h, norm_zero, show ‖a.val.snd‖ = 1 from a.norm_snd] at h₁
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show a.inner ^ 2 = 1 ^ 2 by
    change ⟪a.val.fst, a.val.snd⟫ ^ 2 = 1 ^ 2; linarith) with h₂ | h₂
  · exact .inl (torusTime_eq_of_inner (h₂.trans (by simp)))
  · exact .inr (torusTime_eq_of_inner (h₂.trans (by simp)))

/-- Every point is in the orbit of the point `s_t` of the cross section, `t = torusTime a`. -/
theorem exists_smul_torusSection (hn : 2 ≤ n) (a : SigmaTorus n) :
    ∃ g : orthogonalGroup (Fin n) ℝ, g • torusSection hn (Real.pi * torusTime a) = a := by
  refine SigmaTorus.exists_smul_eq_of_inner_eq ?_
  have hi := abs_le.1 (SigmaTorus.abs_inner_le_one a)
  rw [inner_torusSection]
  change Real.cos (Real.pi * (Real.arccos a.inner / Real.pi)) = _
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos hi.1 hi.2]

/-! ### The self-equivalence of a path -/

/-- The pairs `(I, ∂I) → (O(2), O(1) × O(1))`. -/
abbrev IntervalPair : Type := PairMap I O2 {0, 1} (axisSubgroup : Set O2)

/-- The point with frame coordinates `γ(t)` in the frame of `a`. -/
def pairMove (γ : IntervalPair) (a : SigmaTorus n) : SigmaTorus n :=
  have h := inner_frame (A := γ.1 (torusTime a)) (p := a.val) fun h => γ.2 (torusTime_of_perp h)
  SigmaTorus.mk (frameFst (γ.1 (torusTime a)) a.val) (frameSnd (γ.1 (torusTime a)) a.val)
    (by rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, h.1, one_pow])
    (by rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, h.2.2,
      show ‖a.val.snd‖ = 1 from a.norm_snd])

theorem inner_pairMove (γ : IntervalPair) (a : SigmaTorus n) : (pairMove γ a).inner = a.inner :=
  (inner_frame (A := γ.1 (torusTime a)) (p := a.val) fun h => γ.2 (torusTime_of_perp h)).2.1

theorem pairMove_smul (γ : IntervalPair) (g : orthogonalGroup (Fin n) ℝ) (a : SigmaTorus n) :
    pairMove γ (g • a) = g • pairMove γ a := by
  refine SigmaTorus.ext ?_ ?_
  · change frameFst (γ.1 (torusTime (g • a))) (g • a.val) = _
    rw [torusTime_smul, frameFst_smul]
    rfl
  · change frameSnd (γ.1 (torusTime (g • a))) (g • a.val) = _
    rw [torusTime_smul, frameSnd_smul]
    rfl

/-- `pairMove` is continuous in the path and the point. -/
theorem continuous_pairMove {Z : Type*} [TopologicalSpace Z] {γ : Z → IntervalPair}
    (hγ : Continuous fun p : Z × I => (γ p.1).1 p.2) :
    Continuous fun p : Z × SigmaTorus n => pairMove (γ p.1) p.2 := by
  have hA : Continuous fun p : Z × SigmaTorus n => (γ p.1).1 (torusTime p.2) :=
    hγ.comp (continuous_fst.prodMk (torusTime.continuous.comp continuous_snd))
  have he (i j : Fin 2) := (O2.continuous_ent i j).comp hA
  have ha : Continuous fun p : Z × SigmaTorus n => p.2.val :=
    SigmaTorus.continuous_val.comp continuous_snd
  have h₁ : Continuous fun p : Z × SigmaTorus n => frameFst ((γ p.1).1 (torusTime p.2)) p.2.val :=
    ((he 0 0).smul (SigmaPiece.continuous_fst.comp ha)).add
      (continuous_smul_unitPerp (he 1 0) ha fun p h => ((γ p.1).2 (torusTime_of_perp h)).2)
  refine SigmaTorus.continuous_mk h₁ ?_ _ _
  exact ((SigmaPiece.continuous_inner_fst_snd.comp ha).smul h₁).add
    ((((SigmaPiece.continuous_perp.comp ha).norm.mul (he 0 1)).smul
      (SigmaPiece.continuous_fst.comp ha)).add
        ((he 1 1).smul (SigmaPiece.continuous_perp.comp ha)))

variable (hn : 2 ≤ n)

/-- **The path acts on the cross section** `s_t = (e₀, cos(πt) e₀ + sin(πt) e₁)` **by the matrix
`γ(t)` in the plane of `e₀, e₁`.** -/
theorem pairMove_torusSection (γ : IntervalPair) (t : I) :
    (pairMove γ (torusSection hn (Real.pi * t))).fst =
        (γ.1 t).ent 0 0 • sigmaE0 hn + (γ.1 t).ent 1 0 • sigmaE1 hn ∧
      (pairMove γ (torusSection hn (Real.pi * t))).snd =
        Real.cos (Real.pi * t) •
            ((γ.1 t).ent 0 0 • sigmaE0 hn + (γ.1 t).ent 1 0 • sigmaE1 hn) +
          Real.sin (Real.pi * t) •
            ((γ.1 t).ent 0 1 • sigmaE0 hn + (γ.1 t).ent 1 1 • sigmaE1 hn) := by
  have ht : torusTime (torusSection hn (Real.pi * t)) = t :=
    torusTime_eq_of_inner (inner_torusSection hn _)
  have hs : 0 ≤ Real.sin (Real.pi * t) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le t.2.1) (mul_le_of_le_one_right Real.pi_pos.le t.2.2)
  have hc : ⟪(torusSection hn (Real.pi * t)).val.fst, (torusSection hn (Real.pi * t)).val.snd⟫ =
    Real.cos (Real.pi * t) := inner_torusSection hn _
  have hp : (torusSection hn (Real.pi * t)).val.perp = Real.sin (Real.pi * t) • sigmaE1 hn := by
    rw [SigmaPiece.perp, hc]
    change (Real.cos _ • sigmaE0 hn + Real.sin _ • sigmaE1 hn) - Real.cos _ • sigmaE0 hn = _
    rw [add_sub_cancel_left]
  have hnp : ‖(torusSection hn (Real.pi * t)).val.perp‖ = Real.sin (Real.pi * t) := by
    rw [hp, norm_smul, norm_sigmaE1, mul_one, Real.norm_of_nonneg hs]
  have h₁ : frameFst (γ.1 t) (torusSection hn (Real.pi * t)).val =
      (γ.1 t).ent 0 0 • sigmaE0 hn + (γ.1 t).ent 1 0 • sigmaE1 hn := by
    refine congrArg₂ (· + ·) rfl ?_
    by_cases h₀ : Real.sin (Real.pi * t) = 0
    · have hm : t ∈ ({0, 1} : Set I) := ht ▸ torusTime_of_perp (by rw [hp, h₀, zero_smul])
      rw [(γ.2 hm).2, zero_smul, zero_smul]
    · rw [SigmaPiece.unitPerp, hnp, hp, inv_smul_smul₀ h₀]
  constructor
  · change frameFst (γ.1 (torusTime _)) _ = _
    rw [ht, h₁]
  · change frameSnd (γ.1 (torusTime _)) _ = _
    rw [ht, frameSnd, h₁, hc, hnp, hp]
    change _ + ((_ * _) • sigmaE0 hn + _) = _
    module

omit hn in
theorem continuous_pairMove_right (γ : IntervalPair) : Continuous (pairMove (n := n) γ) := by
  have h : Continuous fun p : I × SigmaTorus n => pairMove γ p.2 :=
    continuous_pairMove (γ := fun _ => γ) (γ.1.continuous.comp continuous_snd)
  have h' := h.comp (Continuous.prodMk_right (X := I) (Y := SigmaTorus n) 0)
  exact h'

theorem isSelfEquivalence_pairMove (γ : IntervalPair) :
    (sigmaTorusSpaceOver hn).IsSelfEquivalence ⟨pairMove γ, continuous_pairMove_right γ⟩ := by
  rw [SpaceOver.isSelfEquivalence_iff]
  refine ⟨fun g a => pairMove_smul γ g a, fun a => ?_⟩
  rw [sigmaTorusSpaceOver_proj, sigmaTorusSpaceOver_proj]
  exact Subtype.ext (congrArg (fun c : ℝ => (1 - c) / 2) (inner_pairMove γ a))

/-- **The self-equivalence of `S^{n-1} × S^{n-1}` over `I` of a path** `γ` in `O(2)` with ends in
`O(1) × O(1)` (Bredon, *Introduction to Compact Transformation Groups*, Example V.7.4, p. 263). -/
def pairSelfEquiv (γ : IntervalPair) : (sigmaTorusSpaceOver hn).SelfEquivalence :=
  ⟨⟨pairMove γ, continuous_pairMove_right γ⟩, isSelfEquivalence_pairMove hn γ⟩

theorem pairSelfEquiv_apply (γ : IntervalPair) (a : SigmaTorus n) :
    (pairSelfEquiv hn γ).1 a = pairMove γ a :=
  rfl

/-- Self-equivalences with the same values on the cross section agree. -/
theorem selfEquivalence_ext {f f' : (sigmaTorusSpaceOver hn).SelfEquivalence}
    (h : ∀ t : I, f.1 (torusSection hn (Real.pi * t)) = f'.1 (torusSection hn (Real.pi * t))) :
    f = f' := by
  refine Subtype.ext (ContinuousMap.ext fun a => ?_)
  obtain ⟨g, hg⟩ := exists_smul_torusSection hn a
  rw [← hg, (((sigmaTorusSpaceOver hn).isSelfEquivalence_iff _).1 f.2).1,
    (((sigmaTorusSpaceOver hn).isSelfEquivalence_iff _).1 f'.2).1, h]

/-- **Every self-equivalence over `I` comes from a path in `O(2)`.** -/
theorem surjective_pairSelfEquiv : Function.Surjective (pairSelfEquiv hn) := by
  intro f
  obtain ⟨⟨θ', hθ'⟩, hf⟩ := f.2
  have hχ : θ'.toHomeomorph ∈ halfTurnGroup n := (mem_halfTurnGroup_iff_proj hn).2
    ⟨θ'.map_smul, fun a => (congrArg _ (congrFun hθ' a)).trans (hf a)⟩
  obtain ⟨θ, d, h⟩ := exists_isHalfTurnFrame hn ⟨_, hχ⟩
  let r : O2 := if d then O2.refl else 1
  have hr : r ∈ axisSubgroup := by
    cases d
    · exact one_mem _
    · exact O2.refl_mem
  have hrot (t : I) (ht : Real.sin (Real.pi * t) = 0) : O2.rot (θ t) ∈ axisSubgroup := by
    have := h.sin_eq_zero hn ht
    exact ⟨by rw [O2.rot_ent01, this, neg_zero], by rw [O2.rot_ent10, this]⟩
  let γ : IntervalPair := ⟨⟨fun t => O2.rot (θ t) * r,
    (O2.continuous_rot.comp θ.continuous).mul continuous_const⟩, by
      rintro t (rfl | rfl)
      · exact mul_mem (hrot 0 (by simp)) hr
      · exact mul_mem (hrot 1 (by simp)) hr⟩
  have he : ∀ t, (γ.1 t).ent 0 0 = Real.cos (θ t) ∧ (γ.1 t).ent 1 0 = Real.sin (θ t) ∧
      (γ.1 t).ent 0 1 = boolSign d * -Real.sin (θ t) ∧
        (γ.1 t).ent 1 1 = boolSign d * Real.cos (θ t) := fun t => by
    change (O2.rot (θ t) * r).ent 0 0 = _ ∧ (O2.rot (θ t) * r).ent 1 0 = _ ∧
      (O2.rot (θ t) * r).ent 0 1 = _ ∧ (O2.rot (θ t) * r).ent 1 1 = _
    simp only [O2.mul_ent, O2.rot_ent00, O2.rot_ent01, O2.rot_ent10, O2.rot_ent11]
    cases d
    · simp [r, O2.one_ent, boolSign]
    · simp [r, O2.refl, O2.ent, boolSign]
  refine ⟨γ, selfEquivalence_ext hn fun t => ?_⟩
  obtain ⟨h₁, h₂⟩ := pairMove_torusSection hn γ t
  obtain ⟨e₁, e₂, e₃, e₄⟩ := he t
  have h₃ : f.1 (torusSection hn (Real.pi * t)) =
    frameElt hn (θ t) d • torusSection hn (Real.pi * t) := (congrFun hθ' _).symm.trans (h t)
  rw [h₃, pairSelfEquiv_apply]
  refine SigmaTorus.ext ?_ ?_
  · rw [h₁, e₁, e₂, SigmaTorus.smul_fst, torusSection_fst, frameElt_smul_sigmaE0]
  · rw [h₂, e₁, e₂, e₃, e₄, SigmaTorus.smul_snd, torusSection_snd,
      smul_add (frameElt hn (θ t) d),
      smul_comm (frameElt hn (θ t) d), smul_comm (frameElt hn (θ t) d), frameElt_smul_sigmaE0,
      frameElt_smul_sigmaE1]
    module

/-! ### Homotopies -/

/-- The second column of a matrix in `O(2)` is determined by the first and the determinant. -/
theorem O2.ent_one (A : O2) : A.ent 0 1 = -A.det * A.ent 1 0 ∧ A.ent 1 1 = A.det * A.ent 0 0 := by
  have h₀ := A.col0
  have h₁ := A.col01
  constructor
  · rw [O2.det]
    linear_combination A.ent 0 0 * h₁ - A.ent 0 1 * h₀
  · rw [O2.det]
    linear_combination A.ent 1 0 * h₁ - A.ent 1 1 * h₀

/-- `t = 1/2`. -/
def sectionHalfPoint : I := ⟨1 / 2, by norm_num, by norm_num⟩

include hn in
/-- **Paths with continuously varying self-equivalences vary continuously.** -/
theorem continuous_of_pairMove {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {γ : Z → IntervalPair}
    (h : Continuous fun p : Z × SigmaTorus n => pairMove (γ p.1) p.2) :
    Continuous fun p : Z × I => (γ p.1).1 p.2 := by
  have hsec : Continuous fun t : I => torusSection hn (Real.pi * t) :=
    (continuous_torusSection hn).comp (by fun_prop)
  have hq : Continuous fun p : Z × I => pairMove (γ p.1) (torusSection hn (Real.pi * p.2)) :=
    h.comp (continuous_fst.prodMk (hsec.comp continuous_snd))
  have hq₁ := SigmaTorus.continuous_fst.comp hq
  have hq₂ := (SigmaTorus.continuous_snd.comp hq).comp
    (continuous_id.prodMk (continuous_const (y := sectionHalfPoint)))
  -- the first column, and the second one at `t = 1/2`
  have h₀ : Continuous fun p : Z × I => ((γ p.1).1 p.2).ent 0 0 :=
    ((continuous_const (y := sigmaE0 hn)).inner (𝕜 := ℝ) hq₁).congr fun p => by
      change ⟪sigmaE0 hn, (pairMove _ _).fst⟫ = _
      rw [(pairMove_torusSection hn _ _).1, inner_sigmaE]
  have h₁ : Continuous fun p : Z × I => ((γ p.1).1 p.2).ent 1 0 :=
    ((continuous_const (y := sigmaE1 hn)).inner (𝕜 := ℝ) hq₁).congr fun p => by
      change ⟪sigmaE1 hn, (pairMove _ _).fst⟫ = _
      rw [(pairMove_torusSection hn _ _).1, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, inner_sigmaE1_sigmaE0, inner_sigmaE1_self]
      ring
  have hπ : Real.pi * (sectionHalfPoint : ℝ) = Real.pi / 2 := by
    change Real.pi * (1 / 2) = _
    ring
  have hs (z : Z) : (pairMove (γ z) (torusSection hn (Real.pi * sectionHalfPoint))).snd =
      ((γ z).1 sectionHalfPoint).ent 0 1 • sigmaE0 hn +
        ((γ z).1 sectionHalfPoint).ent 1 1 • sigmaE1 hn := by
    rw [(pairMove_torusSection hn _ _).2, hπ, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul,
      zero_add, one_smul]
  have h₂ : Continuous fun z : Z => ((γ z).1 sectionHalfPoint).ent 0 1 :=
    ((continuous_const (y := sigmaE0 hn)).inner (𝕜 := ℝ) hq₂).congr fun z => by
      change ⟪sigmaE0 hn, (pairMove _ _).snd⟫ = _
      exact (congrArg _ (hs z)).trans (inner_sigmaE hn _ _)
  have h₃ : Continuous fun z : Z => ((γ z).1 sectionHalfPoint).ent 1 1 :=
    ((continuous_const (y := sigmaE1 hn)).inner (𝕜 := ℝ) hq₂).congr fun z => by
      change ⟪sigmaE1 hn, (pairMove _ _).snd⟫ = _
      refine (congrArg _ (hs z)).trans ?_
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sigmaE1_sigmaE0,
        inner_sigmaE1_self]
      ring
  -- the determinant is constant
  have hZ : Continuous fun z : Z => (z, sectionHalfPoint) := continuous_id.prodMk continuous_const
  have hd (p q : Z × I) : ((γ p.1).1 p.2).det = ((γ q.1).1 q.2).det := by
    have e₁ (p : Z × I) : ((γ p.1).1 p.2).det = ((γ p.1).1 sectionHalfPoint).det :=
      eq_of_continuous_sq_eq_one (O2.continuous_det.comp (γ p.1).1.continuous)
        (fun _ => O2.det_sq _) _ _
    have e₂ : Continuous fun z : Z => ((γ z).1 sectionHalfPoint).det :=
      ((h₀.comp hZ).mul h₃).sub (h₂.mul (h₁.comp hZ))
    rw [e₁ p, e₁ q]
    exact eq_of_continuous_sq_eq_one e₂ (fun _ => O2.det_sq _) _ _
  refine continuous_iff_continuousAt.2 fun q => Continuous.continuousAt ?_
  refine Continuous.subtype_mk (f := fun p : Z × I => ((γ p.1).1 p.2).1)
    (continuous_matrix fun i j => ?_) _
  have h₄ (p : Z × I) := O2.ent_one ((γ p.1).1 p.2)
  fin_cases j
  · fin_cases i
    · exact h₀
    · exact h₁
  · fin_cases i
    · exact (h₁.const_mul (-((γ q.1).1 q.2).det)).congr fun p => by rw [hd q p, ← (h₄ p).1]; rfl
    · exact (h₀.const_mul ((γ q.1).1 q.2).det).congr fun p => by rw [hd q p, ← (h₄ p).2]; rfl

theorem injective_pairSelfEquiv : Function.Injective (pairSelfEquiv hn) := by
  intro γ γ' h
  -- the paths `γ`, `γ'` over the two points of an indiscrete space
  let _ : TopologicalSpace Bool := ⊤
  have hc := continuous_of_pairMove hn (Z := Bool) (γ := fun b => if b then γ else γ') (by
    have h₁ : (fun p : Bool × SigmaTorus n => pairMove (if p.1 then γ else γ') p.2) =
        fun p => pairMove γ p.2 := by
      funext p
      split_ifs
      · rfl
      · exact (DFunLike.congr_fun (congrArg Subtype.val h) p.2).symm
    rw [h₁]
    exact (continuous_pairMove_right γ).comp continuous_snd)
  refine Subtype.ext (ContinuousMap.ext fun t => ?_)
  have h₂ : Continuous fun b : Bool => (if b then γ else γ').1 t :=
    hc.comp (continuous_id.prodMk continuous_const)
  exact ((by simp [Inseparable, nhds_top] : Inseparable true false).map h₂).eq

/-- **`[I, ∂I; O(2), O(1) × O(1)] ≅ π₀Homeo_I(S^{n-1} × S^{n-1})`** (Bredon, *Introduction to
Compact Transformation Groups*, Example V.7.4, p. 263): the class of a path `γ` goes to the class of
the self-equivalence that acts on the cross section `s_t` by `γ(t)` in the plane of `e₀, e₁`. -/
def pairClassesSelfEquiv :
    PairClasses I O2 {0, 1} (axisSubgroup : Set O2) ≃
      (sigmaTorusSpaceOver hn).SelfEquivalenceClasses :=
  Quotient.congr (.ofBijective (pairSelfEquiv hn)
    ⟨injective_pairSelfEquiv hn, surjective_pairSelfEquiv hn⟩) fun γ γ' => by
    constructor
    · rintro ⟨F, hF⟩
      have hF' (s : I) : MapsTo (fun t => F (s, t)) {0, 1} (axisSubgroup : Set O2) := hF s
      let δ (s : I) : IntervalPair := ⟨⟨fun t => F (s, t), by fun_prop⟩, hF' s⟩
      have h₀ : δ 0 = γ := Subtype.ext (ContinuousMap.ext F.apply_zero)
      have h₁ : δ 1 = γ' := Subtype.ext (ContinuousMap.ext F.apply_one)
      exact ⟨⟨⟨fun p => pairMove (δ p.1) p.2, continuous_pairMove (γ := δ) F.continuous⟩,
        fun a => congrArg (pairMove · a) h₀, fun a => congrArg (pairMove · a) h₁⟩,
        fun s => (pairSelfEquiv hn (δ s)).2⟩
    · rintro ⟨F, hF⟩
      choose δ hδ using fun s : I => surjective_pairSelfEquiv hn ⟨_, hF s⟩
      have hδ' (s : I) (a : SigmaTorus n) : pairMove (δ s) a = F (s, a) :=
        DFunLike.congr_fun (congrArg Subtype.val (hδ s)) a
      have h₀ : δ 0 = γ := injective_pairSelfEquiv hn ((hδ 0).trans
        (Subtype.ext (ContinuousMap.ext F.apply_zero)))
      have h₁ : δ 1 = γ' := injective_pairSelfEquiv hn ((hδ 1).trans
        (Subtype.ext (ContinuousMap.ext F.apply_one)))
      have hc := continuous_of_pairMove hn (γ := δ) (by
        simp only [hδ']
        exact F.continuous)
      exact ⟨⟨⟨fun p => (δ p.1).1 p.2, hc⟩, fun t => congrArg (fun δ : IntervalPair => δ.1 t) h₀,
        fun t => congrArg (fun δ : IntervalPair => δ.1 t) h₁⟩, fun s => (δ s).2⟩

theorem pairClassesSelfEquiv_mk (γ : IntervalPair) :
    pairClassesSelfEquiv hn (Quotient.mk _ γ) = Quotient.mk _ (pairSelfEquiv hn γ) :=
  rfl

end TopComb

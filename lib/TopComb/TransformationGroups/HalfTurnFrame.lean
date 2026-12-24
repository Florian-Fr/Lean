module

public import TopComb.TransformationGroups.HalfTurnRotation
public import TopComb.TransformationGroups.HalfTurnPathClass

/-!
# Self-equivalences of `S^{n-1} × S^{n-1}` over `I` as paths in `O(2)`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.7.4
(pp. 263–265). Let `H = O(n - 2)` act on the last `n - 2` coordinates, so that `N(H)/H ≈ O(2)` acts
on the plane of `e₀, e₁`, and let `s_t = (e₀, cos(πt) e₀ + sin(πt) e₁)`, `t ∈ I`, be the cross
section of `S^{n-1} × S^{n-1}` over `I`. A self-equivalence `χ` of `S^{n-1} × S^{n-1}` over `I`
moves `s_t` within its orbit, by an element of `O(2)` (since `χ(s_t)` is fixed by `H`):

  `χ(s_t) = R(θ(t)) ε s_t`,

where `R(θ)` is the rotation by `θ` (`TopComb.planeRotation`), `ε` is `1` or the reflection
`e₁ ↦ -e₁` (`TopComb.planeFlip`), and `θ : I → ℝ` is continuous
(`TopComb.IsHalfTurnFrame`, `TopComb.exists_isHalfTurnFrame`). This is the path
`t ↦ R(θ(t)) ε` in `O(2)` of Corollary V.7.3; it ends in `O(1) × O(1)`: `θ(0), θ(1) ∈ πℤ`. Its
number of half turns `(θ(1) - θ(0))/π` (`TopComb.halfTurnCount`) depends only on `χ`, and
composition multiplies the paths (`TopComb.IsHalfTurnFrame.mul`), so
`count(ψ χ) = count(χ) ± count(ψ)` (`TopComb.halfTurnCount_mul`). For `φ^k`,
`θ(t) = -kπt` (`TopComb.halfTurnCount_sigmaPhiPow`).
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix unitInterval

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ} (hn : 2 ≤ n)

/-! ### The reflection `e₁ ↦ -e₁` -/

/-- The reflection `v ↦ v - 2 (e₁ · v) e₁`. -/
def planeFlipFun (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  v - (2 * ⟪sigmaE1 hn, v⟫) • sigmaE1 hn

theorem inner_sigmaE0_planeFlipFun (v : EuclideanSpace ℝ (Fin n)) :
    ⟪sigmaE0 hn, planeFlipFun hn v⟫ = ⟪sigmaE0 hn, v⟫ := by
  simp only [planeFlipFun, inner_sub_right, real_inner_smul_right, inner_sigmaE0_sigmaE1]
  ring

theorem inner_sigmaE1_planeFlipFun (v : EuclideanSpace ℝ (Fin n)) :
    ⟪sigmaE1 hn, planeFlipFun hn v⟫ = -⟪sigmaE1 hn, v⟫ := by
  simp only [planeFlipFun, inner_sub_right, real_inner_smul_right, inner_sigmaE1_self]
  ring

theorem norm_planeFlipFun (v : EuclideanSpace ℝ (Fin n)) : ‖planeFlipFun hn v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [planeFlipFun, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, inner_sigmaE1_self, real_inner_comm v (sigmaE1 hn)]
  ring

/-- The reflection `e₁ ↦ -e₁` as a linear isometry. -/
def planeFlipIsometry : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := planeFlipFun hn
  map_add' v w := by
    simp only [planeFlipFun, inner_add_right]
    module
  map_smul' c v := by
    simp only [planeFlipFun, real_inner_smul_right, RingHom.id_apply]
    module
  norm_map' := norm_planeFlipFun hn

theorem exists_planeFlip :
    ∃ A : orthogonalGroup (Fin n) ℝ, ∀ v, A • v = planeFlipFun hn v := by
  obtain ⟨A, hA⟩ :=
    exists_orthogonalGroup_smul_eq ((planeFlipIsometry hn).toLinearIsometryEquiv rfl)
  exact ⟨A, fun v => hA v⟩

/-- **The reflection `e₁ ↦ -e₁`** in `O(n)`, the element `diag(1, -1)` of `O(1) × O(1) ⊆ O(2)`. -/
def planeFlip : orthogonalGroup (Fin n) ℝ :=
  (exists_planeFlip hn).choose

theorem planeFlip_smul (v : EuclideanSpace ℝ (Fin n)) : planeFlip hn • v = planeFlipFun hn v :=
  (exists_planeFlip hn).choose_spec v

theorem planeFlip_smul_sigmaE0 : planeFlip hn • sigmaE0 hn = sigmaE0 hn := by
  rw [planeFlip_smul, planeFlipFun, inner_sigmaE1_sigmaE0, mul_zero, zero_smul, sub_zero]

theorem planeFlip_smul_sigmaE1 : planeFlip hn • sigmaE1 hn = -sigmaE1 hn := by
  rw [planeFlip_smul, planeFlipFun, inner_sigmaE1_self]
  module

theorem planeFlip_mul_self : planeFlip hn * planeFlip hn = 1 :=
  orthogonalGroup_ext fun v => by
    rw [mul_smul, planeFlip_smul, planeFlip_smul, one_smul, planeFlipFun,
      inner_sigmaE1_planeFlipFun, planeFlipFun]
    module

theorem planeFlip_mul_planeRotation (α : ℝ) :
    planeFlip hn * planeRotation hn α = planeRotation hn (-α) * planeFlip hn :=
  orthogonalGroup_ext fun v => by
    rw [mul_smul, mul_smul, planeFlip_smul, planeRotation_smul, planeRotation_smul,
      planeFlip_smul]
    simp only [planeFlipFun, planeRotFun, inner_add_right, inner_sub_right,
      real_inner_smul_right, inner_sigmaE1_self, inner_sigmaE0_sigmaE1,
      inner_sigmaE1_sigmaE0, Real.cos_neg, Real.sin_neg]
    module

/-! ### The elements `R(θ) ε` of `O(2)` -/

/-- `1` or the reflection `e₁ ↦ -e₁`. -/
def flipPow (d : Bool) : orthogonalGroup (Fin n) ℝ := if d then planeFlip hn else 1

/-- The sign `±1` of `d`. -/
def boolSign (d : Bool) : ℤ := if d then -1 else 1

/-- **The element `R(θ) ε ∈ O(2) ⊆ O(n)`**, `ε` the reflection `e₁ ↦ -e₁` if `d` and `1`
otherwise. -/
def frameElt (θ : ℝ) (d : Bool) : orthogonalGroup (Fin n) ℝ :=
  planeRotation hn θ * flipPow hn d

theorem frameElt_mul (a b : ℝ) (d d' : Bool) :
    frameElt hn a d * frameElt hn b d' = frameElt hn (a + boolSign d * b) (xor d d') := by
  have hfr := planeFlip_mul_planeRotation hn b
  rcases d with _ | _ <;> rcases d' with _ | _ <;>
    simp only [frameElt, flipPow, boolSign, Bool.false_eq_true, ↓reduceIte, Bool.xor_false,
      Bool.xor_true, Bool.not_false, Bool.not_true, Int.cast_one, Int.cast_neg, one_mul,
      neg_one_mul, mul_one, planeRotation_add, mul_assoc]
  · rw [hfr]
  · rw [← mul_assoc (planeFlip hn), hfr, mul_assoc, planeFlip_mul_self, mul_one]

theorem frameElt_smul_sigmaE0 (θ : ℝ) (d : Bool) :
    frameElt hn θ d • sigmaE0 hn = Real.cos θ • sigmaE0 hn + Real.sin θ • sigmaE1 hn := by
  cases d <;>
    simp only [frameElt, flipPow, Bool.false_eq_true, ↓reduceIte, mul_one, mul_smul,
      planeFlip_smul_sigmaE0, planeRotation_smul_sigmaE0]

theorem frameElt_smul_sigmaE1 (θ : ℝ) (d : Bool) :
    frameElt hn θ d • sigmaE1 hn =
      (boolSign d : ℝ) • (-Real.sin θ • sigmaE0 hn + Real.cos θ • sigmaE1 hn) := by
  cases d <;>
    simp only [frameElt, flipPow, boolSign, Bool.false_eq_true, ↓reduceIte, mul_one, mul_smul,
      planeFlip_smul_sigmaE1, planeRotation_smul_sigmaE1, smul_neg, Int.cast_one, one_smul,
      Int.cast_neg, neg_smul]

/-! ### Vectors fixed by `O(n - 2)` and by `O(n - 1)` -/

/-- The reflection `v ↦ 2((e₀ · v) e₀ + (e₁ · v) e₁) - v` in the plane of `e₀, e₁`. -/
def planeMirrorFun (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 : ℝ) • (⟪sigmaE0 hn, v⟫ • sigmaE0 hn + ⟪sigmaE1 hn, v⟫ • sigmaE1 hn) - v

/-- The reflection `v ↦ 2 (e₀ · v) e₀ - v` in the line of `e₀`. -/
def lineMirrorFun (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 * ⟪sigmaE0 hn, v⟫) • sigmaE0 hn - v

theorem norm_planeMirrorFun (v : EuclideanSpace ℝ (Fin n)) : ‖planeMirrorFun hn v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [planeMirrorFun, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_sigmaE0_self,
    inner_sigmaE1_self, inner_sigmaE0_sigmaE1, inner_sigmaE1_sigmaE0,
    real_inner_comm v (sigmaE0 hn), real_inner_comm v (sigmaE1 hn)]
  ring

theorem norm_lineMirrorFun (v : EuclideanSpace ℝ (Fin n)) : ‖lineMirrorFun hn v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [lineMirrorFun, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, inner_sigmaE0_self, real_inner_comm v (sigmaE0 hn)]
  ring

theorem exists_planeMirror :
    ∃ A : orthogonalGroup (Fin n) ℝ, ∀ v, A • v = planeMirrorFun hn v := by
  let L : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := planeMirrorFun hn
      map_add' := fun v w => by
        simp only [planeMirrorFun, inner_add_right]
        module
      map_smul' := fun c v => by
        simp only [planeMirrorFun, real_inner_smul_right, RingHom.id_apply]
        module
      norm_map' := norm_planeMirrorFun hn }
  obtain ⟨A, hA⟩ := exists_orthogonalGroup_smul_eq (L.toLinearIsometryEquiv rfl)
  exact ⟨A, fun v => hA v⟩

theorem exists_lineMirror :
    ∃ A : orthogonalGroup (Fin n) ℝ, ∀ v, A • v = lineMirrorFun hn v := by
  let L : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := lineMirrorFun hn
      map_add' := fun v w => by
        simp only [lineMirrorFun, inner_add_right]
        module
      map_smul' := fun c v => by
        simp only [lineMirrorFun, real_inner_smul_right, RingHom.id_apply]
        module
      norm_map' := norm_lineMirrorFun hn }
  obtain ⟨A, hA⟩ := exists_orthogonalGroup_smul_eq (L.toLinearIsometryEquiv rfl)
  exact ⟨A, fun v => hA v⟩

/-- **A vector fixed by `O(n - 2)` lies in the plane of `e₀, e₁`.** -/
theorem eq_of_forall_orthogonalStabilizer_two {v : EuclideanSpace ℝ (Fin n)}
    (h : ∀ A ∈ orthogonalStabilizer n 2, A • v = v) :
    v = ⟪sigmaE0 hn, v⟫ • sigmaE0 hn + ⟪sigmaE1 hn, v⟫ • sigmaE1 hn := by
  obtain ⟨M, hM⟩ := exists_planeMirror hn
  have hMH : M ∈ orthogonalStabilizer n 2 := by
    rw [mem_orthogonalStabilizer_two_iff hn, hM, hM]
    simp only [planeMirrorFun, inner_sigmaE0_self, inner_sigmaE1_self, inner_sigmaE0_sigmaE1,
      inner_sigmaE1_sigmaE0]
    constructor <;> module
  have hv := h M hMH
  rw [hM, planeMirrorFun] at hv
  calc v = (1 / 2 : ℝ) • (v + v) := by module
    _ = (1 / 2 : ℝ) • (v + ((2 : ℝ) • (⟪sigmaE0 hn, v⟫ • sigmaE0 hn +
          ⟪sigmaE1 hn, v⟫ • sigmaE1 hn) - v)) := by rw [hv]
    _ = _ := by module

/-- **A vector fixed by `O(n - 1)` lies on the line of `e₀`.** -/
theorem eq_of_forall_orthogonalStabilizer_one {v : EuclideanSpace ℝ (Fin n)}
    (h : ∀ A ∈ orthogonalStabilizer n 1, A • v = v) : v = ⟪sigmaE0 hn, v⟫ • sigmaE0 hn := by
  obtain ⟨M, hM⟩ := exists_lineMirror hn
  have hMK : M ∈ orthogonalStabilizer n 1 := by
    rw [mem_orthogonalStabilizer_one_iff hn, hM, lineMirrorFun, inner_sigmaE0_self]
    module
  have hv := h M hMK
  rw [hM, lineMirrorFun] at hv
  calc v = (1 / 2 : ℝ) • (v + v) := by module
    _ = (1 / 2 : ℝ) • (v + ((2 * ⟪sigmaE0 hn, v⟫) • sigmaE0 hn - v)) := by rw [hv]
    _ = _ := by module

include hn in
theorem orthogonalStabilizer_two_le_one :
    orthogonalStabilizer n 2 ≤ orthogonalStabilizer n 1 := fun _ hA =>
  (mem_orthogonalStabilizer_one_iff hn).2 ((mem_orthogonalStabilizer_two_iff hn).1 hA).1

/-- `O(n - 2)` fixes the cross section `(e₀, cos α e₀ + sin α e₁)`. -/
theorem smul_torusSection_of_mem_two {A : orthogonalGroup (Fin n) ℝ}
    (hA : A ∈ orthogonalStabilizer n 2) (α : ℝ) : A • torusSection hn α = torusSection hn α := by
  obtain ⟨h0, h1⟩ := (mem_orthogonalStabilizer_two_iff hn).1 hA
  refine SigmaTorus.ext ?_ ?_
  · rw [SigmaTorus.smul_fst, torusSection_fst, h0]
  · rw [SigmaTorus.smul_snd, torusSection_snd, smul_add, smul_comm A, smul_comm A, h0, h1]

/-- `O(n - 1)` fixes the cross section at the ends, `(e₀, ±e₀)`. -/
theorem smul_torusSection_of_mem_one {A : orthogonalGroup (Fin n) ℝ}
    (hA : A ∈ orthogonalStabilizer n 1) {α : ℝ} (hα : Real.sin α = 0) :
    A • torusSection hn α = torusSection hn α := by
  have h0 := (mem_orthogonalStabilizer_one_iff hn).1 hA
  refine SigmaTorus.ext ?_ ?_
  · rw [SigmaTorus.smul_fst, torusSection_fst, h0]
  · rw [SigmaTorus.smul_snd, torusSection_snd, hα, zero_smul, add_zero, smul_comm A, h0]

/-! ### The path `θ` of a self-equivalence -/

theorem continuous_torusSection : Continuous (torusSection hn) :=
  SigmaTorus.continuous_mk continuous_const
    ((Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const))
    _ _

/-- **The path in `O(2)` of a self-equivalence `χ` of `S^{n-1} × S^{n-1}` over `I`**: `χ` moves
the cross section `s_t = (e₀, cos(πt) e₀ + sin(πt) e₁)` by `R(θ(t)) ε`, `ε = 1` or the reflection
`e₁ ↦ -e₁` (Bredon, p. 264). -/
def IsHalfTurnFrame (χ : halfTurnGroup n) (θ : C(I, ℝ)) (d : Bool) : Prop :=
  ∀ t : I, (χ : SigmaTorus n ≃ₜ SigmaTorus n) (torusSection hn (Real.pi * t)) =
    frameElt hn (θ t) d • torusSection hn (Real.pi * t)

/-- **A self-equivalence over `I` is determined by its values on the cross section.** -/
theorem halfTurnGroup_ext_torusSection {χ ψ : halfTurnGroup n}
    (h : ∀ t : I, (χ : SigmaTorus n ≃ₜ SigmaTorus n) (torusSection hn (Real.pi * t)) =
      (ψ : SigmaTorus n ≃ₜ SigmaTorus n) (torusSection hn (Real.pi * t))) : χ = ψ := by
  refine Subtype.ext (Homeomorph.ext fun a => ?_)
  have hm : Real.arccos a.inner / Real.pi ∈ I :=
    ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩
  have hi := abs_le.1 (SigmaTorus.abs_inner_le_one a)
  obtain ⟨A, hA⟩ := SigmaTorus.exists_smul_eq_of_inner_eq
    (a := torusSection hn (Real.pi * ((⟨_, hm⟩ : I) : ℝ))) (b := a) (by
      rw [inner_torusSection, mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos hi.1 hi.2])
  rw [← hA, halfTurnGroup.map_smul, halfTurnGroup.map_smul, h]

theorem inner_sigmaE1_frameElt_smul_sigmaE0 (θ : ℝ) (d : Bool) :
    ⟪sigmaE1 hn, frameElt hn θ d • sigmaE0 hn⟫ = Real.sin θ := by
  rw [frameElt_smul_sigmaE0, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_sigmaE1_sigmaE0, inner_sigmaE1_self]
  ring

theorem inner_sigmaE0_frameElt_smul_sigmaE0 (θ : ℝ) (d : Bool) :
    ⟪sigmaE0 hn, frameElt hn θ d • sigmaE0 hn⟫ = Real.cos θ := by
  rw [frameElt_smul_sigmaE0, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_sigmaE0_sigmaE1, inner_sigmaE0_self]
  ring

theorem IsHalfTurnFrame.fst_eq {χ : halfTurnGroup n} {θ : C(I, ℝ)} {d : Bool}
    (h : IsHalfTurnFrame hn χ θ d) (t : I) :
    ((χ : SigmaTorus n ≃ₜ SigmaTorus n) (torusSection hn (Real.pi * t))).fst =
      frameElt hn (θ t) d • sigmaE0 hn := by
  rw [h t, SigmaTorus.smul_fst, torusSection_fst]

/-- **The path ends in `O(1) × O(1)`**: where `s_t` is fixed by `O(n - 1)`, `sin θ(t) = 0`. -/
theorem IsHalfTurnFrame.sin_eq_zero {χ : halfTurnGroup n} {θ : C(I, ℝ)} {d : Bool}
    (h : IsHalfTurnFrame hn χ θ d) {t : I} (ht : Real.sin (Real.pi * t) = 0) :
    Real.sin (θ t) = 0 := by
  have hfix : ∀ A ∈ orthogonalStabilizer n 1,
      A • ((χ : SigmaTorus n ≃ₜ SigmaTorus n) (torusSection hn (Real.pi * t))).fst =
        ((χ : SigmaTorus n ≃ₜ SigmaTorus n) (torusSection hn (Real.pi * t))).fst := fun A hA => by
    rw [← SigmaTorus.smul_fst, ← halfTurnGroup.map_smul, smul_torusSection_of_mem_one hn hA ht]
  have := eq_of_forall_orthogonalStabilizer_one hn hfix
  have h1 := congrArg (fun v => ⟪sigmaE1 hn, v⟫) this
  simp only [real_inner_smul_right, inner_sigmaE1_sigmaE0, mul_zero] at h1
  rw [h.fst_eq, inner_sigmaE1_frameElt_smul_sigmaE0] at h1
  exact h1

/-- Two continuous lifts of the same circle path have the same increment. -/
theorem sub_eq_sub_of_exp_eq {θ θ' : C(I, ℝ)}
    (h : ∀ t, Circle.exp (θ t) = Circle.exp (θ' t)) : θ' 1 - θ' 0 = θ 1 - θ 0 := by
  let γ : C(I, Circle) := Circle.exp.comp θ
  let Γ : C(I, ℝ) := ⟨fun t => θ' t - θ' 0 + θ 0, by fun_prop⟩
  have h1 : θ = Circle.isCoveringMap_exp.liftPath γ (θ 0) rfl :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' rfl).2 ⟨rfl, rfl⟩
  have h2 : Γ = Circle.isCoveringMap_exp.liftPath γ (θ 0) rfl := by
    refine (Circle.isCoveringMap_exp.eq_liftPath_iff' rfl).2 ⟨funext fun t => ?_, ?_⟩
    · change Circle.exp (θ' t - θ' 0 + θ 0) = Circle.exp (θ t)
      rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_add, Circle.exp_neg, h 0, h t,
        inv_mul_cancel_right]
    · change θ' 0 - θ' 0 + θ 0 = θ 0
      ring
  have := congrArg (fun f : C(I, ℝ) => f 1) (h1.trans h2.symm)
  change θ 1 = θ' 1 - θ' 0 + θ 0 at this
  linarith

theorem IsHalfTurnFrame.exp_eq {χ : halfTurnGroup n} {θ θ' : C(I, ℝ)} {d d' : Bool}
    (h : IsHalfTurnFrame hn χ θ d) (h' : IsHalfTurnFrame hn χ θ' d') (t : I) :
    Circle.exp (θ t) = Circle.exp (θ' t) := by
  have e0 := congrArg (fun v => ⟪sigmaE0 hn, v⟫) ((h.fst_eq hn t).symm.trans (h'.fst_eq hn t))
  have e1 := congrArg (fun v => ⟪sigmaE1 hn, v⟫) ((h.fst_eq hn t).symm.trans (h'.fst_eq hn t))
  simp only [inner_sigmaE0_frameElt_smul_sigmaE0, inner_sigmaE1_frameElt_smul_sigmaE0] at e0 e1
  rw [Circle.ext_iff, Complex.ext_iff, Circle.coe_exp, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_im]
  exact ⟨e0, e1⟩

theorem exists_halfTurnCount_of_frame {χ : halfTurnGroup n} {θ₀ : C(I, ℝ)} {d₀ : Bool}
    (h₀ : IsHalfTurnFrame hn χ θ₀ d₀) :
    ∃ m : ℤ, ∀ θ d, IsHalfTurnFrame hn χ θ d → θ 1 - θ 0 = m * Real.pi := by
  obtain ⟨k₀, hk₀⟩ := Real.sin_eq_zero_iff.1 (h₀.sin_eq_zero hn (t := 0) (by simp))
  obtain ⟨k₁, hk₁⟩ := Real.sin_eq_zero_iff.1 (h₀.sin_eq_zero hn (t := 1) (by simp))
  refine ⟨k₁ - k₀, fun θ d h => ?_⟩
  rw [← sub_eq_sub_of_exp_eq fun t => h.exp_eq hn h₀ t, ← hk₀, ← hk₁]
  push_cast
  ring

/-- Every self-equivalence over `I` has a path in `O(2)` (Bredon, pp. 263–264); see
`TopComb.exists_isHalfTurnFrame`. -/
theorem exists_isHalfTurnFrame (χ : halfTurnGroup n) : ∃ θ d, IsHalfTurnFrame hn χ θ d := by
  set F : SigmaTorus n ≃ₜ SigmaTorus n := (χ : SigmaTorus n ≃ₜ SigmaTorus n) with hF
  let q : I → SigmaTorus n := fun t => F (torusSection hn (Real.pi * t))
  have hq : Continuous q :=
    F.continuous.comp
      ((continuous_torusSection hn).comp (continuous_const.mul continuous_subtype_val))
  -- `q t` is fixed by `O(n - 2)`, so it lies in the plane of `e₀, e₁`.
  have hfixq : ∀ t, ∀ A ∈ orthogonalStabilizer n 2, A • q t = q t := fun t A hA => by
    change A • F _ = F _
    rw [← halfTurnGroup.map_smul, smul_torusSection_of_mem_two hn hA]
  have hfst : ∀ t, (q t).fst = ⟪sigmaE0 hn, (q t).fst⟫ • sigmaE0 hn +
      ⟪sigmaE1 hn, (q t).fst⟫ • sigmaE1 hn := fun t =>
    eq_of_forall_orthogonalStabilizer_two hn fun A hA => by
      rw [← SigmaTorus.smul_fst, hfixq t A hA]
  have hsnd : ∀ t, (q t).snd = ⟪sigmaE0 hn, (q t).snd⟫ • sigmaE0 hn +
      ⟪sigmaE1 hn, (q t).snd⟫ • sigmaE1 hn := fun t =>
    eq_of_forall_orthogonalStabilizer_two hn fun A hA => by
      rw [← SigmaTorus.smul_snd, hfixq t A hA]
  set a₀ : I → ℝ := fun t => ⟪sigmaE0 hn, (q t).fst⟫ with ha₀
  set a₁ : I → ℝ := fun t => ⟪sigmaE1 hn, (q t).fst⟫ with ha₁
  set b₀ : I → ℝ := fun t => ⟪sigmaE0 hn, (q t).snd⟫ with hb₀
  set b₁ : I → ℝ := fun t => ⟪sigmaE1 hn, (q t).snd⟫ with hb₁
  have ca₀ : Continuous a₀ := continuous_const.inner (SigmaTorus.continuous_fst.comp hq)
  have ca₁ : Continuous a₁ := continuous_const.inner (SigmaTorus.continuous_fst.comp hq)
  have cb₀ : Continuous b₀ := continuous_const.inner (SigmaTorus.continuous_snd.comp hq)
  have cb₁ : Continuous b₁ := continuous_const.inner (SigmaTorus.continuous_snd.comp hq)
  have na : ∀ t, a₀ t ^ 2 + a₁ t ^ 2 = 1 := fun t => by
    rw [← norm_sq_sigmaE hn, ← hfst t, SigmaTorus.norm_fst, one_pow]
  have nb : ∀ t, b₀ t ^ 2 + b₁ t ^ 2 = 1 := fun t => by
    rw [← norm_sq_sigmaE hn, ← hsnd t, SigmaTorus.norm_snd, one_pow]
  have iab : ∀ t : I, a₀ t * b₀ t + a₁ t * b₁ t = Real.cos (Real.pi * t) := fun t => by
    have h := halfTurnGroup.inner_apply χ (torusSection hn (Real.pi * t))
    rw [inner_torusSection] at h
    rw [← h]
    change _ = ⟪(q t).fst, (q t).snd⟫
    conv_rhs => rw [hfst t, hsnd t]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_sigmaE0_self, inner_sigmaE1_self, inner_sigmaE0_sigmaE1, inner_sigmaE1_sigmaE0]
    ring
  -- The circle path `t ↦ a₀(t) + a₁(t) i` and its lift `θ`.
  have hmem : ∀ t, (a₀ t : ℂ) + (a₁ t : ℂ) * Complex.I ∈ Submonoid.unitSphere ℂ := fun t => by
    simp [Submonoid.unitSphere, Complex.norm_add_mul_I, na t]
  have hcc : Continuous fun t => (a₀ t : ℂ) + (a₁ t : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp ca₀).add
      ((Complex.continuous_ofReal.comp ca₁).mul continuous_const)
  let c : C(I, Circle) := ⟨fun t => ⟨_, hmem t⟩, hcc.subtype_mk hmem⟩
  let θ : C(I, ℝ) := Circle.isCoveringMap_exp.liftPath c (Complex.arg (c 0))
    (Circle.leftInverse_exp_arg (c 0)).symm
  have hθ : ∀ t, Circle.exp (θ t) = c t := fun t =>
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts c _ _) t
  have hc : ∀ t, (Circle.exp (θ t) : ℂ) = (a₀ t : ℂ) + (a₁ t : ℂ) * Complex.I := fun t =>
    congrArg Subtype.val (hθ t)
  have hcos : ∀ t, Real.cos (θ t) = a₀ t := fun t => by
    have := congrArg Complex.re (hc t)
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at this
    simpa using this
  have hsin : ∀ t, Real.sin (θ t) = a₁ t := fun t => by
    have := congrArg Complex.im (hc t)
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at this
    simpa using this
  -- The second coordinate in the rotated frame: `λ = ±sin(πt)`.
  set l : I → ℝ := fun t => -a₁ t * b₀ t + a₀ t * b₁ t with hl
  have cl : Continuous l := ((ca₁.neg.mul cb₀).add (ca₀.mul cb₁))
  have hl2 : ∀ t : I, l t ^ 2 = Real.sin (Real.pi * t) ^ 2 := fun t => by
    have := Real.sin_sq_add_cos_sq (Real.pi * t)
    rw [← iab t] at this
    simp only [hl]
    linear_combination (-1 : ℝ) * this + (b₀ t ^ 2 + b₁ t ^ 2) * na t + nb t
  have hb₀' : ∀ t : I, b₀ t = a₀ t * Real.cos (Real.pi * t) - a₁ t * l t := fun t => by
    rw [← iab t]
    simp only [hl]
    linear_combination (-b₀ t) * na t
  have hb₁' : ∀ t : I, b₁ t = a₁ t * Real.cos (Real.pi * t) + a₀ t * l t := fun t => by
    rw [← iab t]
    simp only [hl]
    linear_combination (-b₁ t) * na t
  -- The sign is constant on `(0, 1)`.
  have hhalf : (1 / 2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  let d : Bool := decide (l ⟨1 / 2, hhalf⟩ < 0)
  have hsig : ∀ t : I, l t = (boolSign d : ℝ) * Real.sin (Real.pi * t) := by
    have hsin_pos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < Real.sin (Real.pi * r) := fun r hr =>
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hr.1)
        (by nlinarith [Real.pi_pos, hr.2])
    have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
    let g : Ioo (0 : ℝ) 1 → ℝ := fun r =>
      l (projIcc 0 1 zero_le_one r) / Real.sin (Real.pi * r)
    have cg : Continuous g := by
      refine (cl.comp (continuous_projIcc.comp continuous_subtype_val)).div
        (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)) fun r => ?_
      exact (hsin_pos r r.2).ne'
    have hproj : ∀ r (hr : r ∈ Ioo (0 : ℝ) 1),
        projIcc 0 1 zero_le_one r = ⟨r, Ioo_subset_Icc_self hr⟩ :=
      fun r hr => projIcc_of_mem _ (Ioo_subset_Icc_self hr)
    have hg2 : ∀ r, g r ^ 2 = 1 := fun r => by
      simp only [g, div_pow, hproj r r.2, hl2]
      exact div_self (pow_ne_zero 2 (hsin_pos r r.2).ne')
    have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hgmid : g ⟨1 / 2, hmid⟩ = l ⟨1 / 2, hhalf⟩ := by
      simp only [g, hproj _ hmid]
      rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, div_one]
    have hlmid : l ⟨1 / 2, hhalf⟩ = (boolSign d : ℝ) := by
      have h2 := hg2 ⟨1 / 2, hmid⟩
      rw [hgmid] at h2
      have h' : (l ⟨1 / 2, hhalf⟩ - 1) * (l ⟨1 / 2, hhalf⟩ + 1) = 0 := by linear_combination h2
      simp only [d, boolSign]
      by_cases hneg : l ⟨1 / 2, hhalf⟩ < 0
      · simp only [hneg, decide_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
        rcases mul_eq_zero.1 h' with h'' | h'' <;> linarith
      · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_one]
        rcases mul_eq_zero.1 h' with h'' | h'' <;> linarith
    intro t
    by_cases ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1
    · have h1 := eq_of_continuous_sq_eq_one cg hg2 ⟨t, ht⟩ ⟨1 / 2, hmid⟩
      rw [hgmid, hlmid] at h1
      simp only [g, hproj _ ht] at h1
      rw [div_eq_iff (hsin_pos _ ht).ne'] at h1
      exact h1
    · have hs : Real.sin (Real.pi * t) = 0 := by
        have h01 := t.2
        simp only [mem_Ioo, not_and_or, not_lt] at ht
        rcases ht with h | h
        · rw [le_antisymm h h01.1, mul_zero, Real.sin_zero]
        · rw [le_antisymm h01.2 h, mul_one, Real.sin_pi]
      have hl0 : l t = 0 := by
        have h2 := hl2 t
        rw [hs] at h2
        exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [h2]; ring)
      rw [hl0, hs, mul_zero]
  refine ⟨θ, d, fun t => SigmaTorus.ext ?_ ?_⟩
  · change (q t).fst = _
    rw [SigmaTorus.smul_fst, torusSection_fst, frameElt_smul_sigmaE0, hfst t, hcos, hsin]
  · change (q t).snd = _
    rw [SigmaTorus.smul_snd, torusSection_snd, smul_add, smul_comm _ (Real.cos _),
      smul_comm _ (Real.sin _), frameElt_smul_sigmaE0, frameElt_smul_sigmaE1, hsnd t, hcos, hsin]
    change b₀ t • sigmaE0 hn + b₁ t • sigmaE1 hn = _
    rw [hb₀' t, hb₁' t, hsig t]
    module

theorem exists_halfTurnCount (χ : halfTurnGroup n) :
    ∃ m : ℤ, ∀ θ d, IsHalfTurnFrame hn χ θ d → θ 1 - θ 0 = m * Real.pi := by
  obtain ⟨θ₀, d₀, h₀⟩ := exists_isHalfTurnFrame hn χ
  exact exists_halfTurnCount_of_frame hn h₀

/-- **The number of half turns** `(θ(1) - θ(0))/π ∈ ℤ` of the path in `O(2)` of a self-equivalence
`χ` of `S^{n-1} × S^{n-1}` over `I`. -/
def halfTurnCount (χ : halfTurnGroup n) : ℤ := (exists_halfTurnCount hn χ).choose

theorem IsHalfTurnFrame.sub_eq {χ : halfTurnGroup n} {θ : C(I, ℝ)} {d : Bool}
    (h : IsHalfTurnFrame hn χ θ d) : θ 1 - θ 0 = halfTurnCount hn χ * Real.pi :=
  (exists_halfTurnCount hn χ).choose_spec θ d h

theorem halfTurnCount_eq_of_frame {χ : halfTurnGroup n} {θ : C(I, ℝ)} {d : Bool}
    (h : IsHalfTurnFrame hn χ θ d) {m : ℤ} (hm : θ 1 - θ 0 = m * Real.pi) :
    halfTurnCount hn χ = m := by
  have := (h.sub_eq hn).symm.trans hm
  exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero this

/-- **Composition multiplies the paths**: if `χ(s_t) = R(θ(t)) ε s_t` and
`ψ(s_t) = R(θ'(t)) ε' s_t`, then `ψ χ (s_t) = R(θ(t) ± θ'(t)) ε ε' s_t`. -/
theorem IsHalfTurnFrame.mul {χ ψ : halfTurnGroup n} {θ θ' : C(I, ℝ)} {d d' : Bool}
    (hχ : IsHalfTurnFrame hn χ θ d) (hψ : IsHalfTurnFrame hn ψ θ' d') :
    IsHalfTurnFrame hn (ψ * χ) (θ + ((boolSign d : ℤ) : ℝ) • θ') (xor d d') := fun t => by
  change (ψ : SigmaTorus n ≃ₜ SigmaTorus n) ((χ : SigmaTorus n ≃ₜ SigmaTorus n) _) = _
  rw [hχ t, halfTurnGroup.map_smul, hψ t, smul_smul, frameElt_mul]
  rfl

/-- **The number of half turns of a composite**: `count(ψ χ) = count(χ) ± count(ψ)`. -/
theorem halfTurnCount_mul {χ : halfTurnGroup n} {θ : C(I, ℝ)} {d : Bool}
    (hχ : IsHalfTurnFrame hn χ θ d) (ψ : halfTurnGroup n) :
    halfTurnCount hn (ψ * χ) = halfTurnCount hn χ + boolSign d * halfTurnCount hn ψ := by
  obtain ⟨θ', d', hψ⟩ := exists_isHalfTurnFrame hn ψ
  refine halfTurnCount_eq_of_frame hn (hχ.mul hn hψ) ?_
  have e1 := hχ.sub_eq hn
  have e2 := hψ.sub_eq hn
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  push_cast
  linear_combination e1 + (boolSign d : ℝ) * e2

/-- **`φ^k` corresponds to the path `t ↦ R(-kπt)`** (Bredon, p. 265). -/
theorem isHalfTurnFrame_sigmaPhiPow (k : ℤ) :
    IsHalfTurnFrame hn (sigmaPhiPow n k) ⟨fun t => -(k * (Real.pi * t)), by fun_prop⟩ false :=
  fun t => by
    rw [coe_sigmaPhiPow, sigmaPhi_zpow_torusSection]
    simp only [frameElt, flipPow, Bool.false_eq_true, ↓reduceIte, mul_one, ContinuousMap.coe_mk]

/-- **`φ^k` makes `-k` half turns.** -/
theorem halfTurnCount_sigmaPhiPow (k : ℤ) : halfTurnCount hn (sigmaPhiPow n k) = -k :=
  halfTurnCount_eq_of_frame hn (isHalfTurnFrame_sigmaPhiPow hn k) (by simp)

end TopComb

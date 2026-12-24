module

public import TopComb.TransformationGroups.SigmaSpaceBasic

/-!
# The clutching map of a plumbed tangent sphere bundle

For Theorem V.8.1 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 271. On `T = S^{n-1} × S^{n-1}` let `ψ(x, y) = (-θ_x(y), x)`, the composite of the
clutching function `(x, y) ↦ (x, -θ_x(y))` of the tangent sphere bundle of `Sⁿ` and the interchange
`μ` of the two factors (`TopComb.plumbingPhi`). It differs from the homeomorphism
`φ(x, y) = (θ_x(y), x)` that defines the spaces `Σ_k^{2n-1}` by a sign. The main result is
`TopComb.exists_signs_sigmaPhi_pow`: for every `k` there are signs `ε₁`, `ε₂` such that

  `φ^{k+1}(ε₁ x, ε₂ θ_x(y)) = ψ^k(μ(x, y))`,

and `(x, y) ↦ (ε₁ x, ε₂ θ_x(y))` extends to an equivariant homeomorphism of `S^{n-1} × Dⁿ`
(`TopComb.SigmaPiece.signTheta`).
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

open scoped RealInnerProductSpace

namespace TopComb

section Signs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
theorem norm_sign_smul (e : ℤˣ) (x : V) : ‖e • x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, norm_neg]

theorem sigmaTheta_sign_smul_left (e : ℤˣ) (x y : V) : sigmaTheta (e • x) y = sigmaTheta x y := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, sigmaTheta, sigmaTheta, inner_neg_left, mul_neg, neg_smul_neg]

theorem sigmaTheta_sign_smul_right (e : ℤˣ) (x y : V) :
    sigmaTheta x (e • y) = e • sigmaTheta x y := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [Units.neg_smul, one_smul, Units.neg_smul, one_smul, sigmaTheta, sigmaTheta,
      inner_neg_right, mul_neg, neg_smul, neg_sub, sub_neg_eq_add, neg_add_eq_sub]

omit [InnerProductSpace ℝ V] in
theorem sign_smul_smul_self (e : ℤˣ) (x : V) : e • e • x = x := by
  rw [smul_smul, Int.units_mul_self, one_smul]

end Signs

variable {n : ℕ}

theorem orthogonalGroup_smul_sign (A : orthogonalGroup (Fin n) ℝ) (e : ℤˣ)
    (x : EuclideanSpace ℝ (Fin n)) : A • e • x = e • A • x := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [Units.neg_smul, one_smul, Units.neg_smul, one_smul, smul_neg]

theorem continuous_sign_smul (e : ℤˣ) :
    Continuous fun x : EuclideanSpace ℝ (Fin n) => e • x := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp only [one_smul]
    exact continuous_id
  · simp only [Units.neg_smul, one_smul]
    exact continuous_neg

namespace SigmaTorus

/-- The map `(x, y) ↦ (ε₁ x, ε₂ y)` of `S^{n-1} × S^{n-1}`. -/
def sign (e₁ e₂ : ℤˣ) (a : SigmaTorus n) : SigmaTorus n :=
  mk (e₁ • a.fst) (e₂ • a.snd) ((norm_sign_smul _ _).trans a.norm_fst)
    ((norm_sign_smul _ _).trans a.norm_snd)

@[simp] theorem sign_fst (e₁ e₂ : ℤˣ) (a : SigmaTorus n) : (sign e₁ e₂ a).fst = e₁ • a.fst := rfl

@[simp] theorem sign_snd (e₁ e₂ : ℤˣ) (a : SigmaTorus n) : (sign e₁ e₂ a).snd = e₂ • a.snd := rfl

theorem sign_sign (e₁ e₂ e₁' e₂' : ℤˣ) (a : SigmaTorus n) :
    sign e₁ e₂ (sign e₁' e₂' a) = sign (e₁ * e₁') (e₂ * e₂') a :=
  ext (smul_smul _ _ _) (smul_smul _ _ _)

/-- `φ(ε₂ x, ε₁ y) = (ε₁ θ_x(y), ε₂ x)`. -/
theorem sign_sigmaPhi (e₁ e₂ : ℤˣ) (a : SigmaTorus n) :
    sign e₁ e₂ (sigmaPhi n a) = sigmaPhi n (sign e₂ e₁ a) := by
  refine ext ?_ ?_
  · rw [sign_fst, sigmaPhi_fst, sigmaPhi_fst, sign_fst, sign_snd, sigmaTheta_sign_smul_left,
      sigmaTheta_sign_smul_right]
  · rw [sign_snd, sigmaPhi_snd, sigmaPhi_snd, sign_fst]

/-- Signs can be moved across the powers of `φ`. -/
theorem exists_sign_sigmaPhi_pow (j : ℕ) (e₁ e₂ : ℤˣ) :
    ∃ e₁' e₂' : ℤˣ, ∀ a : SigmaTorus n,
      sign e₁ e₂ ((sigmaPhi n ^ j) a) = (sigmaPhi n ^ j) (sign e₁' e₂' a) := by
  induction j generalizing e₁ e₂ with
  | zero => exact ⟨e₁, e₂, fun a => rfl⟩
  | succ j ih =>
    obtain ⟨e₁', e₂', h⟩ := ih e₂ e₁
    refine ⟨e₁', e₂', fun a => ?_⟩
    rw [pow_succ']
    change sign e₁ e₂ (sigmaPhi n ((sigmaPhi n ^ j) a)) =
      sigmaPhi n ((sigmaPhi n ^ j) (sign e₁' e₂' a))
    rw [sign_sigmaPhi, h]

/-- The interchange `μ(x, y) = (y, x)` of the factors of `S^{n-1} × S^{n-1}`. -/
def swap (a : SigmaTorus n) : SigmaTorus n := mk a.snd a.fst a.norm_snd a.norm_fst

@[simp] theorem swap_fst (a : SigmaTorus n) : a.swap.fst = a.snd := rfl

@[simp] theorem swap_snd (a : SigmaTorus n) : a.swap.snd = a.fst := rfl

/-- The map `(x, y) ↦ (x, θ_x(y))` of `S^{n-1} × S^{n-1}`. -/
def theta (a : SigmaTorus n) : SigmaTorus n :=
  mk a.fst (sigmaTheta a.fst a.snd) a.norm_fst
    ((norm_sigmaTheta a.norm_fst _).trans a.norm_snd)

@[simp] theorem theta_fst (a : SigmaTorus n) : a.theta.fst = a.fst := rfl

@[simp] theorem theta_snd (a : SigmaTorus n) : a.theta.snd = sigmaTheta a.fst a.snd := rfl

end SigmaTorus

variable (n) in
/-- **The clutching map** `ψ(x, y) = (-θ_x(y), x)` of `S^{n-1} × S^{n-1}`, with inverse
`(x, y) ↦ (y, -θ_y(x))`. -/
def plumbingPhi : SigmaTorus n ≃ₜ SigmaTorus n where
  toFun a := SigmaTorus.mk (-sigmaTheta a.fst a.snd) a.fst
    ((norm_neg _).trans ((norm_sigmaTheta a.norm_fst _).trans a.norm_snd)) a.norm_fst
  invFun a := SigmaTorus.mk a.snd (-sigmaTheta a.snd a.fst) a.norm_snd
    ((norm_neg _).trans ((norm_sigmaTheta a.norm_snd _).trans a.norm_fst))
  left_inv a := SigmaTorus.ext rfl (by
    have h := sigmaTheta_sign_smul_right (-1) a.fst (sigmaTheta a.fst a.snd)
    rw [Units.neg_smul, one_smul, sigmaTheta_sigmaTheta a.norm_fst, Units.neg_smul, one_smul] at h
    rw [SigmaTorus.mk_snd, SigmaTorus.mk_snd, SigmaTorus.mk_fst, h, neg_neg])
  right_inv a := SigmaTorus.ext (by
    have h := sigmaTheta_sign_smul_right (-1) a.snd (sigmaTheta a.snd a.fst)
    rw [Units.neg_smul, one_smul, sigmaTheta_sigmaTheta a.norm_snd, Units.neg_smul, one_smul] at h
    rw [SigmaTorus.mk_fst, SigmaTorus.mk_snd, SigmaTorus.mk_fst, h, neg_neg]) rfl
  continuous_toFun := SigmaTorus.continuous_mk
    (continuous_sigmaTheta.comp
      (SigmaTorus.continuous_fst.prodMk SigmaTorus.continuous_snd)).neg
    SigmaTorus.continuous_fst _ _
  continuous_invFun := SigmaTorus.continuous_mk SigmaTorus.continuous_snd
    (continuous_sigmaTheta.comp
      (SigmaTorus.continuous_snd.prodMk SigmaTorus.continuous_fst)).neg _ _

@[simp] theorem plumbingPhi_fst (a : SigmaTorus n) :
    (plumbingPhi n a).fst = -sigmaTheta a.fst a.snd :=
  rfl

@[simp] theorem plumbingPhi_snd (a : SigmaTorus n) : (plumbingPhi n a).snd = a.fst :=
  rfl

/-- `ψ(x, y) = (-θ_x(y), x)` is `φ(x, y)` with the sign `-1` in the first factor. -/
theorem plumbingPhi_eq (a : SigmaTorus n) :
    plumbingPhi n a = SigmaTorus.sign (-1) 1 (sigmaPhi n a) :=
  SigmaTorus.ext
    (by rw [SigmaTorus.sign_fst, Units.neg_smul, one_smul, plumbingPhi_fst, sigmaPhi_fst])
    (by rw [SigmaTorus.sign_snd, one_smul, plumbingPhi_snd, sigmaPhi_snd])

theorem plumbingPhi_smul (A : orthogonalGroup (Fin n) ℝ) (a : SigmaTorus n) :
    plumbingPhi n (A • a) = A • plumbingPhi n a :=
  SigmaTorus.ext (by rw [plumbingPhi_fst, SigmaTorus.smul_fst, SigmaTorus.smul_snd,
    SigmaTorus.smul_fst, plumbingPhi_fst, smul_neg, smul_sigmaTheta])
    (by rw [plumbingPhi_snd, SigmaTorus.smul_fst, SigmaTorus.smul_snd, plumbingPhi_snd])

/-- **The powers `ψ^m` are equivariant.** -/
theorem plumbingPhi_pow_smul (m : ℕ) (A : orthogonalGroup (Fin n) ℝ) (a : SigmaTorus n) :
    (plumbingPhi n ^ m) (A • a) = A • (plumbingPhi n ^ m) a :=
  Subgroup.pow_mem (equivariantHomeomorphSubgroup (orthogonalGroup (Fin n) ℝ) (SigmaTorus n))
    (fun A a => plumbingPhi_smul A a) m A a

theorem plumbingPhi_pow_succ (m : ℕ) (a : SigmaTorus n) :
    (plumbingPhi n ^ (m + 1)) a = (plumbingPhi n ^ m) (plumbingPhi n a) := by
  rw [pow_succ]
  rfl

/-- **Comparison of the clutching maps** `φ` and `ψ`: for every `k` there are signs with
`φ^{k+1}(ε₁ x, ε₂ θ_x(y)) = ψ^k(y, x)`. -/
theorem exists_signs_sigmaPhi_pow (n k : ℕ) :
    ∃ e₁ e₂ : ℤˣ, ∀ a : SigmaTorus n,
      (sigmaPhi n ^ (k + 1)) (SigmaTorus.sign e₁ e₂ a.theta) = (plumbingPhi n ^ k) a.swap := by
  induction k with
  | zero =>
    refine ⟨1, 1, fun a => ?_⟩
    rw [zero_add, pow_one, pow_zero]
    refine SigmaTorus.ext ?_ ?_
    · rw [sigmaPhi_fst, SigmaTorus.sign_fst, SigmaTorus.sign_snd, one_smul, one_smul,
        SigmaTorus.theta_fst, SigmaTorus.theta_snd, sigmaTheta_sigmaTheta a.norm_fst]
      rfl
    · rw [sigmaPhi_snd, SigmaTorus.sign_fst, one_smul]
      rfl
  | succ k ih =>
    obtain ⟨e₁, e₂, h⟩ := ih
    obtain ⟨e₁', e₂', h'⟩ := SigmaTorus.exists_sign_sigmaPhi_pow (n := n) (k + 2) (-1) 1
    refine ⟨e₁' * e₁, e₂' * e₂, fun a => ?_⟩
    rw [pow_succ' (plumbingPhi n)]
    change _ = plumbingPhi n ((plumbingPhi n ^ k) a.swap)
    rw [← h, plumbingPhi_eq, ← SigmaTorus.sign_sign, ← h', pow_succ' (sigmaPhi n) (k + 1)]
    rfl

/-! ### The extension over `S^{n-1} × Dⁿ` -/

namespace SigmaPiece

/-- **The map `(x, y) ↦ (ε₁ x, ε₂ θ_x(y))` of `S^{n-1} × Dⁿ`.** -/
def signTheta (e₁ e₂ : ℤˣ) (p : SigmaPiece n) : SigmaPiece n :=
  mk (e₁ • p.fst) (e₂ • sigmaTheta p.fst p.snd) ((norm_sign_smul _ _).trans p.norm_fst)
    (((norm_sign_smul _ _).trans (norm_sigmaTheta p.norm_fst _)).trans_le p.norm_snd_le)

@[simp] theorem signTheta_fst (e₁ e₂ : ℤˣ) (p : SigmaPiece n) :
    (signTheta e₁ e₂ p).fst = e₁ • p.fst := rfl

@[simp] theorem signTheta_snd (e₁ e₂ : ℤˣ) (p : SigmaPiece n) :
    (signTheta e₁ e₂ p).snd = e₂ • sigmaTheta p.fst p.snd := rfl

theorem norm_signTheta_snd (e₁ e₂ : ℤˣ) (p : SigmaPiece n) : ‖(signTheta e₁ e₂ p).snd‖ = ‖p.snd‖ :=
  (norm_sign_smul _ _).trans (norm_sigmaTheta p.norm_fst _)

theorem signTheta_val (e₁ e₂ : ℤˣ) (a : SigmaTorus n) :
    signTheta e₁ e₂ a.val = (SigmaTorus.sign e₁ e₂ a.theta).val :=
  rfl

theorem signTheta_smul (e₁ e₂ : ℤˣ) (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    signTheta e₁ e₂ (A • p) = A • signTheta e₁ e₂ p :=
  ext (orthogonalGroup_smul_sign A e₁ p.fst).symm (by
    rw [signTheta_snd, smul_fst, smul_snd, ← smul_sigmaTheta, smul_snd, signTheta_snd,
      orthogonalGroup_smul_sign])

theorem continuous_signTheta (e₁ e₂ : ℤˣ) : Continuous (signTheta e₁ e₂ : SigmaPiece n → _) :=
  continuous_mk ((continuous_sign_smul e₁).comp continuous_fst)
    ((continuous_sign_smul e₂).comp (continuous_sigmaTheta.comp
      (continuous_fst.prodMk continuous_snd))) _ _

/-- The inverse of `(x, y) ↦ (ε₁ x, ε₂ θ_x(y))` is `(x, y) ↦ (ε₁ x, ε₂ θ_x(y))`. -/
theorem signTheta_signTheta (e₁ e₂ : ℤˣ) (p : SigmaPiece n) :
    signTheta e₁ e₂ (signTheta e₁ e₂ p) = p :=
  ext (sign_smul_smul_self e₁ _) (by
    rw [signTheta_snd, signTheta_fst, signTheta_snd, sigmaTheta_sign_smul_left,
      sigmaTheta_sign_smul_right, sigmaTheta_sigmaTheta p.norm_fst, sign_smul_smul_self])

theorem signTheta_injective (e₁ e₂ : ℤˣ) :
    Function.Injective (signTheta e₁ e₂ : SigmaPiece n → _) :=
  Function.Involutive.injective (signTheta_signTheta e₁ e₂)

end SigmaPiece

end TopComb

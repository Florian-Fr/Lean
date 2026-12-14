module

public import TopComb.PLTop.PLVocab
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-!
# The intersection orientation in chart form (C1♭, clause 4)

Clause 4 of `SurgeryCone` asks that `intOr` at the two ends `w_X`, `w_Y` of the new ball `δ`
agree. Near both ends the new sheet `F'` is in chart form over `G`:
`F' = G(W) + N z` with `G`-domain coordinate `W`, fibre coordinate `z` and fibre frame `N`. The
intersection is `{z = 0}`. At the linear level, `A = B U + N V`. We compute `intOr` there
outright, so no chain of block-determinant identities along `δ` is needed:

  `intOr A B α (U α) = c · sign det [N | B] · sign det [α | S]`  (`exists_intOr_chart`),

for any right inverse `S` of `V`, with `c = ±1` fixed by the dimensions. The first factor is the
transversality sign of the fibre frame against `G` (positive at both ends by the chain condition of
the `M`-frames). The second is the orientation of the frame of `δ` relative to the fibre coordinate
(the U-turn computation, `Par/S6Strip.lean`). So equal factors at `X` and `Y` give equal `intOr`
(`intOr_eq_of_chart_coord`).

* `sg_det_fromCols_eq`: the complement characterisation
  `sign det [K | Nmᵀ] = sign det [K | C] · sign det (Nm C)` when `Nm K = 0` and `Nm` factors
  through `Nm C`. Proof: multiply both by `[Kᵀ; Nm]`; `Nm Nmᵀ` is positive definite.
* `exists_intOr_chart`: the chart formula, with `β = U α`.
* `exists_intOr_chart'`: the same for any `β` with `A α = B β`, `B` injective.
* `exists_intOr_chart_coord`: chart form in coordinates `T` (`A T = B U + N V`, `α = T α'`) and
  any complement `S` with `V S = W` invertible; extra factors `sign det T`, `sign det W`.
* `intOr_eq_of_chart_coord`: clause 4's equality from the two sign conditions.
* `coordSign`, `coordSign_mul_sign₂`, `intOr_eq_of_chart_proj`: the same without a complement
  `S`. With coordinates `(P, V)` on `F'`'s domain (`P` the `M`-projection in box coordinates),
  the frame condition reads `sign det T · coordSign P V · sign det (P α')` equal at both ends.
* `sign₂_comp`, `sign₂_comp_right`: `sign det [T α | T S] = sign det T · sign det [α | S]` and
  `sign det [α | S W] = sign det W · sign det [α | S]`.
-/

noncomputable section

open Matrix

namespace TopComb

namespace S7

/-- The sign of a real number, as an integer. -/
abbrev sg (x : ℝ) : ℤ := ((SignType.sign x : SignType) : ℤ)

theorem sg_ne_zero {x : ℝ} (h : x ≠ 0) : sg x ≠ 0 := by
  rcases lt_or_gt_of_ne h with h | h <;> simp [sg, sign_neg, sign_pos, h]

theorem sg_mul_self {x : ℝ} (h : sg x ≠ 0) : sg x * sg x = 1 := by
  rcases lt_trichotomy x 0 with h' | h' | h'
  · simp [sg, sign_neg h']
  · simp [sg, h'] at h
  · simp [sg, sign_pos h']

theorem sg_mul (x y : ℝ) : sg (x * y) = sg x * sg y := by
  simp [sg, sign_mul]

/-- Reindexing the columns of a square matrix by a fixed bijection changes the sign of the
determinant by a fixed sign. -/
theorem exists_sg_det_reindex {R C : Type*} [Fintype R] [DecidableEq R] (e₁ e₂ : R ≃ C) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ M : Matrix R C ℝ,
      sg (M.submatrix id e₁).det = c * sg (M.submatrix id e₂).det := by
  refine ⟨((Equiv.Perm.sign (e₁.trans e₂.symm) : ℤˣ) : ℤ), ?_, fun M => ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign (e₁.trans e₂.symm)) with h | h <;> simp [h]
  · have key : M.submatrix id e₁ = (M.submatrix id e₂).submatrix id (e₁.trans e₂.symm) := by
      ext i j; simp
    rw [key, det_permute']
    rcases Int.units_eq_one_or (Equiv.Perm.sign (e₁.trans e₂.symm)) with h | h <;>
      simp [h, sg, Left.sign_neg]

/-- A square matrix with a zero column combination has determinant zero. -/
theorem det_submatrix_eq_zero {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    (e : R ≃ C) (M : Matrix R C ℝ) (v : C → ℝ) (hv : v ≠ 0) (hM : M *ᵥ v = 0) :
    (M.submatrix id e).det = 0 := by
  refine exists_mulVec_eq_zero_iff.1 ⟨v ∘ e, fun h => hv ?_, ?_⟩
  · funext c
    simpa using congrFun h (e.symm c)
  · rw [submatrix_mulVec_equiv]
    simp [Function.comp_def, hM]

/-- **Complement characterisation.** Let `K` (the frame columns) and `Nm` satisfy `Nm K = 0`, and
let `C` be a complement with `Nm = (Nm C) Y` for some `Y` (e.g. `Nm C` invertible). Then the sign
of `det [K | Nmᵀ]` is the sign of `det [K | C]` times the sign of `det (Nm C)`, for any fixed
identification `e` of the columns with the rows. -/
theorem sg_det_fromCols_eq {ρ κ₁ κ₂ : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype κ₁]
    [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂] (e : ρ ≃ κ₁ ⊕ κ₂) (K : Matrix ρ κ₁ ℝ)
    (Nm : Matrix κ₂ ρ ℝ) (C : Matrix ρ κ₂ ℝ) (hNK : Nm * K = 0)
    (hY : ∃ Y : Matrix κ₂ ρ ℝ, Nm = (Nm * C) * Y) :
    sg ((fromCols K Nmᵀ).submatrix id e).det =
      sg ((fromCols K C).submatrix id e).det * sg (Nm * C).det := by
  obtain ⟨Y, hY⟩ := hY
  -- degenerate case: `Nm C` singular, so `Nm` has a left kernel vector
  by_cases hc : (Nm * C).det = 0
  · obtain ⟨w, hw0, hw⟩ := exists_vecMul_eq_zero_iff.2 hc
    have hwN : w ᵥ* Nm = 0 := by rw [hY, ← vecMul_vecMul, hw, zero_vecMul]
    rw [det_submatrix_eq_zero e _ (Sum.elim 0 w) (fun h => hw0 (funext fun i => by
      simpa using congrFun h (Sum.inr i)))]
    · simp [sg, hc]
    · ext i
      simp [fromCols, mulVec, dotProduct, Fintype.sum_sum_type]
      have := congrFun hwN i
      simpa [vecMul, dotProduct, mul_comm] using this
  -- degenerate case: `K` not injective
  by_cases ha : (Kᵀ * K).det = 0
  · obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 ha
    have hKv : K *ᵥ v = 0 := by
      have h0 : (K *ᵥ v) ⬝ᵥ (K *ᵥ v) = 0 := by
        have : v ⬝ᵥ ((Kᵀ * K) *ᵥ v) = (K *ᵥ v) ⬝ᵥ (K *ᵥ v) := by
          rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        rw [← this, hv, dotProduct_zero]
      exact dotProduct_self_eq_zero.1 h0
    have hz : ∀ X : Matrix ρ κ₂ ℝ, ((fromCols K X).submatrix id e).det = 0 := fun X =>
      det_submatrix_eq_zero e _ (Sum.elim v 0) (fun h => hv0 (funext fun i => by
        simpa using congrFun h (Sum.inl i))) (by
        ext i; simpa [fromCols, mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hKv i)
    simp [hz, sg]
  -- main case
  set R : Matrix (κ₁ ⊕ κ₂) ρ ℝ := fromRows Kᵀ Nm
  have hprod : ∀ X : Matrix ρ κ₂ ℝ, (R.submatrix e id).det * ((fromCols K X).submatrix id e).det =
      (Kᵀ * K).det * (Nm * X).det := by
    intro X
    rw [← det_mul, ← submatrix_mul _ _ _ _ _ Function.bijective_id, det_submatrix_equiv_self,
      fromRows_mul_fromCols, hNK, det_fromBlocks_zero₂₁]
  have hb : 0 < (Nm * Nmᵀ).det := by
    have hpd : (Nm * Nmᴴ).PosDef := by
      refine PosDef.mul_conjTranspose_self _ fun w₁ w₂ hw => ?_
      have h0 : (w₁ - w₂) ᵥ* Nm = 0 := by
        rw [sub_vecMul]; exact sub_eq_zero.2 hw
      have h1 : (w₁ - w₂) ᵥ* (Nm * C) = 0 := by rw [← vecMul_vecMul, h0, zero_vecMul]
      by_contra hne
      exact hc (exists_vecMul_eq_zero_iff.1 ⟨_, sub_ne_zero.2 hne, h1⟩)
    simpa [conjTranspose_eq_transpose_of_trivial] using hpd.det_pos
  have hQ := hprod Nmᵀ
  have hP := hprod C
  have hR : (R.submatrix e id).det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hQ
    exact mul_ne_zero ha hb.ne' hQ.symm
  have e1 := congrArg sg hQ
  have e2 := congrArg sg hP
  rw [sg_mul, sg_mul] at e1 e2
  have sb : sg (Nm * Nmᵀ).det = 1 := by simp [sg, sign_pos hb]
  rw [sb, mul_one] at e1
  have hxa := sg_ne_zero ha
  have hxc := sg_ne_zero hc
  have hxr := sg_ne_zero hR
  revert e1 e2 hxa hxc hxr
  unfold sg
  generalize SignType.sign (R.submatrix e id).det = x
  generalize SignType.sign ((fromCols K Nmᵀ).submatrix id e).det = y
  generalize SignType.sign ((fromCols K C).submatrix id e).det = z
  generalize SignType.sign (Kᵀ * K).det = a
  generalize SignType.sign (Nm * C).det = c
  revert x y z a c
  decide

/-- Multiplying the last `b` columns by `W` multiplies the determinant by `det W`. -/
theorem det_fromCols_mul_reindex {n a b : ℕ} (h : Fin n ≃ Fin a ⊕ Fin b)
    (X : Matrix (Fin n) (Fin a) ℝ) (Y : Matrix (Fin n) (Fin b) ℝ) (W : Matrix (Fin b) (Fin b) ℝ) :
    ((fromCols X (Y * W)).submatrix id h).det = ((fromCols X Y).submatrix id h).det * W.det := by
  have hW : fromCols X (Y * W) = fromCols X Y *
      fromBlocks (1 : Matrix (Fin a) (Fin a) ℝ) 0 0 W := by
    simp only [fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add]
  rw [hW, submatrix_mul _ _ id h h h.bijective, det_mul, det_submatrix_equiv_self,
    det_fromBlocks_zero₂₁, det_one, one_mul]

/-- Negating the last `b` columns multiplies the determinant by `(-1)^b`. -/
theorem det_fromCols_neg_reindex {n a b : ℕ} (h : Fin n ≃ Fin a ⊕ Fin b)
    (X : Matrix (Fin n) (Fin a) ℝ) (Y : Matrix (Fin n) (Fin b) ℝ) :
    ((fromCols X (-Y)).submatrix id h).det = ((fromCols X Y).submatrix id h).det * (-1) ^ b := by
  have := det_fromCols_mul_reindex h X Y (-1)
  rw [Matrix.mul_neg, Matrix.mul_one, det_neg, det_one, mul_one] at this
  rw [this, Fintype.card_fin]

/-- `intOr` as the sign of `det [K | Nmᵀ]`, with `K = (β; α)` and `Nm = [B | -A]`, for a fixed
identification of the columns with the rows. -/
theorem intOr_eq_sg {p q k d : ℕ} (hk : k + d = q + p) (A : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ)
    (B : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ) (α : (Fin k → ℝ) →ₗ[ℝ] Fin p → ℝ)
    (β : (Fin k → ℝ) →ₗ[ℝ] Fin q → ℝ) :
    intOr A B α β = sg ((fromCols (fromRows (LinearMap.toMatrix' β) (LinearMap.toMatrix' α))
      (fromCols (LinearMap.toMatrix' B) (-LinearMap.toMatrix' A))ᵀ).submatrix id
        (finSumFinEquiv.trans ((finCongr hk.symm).trans finSumFinEquiv.symm))).det := by
  unfold intOr
  rw [dite_eq_left hk]
  have key : (fromBlocks (LinearMap.toMatrix' β) (LinearMap.toMatrix' B)ᵀ (LinearMap.toMatrix' α)
      (-(LinearMap.toMatrix' A)ᵀ)).submatrix finSumFinEquiv.symm
        (finSumFinEquiv.symm ∘ Fin.cast hk.symm) =
      ((fromCols (fromRows (LinearMap.toMatrix' β) (LinearMap.toMatrix' α))
        (fromCols (LinearMap.toMatrix' B) (-LinearMap.toMatrix' A))ᵀ).submatrix id
          (finSumFinEquiv.trans ((finCongr hk.symm).trans finSumFinEquiv.symm))).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    simp only [submatrix_apply, id, Function.comp_apply, Equiv.trans_apply,
      Equiv.apply_symm_apply, finCongr_apply, transpose_fromCols]
    rcases finSumFinEquiv.symm i with a | a <;>
      rcases finSumFinEquiv.symm (Fin.cast hk.symm j) with b | b <;> simp
  rw [key, det_submatrix_equiv_self]

/-- **The intersection orientation in chart form.**

Let the sheet `F'` have linear part `A = B U + N V` near a point of its intersection with `G`
(linear part `B`): `U` is the `G`-domain coordinate, `V` the fibre coordinate (`r = d - q`
components) and `N` the fibre frame. Let `α` be a frame of the intersection in `F'`'s domain
(`V α = 0`; its `G`-domain frame is then `β = U α`), and let `S` be a right inverse of `V`. Then

  `intOr A B α (U α) = c · sign₂ N B · sign₂ α S`,

with `c = ±1` depending on the dimensions only. So the orientation is the product of the
transversality sign `sign det [N | B]` of the fibre frame against `G` and the orientation of `α`
relative to the fibre coordinate `V` (`sign det [α | S]` does not depend on the right inverse
`S`). No transversality hypothesis is needed: both sides vanish together. -/
theorem exists_intOr_chart {p q k r d : ℕ} (hk : k + d = q + p) (hd : q + r = d) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ (A : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ)
      (B : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ) (N : (Fin r → ℝ) →ₗ[ℝ] Fin d → ℝ)
      (U : (Fin p → ℝ) →ₗ[ℝ] Fin q → ℝ) (V : (Fin p → ℝ) →ₗ[ℝ] Fin r → ℝ)
      (S : (Fin r → ℝ) →ₗ[ℝ] Fin p → ℝ) (α : (Fin k → ℝ) →ₗ[ℝ] Fin p → ℝ),
      A = B ∘ₗ U + N ∘ₗ V → V ∘ₗ α = 0 → V ∘ₗ S = LinearMap.id →
      intOr A B α (U ∘ₗ α) = c * sign₂ N B * sign₂ α S := by
  have hp : k + r = p := by omega
  have hd' : r + q = d := by omega
  set f : Fin q ⊕ Fin r ≃ Fin d := finSumFinEquiv.trans (finCongr hd)
  set e : Fin q ⊕ Fin p ≃ Fin k ⊕ Fin d :=
    finSumFinEquiv.trans ((finCongr hk.symm).trans finSumFinEquiv.symm)
  set eN : Fin d ≃ Fin r ⊕ Fin q := (finCongr hd'.symm).trans finSumFinEquiv.symm
  set h : Fin p ≃ Fin k ⊕ Fin r := (finCongr hp.symm).trans finSumFinEquiv.symm
  set g : Fin q ⊕ Fin p ≃ Fin k ⊕ (Fin q ⊕ Fin r) :=
    (Equiv.sumCongr (Equiv.refl _) h).trans ((Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)))
  set eP : Fin q ⊕ Fin p ≃ Fin k ⊕ (Fin q ⊕ Fin r) := e.trans (Equiv.sumCongr (Equiv.refl _) f.symm)
  obtain ⟨c₁, hc₁, h₁⟩ := exists_sg_det_reindex f.symm (eN.trans (Equiv.sumComm _ _))
  obtain ⟨c₂, hc₂, h₂⟩ := exists_sg_det_reindex eP g
  refine ⟨c₂ * (-1) ^ r * c₁, ?_, fun A B N U V S α hA hVα hVS => ?_⟩
  · rcases neg_one_pow_eq_or ℤ r with h | h <;> rcases hc₁ with rfl | rfl <;>
      rcases hc₂ with rfl | rfl <;> simp [h]
  set mA := LinearMap.toMatrix' A
  set mB := LinearMap.toMatrix' B
  set mN := LinearMap.toMatrix' N
  set mU := LinearMap.toMatrix' U
  set mV := LinearMap.toMatrix' V
  set mS := LinearMap.toMatrix' S
  set mα := LinearMap.toMatrix' α
  have hA' : mA = mB * mU + mN * mV := by
    simp only [mA, hA, map_add, LinearMap.toMatrix'_comp]; rfl
  have hVα' : mV * mα = 0 := by
    rw [← LinearMap.toMatrix'_comp, hVα, map_zero]
  have hVS' : mV * mS = 1 := by
    rw [← LinearMap.toMatrix'_comp, hVS, LinearMap.toMatrix'_id]
  rw [intOr_eq_sg hk, LinearMap.toMatrix'_comp]
  set K := fromRows (mU * mα) mα
  set Nm := fromCols mB (-mA)
  set C₀ : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin r) ℝ := fromBlocks 1 (-(mU * mS)) 0 (-mS)
  have hNK : Nm * K = 0 := by
    simp only [Nm, K, fromCols_mul_fromRows, hA', Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc,
      hVα', Matrix.mul_zero, add_zero, add_neg_cancel]
  have hNC₀ : Nm * C₀ = fromCols mB mN := by
    simp only [Nm, C₀, fromCols_mul_fromBlocks, hA', Matrix.mul_one, Matrix.mul_zero, add_zero,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.add_mul, Matrix.mul_assoc, hVS']
    congr 1
    abel
  have hNC : Nm * C₀.submatrix id f.symm = (fromCols mB mN).submatrix id f.symm := by
    rw [← hNC₀, submatrix_mul Nm C₀ id id f.symm Function.bijective_id, submatrix_id_id]
  have hY : ∃ Y : Matrix (Fin d) (Fin q ⊕ Fin p) ℝ, Nm = (Nm * C₀.submatrix id f.symm) * Y := by
    refine ⟨(fromBlocks 1 (-mU) 0 (-mV)).submatrix f.symm id, ?_⟩
    rw [hNC, submatrix_mul_equiv, submatrix_id_id, fromCols_mul_fromBlocks]
    simp only [Nm, hA', Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg, neg_add]
  rw [sg_det_fromCols_eq e K Nm _ hNK hY, hNC, h₁]
  -- the transversality factor
  have hs₂ : sign₂ N B = sg ((fromCols mB mN).submatrix id (eN.trans (Equiv.sumComm _ _))).det := by
    unfold sign₂
    rw [dite_eq_left hd']
    congr 3
    ext i j
    simp only [submatrix_apply, id, Function.comp_apply, Equiv.trans_apply, eN, finCongr_apply]
    rcases finSumFinEquiv.symm (Fin.cast hd'.symm j) with b | b <;> simp [mN, mB]
  -- the frame factor
  have hfr : (fromCols K (C₀.submatrix id f.symm)).submatrix id e =
      (fromCols K C₀).submatrix id eP := by
    ext i j
    simp only [submatrix_apply, id, eP, Equiv.trans_apply]
    rcases e j with b | b <;> simp
  have hblk : (fromCols K C₀).submatrix id g =
      fromBlocks 1 ((fromCols (mU * mα) (-(mU * mS))).submatrix id h) 0
        ((fromCols mα (-mS)).submatrix id h) := by
    ext (i | i) (j | j)
    · simp [g, C₀]
    · obtain ⟨x, rfl⟩ := h.symm.surjective j
      rcases x with a | a <;> simp [g, K, C₀]
    · simp [g, C₀]
    · obtain ⟨x, rfl⟩ := h.symm.surjective j
      rcases x with a | a <;> simp [g, K, C₀]
  have hdet := det_fromCols_neg_reindex h mα mS
  have hsα : sign₂ α S = sg ((fromCols mα mS).submatrix id h).det := by
    unfold sign₂
    rw [dite_eq_left hp]
    rfl
  rw [hfr, h₂, hblk, det_fromBlocks_zero₂₁, det_one, one_mul, hdet, sg_mul, ← hs₂, ← hsα]
  have : sg ((-1 : ℝ) ^ r) = (-1) ^ r := by
    simp [sg, sign_pow]
  rw [this]
  ring

/-- The orientation of a frame is multiplied by `sign det T` under a linear automorphism `T`. -/
theorem sign₂_comp {k r p : ℕ} (T : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) (α : (Fin k → ℝ) →ₗ[ℝ] Fin p → ℝ)
    (S : (Fin r → ℝ) →ₗ[ℝ] Fin p → ℝ) :
    sign₂ (T ∘ₗ α) (T ∘ₗ S) = sg (LinearMap.det T) * sign₂ α S := by
  unfold sign₂
  by_cases hp : k + r = p
  · have hm : ∀ {X : Type} (M : Matrix (Fin p) X ℝ) (e : Fin p → X),
        (LinearMap.toMatrix' T * M).submatrix id e = LinearMap.toMatrix' T * M.submatrix id e :=
      fun M e => by ext i j; simp [Matrix.mul_apply]
    rw [dite_eq_left hp, dite_eq_left hp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,
      ← mul_fromCols, hm, det_mul, LinearMap.det_toMatrix']
    exact sg_mul _ _
  · simp [dite_eq_right hp]

/-- Reparametrising the complement `S` by `W` multiplies the orientation by `sign det W`. -/
theorem sign₂_comp_right {k r p : ℕ} (α : (Fin k → ℝ) →ₗ[ℝ] Fin p → ℝ)
    (S : (Fin r → ℝ) →ₗ[ℝ] Fin p → ℝ) (W : (Fin r → ℝ) →ₗ[ℝ] Fin r → ℝ) :
    sign₂ α (S ∘ₗ W) = sg (LinearMap.det W) * sign₂ α S := by
  unfold sign₂
  by_cases hp : k + r = p
  · rw [dite_eq_left hp, dite_eq_left hp, LinearMap.toMatrix'_comp,
      show (⇑finSumFinEquiv.symm ∘ Fin.cast hp.symm : Fin p → Fin k ⊕ Fin r) =
        ⇑((finCongr hp.symm).trans finSumFinEquiv.symm) from rfl,
      det_fromCols_mul_reindex,
      LinearMap.det_toMatrix', mul_comm]
    exact sg_mul _ _
  · simp [dite_eq_right hp]

/-- **Clause-4 form.** In chart form `A = B U + N V` with `B` injective, every frame
`A α = B β` with `V α = 0` has `β = U α`, and its orientation is `c · sign₂ N B · sign₂ α S`. -/
theorem exists_intOr_chart' {p q k r d : ℕ} (hk : k + d = q + p) (hd : q + r = d) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ (A : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ)
      (B : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ) (N : (Fin r → ℝ) →ₗ[ℝ] Fin d → ℝ)
      (U : (Fin p → ℝ) →ₗ[ℝ] Fin q → ℝ) (V : (Fin p → ℝ) →ₗ[ℝ] Fin r → ℝ)
      (S : (Fin r → ℝ) →ₗ[ℝ] Fin p → ℝ) (α : (Fin k → ℝ) →ₗ[ℝ] Fin p → ℝ)
      (β : (Fin k → ℝ) →ₗ[ℝ] Fin q → ℝ),
      A = B ∘ₗ U + N ∘ₗ V → V ∘ₗ α = 0 → V ∘ₗ S = LinearMap.id → Function.Injective B →
      A ∘ₗ α = B ∘ₗ β → intOr A B α β = c * sign₂ N B * sign₂ α S := by
  obtain ⟨c, hc, h⟩ := exists_intOr_chart hk hd
  refine ⟨c, hc, fun A B N U V S α β hA hVα hVS hB hαβ => ?_⟩
  have hβ : β = U ∘ₗ α := by
    refine LinearMap.ext fun w => hB ?_
    have h1 := LinearMap.congr_fun hαβ w
    have h2 := LinearMap.congr_fun hVα w
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2
    rw [← h1, hA]
    simp [h2]
  rw [hβ]
  exact h A B N U V S α hA hVα hVS

/-- **Box coordinates.** As `exists_intOr_chart'`, with the chart form and the frames given in
coordinates `T` on `F'`'s domain (e.g. the linear part of the box chart `Ψ`, composed with a fixed
identification of the box with `ℝ^p`): `A T = B U + N V`, `α = T α'`, `V α' = 0`, and `S` any
complement with `V S = W` invertible. The orientation picks up `sign det T` and `sign det W`. -/
theorem exists_intOr_chart_coord {p q k r d : ℕ} (hk : k + d = q + p) (hd : q + r = d) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ (A : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ)
      (B : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ) (N : (Fin r → ℝ) →ₗ[ℝ] Fin d → ℝ)
      (T : (Fin p → ℝ) ≃ₗ[ℝ] Fin p → ℝ)
      (U : (Fin p → ℝ) →ₗ[ℝ] Fin q → ℝ) (V : (Fin p → ℝ) →ₗ[ℝ] Fin r → ℝ)
      (S : (Fin r → ℝ) →ₗ[ℝ] Fin p → ℝ) (W : (Fin r → ℝ) ≃ₗ[ℝ] Fin r → ℝ)
      (α' : (Fin k → ℝ) →ₗ[ℝ] Fin p → ℝ) (β : (Fin k → ℝ) →ₗ[ℝ] Fin q → ℝ),
      A ∘ₗ (T : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) = B ∘ₗ U + N ∘ₗ V → V ∘ₗ α' = 0 →
      V ∘ₗ S = (W : (Fin r → ℝ) →ₗ[ℝ] Fin r → ℝ) → Function.Injective B →
      A ∘ₗ ((T : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) ∘ₗ α') = B ∘ₗ β →
      intOr A B ((T : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) ∘ₗ α') β =
        c * sign₂ N B * sg (LinearMap.det (T : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ)) *
          sg (LinearMap.det (W : (Fin r → ℝ) →ₗ[ℝ] Fin r → ℝ)) * sign₂ α' S := by
  obtain ⟨c, hc, h⟩ := exists_intOr_chart' hk hd
  refine ⟨c, hc, fun A B N T U V S₀ W α' β hA hVα hVS₀ hB hαβ => ?_⟩
  set S := S₀ ∘ₗ W.symm.toLinearMap
  have hVS : V ∘ₗ S = LinearMap.id := LinearMap.ext fun x => by
    simpa [S] using LinearMap.congr_fun hVS₀ (W.symm x)
  have hSW : sign₂ α' S₀ = sg (LinearMap.det W.toLinearMap) * sign₂ α' S := by
    have e : S₀ = S ∘ₗ W.toLinearMap := LinearMap.ext fun x => by simp [S]
    rw [e, sign₂_comp_right]
  have hWW : sg (LinearMap.det W.toLinearMap) * sg (LinearMap.det W.toLinearMap) = 1 := by
    rw [← sg_mul, sg, sign_pos (mul_self_pos.2 W.isUnit_det'.ne_zero)]
    rfl
  rw [hSW]
  set Tl : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ := T.toLinearMap
  set Ti : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ := T.symm.toLinearMap
  have hA' : A = B ∘ₗ (U ∘ₗ Ti) + N ∘ₗ (V ∘ₗ Ti) := LinearMap.ext fun x => by
    have := LinearMap.congr_fun hA (T.symm x)
    simpa [Tl, Ti] using this
  have hVα' : (V ∘ₗ Ti) ∘ₗ (Tl ∘ₗ α') = 0 := LinearMap.ext fun x => by
    simpa [Tl, Ti] using LinearMap.congr_fun hVα x
  have hVS' : (V ∘ₗ Ti) ∘ₗ (Tl ∘ₗ S) = LinearMap.id := LinearMap.ext fun x => by
    simpa [Tl, Ti] using LinearMap.congr_fun hVS x
  rw [h A B N (U ∘ₗ Ti) (V ∘ₗ Ti) (Tl ∘ₗ S) (Tl ∘ₗ α') β hA' hVα' hVS' hB hαβ, sign₂_comp]
  linear_combination (-(c * sign₂ N B * sg (LinearMap.det Tl) * sign₂ α' S)) * hWW

/-- **Equality of the orientations at the two ends** (clause 4 of `SurgeryCone`). At `X` and
`Y` the sheets are in chart form in coordinates `T_X`, `T_Y`; if the fibre frames have the same
transversality sign against `G` (e.g. `det [N | L_G] > 0` at both ends, the chain condition of the
`M`-frames) and the frames of `δ` have the same orientation relative to the fibre coordinate
(the U-turn computation), then the intersection orientations agree. -/
theorem intOr_eq_of_chart_coord {p q k r d : ℕ} (hk : k + d = q + p) (hd : q + r = d)
    (AX AY : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ) (BX BY : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ)
    (NX NY : (Fin r → ℝ) →ₗ[ℝ] Fin d → ℝ) (TX TY : (Fin p → ℝ) ≃ₗ[ℝ] Fin p → ℝ)
    (UX UY : (Fin p → ℝ) →ₗ[ℝ] Fin q → ℝ) (VX VY : (Fin p → ℝ) →ₗ[ℝ] Fin r → ℝ)
    (SX SY : (Fin r → ℝ) →ₗ[ℝ] Fin p → ℝ) (WX WY : (Fin r → ℝ) ≃ₗ[ℝ] Fin r → ℝ) (αX αY : (Fin k → ℝ) →ₗ[ℝ] Fin p → ℝ)
    (βX βY : (Fin k → ℝ) →ₗ[ℝ] Fin q → ℝ)
    (hAX : AX ∘ₗ (TX : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) = BX ∘ₗ UX + NX ∘ₗ VX)
    (hAY : AY ∘ₗ (TY : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) = BY ∘ₗ UY + NY ∘ₗ VY)
    (hVαX : VX ∘ₗ αX = 0) (hVαY : VY ∘ₗ αY = 0)
    (hVSX : VX ∘ₗ SX = (WX : (Fin r → ℝ) →ₗ[ℝ] Fin r → ℝ))
    (hVSY : VY ∘ₗ SY = (WY : (Fin r → ℝ) →ₗ[ℝ] Fin r → ℝ))
    (hBX : Function.Injective BX) (hBY : Function.Injective BY)
    (hαβX : AX ∘ₗ ((TX : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) ∘ₗ αX) = BX ∘ₗ βX)
    (hαβY : AY ∘ₗ ((TY : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) ∘ₗ αY) = BY ∘ₗ βY)
    (hN : sign₂ NX BX = sign₂ NY BY)
    (hα : sg (LinearMap.det (TX : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ)) *
        sg (LinearMap.det (WX : (Fin r → ℝ) →ₗ[ℝ] Fin r → ℝ)) * sign₂ αX SX =
      sg (LinearMap.det (TY : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ)) *
        sg (LinearMap.det (WY : (Fin r → ℝ) →ₗ[ℝ] Fin r → ℝ)) * sign₂ αY SY) :
    intOr AX BX ((TX : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) ∘ₗ αX) βX =
      intOr AY BY ((TY : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) ∘ₗ αY) βY := by
  obtain ⟨c, -, h⟩ := exists_intOr_chart_coord hk hd
  rw [h AX BX NX TX UX VX SX WX αX βX hAX hVαX hVSX hBX hαβX,
    h AY BY NY TY UY VY SY WY αY βY hAY hVαY hVSY hBY hαβY, hN]
  linear_combination (c * sign₂ NY BY) * hα

/-- The orientation sign of a pair of coordinate maps `(P, V) : ℝ^p → ℝ^k × ℝ^r`:
`sign det [P; V]`, with the rows identified with `Fin p` as in `sign₂` (`0` unless
`k + r = p`). -/
def coordSign {p k r : ℕ} (P : (Fin p → ℝ) →ₗ[ℝ] Fin k → ℝ) (V : (Fin p → ℝ) →ₗ[ℝ] Fin r → ℝ) :
    ℤ :=
  if h : k + r = p then
    sg ((fromRows (LinearMap.toMatrix' P) (LinearMap.toMatrix' V)).submatrix
      (finSumFinEquiv.symm ∘ Fin.cast h.symm) id).det
  else 0

/-- **Orientation of a frame in coordinates.** If `(P, V)` are coordinates on `ℝ^p`, `α` is a
frame of `ker V` and `S` a complement with `P S = 0`, then
`coordSign P V · sign det [α | S] = sign det (P α) · sign det (V S)`. -/
theorem coordSign_mul_sign₂ {p k r : ℕ} (P : (Fin p → ℝ) →ₗ[ℝ] Fin k → ℝ)
    (V : (Fin p → ℝ) →ₗ[ℝ] Fin r → ℝ) (α : (Fin k → ℝ) →ₗ[ℝ] Fin p → ℝ)
    (S : (Fin r → ℝ) →ₗ[ℝ] Fin p → ℝ) (hp : k + r = p) (hVα : V ∘ₗ α = 0) (hPS : P ∘ₗ S = 0) :
    coordSign P V * sign₂ α S = sg (LinearMap.det (P ∘ₗ α)) * sg (LinearMap.det (V ∘ₗ S)) := by
  unfold coordSign sign₂
  · rw [dite_eq_left hp, dite_eq_left hp, ← sg_mul, ← sg_mul, ← det_mul]
    set h : Fin p ≃ Fin k ⊕ Fin r := (finCongr hp.symm).trans finSumFinEquiv.symm
    rw [show (⇑finSumFinEquiv.symm ∘ Fin.cast hp.symm : Fin p → Fin k ⊕ Fin r) = ⇑h from rfl,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, det_submatrix_equiv_self, fromRows_mul_fromCols, ← LinearMap.toMatrix'_comp,
      ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, hVα, hPS,
      map_zero, map_zero, det_fromBlocks_zero₂₁, LinearMap.det_toMatrix', LinearMap.det_toMatrix']

/-- Coordinates `(P, V)` have a complement of `ker V` inside `ker P`: some `S` with `V S = id`
and `P S = 0`. -/
theorem exists_compl_of_coordSign {p k r : ℕ} (hp : k + r = p) (P : (Fin p → ℝ) →ₗ[ℝ] Fin k → ℝ)
    (V : (Fin p → ℝ) →ₗ[ℝ] Fin r → ℝ) (hc : coordSign P V ≠ 0) :
    ∃ S : (Fin r → ℝ) →ₗ[ℝ] Fin p → ℝ, V ∘ₗ S = LinearMap.id ∧ P ∘ₗ S = 0 := by
  unfold coordSign at hc
  rw [dite_eq_left hp] at hc
  set h : Fin p ≃ Fin k ⊕ Fin r := (finCongr hp.symm).trans finSumFinEquiv.symm
  set R := fromRows (LinearMap.toMatrix' P) (LinearMap.toMatrix' V)
  set M := R.submatrix h id
  have hM : M.det ≠ 0 := by
    intro h0
    apply hc
    change sg M.det = 0
    simp [sg, h0]
  have hMinv : M * M⁻¹ = 1 := mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM)
  have key : ∀ x y : Fin k ⊕ Fin r,
      ∑ l, R x l * M⁻¹ l (h.symm y) = if x = y then 1 else 0 := by
    intro x y
    have := congrFun (congrFun hMinv (h.symm x)) (h.symm y)
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [h.symm.injective.eq_iff] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [M]
  refine ⟨Matrix.toLin' (M⁻¹.submatrix id (h.symm ∘ Sum.inr)), ?_, ?_⟩
  · apply LinearMap.toMatrix'.injective
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id]
    ext b b'
    have := key (Sum.inr b) (Sum.inr b')
    simp only [R, fromRows_apply_inr, Sum.inr.injEq] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact this
  · apply LinearMap.toMatrix'.injective
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', map_zero]
    ext a b'
    have := key (Sum.inl a) (Sum.inr b')
    simp only [R, fromRows_apply_inl, reduceCtorEq, ite_false] at this
    rw [Matrix.mul_apply]
    exact this

/-- **Final form: equality of the orientations at the two ends** (clause 4 of
`SurgeryCone`). At `X` and `Y` the sheets are in chart form in coordinates `T_X`, `T_Y` on `F'`'s
domain: `A T = B U + N V`, with `B` injective. The frames of `δ` are `α = T α'` with `V α' = 0`,
and `A α = B β`. Let `P : ℝ^p → ℝ^k` complete `V` to coordinates (`coordSign P V ≠ 0`; in box
coordinates, the projection to the `M`-coordinates). Suppose that
* the fibre frames have the same transversality sign against `G` (`sign₂ N_X B_X = sign₂ N_Y B_Y`;
  e.g. `det [N | L_G] > 0` at both ends, the chain condition of the `M`-frames); and
* `sign det T · coordSign P V · sign det (P α')` agrees at `X` and `Y`. This is the U-turn: the
  fibre coordinate flips its `t`-slope, so `coordSign` flips, and so does the orientation of the
  `M`-parametrisation `P α'` of `δ`.

Then the intersection orientations agree. -/
theorem intOr_eq_of_chart_proj {p q k r d : ℕ} (hk : k + d = q + p) (hd : q + r = d)
    (AX AY : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ) (BX BY : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ)
    (NX NY : (Fin r → ℝ) →ₗ[ℝ] Fin d → ℝ) (TX TY : (Fin p → ℝ) ≃ₗ[ℝ] Fin p → ℝ)
    (UX UY : (Fin p → ℝ) →ₗ[ℝ] Fin q → ℝ) (VX VY : (Fin p → ℝ) →ₗ[ℝ] Fin r → ℝ)
    (PX PY : (Fin p → ℝ) →ₗ[ℝ] Fin k → ℝ) (αX αY : (Fin k → ℝ) →ₗ[ℝ] Fin p → ℝ)
    (βX βY : (Fin k → ℝ) →ₗ[ℝ] Fin q → ℝ)
    (hAX : AX ∘ₗ (TX : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) = BX ∘ₗ UX + NX ∘ₗ VX)
    (hAY : AY ∘ₗ (TY : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) = BY ∘ₗ UY + NY ∘ₗ VY)
    (hVαX : VX ∘ₗ αX = 0) (hVαY : VY ∘ₗ αY = 0)
    (hBX : Function.Injective BX) (hBY : Function.Injective BY)
    (hαβX : AX ∘ₗ ((TX : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) ∘ₗ αX) = BX ∘ₗ βX)
    (hαβY : AY ∘ₗ ((TY : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) ∘ₗ αY) = BY ∘ₗ βY)
    (hPX : coordSign PX VX ≠ 0) (hPY : coordSign PY VY ≠ 0)
    (hN : sign₂ NX BX = sign₂ NY BY)
    (hα : sg (LinearMap.det (TX : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ)) * coordSign PX VX *
        sg (LinearMap.det (PX ∘ₗ αX)) =
      sg (LinearMap.det (TY : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ)) * coordSign PY VY *
        sg (LinearMap.det (PY ∘ₗ αY))) :
    intOr AX BX ((TX : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) ∘ₗ αX) βX =
      intOr AY BY ((TY : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) ∘ₗ αY) βY := by
  have hp : k + r = p := by omega
  obtain ⟨c, -, h⟩ := exists_intOr_chart_coord hk hd
  -- the orientation of `α` against a complement inside `ker P`
  have side : ∀ (P : (Fin p → ℝ) →ₗ[ℝ] Fin k → ℝ) (V : (Fin p → ℝ) →ₗ[ℝ] Fin r → ℝ)
      (α : (Fin k → ℝ) →ₗ[ℝ] Fin p → ℝ), V ∘ₗ α = 0 → coordSign P V ≠ 0 →
      ∃ S : (Fin r → ℝ) →ₗ[ℝ] Fin p → ℝ, V ∘ₗ S = LinearMap.id ∧
        sign₂ α S = coordSign P V * sg (LinearMap.det (P ∘ₗ α)) := by
    intro P V α hVα hc
    obtain ⟨S, hVS, hPS⟩ := exists_compl_of_coordSign hp P V hc
    refine ⟨S, hVS, ?_⟩
    have e := coordSign_mul_sign₂ P V α S hp hVα hPS
    rw [hVS, LinearMap.det_id] at e
    have hc2 : coordSign P V * coordSign P V = 1 := by
      unfold coordSign at hc ⊢
      rw [dite_eq_left hp] at hc ⊢
      exact sg_mul_self hc
    have : sg (1 : ℝ) = 1 := by simp [sg]
    rw [this, mul_one] at e
    linear_combination coordSign P V * e - sign₂ α S * hc2
  obtain ⟨SX, hVSX, hSX⟩ := side PX VX αX hVαX hPX
  obtain ⟨SY, hVSY, hSY⟩ := side PY VY αY hVαY hPY
  have hrefl : ((LinearEquiv.refl ℝ (Fin r → ℝ)) : (Fin r → ℝ) →ₗ[ℝ] Fin r → ℝ) =
      LinearMap.id := rfl
  have h1 : sg (LinearMap.det ((LinearEquiv.refl ℝ (Fin r → ℝ)) :
      (Fin r → ℝ) →ₗ[ℝ] Fin r → ℝ)) = 1 := by simp [sg]
  rw [h AX BX NX TX UX VX SX (LinearEquiv.refl ℝ _) αX βX hAX hVαX (hVSX.trans hrefl.symm) hBX hαβX,
    h AY BY NY TY UY VY SY (LinearEquiv.refl ℝ _) αY βY hAY hVαY (hVSY.trans hrefl.symm) hBY hαβY,
    h1, hN, hSX, hSY]
  linear_combination (c * sign₂ NY BY) * hα

end S7

end TopComb

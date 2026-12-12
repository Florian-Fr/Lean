module

public import TopComb.MassPartition.MomentCurve.Chart

/-!
# The linear part of the chart roots

Near the zero of the reference map given by a set `S` of intervals (arXiv:1509.02959,
Section 4), the inverse chart computes the roots in `I_l` from the Walsh coordinates `w_l` as
partial sums of gap lengths: `chartRoots w s = quarterRoots + rootLin (s⁻¹ • w)`
(`chartRoots_eq`), where `rootLin` is block diagonal with the `3 × 3` blocks
`|I_l| / 4 · (∑_{k ≤ i} χ_j(π_l k))_{i,j}` for the sign patterns `π_l = refPat l` of the
reference.

Across the reference root `(l, k)` the pattern changes in the coordinate of the polynomial
owning that root (`refPat_succ`), so `π_l` is a Gray code: `Q, P, Q` for `l ∈ S` and `P, Q, P`
for `l ∉ S` (`refPat_eq_grayPat`). The block determinant is then `-4` or `4` whatever the first
pattern (`det_blockMat_refPat`), and `sign det rootLin = (-1)^{|S|}`
(`sign_det_rootLin`).
-/

@[expose] public section

noncomputable section

open Finset Polynomial TopComb.Dihedral TopComb.Products

namespace TopComb.MassPartition

variable {m : ℕ}

/-! ### Gray codes -/

/-- The Walsh character `χ_j(β) = (-1)^{∑_{t ∈ T_j} β_t}`. -/
def walshChar (j : Fin 3) (β : Fin 2 → ZMod 2) : ℝ := walshSign (∑ t ∈ walshSet j, β t)

/-- The matrix of the partial sums `∑_{k ≤ i} χ_j(π k)`. -/
def blockMat (π : Fin 4 → Fin 2 → ZMod 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ∑ k : Fin 4, if (k : ℕ) ≤ i then walshChar j (π k) else 0

/-- The Gray code `β, β + e_x, β + e_x + e_y, β + e_y`. -/
def grayPat (β : Fin 2 → ZMod 2) (x y : Fin 2) : Fin 4 → Fin 2 → ZMod 2 :=
  ![β, β + Pi.single x 1, β + Pi.single x 1 + Pi.single y 1, β + Pi.single y 1]

/-- `walshSign` with integer values. -/
def walshSignZ (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

/-- `blockMat` with integer entries. -/
def blockMatZ (π : Fin 4 → Fin 2 → ZMod 2) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => ∑ k : Fin 4, if (k : ℕ) ≤ i then walshSignZ (∑ t ∈ walshSet j, π k t) else 0

theorem blockMat_eq_map (π : Fin 4 → Fin 2 → ZMod 2) :
    blockMat π = (blockMatZ π).map (Int.castRingHom ℝ) := by
  ext i j
  simp only [blockMat, blockMatZ, Matrix.map_apply, map_sum, walshChar]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [walshSign, walshSignZ]

theorem det_blockMatZ_grayPat (u v : ZMod 2) :
    (blockMatZ (grayPat ![u, v] 1 0)).det = -4 ∧ (blockMatZ (grayPat ![u, v] 0 1)).det = 4 := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  revert u v
  decide

theorem det_blockMat_grayPat (β : Fin 2 → ZMod 2) :
    (blockMat (grayPat β 1 0)).det = -4 ∧ (blockMat (grayPat β 0 1)).det = 4 := by
  have hβ : β = ![β 0, β 1] := by funext t; fin_cases t <;> rfl
  obtain ⟨h1, h2⟩ := det_blockMatZ_grayPat (β 0) (β 1)
  rw [hβ, blockMat_eq_map, blockMat_eq_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, ← RingHom.map_det, h1, h2]
  simp

/-! ### The reference patterns -/

/-- The reference polynomial keeps its sign across a window that is not its own. -/
theorem Intervals.ref_noflip {a b : Fin m → ℝ} (hI : Intervals a b) {S : Finset (Fin m)}
    {p : Fin m × Fin 3} (hp : p ∉ own S) :
    0 < (rootsPoly (quarterRoots a b) (own S)).eval (testPt a b p.1 p.2) *
      (rootsPoly (quarterRoots a b) (own S)).eval (testPt a b p.1 (p.2 + 1)) := by
  have hk : (p.2 : ℕ) + 1 ≤ 3 := by have := p.2.isLt; omega
  refine eval_mul_pos_of_forall_ne (testPt_le (hI.lt p.1) (by omega)) fun z hz h0 => ?_
  rw [eval_rootsPoly] at h0
  obtain ⟨p', hp', h0⟩ := prod_eq_zero_iff.mp h0
  have hz' : z ∈ window a b p' := sub_eq_zero.mp h0 ▸ hI.quarterRoots_mem p'
  have h1 : testPt a b p.1 p.2 ≠ z := fun h => hI.testPt_not_mem_window p' p.1 (by omega)
    (h ▸ hz')
  have h2 : testPt a b p.1 (p.2 + 1) ≠ z := fun h => hI.testPt_not_mem_window p' p.1 hk
    (h ▸ hz')
  have hzp : z ∈ window a b p := ⟨lt_of_le_of_ne hz.1 h1, lt_of_le_of_ne hz.2 h2.symm⟩
  exact hp (hI.window_disjoint hzp hz' ▸ hp')

theorem sgnBit_of_mul_neg {x y : ℝ} (h : x * y < 0) :
    (if 0 < y then (0 : ZMod 2) else 1) = (if 0 < x then 0 else 1) + 1 := by
  rcases lt_or_ge 0 x with hx | hx
  · have : ¬ 0 < y := fun hy => absurd (mul_pos hx hy) (not_lt.mpr h.le)
    simp only [hx, this, ite_true, ite_false, zero_add]
  · have : 0 < y := by
      by_contra hy
      push Not at hy
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hx hy]
    simp only [not_lt.mpr hx, this, ite_true, ite_false]
    decide

theorem sgnBit_of_mul_pos {x y : ℝ} (h : 0 < x * y) :
    (if 0 < y then (0 : ZMod 2) else 1) = (if 0 < x then 0 else 1) := by
  rcases lt_or_ge 0 x with hx | hx
  · simp only [hx, (pos_iff_pos_of_mul_pos h).mp hx, ite_true]
  · have : ¬ 0 < y := fun hy => absurd ((pos_iff_pos_of_mul_pos h).mpr hy) (not_lt.mpr hx)
    simp only [not_lt.mpr hx, this, ite_false]

/-- **Steps of the reference pattern.** Across the root `(l, k)` the sign of its owner changes. -/
theorem refPat_succ {a b : Fin m → ℝ} (hI : Intervals a b) (S : Finset (Fin m)) {σ₀ σ₁ : ℝ}
    (h₀ : σ₀ ≠ 0) (h₁ : σ₁ ≠ 0) (l : Fin m) (k : Fin 3) :
    refPat a b S σ₀ σ₁ l k.succ = refPat a b S σ₀ σ₁ l k.castSucc +
      Pi.single (if (l, k) ∈ own S then 0 else 1) 1 := by
  have key : ∀ (σ : ℝ), σ ≠ 0 → ∀ (R : ℝ[X]) (u v : ℝ),
      (R.eval u * R.eval v < 0 → (C σ * R).eval u * (C σ * R).eval v < 0) ∧
      (0 < R.eval u * R.eval v → 0 < (C σ * R).eval u * (C σ * R).eval v) := fun σ hσ R u v => by
    simp only [eval_mul, eval_C]
    have hs : 0 < σ * σ := mul_self_pos.mpr hσ
    have e : σ * R.eval u * (σ * R.eval v) = (σ * σ) * (R.eval u * R.eval v) := by ring
    rw [e]
    exact ⟨fun h => mul_neg_of_pos_of_neg hs h, fun h => mul_pos hs h⟩
  have hc : (own Sᶜ) = (own S)ᶜ := own_compl S
  have hv : ((k.succ : Fin 4) : ℕ) = (k : ℕ) + 1 := Fin.val_succ k
  have hv' : ((k.castSucc : Fin 4) : ℕ) = k := Fin.val_castSucc k
  funext t
  simp only [refPat, signPattern, Pi.add_apply, hv, hv']
  by_cases hp : (l, k) ∈ own S
  · have hP := (key σ₀ h₀ _ _ _).1 (hI.ref_flip (p := (l, k)) hp)
    have hQ := (key σ₁ h₁ _ _ _).2 (hI.ref_noflip (S := Sᶜ) (p := (l, k))
      (by rw [hc]; exact Finset.notMem_compl.mpr hp))
    fin_cases t
    · simp only [hp, ite_true, Fin.zero_eta, Matrix.cons_val_zero, Pi.single_eq_same]
      exact sgnBit_of_mul_neg hP
    · simp only [hp, ite_true, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Pi.single_eq_of_ne (by decide), add_zero]
      exact sgnBit_of_mul_pos hQ
  · have hQ := (key σ₁ h₁ _ _ _).1 (hI.ref_flip (S := Sᶜ) (p := (l, k))
      (by rw [hc]; exact Finset.mem_compl.mpr hp))
    have hP := (key σ₀ h₀ _ _ _).2 (hI.ref_noflip (p := (l, k)) hp)
    fin_cases t
    · simp only [hp, ite_false, Fin.zero_eta, Matrix.cons_val_zero]
      rw [Pi.single_eq_of_ne (by decide), add_zero]
      exact sgnBit_of_mul_pos hP
    · simp only [hp, ite_false, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        Pi.single_eq_same]
      exact sgnBit_of_mul_neg hQ

/-- **The reference pattern is a Gray code**: `Q, P, Q` for `l ∈ S`, `P, Q, P` for `l ∉ S`. -/
theorem refPat_eq_grayPat {a b : Fin m → ℝ} (hI : Intervals a b) (S : Finset (Fin m))
    {σ₀ σ₁ : ℝ} (h₀ : σ₀ ≠ 0) (h₁ : σ₁ ≠ 0) (l : Fin m) :
    refPat a b S σ₀ σ₁ l = grayPat (refPat a b S σ₀ σ₁ l 0) (if l ∈ S then 1 else 0)
      (if l ∈ S then 0 else 1) := by
  have s0 := refPat_succ hI S h₀ h₁ l 0
  have s1 := refPat_succ hI S h₀ h₁ l 1
  have s2 := refPat_succ hI S h₀ h₁ l 2
  have m0 : (l, (0 : Fin 3)) ∈ own S ↔ l ∉ S := by simp [mem_own]
  have m1 : (l, (1 : Fin 3)) ∈ own S ↔ l ∈ S := by simp [mem_own]
  have m2 : (l, (2 : Fin 3)) ∈ own S ↔ l ∉ S := by simp [mem_own]
  have e1 : (Fin.succ (0 : Fin 3)) = 1 := rfl
  have e2 : (Fin.succ (1 : Fin 3)) = 2 := rfl
  have e3 : (Fin.succ (2 : Fin 3)) = 3 := rfl
  have c1 : (Fin.castSucc (1 : Fin 3)) = 1 := rfl
  have c2 : (Fin.castSucc (2 : Fin 3)) = 2 := rfl
  rw [e1, Fin.castSucc_zero] at s0
  rw [e2, c1] at s1
  rw [e3, c2] at s2
  funext k
  fin_cases k
  · rfl
  · simp only [grayPat, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, s0]
    by_cases hl : l ∈ S <;> simp [hl, m0]
  · simp only [grayPat, Fin.reduceFinMk, Matrix.cons_val, s1, s0]
    by_cases hl : l ∈ S <;> simp [hl, m0, m1]
  · simp only [grayPat, Fin.reduceFinMk, Matrix.cons_val, s2, s1, s0]
    have h11 : ∀ x : Fin 2, (Pi.single x (1 : ZMod 2) : Fin 2 → ZMod 2) + Pi.single x 1 = 0 :=
      fun x => by funext t; simp only [Pi.add_apply, Pi.zero_apply]; by_cases h : t = x <;>
        simp [h]; decide
    by_cases hl : l ∈ S
    · simp only [hl, m0, m1, m2, not_true_eq_false, ite_false, ite_true, add_assoc]
      rw [add_left_comm (Pi.single 1 1), h11, add_zero]
    · simp only [hl, m0, m1, m2, not_false_eq_true, ite_false, ite_true, add_assoc]
      rw [add_left_comm (Pi.single 0 1), h11, add_zero]

theorem det_blockMat_refPat {a b : Fin m → ℝ} (hI : Intervals a b) (S : Finset (Fin m))
    {σ₀ σ₁ : ℝ} (h₀ : σ₀ ≠ 0) (h₁ : σ₁ ≠ 0) (l : Fin m) :
    (blockMat (refPat a b S σ₀ σ₁ l)).det = if l ∈ S then -4 else 4 := by
  rw [refPat_eq_grayPat hI S h₀ h₁ l]
  by_cases hl : l ∈ S
  · simp only [hl, ite_true]; exact (det_blockMat_grayPat _).1
  · simp only [hl, ite_false]; exact (det_blockMat_grayPat _).2

/-! ### The linear part -/

/-- The block `|I_l| / 4 · blockMat (refPat l)`. -/
def blockLin (a b : Fin m → ℝ) (S : Finset (Fin m)) (σ₀ σ₁ : ℝ) (l : Fin m) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ((b l - a l) / 4) •
    LinearMap.toContinuousLinearMap (Matrix.toLin' (blockMat (refPat a b S σ₀ σ₁ l)))

/-- The linear part of `chartRoots`: the blocks `blockLin l`. -/
def rootLin (a b : Fin m → ℝ) (S : Finset (Fin m)) (σ₀ σ₁ : ℝ) :
    (Fin m → Fin 3 → ℝ) →L[ℝ] (Fin m → Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun l => (blockLin a b S σ₀ σ₁ l).comp (ContinuousLinearMap.proj l)

theorem chartRoots_eq (a b : Fin m → ℝ) (S : Finset (Fin m)) (σ₀ σ₁ : ℝ)
    (w : Fin m → Fin 3 → ℝ) (s : ℝ) :
    chartRoots a b S σ₀ σ₁ w s = quarterRoots a b + rootLin a b S σ₀ σ₁ (s⁻¹ • w) := by
  funext l i
  simp only [chartRoots, rootLin, blockLin, Pi.add_apply, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, _root_.smul_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    blockMat, invW, walshChar, quarterRoots, quarter, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_three, Fin.sum_univ_four]
  fin_cases i <;> simp [rootsOfLen] <;> ring

theorem det_blockLin {a b : Fin m → ℝ} (hI : Intervals a b) (S : Finset (Fin m))
    {σ₀ σ₁ : ℝ} (h₀ : σ₀ ≠ 0) (h₁ : σ₁ ≠ 0) (l : Fin m) :
    (blockLin a b S σ₀ σ₁ l).det = ((b l - a l) / 4) ^ 3 * (if l ∈ S then -4 else 4) := by
  rw [ContinuousLinearMap.det, blockLin, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin', det_blockMat_refPat hI S h₀ h₁ l,
    Module.finrank_fin_fun]

/-- **The sign of the linear part** is `(-1)^{|S|}`. -/
theorem sign_det_rootLin {a b : Fin m → ℝ} (hI : Intervals a b) (S : Finset (Fin m))
    {σ₀ σ₁ : ℝ} (h₀ : σ₀ ≠ 0) (h₁ : σ₁ ≠ 0) :
    SignType.sign (rootLin a b S σ₀ σ₁).det = (-1) ^ S.card := by
  rw [rootLin, ContinuousLinearMap.det_pi]
  rw [show SignType.sign (∏ l, (blockLin a b S σ₀ σ₁ l).det) =
    ∏ l, SignType.sign (blockLin a b S σ₀ σ₁ l).det from map_prod signHom _ _]
  have : ∀ l, SignType.sign (blockLin a b S σ₀ σ₁ l).det = if l ∈ S then -1 else 1 := fun l => by
    rw [det_blockLin hI S h₀ h₁ l]
    have hL : 0 < ((b l - a l) / 4) ^ 3 := pow_pos (by linarith [hI.lt l]) 3
    by_cases hl : l ∈ S
    · simp only [hl, ite_true, sign_mul, sign_pos hL, one_mul]; simp
    · simp only [hl, ite_false, sign_mul, sign_pos hL, one_mul]; simp
  simp only [this]
  rw [prod_ite_mem, univ_inter, prod_const]

end TopComb.MassPartition

module

public import AdmissiblePrescribable.PLTop.Surgery.ShearStep
public import AdmissiblePrescribable.PLTop.Surgery.TwistBox
public import AdmissiblePrescribable.PLTop.PLKit.FrameChain
public import AdmissiblePrescribable.PLTop.PLKit.GLChain
public import AdmissiblePrescribable.PLGen.Chart

@[expose] public section

/-!
# The twisted box as a global PL bijection (C1♭)

Box coordinates `x = ι t z` in `ℝ^p`, ordered as in `blk h Q (colOf e)`: `z ∈ ℝ^{p'}` in the first
block and `t` in the last coordinate `i₀`, so `blk h Q (colOf e) *ᵥ ι t z = Q z + t e`.

`exists_twist`: given `det [Q | e] > 0` and `det [Q' | e] > 0`, for every small `ε` there is a
PL bijection `Φ` of `ℝ^p`, moving points by `≤ K ε`, which is the identity for `t ≤ lo` and on
the core `z = 0`, and after which `blk h Q (colOf e)` reads `t e + Q' z` for `t ≥ hi` and
`‖z‖ ≤ ε`. It is a composition of one-column clamp steps (`Shear.comp`): the steps of a
one-column factorisation of `X` (where `Q' = Q X + e Y`), then one step per entry of `Y`.

`isPL_surjInv`: a PL bijection with bounded displacement has a PL inverse on bounded sets
(`PLGen.exists_chart_inverse` on a large cube).
-/

noncomputable section

open Set Matrix

namespace AdmissiblePrescribable

namespace Shear

variable {p p' : ℕ} (h : p' + 1 = p)

/-- Box coordinates: `z` in the first block, `t` last. -/
def ι (t : ℝ) (z : Fin p' → ℝ) : Fin p → ℝ := Sum.elim z (fun _ : Fin 1 => t) ∘ blkEquiv h

/-- The driver index. -/
def i₀ : Fin p := (blkEquiv h).symm (Sum.inr 0)

theorem ι_i₀ (t : ℝ) (z : Fin p' → ℝ) : ι h t z (i₀ h) = t := by
  simp [ι, i₀]

theorem ι_inl (t : ℝ) (z : Fin p' → ℝ) (j : Fin p') : ι h t z ((blkEquiv h).symm (Sum.inl j)) = z j := by
  simp [ι]

theorem blk_mulVec_ι (Q : Matrix (Fin p) (Fin p') ℝ) (e : Fin p → ℝ) (t : ℝ) (z : Fin p' → ℝ) :
    blk h Q (colOf e) *ᵥ ι h t z = Q *ᵥ z + t • e := by
  rw [ι, blk_mulVec, colOf_mulVec]

/-- The block matrix acting on box coordinates. -/
def bm (A : Matrix (Fin p') (Fin p') ℝ) (B : Matrix (Fin 1) (Fin p') ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (fromBlocks A 0 B 1).submatrix (blkEquiv h) (blkEquiv h)

theorem bm_mul (A A' : Matrix (Fin p') (Fin p') ℝ) (B B' : Matrix (Fin 1) (Fin p') ℝ) :
    bm h A B * bm h A' B' = bm h (A * A') (B * A' + B') := by
  rw [bm, bm, bm, submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem bm_mulVec_ι (A : Matrix (Fin p') (Fin p') ℝ) (B : Matrix (Fin 1) (Fin p') ℝ) (t : ℝ)
    (z : Fin p' → ℝ) : bm h A B *ᵥ ι h t z = ι h (t + (B *ᵥ z) 0) (A *ᵥ z) := by
  ext r
  obtain ⟨r, rfl⟩ := (blkEquiv h).symm.surjective r
  rw [bm, ι, ι, submatrix_mulVec_equiv]
  rcases r with r | r
  · simp [fromBlocks_mulVec, Function.comp_def]
  · simp [fromBlocks_mulVec, Function.comp_def, Fin.fin_one_eq_zero r, add_comm]

theorem one_symm (a b : Fin p' ⊕ Fin 1) :
    (1 : Matrix (Fin p) (Fin p) ℝ) ((blkEquiv h).symm a) ((blkEquiv h).symm b) =
      if a = b then 1 else 0 := by
  simp only [Matrix.one_apply, (blkEquiv h).symm.injective.eq_iff]

/-- The step lifting a one-column matrix of the first block. -/
def liftE (E : Matrix (Fin p') (Fin p') ℝ) (j : Fin p') : Fin p × (Fin p → ℝ) :=
  ((blkEquiv h).symm (Sum.inl j),
    fun r => Sum.elim (fun i => E i j - (1 : Matrix (Fin p') (Fin p') ℝ) i j) 0 (blkEquiv h r))

theorem mat_liftE {E : Matrix (Fin p') (Fin p') ℝ} {j : Fin p'}
    (hE : ∀ a b, b ≠ j → E a b = (1 : Matrix (Fin p') (Fin p') ℝ) a b) :
    mat (liftE h E j) = bm h E 0 := by
  ext r c
  obtain ⟨r, rfl⟩ := (blkEquiv h).symm.surjective r
  obtain ⟨c, rfl⟩ := (blkEquiv h).symm.surjective c
  rw [bm, submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [mat, liftE, Matrix.add_apply, of_apply, one_symm,
    (blkEquiv h).symm.injective.eq_iff, Equiv.apply_symm_apply]
  rcases r with r | r <;> rcases c with c | c
  · by_cases hc : c = j
    · subst hc
      simp [fromBlocks, Matrix.one_apply]
    · simp [fromBlocks, hc, hE r c hc, Matrix.one_apply]
  · simp [fromBlocks]
  · by_cases hc : c = j <;> simp [fromBlocks, hc]
  · simp [fromBlocks, Fin.fin_one_eq_zero r, Fin.fin_one_eq_zero c]

/-- The step adding `y` times coordinate `j` to `t`. -/
def stepY (y : ℝ) (j : Fin p') : Fin p × (Fin p → ℝ) :=
  ((blkEquiv h).symm (Sum.inl j), fun r => Sum.elim 0 (fun _ => y) (blkEquiv h r))

/-- The row `y` at `j`. -/
def rowS (y : ℝ) (j : Fin p') : Matrix (Fin 1) (Fin p') ℝ := Matrix.of fun _ c => if c = j then y else 0

theorem mat_stepY (y : ℝ) (j : Fin p') : mat (stepY h y j) = bm h 1 (rowS y j) := by
  ext r c
  obtain ⟨r, rfl⟩ := (blkEquiv h).symm.surjective r
  obtain ⟨c, rfl⟩ := (blkEquiv h).symm.surjective c
  rw [bm, submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [mat, stepY, Matrix.add_apply, of_apply, one_symm,
    (blkEquiv h).symm.injective.eq_iff, Equiv.apply_symm_apply]
  rcases r with r | r <;> rcases c with c | c
  · by_cases hc : c = j <;> simp [fromBlocks, hc, Matrix.one_apply]
  · simp [fromBlocks]
  · by_cases hc : c = j <;> simp [fromBlocks, hc, rowS]
  · simp [fromBlocks, Fin.fin_one_eq_zero r, Fin.fin_one_eq_zero c]

theorem matL_append (A B : List (Fin p × (Fin p → ℝ))) : matL (A ++ B) = matL A * matL B := by
  induction A with
  | nil => simp [matL]
  | cons jw A ih => simp [matL, ih, Matrix.mul_assoc]

theorem lin_append {lo hi a : ℝ} {i : Fin p} (A B : List (Fin p × (Fin p → ℝ))) (x : Fin p → ℝ) :
    Lin lo hi a i (A ++ B) x ↔ Lin lo hi a i B x ∧ Lin lo hi a i A (matL B *ᵥ x) := by
  induction A with
  | nil => simp [Lin]
  | cons jw A ih =>
    simp only [List.cons_append, Lin, ih, matL_append, ← mulVec_mulVec]
    tauto

/-- The `Y`-steps over a list of indices. -/
def stepsY (Y : Matrix (Fin 1) (Fin p') ℝ) (js : List (Fin p')) : List (Fin p × (Fin p → ℝ)) :=
  js.map fun j => stepY h (Y 0 j) j

theorem matL_stepsY (Y : Matrix (Fin 1) (Fin p') ℝ) (js : List (Fin p')) :
    matL (stepsY h Y js) = bm h 1 (js.map fun j => rowS (Y 0 j) j).sum := by
  induction js with
  | nil =>
    simp only [stepsY, List.map_nil, matL, List.sum_nil]
    rw [bm, fromBlocks_one, submatrix_one_equiv]
  | cons j js ih =>
    simp only [stepsY, List.map_cons, matL, List.sum_cons] at ih ⊢
    rw [ih, mat_stepY, bm_mul]
    simp

theorem sum_rowS (Y : Matrix (Fin 1) (Fin p') ℝ) :
    ((List.finRange p').map fun j => rowS (Y 0 j) j).sum = Y := by
  ext r c
  rw [Fin.fin_one_eq_zero r, ← Fin.sum_univ_def, Matrix.sum_apply]
  simp [rowS]

/-- The lifted one-column steps of a list. -/
def stepsX (Es : List (Matrix (Fin p') (Fin p') ℝ)) (col : Matrix (Fin p') (Fin p') ℝ → Fin p') :
    List (Fin p × (Fin p → ℝ)) :=
  Es.map fun E => liftE h E (col E)

theorem matL_stepsX {Es : List (Matrix (Fin p') (Fin p') ℝ)} {col : Matrix (Fin p') (Fin p') ℝ → Fin p'}
    (hcol : ∀ E ∈ Es, ∀ a b, b ≠ col E → E a b = (1 : Matrix (Fin p') (Fin p') ℝ) a b) :
    matL (stepsX h Es col) = bm h Es.prod 0 := by
  induction Es with
  | nil =>
    simp only [stepsX, List.map_nil, matL, List.prod_nil]
    rw [bm, fromBlocks_one, submatrix_one_equiv]
  | cons E Es ih =>
    simp only [stepsX, List.map_cons, matL, List.prod_cons] at ih ⊢
    rw [ih fun E' h' => hcol E' (List.mem_cons_of_mem _ h'), mat_liftE h (hcol E List.mem_cons_self),
      bm_mul]
    simp

theorem lin_stepsY {lo hi a : ℝ} (Y : Matrix (Fin 1) (Fin p') ℝ) (t : ℝ) (z : Fin p' → ℝ)
    (hz : ∀ j, |z j| ≤ a) :
    ∀ js : List (Fin p'), hi + (js.map fun j => |Y 0 j| * |z j|).sum ≤ t →
      Lin lo hi a (i₀ h) (stepsY h Y js) (ι h t z)
  | [], _ => trivial
  | j :: js, ht => by
    have hnn : 0 ≤ |Y 0 j| * |z j| := by positivity
    simp only [List.map_cons, List.sum_cons] at ht
    refine ⟨lin_stepsY Y t z hz js (by linarith), ?_, ?_⟩
    · show hi ≤ (matL (stepsY h Y js) *ᵥ ι h t z) (i₀ h)
      rw [matL_stepsY, bm_mulVec_ι, ι_i₀]
      have : |((js.map fun j => rowS (Y 0 j) j).sum *ᵥ z) 0| ≤
          (js.map fun j => |Y 0 j| * |z j|).sum := by
        clear ht
        induction js with
        | nil => simp
        | cons k js ih =>
          simp only [List.map_cons, List.sum_cons, add_mulVec, Pi.add_apply]
          refine (abs_add_le _ _).trans (add_le_add ?_ ih)
          simp [rowS, mulVec, dotProduct, abs_mul]
      linarith [(abs_le.1 this).1]
    · show |(matL (stepsY h Y js) *ᵥ ι h t z) (stepY h (Y 0 j) j).1| ≤ a
      rw [matL_stepsY, bm_mulVec_ι, one_mulVec]
      simp only [stepY, ι_inl]
      exact hz j

theorem lin_stepsX {lo hi a : ℝ} {Es : List (Matrix (Fin p') (Fin p') ℝ)}
    {col : Matrix (Fin p') (Fin p') ℝ → Fin p'}
    (hcol : ∀ E ∈ Es, ∀ a b, b ≠ col E → E a b = (1 : Matrix (Fin p') (Fin p') ℝ) a b)
    {t : ℝ} (ht : hi ≤ t) {z : Fin p' → ℝ} (hz : ∀ k, ‖(Es.drop k).prod *ᵥ z‖ ≤ a) :
    Lin lo hi a (i₀ h) (stepsX h Es col) (ι h t z) := by
  induction Es with
  | nil => trivial
  | cons E Es ih =>
    have hcol' : ∀ E' ∈ Es, ∀ a b, b ≠ col E' → E' a b = (1 : Matrix (Fin p') (Fin p') ℝ) a b :=
      fun E' h' => hcol E' (List.mem_cons_of_mem _ h')
    refine ⟨ih hcol' fun k => by simpa using hz (k + 1), ?_, ?_⟩
    · show hi ≤ (matL (stepsX h Es col) *ᵥ ι h t z) (i₀ h)
      rw [matL_stepsX h hcol', bm_mulVec_ι, ι_i₀]
      simpa using ht
    · show |(matL (stepsX h Es col) *ᵥ ι h t z) (liftE h E (col E)).1| ≤ a
      rw [matL_stepsX h hcol', bm_mulVec_ι]
      simp only [liftE, ι_inl]
      exact (norm_le_pi_norm _ _).trans (by simpa using hz 1)

/-- A uniform bound for the tails of a list of matrices. -/
theorem exists_tail_bound (Es : List (Matrix (Fin p') (Fin p') ℝ)) :
    ∃ C, 1 ≤ C ∧ ∀ k z, ‖(Es.drop k).prod *ᵥ z‖ ≤ C * ‖z‖ := by
  set f : ℕ → ℝ := fun k => ‖(Matrix.toLin' (Es.drop k).prod).toContinuousLinearMap‖
  refine ⟨1 + ∑ k ∈ Finset.range (Es.length + 1), f k, by
    have : 0 ≤ ∑ k ∈ Finset.range (Es.length + 1), f k := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith, fun k z => ?_⟩
  have hk : (Es.drop k).prod = (Es.drop (min k Es.length)).prod := by
    rcases le_total k Es.length with h' | h'
    · rw [min_eq_left h']
    · rw [min_eq_right h', List.drop_eq_nil_of_le h', List.drop_length]
  have h1 : ‖(Es.drop k).prod *ᵥ z‖ ≤ f (min k Es.length) * ‖z‖ := by
    rw [hk]
    exact (Matrix.toLin' (Es.drop (min k Es.length)).prod).toContinuousLinearMap.le_opNorm z
  have h2 : f (min k Es.length) ≤ ∑ k ∈ Finset.range (Es.length + 1), f k :=
    Finset.single_le_sum (f := f) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _)))
  calc ‖(Es.drop k).prod *ᵥ z‖ ≤ f (min k Es.length) * ‖z‖ := h1
    _ ≤ (1 + ∑ k ∈ Finset.range (Es.length + 1), f k) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- **The twisted box.** -/
theorem exists_twist (hp' : 0 < p') {e : Fin p → ℝ} {Q Q' : Matrix (Fin p) (Fin p') ℝ}
    (hQ : 0 < (blk h Q (colOf e)).det) (hQ' : 0 < (blk h Q' (colOf e)).det) {lo hi : ℝ}
    (hlh : lo < hi) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ ε ∈ Ioc 0 ε₀, ∃ Φ : (Fin p → ℝ) → Fin p → ℝ,
      TauCeti.IsPiecewiseAffineOn Φ univ ∧ Function.Bijective Φ ∧ (∀ x, ‖Φ x - x‖ ≤ K * ε) ∧
      (∀ t z, t ≤ lo → Φ (ι h t z) = ι h t z) ∧ (∀ t, Φ (ι h t 0) = ι h t 0) ∧
      ∀ t z, hi ≤ t → ‖z‖ ≤ ε → blk h Q (colOf e) *ᵥ Φ (ι h t z) = Q' *ᵥ z + t • e := by
  classical
  obtain ⟨X, Y, hXY⟩ := exists_eq_mul_add h hQ.ne' Q'
  have hX : 0 < X.det := by
    rw [hXY, det_blk_mul_add] at hQ'
    exact pos_of_mul_pos_right hQ' hQ.le
  obtain ⟨Es, hEs, hprod⟩ := GLChain.exists_list_oneCol_of_det_pos hX
  have : Nonempty (Fin p') := ⟨⟨0, hp'⟩⟩
  have hcolE : ∀ E : Matrix (Fin p') (Fin p') ℝ, E ∈ Es → ∃ j,
      (∀ a b, b ≠ j → E a b = (1 : Matrix (Fin p') (Fin p') ℝ) a b) ∧ 0 < E j j := hEs
  choose! col hcol hcolpos using hcolE
  set l := stepsX h Es col ++ stepsY h Y (List.finRange p')
  have hmat : matL l = bm h X Y := by
    rw [matL_append, matL_stepsX h hcol, matL_stepsY, sum_rowS, bm_mul, hprod]
    simp
  obtain ⟨C, hC1, hC⟩ := exists_tail_bound Es
  set Ys := ∑ j, |Y 0 j| with hYs
  have hYs0 : 0 ≤ Ys := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set W := (l.map fun jw => ‖jw.2‖).sum
  have hW : 0 ≤ W := List.sum_nonneg fun x hx => by
    obtain ⟨jw, -, rfl⟩ := List.mem_map.1 hx
    exact norm_nonneg _
  set lo' := lo
  set hi' := (lo + hi) / 2
  have hlh' : lo' < hi' := by simp only [lo', hi']; linarith
  -- `ε₀`: the `Y`-steps are bijective, and the `t`-shift is below `(hi - lo) / 2`
  refine ⟨(hi' - lo') / (2 * C * (Ys + 1)), by
    have : 0 < hi' - lo' := sub_pos.2 hlh'
    positivity, C * W, by positivity, fun ε hε => ?_⟩
  have hε0 := hε.1
  set a := C * ε
  have ha : 0 ≤ a := by positivity
  have hε1 : ε * (2 * C * (Ys + 1)) ≤ hi' - lo' := by
    have := hε.2
    rw [le_div_iff₀ (by positivity)] at this
    exact this
  have hok : ∀ jw ∈ l, StepOK lo' hi' a (i₀ h) jw := by
    intro jw hjw
    rcases List.mem_append.1 hjw with hx | hy
    · obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hx
      simp only [StepOK, liftE, i₀, Equiv.apply_symm_apply, Sum.elim_inr, Pi.zero_apply, abs_zero,
        mul_zero, zero_div, Sum.elim_inl]
      have := hcolpos E hE
      rw [one_apply_eq]
      rcases le_total 0 (E (col E) (col E) - 1) with h' | h'
      · rw [min_eq_left h']; linarith
      · rw [min_eq_right h']; linarith
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      simp only [StepOK, stepY, i₀, Equiv.apply_symm_apply, Sum.elim_inr, Sum.elim_inl,
        Pi.zero_apply, min_self, add_zero]
      have hYj : |Y 0 j| ≤ Ys := Finset.single_le_sum (f := fun j => |Y 0 j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      rw [div_lt_one (sub_pos.2 hlh')]
      have : a * |Y 0 j| ≤ C * ε * Ys := mul_le_mul_of_nonneg_left hYj ha
      nlinarith
  refine ⟨comp lo' hi' a (i₀ h) l, isPL_comp _ _ _ _ _, comp_bijective hlh' ha l hok,
    fun x => (norm_comp_sub_le ha l x).trans (le_of_eq ?_), fun t z ht => ?_, fun t => ?_,
    fun t z ht hz => ?_⟩
  · have : ∀ c : ℝ, (l.map fun jw => c * ‖jw.2‖).sum = c * W := fun c =>
      List.sum_map_mul_left _ _ _
    rw [this]
    simp only [a]
    ring
  · exact comp_of_le hlh' (by rw [ι_i₀]; exact ht) l
  · refine comp_of_y_zero ha (fun j hj => ?_) l fun jw hjw => ?_
    · obtain ⟨r, rfl⟩ := (blkEquiv h).symm.surjective j
      rcases r with r | r
      · simp [ι]
      · exact absurd (by rw [Fin.fin_one_eq_zero r]; rfl) hj
    · rcases List.mem_append.1 hjw with hx | hy
      · obtain ⟨E, -, rfl⟩ := List.mem_map.1 hx
        simp [liftE, i₀]
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
        simp [stepY, i₀]
  · have hzj : ∀ j, |z j| ≤ ε := fun j => (norm_le_pi_norm z j).trans hz
    have hsum : ((List.finRange p').map fun j => |Y 0 j| * |z j|).sum ≤ Ys * ε := by
      rw [← Fin.sum_univ_def, hYs, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hzj j) (abs_nonneg _)
    have hYz : |(Y *ᵥ z) 0| ≤ Ys * ε := by
      simp only [mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hYs, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hzj j) (abs_nonneg _)
    have hsmall : Ys * ε ≤ hi - hi' := by
      have : hi - hi' = hi' - lo' := by simp only [hi', lo']; ring
      rw [this]
      nlinarith [mul_nonneg hYs0 hε0.le, mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ C) hYs0) hε0.le]
    have hlin : Lin lo' hi' a (i₀ h) l (ι h t z) := by
      rw [lin_append]
      refine ⟨lin_stepsY h Y t z (fun j => (hzj j).trans (le_mul_of_one_le_left hε0.le hC1))
        _ (by linarith), ?_⟩
      rw [matL_stepsY, sum_rowS, bm_mulVec_ι, one_mulVec]
      refine lin_stepsX h hcol (by linarith [(abs_le.1 hYz).1]) fun k => ?_
      exact (hC k z).trans (mul_le_mul_of_nonneg_left hz (by linarith))
    rw [comp_eq_mulVec ha hlh' l _ hlin, hmat, mulVec_mulVec, bm, ← blk_mul_add, ← hXY,
      blk_mulVec_ι]

/-- **The inverse of a PL bijection with bounded displacement is PL on bounded sets.** -/
theorem isPL_surjInv {Φ : (Fin p → ℝ) → Fin p → ℝ} (hPL : TauCeti.IsPiecewiseAffineOn Φ univ)
    (hbij : Function.Bijective Φ) {D : ℝ} (hD : ∀ x, ‖Φ x - x‖ ≤ D) {S : Set (Fin p → ℝ)}
    (hS : Bornology.IsBounded S) :
    TauCeti.IsPiecewiseAffineOn (Function.surjInv hbij.2) S := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  set R' := |R| + |D| + 1 with hR'
  have hR'0 : 0 < R' := by positivity
  let A : (Fin p → ℝ) →ᴬ[ℝ] (Fin p → ℝ) :=
    ((2 * R') • ContinuousLinearMap.id ℝ (Fin p → ℝ)).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ (Fin p → ℝ) (fun _ => -R')
  have hA : ∀ x, A x = (2 * R') • x + fun _ => -R' := fun x => rfl
  have hAPL : TauCeti.IsPiecewiseAffineOn A univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap A univ
  have hAinj : Function.Injective A := fun x x' hxx => by
    rw [hA, hA, add_left_inj] at hxx
    exact smul_right_injective _ (by positivity) hxx
  set φ := Φ ∘ A
  have hφ : TauCeti.IsPiecewiseAffineOn φ (unitCube p) :=
    (hPL.comp hAPL (mapsTo_univ _ _)).mono (subset_univ _)
  have hφinj : InjOn φ (unitCube p) := (hbij.1.comp hAinj).injOn
  obtain ⟨χ, hχ, -, hφχ, -⟩ := PLGen.exists_chart_inverse hφ hφinj rfl
  have hSU : S ⊆ φ '' unitCube p := by
    intro s hs
    set x := Function.surjInv hbij.2 s
    have hx : Φ x = s := Function.surjInv_eq hbij.2 s
    have hxn : ‖x‖ ≤ |R| + |D| := by
      have h1 := hD x
      rw [hx] at h1
      have h2 : ‖s‖ ≤ R := by simpa using hR hs
      have := norm_sub_norm_le x s
      rw [norm_sub_rev] at h1
      linarith [le_abs_self R, le_abs_self D]
    refine ⟨(2 * R')⁻¹ • (x + fun _ => R'), ?_, ?_⟩
    · refine ⟨fun i => ?_, fun i => ?_⟩ <;> simp only [Pi.zero_apply, Pi.one_apply, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul]
      · have := (abs_le.1 ((norm_le_pi_norm x i).trans hxn)).1
        have : 0 ≤ x i + R' := by rw [hR']; linarith
        positivity
      · have := (abs_le.1 ((norm_le_pi_norm x i).trans hxn)).2
        rw [inv_mul_le_one₀ (by positivity)]
        rw [hR']; linarith
    · have : A ((2 * R')⁻¹ • (x + fun _ => R')) = x := by
        rw [hA, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
        ext i; simp
      simp only [φ, Function.comp_apply, this, hx]
  have hinv : ∀ s ∈ φ '' unitCube p, Function.surjInv hbij.2 s = A (χ s) := fun s hs => by
    apply hbij.1
    rw [Function.surjInv_eq hbij.2 s]
    exact (hφχ s hs).symm
  refine ((hAPL.comp hχ (mapsTo_univ _ _)).mono hSU).congr fun s hs => ?_
  exact hinv s (hSU hs)

end Shear

end AdmissiblePrescribable

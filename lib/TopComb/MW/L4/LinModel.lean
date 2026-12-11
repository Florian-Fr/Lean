module

public import TopComb.MW.L4.AgreeConf
public import TopComb.MW.L4.Flat

@[expose] public section

/-!
# The linear model: differences and a section

For a linear model `L : LinModel q d n` (`TopComb.MW.L4.LinModel`), a configuration
`y : Fin (q + 1) → ℝ^d` (index `0` the moving sheet, `i.succ` the fixed plane `i`) has the
*differences* `D i = ρ⁻¹ (y 0 − y (i+1))`. `TopComb.MW.L4.LinModel.diff` records them in the
coordinates of the product form: with `Q j = D (blk j) j` on block coordinates (`0` on `Y`),
* the `i`-th component is `e ↦ D i (emb i e) − Q (emb i e)`;
* the block component is `j ↦ Q j`.

On the model configuration `rpt K` this is `(gY k − x, perp k)`, where `k = ρ⁻¹ (K − z₀)` and
`gY k` only depends on the `Y`-coordinates of `k` (`TopComb.MW.L4.LinModel.diff_rpt`): the blockwise
sheared form. `diff y = 0` iff `y` is on the diagonal (`TopComb.MW.L4.LinModel.mem_offDiag_iff`),
and `TopComb.MW.L4.LinModel.sec` is a continuous section up to a positive scalar.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.L4

namespace LinModel

variable {q d : ℕ} {n : Fin q → ℕ} (L : LinModel q d n)

/-- The block coordinates `{j | blk j ≠ none}`. -/
abbrev Bk : Type := {j : Fin d // L.blk j ≠ none}

/-- The differences `D i = ρ⁻¹ (y 0 − y (i+1))`. -/
def D (ρ : ℝ) (y : Fin (q + 1) → Fin d → ℝ) (i : Fin q) : Fin d → ℝ := ρ⁻¹ • (y 0 - y i.succ)

/-- `Q j = D (blk j) j` on block coordinates, `0` on `Y`. -/
def Q (ρ : ℝ) (y : Fin (q + 1) → Fin d → ℝ) (j : Fin d) : ℝ :=
  match L.blk j with
  | none => 0
  | some i => D ρ y i j

theorem Q_of_none {ρ : ℝ} {y : Fin (q + 1) → Fin d → ℝ} {j : Fin d} (h : L.blk j = none) :
    L.Q ρ y j = 0 := by
  simp [Q, h]

theorem Q_of_some {ρ : ℝ} {y : Fin (q + 1) → Fin d → ℝ} {j : Fin d} {i : Fin q}
    (h : L.blk j = some i) : L.Q ρ y j = D ρ y i j := by
  simp [Q, h]

/-- The differences in the coordinates of the product form. -/
def diff (ρ : ℝ) (y : Fin (q + 1) → Fin d → ℝ) : CubeSp n × (L.Bk → ℝ) :=
  (fun i e => D ρ y i (L.emb i e) - L.Q ρ y (L.emb i e), fun jb => L.Q ρ y jb)

theorem D_add (ρ : ℝ) (y y' : Fin (q + 1) → Fin d → ℝ) (i : Fin q) :
    D ρ (y + y') i = D ρ y i + D ρ y' i := by
  simp only [D, Pi.add_apply]
  rw [← smul_add]
  congr 1
  abel

theorem D_smul (ρ a : ℝ) (y : Fin (q + 1) → Fin d → ℝ) (i : Fin q) :
    D ρ (a • y) i = a • D ρ y i := by
  simp only [D, Pi.smul_apply, smul_comm ρ⁻¹ a, ← smul_sub]

theorem Q_add (ρ : ℝ) (y y' : Fin (q + 1) → Fin d → ℝ) (j : Fin d) :
    L.Q ρ (y + y') j = L.Q ρ y j + L.Q ρ y' j := by
  cases h : L.blk j with
  | none => simp [L.Q_of_none h]
  | some i => simp [L.Q_of_some h, D_add]

theorem Q_smul (ρ a : ℝ) (y : Fin (q + 1) → Fin d → ℝ) (j : Fin d) :
    L.Q ρ (a • y) j = a * L.Q ρ y j := by
  cases h : L.blk j with
  | none => simp [L.Q_of_none h]
  | some i => simp [L.Q_of_some h, D_smul]

/-- `diff` as a linear map. -/
def diffₗ (ρ : ℝ) : (Fin (q + 1) → Fin d → ℝ) →ₗ[ℝ] (CubeSp n × (L.Bk → ℝ)) where
  toFun := L.diff ρ
  map_add' y y' := by
    refine Prod.ext ?_ ?_
    · funext i e
      simp only [diff, Prod.fst_add, Pi.add_apply, D_add, Q_add]
      ring
    · funext jb
      simp only [diff, Prod.snd_add, Pi.add_apply, Q_add]
  map_smul' a y := by
    refine Prod.ext ?_ ?_
    · funext i e
      simp only [diff, Prod.smul_fst, Pi.smul_apply, D_smul, Q_smul, smul_eq_mul,
        RingHom.id_apply]
      ring
    · funext jb
      simp only [diff, Prod.smul_snd, Pi.smul_apply, Q_smul, smul_eq_mul, RingHom.id_apply]

/-- `diff` as a continuous linear map. -/
def diffL (ρ : ℝ) : (Fin (q + 1) → Fin d → ℝ) →L[ℝ] (CubeSp n × (L.Bk → ℝ)) :=
  LinearMap.toContinuousLinearMap (L.diffₗ ρ)

theorem diffL_apply (ρ : ℝ) (y : Fin (q + 1) → Fin d → ℝ) : L.diffL ρ y = L.diff ρ y := rfl

/-- `diff y = 0` iff all differences vanish. -/
theorem diff_eq_zero_iff {ρ : ℝ} {y : Fin (q + 1) → Fin d → ℝ} :
    L.diff ρ y = 0 ↔ ∀ i, D ρ y i = 0 := by
  constructor
  · intro h0 i
    have h1 : ∀ i e, D ρ y i (L.emb i e) = L.Q ρ y (L.emb i e) := fun i e =>
      sub_eq_zero.1 (congrFun (congrFun (congrArg Prod.fst h0) i) e)
    have h2 : ∀ jb : L.Bk, L.Q ρ y jb = 0 := fun jb => congrFun (congrArg Prod.snd h0) jb
    funext j
    cases hb : L.blk j with
    | none =>
      have hj : L.blk j ≠ some i := by rw [hb]; simp
      have := h1 i ((L.emb i).symm ⟨j, hj⟩)
      rw [Equiv.apply_symm_apply, L.Q_of_none hb] at this
      exact this
    | some i' =>
      by_cases hii : i' = i
      · subst hii
        have := h2 ⟨j, by rw [hb]; simp⟩
        rwa [L.Q_of_some hb] at this
      · have hj : L.blk j ≠ some i := by rw [hb]; simpa using hii
        have e1 := h1 i ((L.emb i).symm ⟨j, hj⟩)
        rw [Equiv.apply_symm_apply, L.Q_of_some hb] at e1
        have e2 := h2 ⟨j, by rw [hb]; simp⟩
        rw [L.Q_of_some hb] at e2
        exact e1.trans e2
  · intro h
    have hQ0 : ∀ j, L.Q ρ y j = 0 := fun j => by
      cases hb : L.blk j with
      | none => exact L.Q_of_none hb
      | some i' => rw [L.Q_of_some hb, h]; rfl
    refine Prod.ext ?_ ?_
    · funext i e
      simp only [diff, h, hQ0, Pi.zero_apply, Prod.fst_zero, sub_zero]
    · funext jb
      simp only [diff, hQ0, Prod.snd_zero, Pi.zero_apply]

theorem mem_offDiag_iff {ρ : ℝ} (hρ : ρ ≠ 0) {B : Set (Fin d → ℝ)}
    {y : Fin (q + 1) → Fin d → ℝ} :
    y ∈ OffDiag (q + 1) d B ↔ (∀ i, y i ∈ B) ∧ L.diff ρ y ≠ 0 := by
  have hD : ∀ i, D ρ y i = 0 ↔ y i.succ = y 0 := fun i => by
    rw [D, smul_eq_zero, inv_eq_zero, sub_eq_zero]
    exact ⟨fun h => (h.resolve_left hρ).symm, fun h => Or.inr h.symm⟩
  rw [Ne, L.diff_eq_zero_iff]
  constructor
  · rintro ⟨hB, i, j, hij⟩
    refine ⟨hB, fun h => hij ?_⟩
    have hall : ∀ k, y k = y 0 := fun k => by
      induction k using Fin.cases with
      | zero => rfl
      | succ k => exact (hD k).1 (h k)
    rw [hall i, hall j]
  · rintro ⟨hB, h⟩
    refine ⟨hB, ?_⟩
    by_contra hc
    push Not at hc
    exact h fun i => (hD i).2 (hc _ _)

/-! ### The model configuration -/

theorem norm_ι (i : Fin q) (x : Fin (n i) → ℝ) : ‖L.ι i x‖ = ‖x‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    simp only [ι]
    split_ifs
    · simp
    · exact norm_le_pi_norm x _
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun e => ?_
    have := norm_le_pi_norm (L.ι i x) (L.emb i e)
    simp only [ι, (L.emb i e).2, dite_false, Subtype.coe_eta, Equiv.symm_apply_apply] at this
    exact this

/-- The `Y`-part `gY k`: `(k − perp k) ∘ emb i`. -/
def gY (k : Fin d → ℝ) : CubeSp n := fun i e => (k - L.perp k) (L.emb i e)

/-- The block part of `k`. -/
def perpB (k : Fin d → ℝ) : L.Bk → ℝ := fun jb => k jb

theorem diff_rpt {ρ : ℝ} (hρ : ρ ≠ 0) (z₀ : Fin d → ℝ) {nm : ℕ} (K : (Fin nm → ℝ) → Fin d → ℝ)
    (s : Fin nm → ℝ) (x : CubeSp n) :
    L.diff ρ (L.rpt z₀ ρ K (s, x)) =
      (L.gY (ρ⁻¹ • (K s - z₀)) - x, L.perpB (ρ⁻¹ • (K s - z₀))) := by
  have hD : ∀ i, D ρ (L.rpt z₀ ρ K (s, x)) i = ρ⁻¹ • (K s - z₀) - L.ι i (x i) := fun i => by
    simp only [D, rpt, Fin.cons_zero, Fin.cons_succ]
    rw [show K s - (z₀ + ρ • L.ι i (x i)) = (K s - z₀) - ρ • L.ι i (x i) by abel, smul_sub,
      smul_smul, inv_mul_cancel₀ hρ, one_smul]
  have hQ : ∀ j, L.Q ρ (L.rpt z₀ ρ K (s, x)) j = L.perp (ρ⁻¹ • (K s - z₀)) j := fun j => by
    cases hb : L.blk j with
    | none => rw [L.Q_of_none hb]; simp [perp, hb]
    | some i => rw [L.Q_of_some hb, hD]; simp [perp, ι, hb]
  refine Prod.ext ?_ ?_
  · funext i e
    simp only [diff, hQ, gY, Pi.sub_apply]
    have : L.ι i (x i) (L.emb i e) = x i e := by
      simp only [ι, (L.emb i e).2, dite_false, Subtype.coe_eta, Equiv.symm_apply_apply]
    rw [hD, Pi.sub_apply, this]
    ring
  · funext jb
    simp only [diff, hQ, perpB, perp, jb.2, ite_false]

theorem gY_eq_of_perp {k k' : Fin d → ℝ} (h : ∀ j, L.blk j = none → k j = k' j) :
    L.gY k = L.gY k' := by
  funext i e
  simp only [gY, Pi.sub_apply, perp]
  split_ifs with hb
  · simp [h _ hb]
  · simp

theorem norm_gY_le (k : Fin d → ℝ) : ‖L.gY k‖ ≤ ‖k‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun e => ?_
  simp only [gY, Pi.sub_apply, perp]
  split_ifs
  · simpa using norm_le_pi_norm k _
  · simp

theorem norm_perpB_le (k : Fin d → ℝ) : ‖L.perpB k‖ ≤ ‖k‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun jb => norm_le_pi_norm k jb

theorem perpB_ne_zero_iff (k : Fin d → ℝ) : L.perpB k ≠ 0 ↔ L.perp k ≠ 0 := by
  constructor
  · intro h hp
    apply h
    funext jb
    have := congrFun hp jb
    simpa [perp, perpB, jb.2] using this
  · intro h hp
    apply h
    funext j
    simp only [perp, Pi.zero_apply]
    split_ifs with hb
    · rfl
    · exact congrFun hp ⟨j, hb⟩

/-! ### The section -/

/-- The scaling `1 / (2 max(1, ‖w‖))`. -/
def μ' (w : CubeSp n × (L.Bk → ℝ)) : ℝ := (2 * max 1 ‖w‖)⁻¹

/-- The difference vectors of the section (before scaling). -/
def P (w : CubeSp n × (L.Bk → ℝ)) (i : Fin q) : Fin d → ℝ := fun j =>
  if h : L.blk j = some i then -w.2 ⟨j, by rw [h]; simp⟩
  else -(w.1 i ((L.emb i).symm ⟨j, h⟩) + if h' : L.blk j = none then 0 else w.2 ⟨j, h'⟩)

/-- **The section**: `z₀` for the moving sheet, `z₀ + ρ μ' w P w i` for the fixed sheet `i`. -/
def sec (z₀ : Fin d → ℝ) (ρ : ℝ) (w : CubeSp n × (L.Bk → ℝ)) : Fin (q + 1) → Fin d → ℝ :=
  Fin.cons z₀ fun i => z₀ + (ρ * L.μ' w) • L.P w i

theorem μ'_pos (w : CubeSp n × (L.Bk → ℝ)) : 0 < L.μ' w :=
  inv_pos.2 (mul_pos two_pos (lt_max_of_lt_left one_pos))

theorem continuous_μ' : Continuous L.μ' := by
  unfold μ'
  exact (continuous_const.mul (continuous_const.max continuous_norm)).inv₀ fun w =>
    (mul_pos two_pos (lt_max_of_lt_left one_pos)).ne'

theorem norm_P_le (w : CubeSp n × (L.Bk → ℝ)) (i : Fin q) : ‖L.P w i‖ ≤ 2 * ‖w‖ := by
  have h1 : ∀ i e, ‖w.1 i e‖ ≤ ‖w‖ := fun i e =>
    ((norm_le_pi_norm (w.1 i) e).trans (norm_le_pi_norm w.1 i)).trans (norm_fst_le w)
  have h2 : ∀ jb, ‖w.2 jb‖ ≤ ‖w‖ := fun jb => (norm_le_pi_norm w.2 jb).trans (norm_snd_le w)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  simp only [P]
  split_ifs with h h'
  · rw [norm_neg]; linarith [h2 ⟨j, by rw [h]; simp⟩, norm_nonneg w]
  · rw [norm_neg, add_zero]; linarith [h1 i ((L.emb i).symm ⟨j, h⟩), norm_nonneg w]
  · rw [norm_neg]
    calc ‖w.1 i ((L.emb i).symm ⟨j, h⟩) + w.2 ⟨j, h'⟩‖
        ≤ ‖w.1 i ((L.emb i).symm ⟨j, h⟩)‖ + ‖w.2 ⟨j, h'⟩‖ := norm_add_le _ _
      _ ≤ 2 * ‖w‖ := by linarith [h1 i ((L.emb i).symm ⟨j, h⟩), h2 ⟨j, h'⟩]

theorem continuous_P (i : Fin q) : Continuous fun w : CubeSp n × (L.Bk → ℝ) => L.P w i := by
  refine continuous_pi fun j => ?_
  simp only [P]
  split_ifs with h h'
  all_goals fun_prop

theorem continuous_sec (z₀ : Fin d → ℝ) (ρ : ℝ) : Continuous (L.sec z₀ ρ) := by
  refine continuous_pi fun k => ?_
  induction k using Fin.cases with
  | zero => simp only [sec, Fin.cons_zero]; exact continuous_const
  | succ i =>
    simp only [sec, Fin.cons_succ]
    exact continuous_const.add ((continuous_const.mul L.continuous_μ').smul (L.continuous_P i))

theorem D_sec {ρ : ℝ} (hρ : ρ ≠ 0) (z₀ : Fin d → ℝ) (w : CubeSp n × (L.Bk → ℝ)) (i : Fin q) :
    D ρ (L.sec z₀ ρ w) i = -(L.μ' w • L.P w i) := by
  simp only [D, sec, Fin.cons_zero, Fin.cons_succ, sub_add_cancel_left, smul_neg, smul_smul,
    ← mul_assoc, inv_mul_cancel₀ hρ, one_mul]

theorem diff_sec {ρ : ℝ} (hρ : ρ ≠ 0) (z₀ : Fin d → ℝ) (w : CubeSp n × (L.Bk → ℝ)) :
    L.diff ρ (L.sec z₀ ρ w) = L.μ' w • w := by
  have hQ : ∀ j, L.Q ρ (L.sec z₀ ρ w) j =
      L.μ' w * (if h' : L.blk j = none then 0 else w.2 ⟨j, h'⟩) := fun j => by
    by_cases hb : L.blk j = none
    · rw [L.Q_of_none hb]; simp [hb]
    · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hb
      rw [L.Q_of_some hi, D_sec L hρ]
      simp [P, hi]
  refine Prod.ext ?_ ?_
  · funext i e
    simp only [diff, hQ, D_sec L hρ, Prod.smul_fst, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, P,
      (L.emb i e).2, dite_false, Subtype.coe_eta, Equiv.symm_apply_apply]
    ring
  · funext jb
    simp only [diff, hQ, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, jb.2, dite_false,
      Subtype.coe_eta]

theorem sec_mem {ρ : ℝ} (hρ : 0 < ρ) (z₀ : Fin d → ℝ) (w : CubeSp n × (L.Bk → ℝ))
    (k : Fin (q + 1)) : L.sec z₀ ρ w k ∈ closedBall z₀ ρ := by
  induction k using Fin.cases with
  | zero => simp only [sec, Fin.cons_zero]; exact mem_closedBall_self hρ.le
  | succ i =>
    simp only [sec, Fin.cons_succ, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos (mul_pos hρ (L.μ'_pos w))]
    have h1 := L.norm_P_le w i
    have h2 : L.μ' w * (2 * ‖w‖) ≤ 1 := by
      have hm : 0 < max 1 ‖w‖ := lt_max_of_lt_left one_pos
      rw [μ', ← div_eq_inv_mul, div_le_one (mul_pos two_pos hm)]
      nlinarith [le_max_right 1 ‖w‖]
    calc ρ * L.μ' w * ‖L.P w i‖ ≤ ρ * L.μ' w * (2 * ‖w‖) := by
          gcongr
          exact (mul_pos hρ (L.μ'_pos w)).le
      _ = ρ * (L.μ' w * (2 * ‖w‖)) := by ring
      _ ≤ ρ * 1 := by gcongr
      _ = ρ := mul_one ρ

end LinModel

end TopComb.MW.L4

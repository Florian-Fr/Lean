module

public import TopComb.PLTop.PLKit.Polygon
public import TopComb.PLTop.PLKit.PLOps

@[expose] public section

/-!
# Moving the slicing level to `0` (the surgery-step bridge)

`SlicedConfig` slices at a level `b` in the open cube; `SurgeryData` has the fixed sheet at level
`0`. The bridge conjugates the vertical factor by an explicit **PL homeomorphism of `ℝ^c` preserving
the sup-norm cube and its boundary pointwise, with `b ↦ 0`**:

* `levelUp b y = y + (1 − ‖y‖) b` (`0 ↦ b`);
* `levelDown b z = (z − b) + g_b(z − b) b` (`b ↦ 0`), where
  `g_b(v) = max_j max(v_j / (1 − b_j), −v_j / (1 + b_j))` is the gauge of the cube centred at `b`.

They are mutually inverse on all of `ℝ^c` (`levelUp_levelDown`, `levelDown_levelUp`), both PL,
norm-preserving in the sense `‖levelDown b z‖ = g_b(z − b)`, map the closed cube onto itself and are
the identity on its boundary.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.LinearFrame

variable {c : ℕ}

/-- The term of the gauge for coordinate `j`. -/
def gaugeTerm (b v : Fin c → ℝ) (j : Fin c) : ℝ := max (v j / (1 - b j)) (-v j / (1 + b j))

/-- The gauge of the cube centred at `b` (`‖b‖ < 1`). -/
def gaugeAt (b v : Fin c → ℝ) : ℝ := Finset.univ.fold max 0 (gaugeTerm b v)

/-- `0 ↦ b`, identity on the unit sphere. -/
def levelUp (b y : Fin c → ℝ) : Fin c → ℝ := y + (1 - ‖y‖) • b

/-- `b ↦ 0`, identity on the unit sphere. -/
def levelDown (b z : Fin c → ℝ) : Fin c → ℝ := (z - b) + gaugeAt b (z - b) • b

variable {b : Fin c → ℝ}

theorem one_sub_pos (hb : ‖b‖ < 1) (j : Fin c) : 0 < 1 - b j := by
  have := (abs_le.1 ((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm b j)); linarith [this.2]

theorem one_add_pos (hb : ‖b‖ < 1) (j : Fin c) : 0 < 1 + b j := by
  have := (abs_le.1 ((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm b j)); linarith [this.1]

theorem gaugeAt_nonneg (v : Fin c → ℝ) : 0 ≤ gaugeAt b v :=
  (Finset.le_fold_max _).2 (.inl le_rfl)

/-- The bounds: `−g (1 + b_j) ≤ v_j ≤ g (1 − b_j)`. -/
theorem le_gaugeAt (hb : ‖b‖ < 1) (v : Fin c → ℝ) (j : Fin c) :
    v j ≤ gaugeAt b v * (1 - b j) ∧ -v j ≤ gaugeAt b v * (1 + b j) := by
  have h : gaugeTerm b v j ≤ gaugeAt b v :=
    (Finset.le_fold_max _).2 (.inr ⟨j, Finset.mem_univ _, le_rfl⟩)
  have h1 := (le_max_left _ _).trans h
  have h2 := (le_max_right _ _).trans h
  rw [div_le_iff₀ (one_sub_pos hb j)] at h1
  rw [div_le_iff₀ (one_add_pos hb j)] at h2
  exact ⟨h1, h2⟩

/-- **Characterization**: if `t ≥ 0` satisfies the bounds, with equality in some coordinate, then
`g_b(v) = t`. -/
theorem gaugeAt_eq (hb : ‖b‖ < 1) {v : Fin c → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hle : ∀ j, v j ≤ t * (1 - b j) ∧ -v j ≤ t * (1 + b j))
    (heq : ∃ j, v j = t * (1 - b j) ∨ -v j = t * (1 + b j)) : gaugeAt b v = t := by
  refine le_antisymm ((Finset.fold_max_le _).2 ⟨ht, fun j _ => max_le ?_ ?_⟩) ?_
  · rw [div_le_iff₀ (one_sub_pos hb j)]; exact (hle j).1
  · rw [div_le_iff₀ (one_add_pos hb j)]; exact (hle j).2
  · obtain ⟨j, hj⟩ := heq
    refine (Finset.le_fold_max _).2 (.inr ⟨j, Finset.mem_univ _, ?_⟩)
    rcases hj with hj | hj
    · refine le_trans ?_ (le_max_left _ _)
      rw [le_div_iff₀ (one_sub_pos hb j)]; exact hj.ge
    · refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ (one_add_pos hb j)]; exact hj.ge

/-- `‖v + g_b(v) b‖ = g_b(v)`. -/
theorem norm_add_gaugeAt_smul (hb : ‖b‖ < 1) (v : Fin c → ℝ) :
    ‖v + gaugeAt b v • b‖ = gaugeAt b v := by
  set g := gaugeAt b v
  have hg := gaugeAt_nonneg (b := b) v
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hg).2 fun j => ?_) ?_
  · rw [Real.norm_eq_abs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_le]
    have := le_gaugeAt hb v j
    constructor <;> nlinarith [this.1, this.2]
  · -- attainment
    have h : g ≤ gaugeAt b v := le_rfl
    rcases (Finset.le_fold_max _).1 h with h0 | ⟨j, -, hj⟩
    · exact le_trans h0 (norm_nonneg _)
    · have hjle : gaugeTerm b v j ≤ g :=
        (Finset.le_fold_max _).2 (.inr ⟨j, Finset.mem_univ _, le_rfl⟩)
      have hjeq : gaugeTerm b v j = g := le_antisymm hjle hj
      refine le_trans ?_ (norm_le_pi_norm _ j)
      rw [Real.norm_eq_abs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases le_total (v j / (1 - b j)) (-v j / (1 + b j)) with hm | hm
      · rw [gaugeTerm, max_eq_right hm, div_eq_iff (one_add_pos hb j).ne'] at hjeq
        rw [abs_of_nonpos (by nlinarith)]; nlinarith
      · rw [gaugeTerm, max_eq_left hm, div_eq_iff (one_sub_pos hb j).ne'] at hjeq
        rw [abs_of_nonneg (by nlinarith)]; nlinarith

theorem norm_levelDown (hb : ‖b‖ < 1) (z : Fin c → ℝ) : ‖levelDown b z‖ = gaugeAt b (z - b) :=
  norm_add_gaugeAt_smul hb (z - b)

theorem levelUp_levelDown (hb : ‖b‖ < 1) (z : Fin c → ℝ) : levelUp b (levelDown b z) = z := by
  rw [levelUp, norm_levelDown hb, levelDown]
  module

/-- `g_b(y − ‖y‖ b) = ‖y‖`. -/
theorem gaugeAt_levelUp_sub (hb : ‖b‖ < 1) (hc : 0 < c) (y : Fin c → ℝ) :
    gaugeAt b (levelUp b y - b) = ‖y‖ := by
  have hv : levelUp b y - b = y - ‖y‖ • b := by rw [levelUp]; module
  rw [hv]
  refine gaugeAt_eq hb (norm_nonneg y) (fun j => ?_) ?_
  · have := abs_le.1 ((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm y j)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith [this.1, this.2]
  · have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun l => ‖y l‖₊)
    have hjn : ‖y‖ = |y j| := by rw [Pi.norm_def, hj]; simp
    refine ⟨j, ?_⟩
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases le_total 0 (y j) with h | h
    · left; rw [hjn, abs_of_nonneg h]; ring
    · right; rw [hjn, abs_of_nonpos h]; ring

theorem levelDown_levelUp (hb : ‖b‖ < 1) (hc : 0 < c) (y : Fin c → ℝ) :
    levelDown b (levelUp b y) = y := by
  rw [levelDown, gaugeAt_levelUp_sub hb hc, levelUp]
  module

theorem levelUp_zero : levelUp b 0 = b := by simp [levelUp]

theorem levelDown_self (hb : ‖b‖ < 1) (hc : 0 < c) : levelDown b b = 0 := by
  have := levelDown_levelUp hb hc (0 : Fin c → ℝ)
  rwa [levelUp_zero] at this

theorem levelUp_of_norm_eq_one {y : Fin c → ℝ} (hy : ‖y‖ = 1) : levelUp b y = y := by
  simp [levelUp, hy]

theorem norm_levelUp_le (hb : ‖b‖ < 1) {y : Fin c → ℝ} (hy : ‖y‖ ≤ 1) : ‖levelUp b y‖ ≤ 1 := by
  rw [levelUp]
  calc ‖y + (1 - ‖y‖) • b‖ ≤ ‖y‖ + ‖(1 - ‖y‖) • b‖ := norm_add_le _ _
    _ = ‖y‖ + (1 - ‖y‖) * ‖b‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    _ ≤ 1 := by nlinarith [norm_nonneg y, norm_nonneg b]

theorem norm_levelDown_le (hb : ‖b‖ < 1) {z : Fin c → ℝ} (hz : ‖z‖ ≤ 1) :
    ‖levelDown b z‖ ≤ 1 := by
  rw [norm_levelDown hb]
  refine (Finset.fold_max_le _).2 ⟨zero_le_one, fun j _ => max_le ?_ ?_⟩
  all_goals have := abs_le.1 ((Real.norm_eq_abs _).symm ▸ (norm_le_pi_norm z j).trans hz)
  · rw [div_le_iff₀ (one_sub_pos hb j), Pi.sub_apply]; linarith [this.2]
  · rw [div_le_iff₀ (one_add_pos hb j), Pi.sub_apply]; linarith [this.1]

theorem levelDown_of_norm_eq_one (hb : ‖b‖ < 1) (hc : 0 < c) {z : Fin c → ℝ} (hz : ‖z‖ = 1) :
    levelDown b z = z := by
  conv_lhs => rw [← levelUp_of_norm_eq_one (b := b) hz]
  exact levelDown_levelUp hb hc z

theorem norm_levelDown_eq_one_iff (hb : ‖b‖ < 1) (hc : 0 < c) {z : Fin c → ℝ} :
    ‖levelDown b z‖ = 1 ↔ ‖z‖ = 1 := by
  constructor
  · intro h
    have := levelUp_of_norm_eq_one (b := b) h
    rw [levelUp_levelDown hb] at this
    rw [this, h]
  · intro h; rw [levelDown_of_norm_eq_one hb hc h, h]

/-- `levelUp` is PL. -/
theorem isPiecewiseAffineOn_levelUp (b : Fin c → ℝ) :
    TauCeti.IsPiecewiseAffineOn (levelUp b) univ := by
  have h1 := TauCeti.isPiecewiseAffineOn_continuousAffineMap
    (ContinuousLinearMap.id ℝ (Fin c → ℝ)).toContinuousAffineMap univ
  have h2 : TauCeti.IsPiecewiseAffineOn (fun y : Fin c → ℝ => (1 - ‖y‖) • b) univ :=
    ((TauCeti.isPiecewiseAffineOn_const (1 : ℝ) univ).sub
      (TopComb.isPL_norm c)).smul_const b
  exact (h1.vadd h2).congr fun y _ => rfl

/-- The gauge is PL. -/
theorem isPiecewiseAffineOn_gaugeAt (b : Fin c → ℝ) :
    TauCeti.IsPiecewiseAffineOn (gaugeAt b) univ := by
  classical
  have hterm : ∀ j : Fin c, TauCeti.IsPiecewiseAffineOn (fun v => gaugeTerm b v j) univ := by
    intro j
    have hp := TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c => ℝ) j).toContinuousAffineMap univ
    exact ((hp.smul_const (1 - b j)⁻¹).max (hp.neg.smul_const (1 + b j)⁻¹)).congr fun v _ => by
      simp [gaugeTerm, div_eq_mul_inv]
  have key : ∀ s : Finset (Fin c), TauCeti.IsPiecewiseAffineOn
      (fun v => s.fold max 0 (gaugeTerm b v)) univ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using TauCeti.isPiecewiseAffineOn_const (0 : ℝ) (univ : Set (Fin c → ℝ))
    | insert i s hi ih =>
      simp only [Finset.fold_insert hi]
      exact (hterm i).max ih
  exact key Finset.univ

/-- `levelDown` is PL. -/
theorem isPiecewiseAffineOn_levelDown (b : Fin c → ℝ) :
    TauCeti.IsPiecewiseAffineOn (levelDown b) univ := by
  have hsub : TauCeti.IsPiecewiseAffineOn (fun z : Fin c → ℝ => z - b) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      ((ContinuousLinearMap.id ℝ (Fin c → ℝ)).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (Fin c → ℝ) (-b)) univ |>.congr fun z _ => by
          simp [sub_eq_add_neg]
  have hg : TauCeti.IsPiecewiseAffineOn (fun z : Fin c → ℝ => gaugeAt b (z - b)) univ :=
    (isPiecewiseAffineOn_gaugeAt b).comp hsub (mapsTo_univ _ _)
  exact (hsub.vadd (hg.smul_const b)).congr fun z _ => rfl

end TopComb.MW.LinearFrame

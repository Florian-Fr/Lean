module

public import AdmissiblePrescribable.PLTop.Surgery.DispSecant

@[expose] public section

/-!
# One-column clamp steps: global PL bijections (C1♭)

The twisted `F`-domain box must have a PL inverse, so that the new sheet is `F' = F + corr ∘ ψ⁻¹` as
in the Whitney move (`PLTop/Whitney/Assemble.lean`). A PL map that is only injective on the box
gives a PL inverse on the image of the box, but gluing it to `F` along the image of the boundary
would need invariance of domain. So the twist is built as a **global** PL bijection of `ℝ^n`, a
composition of one-column steps

`step x = x + clampS (a · ramp (x i₀)) (x j) • w`,

with a driver coordinate `i₀` (the box parameter `t`), one column `j`, and a vector `w`.

* `step_bijective`: a step is a bijection of `ℝ^n` if `a · |w i₀| / (hi - lo) < 1 + min 0 (w j)`
  (scalar equation for the clamp value, strictly monotone).
* `comp`: the composition along a list; `comp_bijective`, `norm_comp_sub_le` (bounded
  displacement), `comp_of_le` (identity where `t ≤ lo`), `comp_of_y_zero` (identity on the
  core `y = 0`), `comp_eq_mulVec` (linear, `= matL l`, where all ramps are `1` and no clamp
  saturates).
-/

noncomputable section

open Set Matrix

namespace AdmissiblePrescribable

namespace Shear

/-- The ramp from `lo` to `hi`: `0` before `lo`, `1` after `hi`. -/
def ramp (lo hi s : ℝ) : ℝ := max 0 (min 1 ((s - lo) / (hi - lo)))

theorem ramp_nonneg (lo hi s : ℝ) : 0 ≤ ramp lo hi s := le_max_left _ _

theorem ramp_le_one (lo hi s : ℝ) : ramp lo hi s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem ramp_of_le {lo hi s : ℝ} (hlh : lo < hi) (hs : s ≤ lo) : ramp lo hi s = 0 := by
  have : (s - lo) / (hi - lo) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [ramp, min_le_of_right_le this]

theorem ramp_of_ge {lo hi s : ℝ} (hlh : lo < hi) (hs : hi ≤ s) : ramp lo hi s = 1 := by
  have : 1 ≤ (s - lo) / (hi - lo) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  simp [ramp, min_eq_left this]

theorem abs_ramp_sub_le {lo hi : ℝ} (hlh : lo < hi) (s s' : ℝ) :
    |ramp lo hi s' - ramp lo hi s| ≤ |s' - s| / (hi - lo) := by
  unfold ramp
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp [div_nonneg, abs_nonneg,
    (sub_pos.2 hlh).le]) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp [div_nonneg, abs_nonneg,
    (sub_pos.2 hlh).le]) ?_)
  rw [← sub_div, abs_div, abs_of_pos (sub_pos.2 hlh)]
  apply le_of_eq
  congr 1
  ring_nf

theorem continuous_ramp (lo hi : ℝ) : Continuous (ramp lo hi) := by
  unfold ramp
  fun_prop

theorem abs_clampS_le_of_nonneg {a x : ℝ} (ha : 0 ≤ a) : |clampS a x| ≤ a := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

variable {n : ℕ}

/-- One column step. -/
def step (lo hi a : ℝ) (i₀ : Fin n) (jw : Fin n × (Fin n → ℝ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  x + clampS (a * ramp lo hi (x i₀)) (x jw.1) • jw.2

/-- The condition making a step bijective. -/
def StepOK (lo hi a : ℝ) (i₀ : Fin n) (jw : Fin n × (Fin n → ℝ)) : Prop :=
  a * |jw.2 i₀| / (hi - lo) < 1 + min 0 (jw.2 jw.1)

section bij

variable {lo hi a : ℝ} {i₀ : Fin n} {jw : Fin n × (Fin n → ℝ)}

/-- The scalar function whose zero gives the inverse of a step at `y`. -/
def clampVal (lo hi a : ℝ) (i₀ : Fin n) (jw : Fin n × (Fin n → ℝ)) (y : Fin n → ℝ) (l : ℝ) : ℝ :=
  clampS (a * ramp lo hi (y i₀ - l * jw.2 i₀)) (y jw.1 - l * jw.2 jw.1)

theorem clampVal_sub_le (hlh : lo < hi) (ha : 0 ≤ a) (y : Fin n → ℝ) {l l' : ℝ} (hll : l ≤ l') :
    clampVal lo hi a i₀ jw y l' - clampVal lo hi a i₀ jw y l ≤
      (-min 0 (jw.2 jw.1) + a * |jw.2 i₀| / (hi - lo)) * (l' - l) := by
  set A := a * ramp lo hi (y i₀ - l * jw.2 i₀)
  set A' := a * ramp lo hi (y i₀ - l' * jw.2 i₀)
  set X := y jw.1 - l * jw.2 jw.1
  set X' := y jw.1 - l' * jw.2 jw.1
  have hsplit : clampVal lo hi a i₀ jw y l' - clampVal lo hi a i₀ jw y l =
      (clampS A' X' - clampS A' X) + (clampS A' X - clampS A X) := by
    simp only [clampVal, A, A', X, X']; ring
  obtain ⟨μ, hμ, hμeq⟩ := exists_clampS_sub_eq_mul A' X X'
  have h1 : clampS A' X' - clampS A' X ≤ -min 0 (jw.2 jw.1) * (l' - l) := by
    rw [hμeq]
    have hX : X' - X = -(jw.2 jw.1) * (l' - l) := by simp only [X, X']; ring
    rw [hX]
    have hd : 0 ≤ l' - l := sub_nonneg.2 hll
    rcases le_total 0 (jw.2 jw.1) with hw | hw
    · rw [min_eq_left hw]
      nlinarith [mul_nonneg hμ.1 (mul_nonneg hw hd)]
    · rw [min_eq_right hw]
      nlinarith [mul_nonneg (sub_nonneg.2 hμ.2) (mul_nonneg (neg_nonneg.2 hw) hd)]
  have h2 : clampS A' X - clampS A X ≤ a * |jw.2 i₀| / (hi - lo) * (l' - l) := by
    refine (le_abs_self _).trans ((abs_clampS_sub_le_left A A' X).trans ?_)
    have hr := abs_ramp_sub_le hlh (y i₀ - l * jw.2 i₀) (y i₀ - l' * jw.2 i₀)
    have : |A' - A| = a * |ramp lo hi (y i₀ - l' * jw.2 i₀) - ramp lo hi (y i₀ - l * jw.2 i₀)| := by
      simp only [A, A']
      rw [← mul_sub, abs_mul, abs_of_nonneg ha]
    rw [this]
    have e : |y i₀ - l' * jw.2 i₀ - (y i₀ - l * jw.2 i₀)| = |jw.2 i₀| * (l' - l) := by
      rw [show y i₀ - l' * jw.2 i₀ - (y i₀ - l * jw.2 i₀) = -(jw.2 i₀ * (l' - l)) by ring,
        abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.2 hll)]
    rw [e] at hr
    calc a * |ramp lo hi (y i₀ - l' * jw.2 i₀) - ramp lo hi (y i₀ - l * jw.2 i₀)|
        ≤ a * (|jw.2 i₀| * (l' - l) / (hi - lo)) := mul_le_mul_of_nonneg_left hr ha
      _ = a * |jw.2 i₀| / (hi - lo) * (l' - l) := by ring
  rw [hsplit]
  linarith

theorem clampVal_strictMono (hlh : lo < hi) (ha : 0 ≤ a) (hok : StepOK lo hi a i₀ jw)
    (y : Fin n → ℝ) : StrictMono fun l => l - clampVal lo hi a i₀ jw y l := by
  intro l l' hll
  have := clampVal_sub_le (i₀ := i₀) (jw := jw) hlh ha y hll.le
  unfold StepOK at hok
  have hd : 0 < l' - l := sub_pos.2 hll
  show l - _ < l' - _
  nlinarith

theorem continuous_clampVal (y : Fin n → ℝ) :
    Continuous (clampVal lo hi a i₀ jw y) := by
  unfold clampVal clampS
  have := continuous_ramp lo hi
  fun_prop

theorem abs_clampVal_le (ha : 0 ≤ a) (y : Fin n → ℝ) (l : ℝ) :
    |clampVal lo hi a i₀ jw y l| ≤ a :=
  (abs_clampS_le_of_nonneg (mul_nonneg ha (ramp_nonneg _ _ _))).trans
    (mul_le_of_le_one_right ha (ramp_le_one _ _ _))

theorem step_eq_of_clampVal {y : Fin n → ℝ} {l : ℝ} (hl : clampVal lo hi a i₀ jw y l = l) :
    step lo hi a i₀ jw (y - l • jw.2) = y := by
  simp only [step, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have : clampS (a * ramp lo hi (y i₀ - l * jw.2 i₀)) (y jw.1 - l * jw.2 jw.1) = l := hl
  rw [this]
  abel

/-- **A step is a bijection.** -/
theorem step_bijective (hlh : lo < hi) (ha : 0 ≤ a) (hok : StepOK lo hi a i₀ jw) :
    Function.Bijective (step lo hi a i₀ jw) := by
  refine ⟨fun x x' hxx => ?_, fun y => ?_⟩
  · set y := step lo hi a i₀ jw x
    set l := clampS (a * ramp lo hi (x i₀)) (x jw.1)
    set l' := clampS (a * ramp lo hi (x' i₀)) (x' jw.1)
    have hx : x = y - l • jw.2 := by simp only [y, step, l]; abel
    have hx' : x' = y - l' • jw.2 := by rw [hxx]; simp only [step, l']; abel
    have hl : clampVal lo hi a i₀ jw y l = l := by
      simp only [clampVal]
      conv_rhs => rw [show l = clampS (a * ramp lo hi (x i₀)) (x jw.1) from rfl]
      rw [hx]
      simp [Pi.sub_apply, smul_eq_mul]
    have hl' : clampVal lo hi a i₀ jw y l' = l' := by
      simp only [clampVal]
      conv_rhs => rw [show l' = clampS (a * ramp lo hi (x' i₀)) (x' jw.1) from rfl]
      rw [hx']
      simp [Pi.sub_apply, smul_eq_mul]
    have := (clampVal_strictMono hlh ha hok y).injective (show l - _ = l' - _ by
      rw [hl, hl', sub_self, sub_self])
    rw [hx, hx', this]
  · set g := fun l => l - clampVal lo hi a i₀ jw y l
    have hg : Continuous g := continuous_id.sub (continuous_clampVal y)
    have hga : g (-a) ≤ 0 := by
      have := abs_clampVal_le (jw := jw) (lo := lo) (hi := hi) (i₀ := i₀) ha y (-a)
      simp only [g]; linarith [(abs_le.1 this).1]
    have hgb : 0 ≤ g a := by
      have := abs_clampVal_le (jw := jw) (lo := lo) (hi := hi) (i₀ := i₀) ha y a
      simp only [g]; linarith [(abs_le.1 this).2]
    obtain ⟨l, -, hl⟩ := intermediate_value_Icc (show -a ≤ a by linarith) hg.continuousOn
      ⟨hga, hgb⟩
    exact ⟨_, step_eq_of_clampVal (by simp only [g] at hl; linarith)⟩

end bij

/-- The matrix of a step: column `j` of the identity plus `w`. -/
def mat (jw : Fin n × (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  1 + Matrix.of fun r c => if c = jw.1 then jw.2 r else 0

theorem mat_mulVec (jw : Fin n × (Fin n → ℝ)) (x : Fin n → ℝ) :
    mat jw *ᵥ x = x + x jw.1 • jw.2 := by
  rw [mat, add_mulVec, one_mulVec]
  congr 1
  ext r
  simp [mulVec, dotProduct, mul_comm]

/-- The composition of the steps of a list (the last one is applied first). -/
def comp (lo hi a : ℝ) (i₀ : Fin n) : List (Fin n × (Fin n → ℝ)) → (Fin n → ℝ) → Fin n → ℝ
  | [] => id
  | jw :: l => step lo hi a i₀ jw ∘ comp lo hi a i₀ l

/-- The product of the step matrices. -/
def matL : List (Fin n × (Fin n → ℝ)) → Matrix (Fin n) (Fin n) ℝ
  | [] => 1
  | jw :: l => mat jw * matL l

variable {lo hi a : ℝ} {i₀ : Fin n}

theorem comp_bijective (hlh : lo < hi) (ha : 0 ≤ a) :
    ∀ l : List (Fin n × (Fin n → ℝ)), (∀ jw ∈ l, StepOK lo hi a i₀ jw) →
      Function.Bijective (comp lo hi a i₀ l)
  | [], _ => Function.bijective_id
  | jw :: l, hl =>
    (step_bijective hlh ha (hl jw List.mem_cons_self)).comp
      (comp_bijective hlh ha l fun jw' h => hl jw' (List.mem_cons_of_mem _ h))

/-- **Bounded displacement.** -/
theorem norm_comp_sub_le (ha : 0 ≤ a) :
    ∀ (l : List (Fin n × (Fin n → ℝ))) (x : Fin n → ℝ),
      ‖comp lo hi a i₀ l x - x‖ ≤ (l.map fun jw => a * ‖jw.2‖).sum
  | [], x => by simp [comp]
  | jw :: l, x => by
    have ih := norm_comp_sub_le ha l x
    simp only [comp, Function.comp_apply, List.map_cons, List.sum_cons, step]
    set y := comp lo hi a i₀ l x
    have h1 : ‖clampS (a * ramp lo hi (y i₀)) (y jw.1) • jw.2‖ ≤ a * ‖jw.2‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (abs_clampS_le_of_nonneg (mul_nonneg ha (ramp_nonneg _ _ _))).trans
        (mul_le_of_le_one_right ha (ramp_le_one _ _ _))
    calc ‖y + clampS (a * ramp lo hi (y i₀)) (y jw.1) • jw.2 - x‖
        = ‖(y - x) + clampS (a * ramp lo hi (y i₀)) (y jw.1) • jw.2‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + a * ‖jw.2‖ := (norm_add_le _ _).trans (by linarith)
      _ ≤ _ := by linarith

/-- **Identity before the ramp.** -/
theorem comp_of_le (hlh : lo < hi) {x : Fin n → ℝ} (hx : x i₀ ≤ lo) :
    ∀ l : List (Fin n × (Fin n → ℝ)), comp lo hi a i₀ l x = x
  | [] => rfl
  | jw :: l => by
    simp only [comp, Function.comp_apply, comp_of_le hlh hx l, step, ramp_of_le hlh hx,
      mul_zero, clampS_zero_left, zero_smul, add_zero]

/-- **Identity on the core.** -/
theorem comp_of_y_zero (ha : 0 ≤ a) {x : Fin n → ℝ} (hx : ∀ j, j ≠ i₀ → x j = 0) :
    ∀ l : List (Fin n × (Fin n → ℝ)), (∀ jw ∈ l, jw.1 ≠ i₀) → comp lo hi a i₀ l x = x
  | [], _ => rfl
  | jw :: l, hl => by
    simp only [comp, Function.comp_apply,
      comp_of_y_zero ha hx l fun jw' h => hl jw' (List.mem_cons_of_mem _ h), step,
      hx _ (hl jw List.mem_cons_self), clampS_zero_right (mul_nonneg ha (ramp_nonneg _ _ _)),
      zero_smul, add_zero]

/-- The steps of `l`, applied to `x`, see full ramps and unsaturated clamps. -/
def Lin (lo hi a : ℝ) (i₀ : Fin n) : List (Fin n × (Fin n → ℝ)) → (Fin n → ℝ) → Prop
  | [], _ => True
  | jw :: l, x => Lin lo hi a i₀ l x ∧ hi ≤ (matL l *ᵥ x) i₀ ∧ |(matL l *ᵥ x) jw.1| ≤ a

/-- **Linear after the ramp.** -/
theorem comp_eq_mulVec (ha : 0 ≤ a) (hlh : lo < hi) :
    ∀ (l : List (Fin n × (Fin n → ℝ))) (x : Fin n → ℝ), Lin lo hi a i₀ l x →
      comp lo hi a i₀ l x = matL l *ᵥ x
  | [], x, _ => by simp [comp, matL]
  | jw :: l, x, ⟨hl, h1, h2⟩ => by
    simp only [comp, Function.comp_apply, comp_eq_mulVec ha hlh l x hl, step, matL,
      ← mulVec_mulVec, mat_mulVec, ramp_of_ge hlh h1, mul_one, clampS_of_abs_le h2]

/-- **PL.** -/
theorem isPL_step (lo hi a : ℝ) (i₀ : Fin n) (jw : Fin n × (Fin n → ℝ)) :
    TauCeti.IsPiecewiseAffineOn (step lo hi a i₀ jw) univ := by
  have hc : ∀ i, TauCeti.IsPiecewiseAffineOn (fun x : Fin n → ℝ => x i) univ := fun i =>
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).toContinuousAffineMap univ
  have hid : TauCeti.IsPiecewiseAffineOn (fun x : Fin n → ℝ => x) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ (Fin n → ℝ)) univ
  have hr : TauCeti.IsPiecewiseAffineOn (fun x : Fin n → ℝ => a * ramp lo hi (x i₀)) univ := by
    have h1 : TauCeti.IsPiecewiseAffineOn
        (fun x : Fin n → ℝ => (x i₀ - lo) / (hi - lo)) univ := by
      have := ((hc i₀).sub (TauCeti.isPiecewiseAffineOn_const lo _)).clm_comp
        ((hi - lo)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      refine this.congr fun x _ => ?_
      simp [div_eq_inv_mul]
    have h2 := (TauCeti.isPiecewiseAffineOn_const 0 _).max
      ((TauCeti.isPiecewiseAffineOn_const 1 _).min h1)
    exact h2.clm_comp (a • ContinuousLinearMap.id ℝ ℝ)
  exact hid.vadd ((hr.clampS (hc jw.1)).smul_const jw.2)

theorem isPL_comp (lo hi a : ℝ) (i₀ : Fin n) :
    ∀ l : List (Fin n × (Fin n → ℝ)), TauCeti.IsPiecewiseAffineOn (comp lo hi a i₀ l) univ
  | [] => TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.id ℝ (Fin n → ℝ)) univ
  | jw :: l => (isPL_step lo hi a i₀ jw).comp (isPL_comp lo hi a i₀ l) (mapsTo_univ _ _)

end Shear

end AdmissiblePrescribable

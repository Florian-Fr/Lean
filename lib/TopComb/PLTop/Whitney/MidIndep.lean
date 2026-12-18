module

public import TopComb.PLTop.Whitney.FrameGeneric

@[expose] public section

/-!
# Generic independence of the two directions of the core in the middle

In the middle of the core of the injective Whitney move (`PLTop/Whitney/InjStatement.lean`) the
rails are `A₀ = α`, the segment rail `A₁ t = c' + (t - t₃) e'` of the parameter `π = (c', e')`,
and the slab rails `A₂`, `A₃` (`midRail`). The generic frame (`frameMap_eq_zero_of_cols`,
`PLTop/Whitney/FrameGeneric.lean`) needs the two directions of the core independent at every
point of the open bands `0 < σ < 2`: every mixture `c₁` of one-sided `t`-derivatives and every
mixture `c₂` of one-sided `σ`-derivatives.

`exists_bad_mid_indep`: for `π` outside a set of Hausdorff dimension `≤ dim V + 4` (`< 2 dim V`
for `dim V ≥ 5`), `c₁` and `c₂` are independent at all points of the bands `σ ∈ [0, 2]`, given
that mixtures of the slopes of `α` and of `A₂` do not vanish and `A₂ t ≠ α t`. The count uses
`exists_bad_indep` on the strata of the bands: the mixtures depend on `(t, σ, θ, θ')`, but on
each stratum only two of them are free (`t` or the weight `θ` at a crease `t = τₖ`, and `σ` or
the weight `θ'` on the rail `σ = 1`), so every stratum has dimension `2`.
-/

noncomputable section

open Set Module

namespace TopComb

namespace InjMove

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The rails of the middle of the core, with the segment rail of `π = (c', e')`. -/
def midRail (α A₂ A₃ : ℝ → V) (t₃ : ℝ) (π : V × V) (i : ℕ) (t : ℝ) : V :=
  match i with
  | 0 => α t
  | 1 => π.1 + (t - t₃) • π.2
  | 2 => A₂ t
  | _ => A₃ t

/-- The slopes of the middle rails: the slope of the segment rail is `e'`. -/
def midSlope (a : ℕ → ℕ → V) (π : V × V) (k i : ℕ) : V := if i = 1 then π.2 else a k i

/-- The `t`-derivative of the core without the segment rail. -/
def restS (a : ℕ → ℕ → V) (k : ℕ) (σ : ℝ) : V :=
  tent σ • a k 0 + tent (σ - 2) • a k 2 + tent (σ - 3) • a k 3

/-- The coefficient of `c'` in the `σ`-derivative on the band `j`. -/
def eC (j : ℕ) : ℝ := if j = 0 then 1 else if j = 1 then -1 else 0

/-- The `σ`-derivative on the band `j` without the segment rail. -/
def midRho (α A₂ A₃ : ℝ → V) (j : ℕ) (t : ℝ) : V :=
  if j = 0 then -α t else if j = 1 then A₂ t else A₃ t - A₂ t

theorem railS_midSlope (a : ℕ → ℕ → V) (π : V × V) (k : ℕ) (σ : ℝ) :
    railS 3 (midSlope a π) k σ = tent (σ - 1) • π.2 + restS a k σ := by
  simp only [railS, midSlope, restS, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  abel

theorem railU_midRail (α A₂ A₃ : ℝ → V) (t₃ : ℝ) (π : V × V) {j : ℕ} (hj : j < 3) (t : ℝ) :
    railU (midRail α A₂ A₃ t₃ π) j t =
      eC j • π.1 + (eC j * (t - t₃)) • π.2 + midRho α A₂ A₃ j t := by
  interval_cases j <;> simp only [railU, midRail, eC, midRho] <;> norm_num <;> module

theorem restS_zero (a : ℕ → ℕ → V) (k : ℕ) : restS a k 0 = a k 0 := by
  simp [restS, tent]

theorem restS_two (a : ℕ → ℕ → V) (k : ℕ) : restS a k 2 = a k 2 := by
  simp [restS, tent]
  norm_num

theorem norm_restS_le {a : ℕ → ℕ → V} {k : ℕ} {C : ℝ} (ha : ∀ i ≤ 3, ‖a k i‖ ≤ C) (σ : ℝ) :
    ‖restS a k σ‖ ≤ 3 * C := by
  have h : ∀ x : ℝ, ∀ i ≤ 3, ‖tent x • a k i‖ ≤ C := fun x i hi => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg x)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (tent_le_one x)).trans (ha i hi)
  unfold restS
  refine (norm_add₃_le).trans ?_
  linarith [h σ 0 (by norm_num), h (σ - 2) 2 (by norm_num), h (σ - 3) 3 le_rfl]

theorem norm_restS_sub_le {a : ℕ → ℕ → V} {k : ℕ} {C : ℝ} (ha : ∀ i ≤ 3, ‖a k i‖ ≤ C)
    (σ σ' : ℝ) : ‖restS a k σ - restS a k σ'‖ ≤ 3 * C * |σ - σ'| := by
  have h : ∀ x x' : ℝ, |x - x'| = |σ - σ'| → ∀ i ≤ 3,
      ‖tent x • a k i - tent x' • a k i‖ ≤ C * |σ - σ'| := fun x x' hx i hi => by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm, ← hx]
    exact mul_le_mul (ha i hi) (abs_tent_sub_le x x') (abs_nonneg _)
      ((norm_nonneg _).trans (ha i hi))
  have e : restS a k σ - restS a k σ' = (tent σ • a k 0 - tent σ' • a k 0) +
      (tent (σ - 2) • a k 2 - tent (σ' - 2) • a k 2) +
      (tent (σ - 3) • a k 3 - tent (σ' - 3) • a k 3) := by unfold restS; abel
  rw [e]
  refine (norm_add₃_le).trans ?_
  have h2 := h (σ - 2) (σ' - 2) (by ring_nf) 2 (by norm_num)
  have h3 := h (σ - 3) (σ' - 3) (by ring_nf) 3 le_rfl
  linarith [h σ σ' rfl 0 (by norm_num)]

/-- Mixtures of nearby vectors are near. -/
theorem norm_mix_sub_le {Θ Θ' M : ℝ} {X X' Y Y' : V} (hΘ' : Θ' ∈ Icc (0 : ℝ) 1)
    (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M) :
    ‖(Θ • X + (1 - Θ) • Y) - (Θ' • X' + (1 - Θ') • Y')‖ ≤
      2 * M * |Θ - Θ'| + ‖X - X'‖ + ‖Y - Y'‖ := by
  have e : (Θ • X + (1 - Θ) • Y) - (Θ' • X' + (1 - Θ') • Y') =
      (Θ - Θ') • (X - Y) + Θ' • (X - X') + (1 - Θ') • (Y - Y') := by module
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hΘ'.1, abs_of_nonneg (sub_nonneg.2 hΘ'.2)]
  have h1 : ‖X - Y‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith)
  have h2 : Θ' * ‖X - X'‖ ≤ ‖X - X'‖ := mul_le_of_le_one_left (norm_nonneg _) hΘ'.2
  have h3 : (1 - Θ') * ‖Y - Y'‖ ≤ ‖Y - Y'‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (by linarith [hΘ'.1])
  nlinarith [abs_nonneg (Θ - Θ')]

/-- The weight of a mixture of two equal vectors does not matter. -/
theorem mix_self (θ : ℝ) (X : V) : θ • X + (1 - θ) • X = X := by module

/-- **Generic independence in the middle.** For `π` outside a set of dimension `≤ dim V + 4`,
every mixture of one-sided `t`-derivatives and every mixture of one-sided `σ`-derivatives of the
middle core are independent at every point of the bands `σ ∈ [0, 2]`. -/
theorem exists_bad_mid_indep [FiniteDimensional ℝ V] {α A₂ A₃ : ℝ → V} {a : ℕ → ℕ → V}
    {τ : ℕ → ℝ} {N : ℕ} {g t₃ L C : ℝ} (hg : 0 < g) (hgap : ∀ k < N, g ≤ τ (k + 1) - τ k)
    (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hLip : ∀ t ∈ Icc (τ 0) (τ N), ∀ t' ∈ Icc (τ 0) (τ N), ‖α t - α t'‖ ≤ L * |t - t'| ∧
      ‖A₂ t - A₂ t'‖ ≤ L * |t - t'| ∧ ‖A₃ t - A₃ t'‖ ≤ L * |t - t'|)
    (hB : ∀ t ∈ Icc (τ 0) (τ N), ‖α t‖ ≤ C ∧ ‖A₂ t‖ ≤ C ∧ ‖A₃ t‖ ≤ C ∧ |t - t₃| ≤ C)
    (ha : ∀ k < N, ∀ i ≤ 3, ‖a k i‖ ≤ C)
    (hα : ∀ k < N, ∀ k' < N, ∀ t ∈ Icc (τ k) (τ (k + 1)) ∩ Icc (τ k') (τ (k' + 1)),
      ∀ θ ∈ Icc (0 : ℝ) 1, θ • a k 0 + (1 - θ) • a k' 0 ≠ 0)
    (h₂ : ∀ k < N, ∀ k' < N, ∀ t ∈ Icc (τ k) (τ (k + 1)) ∩ Icc (τ k') (τ (k' + 1)),
      ∀ θ ∈ Icc (0 : ℝ) 1, θ • a k 2 + (1 - θ) • a k' 2 ≠ 0)
    (hsep : ∀ t ∈ Icc (τ 0) (τ N), A₂ t ≠ α t) :
    ∃ B : Set (V × V), dimH B ≤ (finrank ℝ V + 4 : ℕ) ∧ ∀ π ∉ B,
      ∀ k < N, ∀ k' < N, ∀ (j : ℕ), j < 2 → ∀ (j' : ℕ), j' < 2 →
      ∀ t ∈ Icc (τ k) (τ (k + 1)) ∩ Icc (τ k') (τ (k' + 1)),
      ∀ σ ∈ Icc (j : ℝ) (j + 1) ∩ Icc (j' : ℝ) (j' + 1), ∀ θ ∈ Icc (0 : ℝ) 1,
      ∀ θ' ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ,
        x • (θ • railS 3 (midSlope a π) k σ + (1 - θ) • railS 3 (midSlope a π) k' σ) +
          y • (θ' • railU (midRail α A₂ A₃ t₃ π) j t +
            (1 - θ') • railU (midRail α A₂ A₃ t₃ π) j' t) = 0 → x = 0 ∧ y = 0 := by
  classical
  have hτm : ∀ k ≤ N, τ k ∈ Icc (τ 0) (τ N) := fun k hk =>
    ⟨tau_mono hgap hg (Nat.zero_le k) hk, tau_mono hgap hg hk le_rfl⟩
  have hpI : ∀ k < N, ∀ t ∈ Icc (τ k) (τ (k + 1)), t ∈ Icc (τ 0) (τ N) := fun k hk t ht =>
    ⟨(hτm k hk.le).1.trans ht.1, ht.2.trans (hτm (k + 1) hk).2⟩
  -- the strata: two free coordinates among `t`, `θ`, `σ`, `θ'`
  let T (k k' : ℕ) (w : ℝ × ℝ) : ℝ := if k = k' then w.1 else τ (max k k')
  let Θ (k k' : ℕ) (w : ℝ × ℝ) : ℝ := if k = k' then 1 else w.1
  let S (j j' : ℕ) (w : ℝ × ℝ) : ℝ := if j = j' then w.2 else ((max j j' : ℕ) : ℝ)
  let Θ' (j j' : ℕ) (w : ℝ × ℝ) : ℝ := if j = j' then 1 else w.2
  let P (k k' j j' : ℕ) : Set (ℝ × ℝ) :=
    {w | T k k' w ∈ Icc (τ k) (τ (k + 1)) ∩ Icc (τ k') (τ (k' + 1)) ∧
      Θ k k' w ∈ Icc (0 : ℝ) 1 ∧ S j j' w ∈ Icc (j : ℝ) (j + 1) ∩ Icc (j' : ℝ) (j' + 1) ∧
      Θ' j j' w ∈ Icc (0 : ℝ) 1}
  have hT : ∀ k k' w w', |T k k' w - T k k' w'| ≤ dist w w' := fun k k' w w' => by
    simp only [T]; split_ifs
    · rw [← Real.dist_eq]; exact dist_fst_le' w w'
    · simp
  have hΘ : ∀ k k' w w', |Θ k k' w - Θ k k' w'| ≤ dist w w' := fun k k' w w' => by
    simp only [Θ]; split_ifs
    · simp
    · rw [← Real.dist_eq]; exact dist_fst_le' w w'
  have hS : ∀ j j' w w', |S j j' w - S j j' w'| ≤ dist w w' := fun j j' w w' => by
    simp only [S]; split_ifs
    · rw [← Real.dist_eq]; exact dist_snd_le' w w'
    · simp
  have hΘ' : ∀ j j' w w', |Θ' j j' w - Θ' j j' w'| ≤ dist w w' := fun j j' w w' => by
    simp only [Θ']; split_ifs
    · simp
    · rw [← Real.dist_eq]; exact dist_snd_le' w w'
  -- the coefficients on a stratum
  let lam (j j' : ℕ) (w : ℝ × ℝ) : ℝ := tent (S j j' w - 1)
  let r₁ (k k' j j' : ℕ) (w : ℝ × ℝ) : V :=
    Θ k k' w • restS a k (S j j' w) + (1 - Θ k k' w) • restS a k' (S j j' w)
  let μ₁ (j j' : ℕ) (w : ℝ × ℝ) : ℝ := Θ' j j' w * eC j + (1 - Θ' j j' w) * eC j'
  let μ₂ (k k' j j' : ℕ) (w : ℝ × ℝ) : ℝ := μ₁ j j' w * (T k k' w - t₃)
  let r₂ (k k' j j' : ℕ) (w : ℝ × ℝ) : V :=
    Θ' j j' w • midRho α A₂ A₃ j (T k k' w) + (1 - Θ' j j' w) • midRho α A₂ A₃ j' (T k k' w)
  have heC : ∀ j : ℕ, |eC j| ≤ 1 := fun j => by unfold eC; split_ifs <;> norm_num
  have hρL : ∀ j : ℕ, ∀ t ∈ Icc (τ 0) (τ N), ∀ t' ∈ Icc (τ 0) (τ N),
      ‖midRho α A₂ A₃ j t - midRho α A₂ A₃ j t'‖ ≤ 2 * L * |t - t'| := fun j t ht t' ht' => by
    obtain ⟨h1, h2, h3⟩ := hLip t ht t' ht'
    unfold midRho
    split_ifs
    · rw [show -α t - -α t' = -(α t - α t') by abel, norm_neg]; nlinarith [abs_nonneg (t - t')]
    · nlinarith [abs_nonneg (t - t')]
    · rw [show A₃ t - A₂ t - (A₃ t' - A₂ t') = (A₃ t - A₃ t') - (A₂ t - A₂ t') by abel]
      exact (norm_sub_le _ _).trans (by linarith)
  have hρB : ∀ j : ℕ, ∀ t ∈ Icc (τ 0) (τ N), ‖midRho α A₂ A₃ j t‖ ≤ 2 * C := fun j t ht => by
    obtain ⟨h1, h2, h3, -⟩ := hB t ht
    unfold midRho
    split_ifs
    · rw [norm_neg]; linarith
    · linarith
    · exact (norm_sub_le _ _).trans (by linarith)
  have hμ₁b : ∀ j j' w, Θ' j j' w ∈ Icc (0 : ℝ) 1 → |μ₁ j j' w| ≤ 1 := fun j j' w hw => by
    simp only [μ₁]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg (sub_nonneg.2 hw.2)]
    nlinarith [heC j, heC j', hw.1, hw.2]
  have hμ₁L : ∀ j j' w w', |μ₁ j j' w - μ₁ j j' w'| ≤ 2 * dist w w' := fun j j' w w' => by
    have e : μ₁ j j' w - μ₁ j j' w' = (Θ' j j' w - Θ' j j' w') * (eC j - eC j') := by
      simp only [μ₁]; ring
    rw [e, abs_mul]
    have h1 : |eC j - eC j'| ≤ 2 := (abs_sub _ _).trans (by linarith [heC j, heC j'])
    have := hΘ' j j' w w'
    nlinarith [abs_nonneg (Θ' j j' w - Θ' j j' w'), dist_nonneg (x := w) (y := w')]
  -- the bad sets of the strata
  have hstrat : ∀ (k k' : Fin N) (j j' : Fin 2), ∃ B : Set (V × V),
      dimH B ≤ (finrank ℝ (ℝ × ℝ) + 2 + finrank ℝ V : ℕ) ∧ ∀ π ∉ B, ∀ w ∈ P k k' j j',
        ∀ x y : ℝ, x • (lam j j' w • π.2 + r₁ k k' j j' w) +
          y • (μ₁ j j' w • π.1 + μ₂ k k' j j' w • π.2 + r₂ k k' j j' w) = 0 →
          x = 0 ∧ y = 0 := by
    intro k k' j j'
    have hk := k.isLt
    have hk' := k'.isLt
    have hTI : ∀ w ∈ P k k' j j', T k k' w ∈ Icc (τ 0) (τ N) := fun w hw =>
      hpI k k.isLt _ hw.1.1
    refine exists_bad_indep (L := 2 * (6 * C + 2 * L + 3)) (C := 3 * C + 1) (by positivity)
      (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · -- `lam`
      intro w _ w' _
      have h1 : |S j j' w - 1 - (S j j' w' - 1)| ≤ dist w w' := by
        rw [sub_sub_sub_cancel_right]; exact hS j j' w w'
      exact (abs_tent_sub_le _ _).trans (h1.trans
        (le_mul_of_one_le_left dist_nonneg (by nlinarith)))
    · intro w _
      simp only [lam]
      rw [abs_of_nonneg (tent_nonneg _)]
      linarith [tent_le_one (S j j' w - 1)]
    · -- `μ₁`
      intro w _ w' _
      have := hμ₁L j j' w w'
      have : 0 ≤ dist w w' := dist_nonneg
      nlinarith
    · intro w hw
      linarith [hμ₁b j j' w hw.2.2.2]
    · -- `μ₂`
      intro w hw w' hw'
      have e := abs_mul_sub_mul_le (μ₁ j j' w) (μ₁ j j' w') (T k k' w - t₃) (T k k' w' - t₃)
      simp only [μ₂]
      refine e.trans ?_
      rw [show T k k' w - t₃ - (T k k' w' - t₃) = T k k' w - T k k' w' by ring]
      have hb := (hB _ (hTI w hw)).2.2.2
      have h1 := hμ₁L j j' w w'
      have h2 := hμ₁b j j' w' hw'.2.2.2
      have h3 := hT k k' w w'
      have : 0 ≤ dist w w' := dist_nonneg
      nlinarith [abs_nonneg (μ₁ j j' w - μ₁ j j' w'), abs_nonneg (T k k' w - T k k' w'),
        abs_nonneg (μ₁ j j' w'), abs_nonneg (T k k' w - t₃)]
    · intro w hw
      have h1 := hμ₁b j j' w hw.2.2.2
      have hb := (hB _ (hTI w hw)).2.2.2
      simp only [μ₂]
      rw [abs_mul]
      nlinarith [abs_nonneg (μ₁ j j' w), abs_nonneg (T k k' w - t₃)]
    · -- `r₁`
      intro w hw w' hw'
      have h := norm_mix_sub_le (Θ := Θ k k' w) (X := restS a k (S j j' w))
        (Y := restS a k' (S j j' w)) (X' := restS a k (S j j' w'))
        (Y' := restS a k' (S j j' w')) hw'.2.1 (norm_restS_le (ha k hk) _)
        (norm_restS_le (ha k' hk') _)
      refine h.trans ?_
      have e1 := norm_restS_sub_le (ha k hk) (S j j' w) (S j j' w')
      have e2 := norm_restS_sub_le (ha k' hk') (S j j' w) (S j j' w')
      have f1 := hΘ k k' w w'
      have f2 := hS j j' w w'
      have : 0 ≤ dist w w' := dist_nonneg
      nlinarith [abs_nonneg (Θ k k' w - Θ k k' w'), abs_nonneg (S j j' w - S j j' w')]
    · intro w hw
      simp only [r₁]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw.2.1.1,
        abs_of_nonneg (sub_nonneg.2 hw.2.1.2)]
      have e1 := norm_restS_le (ha k hk) (S j j' w)
      have e2 := norm_restS_le (ha k' hk') (S j j' w)
      nlinarith [hw.2.1.1, hw.2.1.2]
    · -- `r₂`
      intro w hw w' hw'
      have h := norm_mix_sub_le (Θ := Θ' j j' w) (X := midRho α A₂ A₃ j (T k k' w))
        (Y := midRho α A₂ A₃ j' (T k k' w)) (X' := midRho α A₂ A₃ j (T k k' w'))
        (Y' := midRho α A₂ A₃ j' (T k k' w')) hw'.2.2.2 (hρB j _ (hTI w hw))
        (hρB j' _ (hTI w hw))
      refine h.trans ?_
      have e1 := hρL j _ (hTI w hw) _ (hTI w' hw')
      have e2 := hρL j' _ (hTI w hw) _ (hTI w' hw')
      have f1 := hΘ' j j' w w'
      have f2 := hT k k' w w'
      have : 0 ≤ dist w w' := dist_nonneg
      nlinarith [abs_nonneg (Θ' j j' w - Θ' j j' w'), abs_nonneg (T k k' w - T k k' w')]
    · intro w hw
      simp only [r₂]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw.2.2.2.1,
        abs_of_nonneg (sub_nonneg.2 hw.2.2.2.2)]
      have e1 := hρB j _ (hTI w hw)
      have e2 := hρB j' _ (hTI w hw)
      nlinarith [hw.2.2.2.1, hw.2.2.2.2]
    · -- the degenerate combinations do not vanish
      intro w hw x y hxy hy hx
      have hj := j.isLt
      have hj' := j'.isLt
      have hSw : S j j' w ∈ Icc (j : ℝ) (j + 1) := hw.2.2.1.1
      have hj1 : ((j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show (j : ℕ) ≤ 1 by omega)
      by_cases hjj : (j : ℕ) = j'
      · -- inside a band: `y = 0`, the band edge, a mixture of slopes
        have hΘ'1 : Θ' j j' w = 1 := by simp [Θ', hjj]
        have hμ : μ₁ j j' w = eC j := by simp only [μ₁, hΘ'1]; ring
        have heCj : eC j ≠ 0 := by
          unfold eC; split_ifs <;> first | (exfalso; omega) | norm_num
        have hy0 : y = 0 := by
          rw [hμ] at hy; exact (mul_eq_zero.1 hy).resolve_right heCj
        subst hy0
        have hx0 : x ≠ 0 := fun h => hxy (by simp [h])
        have hl : tent (S j j' w - 1) = 0 := by
          have h' : x * lam j j' w = 0 := by simpa using hx
          exact (mul_eq_zero.1 h').resolve_left hx0
        simp only [zero_smul, add_zero]
        intro h0
        refine hx0 ((smul_eq_zero.1 h0).resolve_right ?_)
        have hS02 : S j j' w = 0 ∨ S j j' w = 2 := by
          have h1 : 1 ≤ |S j j' w - 1| := by
            by_contra hc
            push Not at hc
            have : 0 < tent (S j j' w - 1) := lt_max_of_lt_right (by linarith)
            linarith
          have h0' : (0 : ℝ) ≤ j := Nat.cast_nonneg _
          rcases le_abs'.1 h1 with h | h
          · left; linarith [hSw.1]
          · right; linarith [hSw.2]
        simp only [r₁]
        rcases hS02 with h | h
        · rw [h, restS_zero, restS_zero]
          exact hα k hk k' hk' _ hw.1 _ hw.2.1
        · rw [h, restS_two, restS_two]
          exact h₂ k hk k' hk' _ hw.1 _ hw.2.1
      · -- on the rail `σ = 1`: `x = 0`, and `A₂ - α ≠ 0`
        have hjj' : ((j : ℕ) = 0 ∧ (j' : ℕ) = 1) ∨ ((j : ℕ) = 1 ∧ (j' : ℕ) = 0) := by omega
        have hS1 : S j j' w = 1 := by
          simp only [S, hjj, ↓reduceIte]
          have : max (j : ℕ) j' = 1 := by omega
          rw [this]; norm_num
        have hl : lam j j' w = 1 := by simp only [lam, hS1, sub_self]; simp [tent]
        rw [hl] at hx
        have hy0 : y ≠ 0 := fun h => hxy (by
          subst h; simp only [zero_mul, add_zero, mul_one] at hx; simp [hx])
        have hμ0 : μ₁ j j' w = 0 := (mul_eq_zero.1 hy).resolve_left hy0
        have hμ20 : μ₂ k k' j j' w = 0 := by simp only [μ₂, hμ0, zero_mul]
        rw [hμ20, mul_zero, add_zero, mul_one] at hx
        subst hx
        simp only [zero_smul, zero_add]
        intro h0
        refine hy0 ((smul_eq_zero.1 h0).resolve_right ?_)
        have hT0 := hTI w hw
        have hμ0' : Θ' j j' w * eC j + (1 - Θ' j j' w) * eC j' = 0 := hμ0
        simp only [r₂]
        rcases hjj' with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have e0 : eC j = 1 := by simp [eC, h0]
          have e1 : eC j' = -1 := by simp [eC, h1]
          rw [e0, e1] at hμ0'
          have hΘh : Θ' j j' w = 1 / 2 := by linarith
          have hm0 : midRho α A₂ A₃ j (T k k' w) = -α (T k k' w) := by simp [midRho, h0]
          have hm1 : midRho α A₂ A₃ j' (T k k' w) = A₂ (T k k' w) := by simp [midRho, h1]
          rw [hΘh, hm0, hm1]
          intro hc
          apply hsep _ hT0
          have h2 : (1 / 2 : ℝ) • (A₂ (T k k' w) - α (T k k' w)) = 0 := by rw [← hc]; module
          exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left (by norm_num))
        · have e0 : eC j = -1 := by simp [eC, h0]
          have e1 : eC j' = 1 := by simp [eC, h1]
          rw [e0, e1] at hμ0'
          have hΘh : Θ' j j' w = 1 / 2 := by linarith
          have hm0 : midRho α A₂ A₃ j (T k k' w) = A₂ (T k k' w) := by simp [midRho, h0]
          have hm1 : midRho α A₂ A₃ j' (T k k' w) = -α (T k k' w) := by simp [midRho, h1]
          rw [hΘh, hm0, hm1]
          intro hc
          apply hsep _ hT0
          have h2 : (1 / 2 : ℝ) • (A₂ (T k k' w) - α (T k k' w)) = 0 := by rw [← hc]; module
          exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left (by norm_num))
  choose Bs hBs hBsP using hstrat
  have hfr : finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  refine ⟨⋃ k, ⋃ k', ⋃ j, ⋃ j', Bs k k' j j', ?_, ?_⟩
  · simp only [dimH_iUnion]
    refine iSup_le fun k => iSup_le fun k' => iSup_le fun j => iSup_le fun j' =>
      (hBs k k' j j').trans (le_of_eq ?_)
    rw [hfr]
    congr 1
    omega
  · intro π hπ k hk k' hk' j hj j' hj' t ht σ hσ θ hθ θ' hθ' x y hxy
    have hTw : T k k' (if k = k' then t else θ, if j = j' then σ else θ') = t := by
      simp only [T]
      split_ifs with h
      · rfl
      · rcases lt_or_gt_of_ne h with h' | h'
        · obtain ⟨e1, e2⟩ := piece_adj hg hgap hk' h' ht.1 ht.2
          rw [max_eq_right h'.le, e2, e1]
        · obtain ⟨e1, e2⟩ := piece_adj hg hgap hk h' ht.2 ht.1
          rw [max_eq_left h'.le, e2, e1]
    have hSw : S j j' (if k = k' then t else θ, if j = j' then σ else θ') = σ := by
      simp only [S]
      split_ifs with h
      · rfl
      · rcases lt_or_gt_of_ne h with h' | h'
        · have e : j' = j + 1 := by omega
          subst e
          rw [max_eq_right h'.le]
          have := hσ.2.1
          push_cast at this ⊢
          linarith [hσ.1.2]
        · have e : j = j' + 1 := by omega
          subst e
          rw [max_eq_left h'.le]
          have := hσ.1.1
          push_cast at this ⊢
          linarith [hσ.2.2]
    have hwP : ((if k = k' then t else θ, if j = j' then σ else θ') : ℝ × ℝ) ∈
        P k k' j j' := by
      refine ⟨by rw [hTw]; exact ht, ?_, by rw [hSw]; exact hσ, ?_⟩
      · simp only [Θ]; split_ifs with h
        · exact ⟨zero_le_one, le_rfl⟩
        · exact hθ
      · simp only [Θ']; split_ifs with h
        · exact ⟨zero_le_one, le_rfl⟩
        · exact hθ'
    have key := hBsP ⟨k, hk⟩ ⟨k', hk'⟩ ⟨j, hj⟩ ⟨j', hj'⟩ π
      (fun h => hπ (mem_iUnion.2 ⟨⟨k, hk⟩, mem_iUnion.2 ⟨⟨k', hk'⟩, mem_iUnion.2
        ⟨⟨j, hj⟩, mem_iUnion.2 ⟨⟨j', hj'⟩, h⟩⟩⟩⟩)) _ hwP x y
    apply key
    rw [← hxy]
    simp only [lam, r₁, μ₁, μ₂, r₂, hTw, hSw]
    rw [railS_midSlope, railS_midSlope, railU_midRail α A₂ A₃ t₃ π (by omega),
      railU_midRail α A₂ A₃ t₃ π (by omega)]
    by_cases hkk : k = k' <;> by_cases hjj : j = j'
    · subst hkk; subst hjj
      simp only [Θ, Θ', ↓reduceIte]
      module
    · subst hkk
      simp only [Θ, Θ', hjj, ↓reduceIte]
      module
    · subst hjj
      simp only [Θ, Θ', hkk, ↓reduceIte]
      module
    · simp only [Θ, Θ', hkk, hjj, ↓reduceIte]
      module

end InjMove

end TopComb

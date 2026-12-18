module

public import TopComb.PLTop.Whitney.CoreRails
public import TopComb.PLTop.Whitney.FrameGeneric

@[expose] public section

/-!
# Injectivity of the core for a generic segment rail

The core of the injective Whitney move (`PLTop/Whitney/InjStatement.lean`) is the rail surface
`railW 3` of the rails `coreRail … c' e'` (`PLTop/Whitney/CoreRails.lean`). Only the `c`-rail
depends on the parameter `π = (c', e')`, and affinely: `cRail = cRail₀ + λ₁ c' + λ₂ e'` with
`λ₁ = min (liftW t) (liftW (1 - t))` and `λ₂ = min (max (t - t₃) 0) ((1 - 2t₃) liftW (1 - t))`
(`cRail_eq_lam`). So the core is the family `famW` of `exists_bad_injOn`
(`PLTop/Whitney/GenericCore.lean`) with `φᵢ = tent (σ - 1) λᵢ` (`railW_coreRail_eq_famW`).

`exists_bad_core_inj`: the core is injective on a compact set `S` for `π` outside a set of
dimension `≤ 4 + dim V`, given the separation of the pairs with equal coefficients, which reduces
to three conditions: the rigid part (`σ ∉ (0, 2)`, or `t` in a planar end, where `φ = 0`) is
injective, pairs with equal `φ₁` in each lift region are separated (the lifted planar core), and
`A₂ ≠ α` in the middle (the pairs `(t, σ)`, `(t, 2 - σ)` differ by `(1 - σ) (α t - A₂ t)`).
-/

noncomputable section

open Set Metric Module
open scoped NNReal ENNReal

namespace TopComb

namespace InjMove

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The coefficient of `c'` in the `c`-rail. -/
def lam₁ (t₂ t₃ t : ℝ) : ℝ := min (liftW t₂ t₃ t) (liftW t₂ t₃ (1 - t))

/-- The coefficient of `e'` in the `c`-rail. -/
def lam₂ (t₂ t₃ t : ℝ) : ℝ := min (max (t - t₃) 0) ((1 - 2 * t₃) * liftW t₂ t₃ (1 - t))

theorem lam_of_le {t₂ t₃ t : ℝ} (h₂₃ : t₂ < t₃) (h₃ : t₃ ≤ 1 - t₃) (ht : t ≤ t₃) :
    lam₁ t₂ t₃ t = liftW t₂ t₃ t ∧ lam₂ t₂ t₃ t = 0 := by
  have h1 : liftW t₂ t₃ (1 - t) = 1 := liftW_of_ge h₂₃ (by linarith)
  refine ⟨by rw [lam₁, h1]; exact min_eq_left (liftW_mem t).2, ?_⟩
  rw [lam₂, h1, max_eq_right (by linarith)]
  exact min_eq_left (by linarith)

theorem lam_mid {t₂ t₃ t : ℝ} (h₂₃ : t₂ < t₃) (h1 : t₃ ≤ t) (h2 : t ≤ 1 - t₃) :
    lam₁ t₂ t₃ t = 1 ∧ lam₂ t₂ t₃ t = t - t₃ := by
  have e1 : liftW t₂ t₃ t = 1 := liftW_of_ge h₂₃ h1
  have e2 : liftW t₂ t₃ (1 - t) = 1 := liftW_of_ge h₂₃ (by linarith)
  refine ⟨by rw [lam₁, e1, e2, min_self], ?_⟩
  rw [lam₂, e2, max_eq_left (by linarith)]
  exact min_eq_left (by linarith)

theorem lam_of_ge {t₂ t₃ t : ℝ} (h₂₃ : t₂ < t₃) (h₃ : t₃ ≤ 1 - t₃) (ht : 1 - t₃ ≤ t) :
    lam₁ t₂ t₃ t = liftW t₂ t₃ (1 - t) ∧
      lam₂ t₂ t₃ t = (1 - 2 * t₃) * liftW t₂ t₃ (1 - t) := by
  have e1 : liftW t₂ t₃ t = 1 := liftW_of_ge h₂₃ (by linarith)
  have hw := liftW_mem (t₂ := t₂) (t₃ := t₃) (1 - t)
  refine ⟨by rw [lam₁, e1]; exact min_eq_right hw.2, ?_⟩
  rw [lam₂, max_eq_left (by linarith)]
  exact min_eq_right (by nlinarith [hw.1, hw.2])

/-- **The `c`-rail is affine in `π`.** -/
theorem cRail_eq_lam (A₀ A₂ : ℝ → V) {t₂ t₃ : ℝ} (h₂₃ : t₂ < t₃) (h₃ : t₃ ≤ 1 - t₃)
    (c' e' : V) (t : ℝ) :
    cRail A₀ A₂ t₂ t₃ c' e' t =
      cRail A₀ A₂ t₂ t₃ 0 0 t + lam₁ t₂ t₃ t • c' + lam₂ t₂ t₃ t • e' := by
  unfold cRail
  split_ifs with h1 h2
  · obtain ⟨e1, e2⟩ := lam_of_le h₂₃ h₃ h1
    rw [e1, e2]; module
  · obtain ⟨e1, e2⟩ := lam_mid h₂₃ (by linarith) h2
    rw [e1, e2]; module
  · obtain ⟨e1, e2⟩ := lam_of_ge h₂₃ h₃ (by linarith)
    rw [e1, e2]; module

/-- **The core is the family of `exists_bad_injOn`.** -/
theorem railW_coreRail_eq_famW (α βs nf : ℝ → V) {κ μ t₂ t₃ : ℝ} (h₂₃ : t₂ < t₃)
    (h₃ : t₃ ≤ 1 - t₃) (π : V × V) (b : ℝ × ℝ) :
    railW 3 (coreRail α βs nf κ μ t₂ t₃ π.1 π.2) b =
      famW (railW 3 (coreRail α βs nf κ μ t₂ t₃ 0 0))
        (fun b => tent (b.2 - 1) * lam₁ t₂ t₃ b.1) (fun b => tent (b.2 - 1) * lam₂ t₂ t₃ b.1)
        π b := by
  simp only [famW, railW, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, coreRail]
  rw [cRail_eq_lam _ _ h₂₃ h₃ π.1 π.2]
  push_cast
  module

theorem abs_liftW_sub_le {t₂ t₃ : ℝ} (h₂₃ : t₂ < t₃) (t t' : ℝ) :
    |liftW t₂ t₃ t - liftW t₂ t₃ t'| ≤ |t - t'| / (t₃ - t₂) := by
  have hd : 0 < t₃ - t₂ := sub_pos.2 h₂₃
  unfold liftW
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (by positivity) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  refine max_le (by positivity) (le_of_eq ?_)
  rw [← sub_div, abs_div, abs_of_pos hd, show t - t₂ - (t' - t₂) = t - t' by ring]

theorem abs_lam_sub_le {t₂ t₃ : ℝ} (h₂₃ : t₂ < t₃) (h0 : 0 ≤ t₃) (h₃ : t₃ ≤ 1 - t₃)
    (t t' : ℝ) :
    |lam₁ t₂ t₃ t - lam₁ t₂ t₃ t'| ≤ (1 + 1 / (t₃ - t₂)) * |t - t'| ∧
      |lam₂ t₂ t₃ t - lam₂ t₂ t₃ t'| ≤ (1 + 1 / (t₃ - t₂)) * |t - t'| := by
  have hd : 0 < t₃ - t₂ := sub_pos.2 h₂₃
  have l1 := abs_liftW_sub_le h₂₃ t t'
  have l2 := abs_liftW_sub_le h₂₃ (1 - t) (1 - t')
  rw [show 1 - t - (1 - t') = -(t - t') by ring, abs_neg] at l2
  have e : |t - t'| / (t₃ - t₂) = 1 / (t₃ - t₂) * |t - t'| := by ring
  rw [e] at l1 l2
  have ha : 0 ≤ |t - t'| := abs_nonneg _
  have hb : 0 ≤ 1 / (t₃ - t₂) * |t - t'| := by positivity
  constructor
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_) <;> nlinarith
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · rw [show t - t₃ - (t' - t₃) = t - t' by ring]; nlinarith
      · rw [sub_self, abs_zero]; nlinarith
    · rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * t₃)]
      have : 1 - 2 * t₃ ≤ 1 := by linarith
      nlinarith [abs_nonneg (liftW t₂ t₃ (1 - t) - liftW t₂ t₃ (1 - t'))]

theorem lam_mem {t₂ t₃ : ℝ} (h0 : 0 ≤ t₃) (h₃ : t₃ ≤ 1 - t₃) (t : ℝ) :
    lam₁ t₂ t₃ t ∈ Icc (0 : ℝ) 1 ∧ lam₂ t₂ t₃ t ∈ Icc (0 : ℝ) 1 := by
  have w1 := liftW_mem (t₂ := t₂) (t₃ := t₃) t
  have w2 := liftW_mem (t₂ := t₂) (t₃ := t₃) (1 - t)
  refine ⟨⟨le_min w1.1 w2.1, (min_le_left _ _).trans w1.2⟩,
    ⟨le_min (le_max_right _ _) (mul_nonneg (by linarith) w2.1), (min_le_right _ _).trans ?_⟩⟩
  nlinarith [w2.1, w2.2]

theorem lipschitzOnWith_phi {t₂ t₃ : ℝ} (h₂₃ : t₂ < t₃)
    {lam : ℝ → ℝ} (hl : ∀ t t', |lam t - lam t'| ≤ (1 + 1 / (t₃ - t₂)) * |t - t'|)
    (hb : ∀ t, |lam t| ≤ 1) (S : Set (ℝ × ℝ)) :
    LipschitzOnWith ⟨2 + 1 / (t₃ - t₂), by have := sub_pos.2 h₂₃; positivity⟩
      (fun b : ℝ × ℝ => tent (b.2 - 1) * lam b.1) S := by
  refine LipschitzOnWith.of_dist_le_mul fun b _ b' _ => ?_
  simp only [Real.dist_eq]
  have h1 := abs_tent_sub_le (b.2 - 1) (b'.2 - 1)
  rw [show b.2 - 1 - (b'.2 - 1) = b.2 - b'.2 by ring] at h1
  have d1 : |b.1 - b'.1| ≤ dist b b' := by rw [← Real.dist_eq]; exact dist_fst_le' b b'
  have d2 : |b.2 - b'.2| ≤ dist b b' := by rw [← Real.dist_eq]; exact dist_snd_le' b b'
  have e := abs_mul_sub_mul_le (tent (b.2 - 1)) (tent (b'.2 - 1)) (lam b.1) (lam b'.1)
  have t1 := tent_le_one (b'.2 - 1)
  have t0 := tent_nonneg (b'.2 - 1)
  have hl' := hl b.1 b'.1
  have hd : 0 < 1 / (t₃ - t₂) := by have := sub_pos.2 h₂₃; positivity
  refine e.trans ?_
  rw [abs_of_nonneg t0]
  have s1 : |tent (b.2 - 1) - tent (b'.2 - 1)| * |lam b.1| ≤ dist b b' :=
    (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (h1.trans d2)
  have s2 : tent (b'.2 - 1) * |lam b.1 - lam b'.1| ≤ (1 + 1 / (t₃ - t₂)) * dist b b' :=
    (mul_le_of_le_one_left (abs_nonneg _) t1).trans
      (hl'.trans (mul_le_mul_of_nonneg_left d1 (by positivity)))
  have s3 : (2 + 1 / (t₃ - t₂)) * dist b b' = dist b b' + (1 + 1 / (t₃ - t₂)) * dist b b' := by
    ring
  change _ ≤ (2 + 1 / (t₃ - t₂)) * dist b b'
  linarith

theorem tent_pos_iff {x : ℝ} : 0 < tent x ↔ |x| < 1 := by
  unfold tent
  constructor
  · intro h; by_contra h'; push Not at h'
    have : max 0 (1 - |x|) = 0 := max_eq_left (by linarith)
    linarith
  · intro h; exact lt_max_of_lt_right (by linarith)

/-- **Injectivity of the core for a generic segment rail.** See the module docstring. -/
theorem exists_bad_core_inj [FiniteDimensional ℝ V] {α βs nf : ℝ → V} {κ μ t₂ t₃ : ℝ}
    (h0 : 0 ≤ t₂) (h₂₃ : t₂ < t₃) (h₃ : t₃ < 1 - t₃) {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    {L : ℝ≥0} (hW : LipschitzOnWith L (railW 3 (coreRail α βs nf κ μ t₂ t₃ 0 0)) S)
    (hR : InjOn (railW 3 (coreRail α βs nf κ μ t₂ t₃ 0 0))
      {b | b ∈ S ∧ (tent (b.2 - 1) = 0 ∨ b.1 ≤ t₂ ∨ 1 - t₂ ≤ b.1)})
    (hX : ∀ b ∈ S, ∀ b' ∈ S, b.1 ∈ Ioc t₂ t₃ → b'.1 ∈ Ioc t₂ t₃ → 0 < tent (b.2 - 1) →
      0 < tent (b'.2 - 1) →
      tent (b.2 - 1) * liftW t₂ t₃ b.1 = tent (b'.2 - 1) * liftW t₂ t₃ b'.1 →
      railW 3 (coreRail α βs nf κ μ t₂ t₃ 0 0) b = railW 3 (coreRail α βs nf κ μ t₂ t₃ 0 0) b' →
      b = b')
    (hY : ∀ b ∈ S, ∀ b' ∈ S, b.1 ∈ Ico (1 - t₃) (1 - t₂) → b'.1 ∈ Ico (1 - t₃) (1 - t₂) →
      0 < tent (b.2 - 1) → 0 < tent (b'.2 - 1) →
      tent (b.2 - 1) * liftW t₂ t₃ (1 - b.1) = tent (b'.2 - 1) * liftW t₂ t₃ (1 - b'.1) →
      railW 3 (coreRail α βs nf κ μ t₂ t₃ 0 0) b = railW 3 (coreRail α βs nf κ μ t₂ t₃ 0 0) b' →
      b = b')
    (hsep : ∀ t ∈ Ioo t₃ (1 - t₃),
      coreRail α βs nf κ μ t₂ t₃ 0 0 2 t ≠ coreRail α βs nf κ μ t₂ t₃ 0 0 0 t) (R : ℝ) :
    ∃ B : Set (V × V), dimH B ≤ (4 + finrank ℝ V : ℕ) ∧ ∀ π : V × V, ‖π‖ ≤ R → π ∉ B →
      InjOn (railW 3 (coreRail α βs nf κ μ t₂ t₃ π.1 π.2)) S := by
  have h₃' : t₃ ≤ 1 - t₃ := h₃.le
  have ht₃ : 0 ≤ t₃ := by linarith
  set W₀ := railW 3 (coreRail α βs nf κ μ t₂ t₃ 0 0) with hW₀
  set φ₁ : ℝ × ℝ → ℝ := fun b => tent (b.2 - 1) * lam₁ t₂ t₃ b.1 with hφ₁
  set φ₂ : ℝ × ℝ → ℝ := fun b => tent (b.2 - 1) * lam₂ t₂ t₃ b.1 with hφ₂
  have hl1 := lipschitzOnWith_phi h₂₃ (fun t t' => (abs_lam_sub_le h₂₃ ht₃ h₃' t t').1)
    (fun t => abs_le.2 ⟨by linarith [(lam_mem (t₂ := t₂) ht₃ h₃' t).1.1],
      (lam_mem ht₃ h₃' t).1.2⟩) S
  have hl2 := lipschitzOnWith_phi h₂₃ (fun t t' => (abs_lam_sub_le h₂₃ ht₃ h₃' t t').2)
    (fun t => abs_le.2 ⟨by linarith [(lam_mem (t₂ := t₂) ht₃ h₃' t).2.1],
      (lam_mem ht₃ h₃' t).2.2⟩) S
  -- the separation of the pairs with equal coefficients
  have hlpos : ∀ t, t₂ < t → t < 1 - t₂ → 0 < lam₁ t₂ t₃ t := fun t h1 h2 => by
    unfold lam₁ liftW
    refine lt_min (lt_max_of_lt_right (lt_min one_pos (div_pos (by linarith) (by linarith))))
      (lt_max_of_lt_right (lt_min one_pos (div_pos (by linarith) (by linarith))))
  have hrig : ∀ b : ℝ × ℝ, (tent (b.2 - 1) = 0 ∨ b.1 ≤ t₂ ∨ 1 - t₂ ≤ b.1) →
      φ₁ b = 0 ∧ φ₂ b = 0 := by
    intro b hb
    rcases hb with h | h | h
    · simp [hφ₁, hφ₂, h]
    · obtain ⟨e1, e2⟩ := lam_of_le h₂₃ h₃' (h.trans h₂₃.le)
      have : liftW t₂ t₃ b.1 = 0 := liftW_of_le h₂₃ h
      simp [hφ₁, hφ₂, e1, e2, this]
    · obtain ⟨e1, e2⟩ := lam_of_ge h₂₃ h₃' (by linarith)
      have : liftW t₂ t₃ (1 - b.1) = 0 := liftW_of_le h₂₃ (by linarith)
      simp [hφ₁, hφ₂, e1, e2, this]
  have hsep' : ∀ b ∈ S, ∀ b' ∈ S, b ≠ b' → φ₁ b = φ₁ b' → φ₂ b = φ₂ b' → W₀ b ≠ W₀ b' := by
    intro b hb b' hb' hne e1 e2 hWe
    by_cases hr : tent (b.2 - 1) = 0 ∨ b.1 ≤ t₂ ∨ 1 - t₂ ≤ b.1
    · -- the rigid part
      have hz := hrig b hr
      by_cases hr' : tent (b'.2 - 1) = 0 ∨ b'.1 ≤ t₂ ∨ 1 - t₂ ≤ b'.1
      · exact hne (hR ⟨hb, hr⟩ ⟨hb', hr'⟩ hWe)
      · push Not at hr'
        have : 0 < φ₁ b' := mul_pos (lt_of_le_of_ne (tent_nonneg _) (Ne.symm hr'.1))
          (hlpos b'.1 hr'.2.1 hr'.2.2)
        rw [← e1, hz.1] at this
        exact lt_irrefl _ this
    · push Not at hr
      by_cases hr' : tent (b'.2 - 1) = 0 ∨ b'.1 ≤ t₂ ∨ 1 - t₂ ≤ b'.1
      · have hz := hrig b' hr'
        have : 0 < φ₁ b := mul_pos (lt_of_le_of_ne (tent_nonneg _) (Ne.symm hr.1))
          (hlpos b.1 hr.2.1 hr.2.2)
        rw [e1, hz.1] at this
        exact lt_irrefl _ this
      push Not at hr'
      have tp : 0 < tent (b.2 - 1) := lt_of_le_of_ne (tent_nonneg _) (Ne.symm hr.1)
      have tp' : 0 < tent (b'.2 - 1) := lt_of_le_of_ne (tent_nonneg _) (Ne.symm hr'.1)
      have hφ1 : 0 < φ₁ b := mul_pos tp (hlpos b.1 hr.2.1 hr.2.2)
      -- `φ₂ = ρ φ₁` with the ratio `ρ` of the region
      have hratio : ∀ c : ℝ × ℝ, t₂ < c.1 → c.1 < 1 - t₂ →
          (c.1 ≤ t₃ ∧ φ₂ c = 0) ∨ (t₃ < c.1 ∧ c.1 < 1 - t₃ ∧ φ₂ c = (c.1 - t₃) * φ₁ c) ∨
            (1 - t₃ ≤ c.1 ∧ φ₂ c = (1 - 2 * t₃) * φ₁ c) := by
        intro c h1 h2
        rcases le_or_gt c.1 t₃ with h | h
        · left; exact ⟨h, by simp [hφ₂, (lam_of_le h₂₃ h₃' h).2]⟩
        rcases lt_or_ge c.1 (1 - t₃) with h' | h'
        · right; left
          obtain ⟨f1, f2⟩ := lam_mid h₂₃ h.le h'.le
          exact ⟨h, h', by simp only [hφ₁, hφ₂, f1, f2]; ring⟩
        · right; right
          obtain ⟨f1, f2⟩ := lam_of_ge h₂₃ h₃' h'
          exact ⟨h', by simp only [hφ₁, hφ₂, f1, f2]; ring⟩
      have hd : 0 < 1 - 2 * t₃ := by linarith
      rcases hratio b hr.2.1 hr.2.2 with ⟨hX1, hX2⟩ | ⟨hM1, hM2, hM3⟩ | ⟨hY1, hY2⟩ <;>
        rcases hratio b' hr'.2.1 hr'.2.2 with ⟨hX1', hX2'⟩ | ⟨hM1', hM2', hM3'⟩ | ⟨hY1', hY2'⟩
      · -- both near `X`
        apply hne
        refine hX b hb b' hb' ⟨hr.2.1, hX1⟩ ⟨hr'.2.1, hX1'⟩ tp tp' ?_ hWe
        have f := (lam_of_le h₂₃ h₃' hX1).1
        have f' := (lam_of_le h₂₃ h₃' hX1').1
        simpa only [hφ₁, f, f'] using e1
      · rw [e2, hM3', ← e1] at hX2
        nlinarith [mul_pos (sub_pos.2 hM1') hφ1]
      · rw [e2, hY2', ← e1] at hX2
        nlinarith [mul_pos hd hφ1]
      · rw [hM3, hX2'] at e2
        nlinarith [mul_pos (sub_pos.2 hM1) hφ1]
      · -- both in the middle: `t = t'`, `σ' = 2 - σ`
        have ht : b.1 = b'.1 := by
          rw [hM3, hM3', ← e1] at e2
          have := mul_right_cancel₀ hφ1.ne' e2
          linarith
        have htt : tent (b.2 - 1) = tent (b'.2 - 1) := by
          have f := (lam_mid h₂₃ hM1.le hM2.le).1
          have f' := (lam_mid h₂₃ hM1'.le hM2'.le).1
          simpa only [hφ₁, f, f', mul_one] using e1
        have hσ : |b.2 - 1| < 1 := tent_pos_iff.1 tp
        have hσ' : |b'.2 - 1| < 1 := tent_pos_iff.1 tp'
        have habs : |b.2 - 1| = |b'.2 - 1| := by
          unfold tent at htt
          rw [max_eq_right (by linarith), max_eq_right (by linarith)] at htt
          linarith
        have hσne : b.2 ≠ b'.2 := fun h => hne (Prod.ext ht h)
        have hsum : b.2 + b'.2 = 2 := by
          rcases abs_eq_abs.1 habs with h | h
          · exact absurd (by linarith) hσne
          · linarith
        rw [abs_lt] at hσ hσ'
        -- the core at `(t, σ)` and `(t, 2 - σ)`
        set t := b.1
        have hA := hsep t ⟨hM1, hM2⟩
        set A := coreRail α βs nf κ μ t₂ t₃ 0 0 with hAdef
        have key : ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → W₀ (t, s) = W₀ (t, 2 - s) → s = 1 := by
          intro s hs hWs
          have w1 := railW_band (n := 3) (j := 0) (by norm_num) A t (σ := s)
            (by rw [Nat.cast_zero, zero_add]; exact hs)
          have w2 := railW_band (n := 3) (j := 1) (by norm_num) A t (σ := 2 - s)
            (by rw [Nat.cast_one]; constructor <;> linarith [hs.1, hs.2])
          simp only [Nat.cast_zero, Nat.cast_one, sub_zero] at w1 w2
          rw [hW₀, w1, w2] at hWs
          simp only [railU] at hWs
          have : (1 - s) • (A 0 t - A 2 t) = 0 := by
            rw [← sub_eq_zero.2 hWs]; module
          rcases smul_eq_zero.1 this with h | h
          · linarith
          · exact absurd (sub_eq_zero.1 h).symm hA
        rcases le_total b.2 1 with h | h
        · have hb2 : b' = (t, 2 - b.2) := Prod.ext ht.symm (by linarith)
          have hb1 : b = (t, b.2) := rfl
          have := key b.2 ⟨by linarith, h⟩ (by rw [← hb1, ← hb2]; exact hWe)
          exact hσne (by linarith)
        · have hb2 : b = (t, 2 - b'.2) := Prod.ext rfl (by linarith)
          have hb1 : b' = (t, b'.2) := Prod.ext ht.symm rfl
          have := key b'.2 ⟨by linarith, by linarith⟩ (by rw [← hb1, ← hb2]; exact hWe.symm)
          exact hσne (by linarith)
      · rw [hM3, hY2', ← e1] at e2
        have := mul_right_cancel₀ hφ1.ne' e2
        linarith
      · rw [hY2, hX2'] at e2
        nlinarith [mul_pos hd hφ1]
      · rw [hY2, hM3', ← e1] at e2
        have := mul_right_cancel₀ hφ1.ne' e2
        linarith
      · -- both near `Y`
        apply hne
        refine hY b hb b' hb' ⟨hY1, hr.2.2⟩ ⟨hY1', hr'.2.2⟩ tp tp' ?_ hWe
        have f := (lam_of_ge h₂₃ h₃' hY1).1
        have f' := (lam_of_ge h₂₃ h₃' hY1').1
        simpa only [hφ₁, f, f'] using e1
  obtain ⟨B, hB, hπ⟩ := exists_bad_injOn (L := max L (max ⟨2 + 1 / (t₃ - t₂), _⟩
    ⟨2 + 1 / (t₃ - t₂), _⟩)) hS (hW.weaken (le_max_left _ _))
    (hl1.weaken (le_max_of_le_right (le_max_left _ _)))
    (hl2.weaken (le_max_of_le_right (le_max_right _ _))) hsep' R
  refine ⟨B, hB, fun π hR hπB => ?_⟩
  intro b hb b' hb' h
  rw [railW_coreRail_eq_famW α βs nf h₂₃ h₃', railW_coreRail_eq_famW α βs nf h₂₃ h₃'] at h
  exact hπ π hR hπB hb hb' h

end InjMove

end TopComb

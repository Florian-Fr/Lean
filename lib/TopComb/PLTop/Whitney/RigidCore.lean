module

public import TopComb.PLTop.Whitney.CoreInj
public import TopComb.PLTop.Whitney.RailLift

@[expose] public section

/-!
# The rigid part of the core

The core of the injective Whitney move (`PLTop/Whitney/InjStatement.lean`) is the rail surface
`railW 3` of the rails `coreRail α βs nf κ μ t₂ t₃ c' e'` (`PLTop/Whitney/CoreRails.lean`), with
`βs = β ∘ s`, `nf = N ∘ s` for the slab `Ψ(x, y) = β x + y N x` along `G`. Its rigid part (the
arc `σ = 0`, the slab band `σ ∈ [2, 3]` and the planar ends `t ≤ t₂`, `t ≥ 1 - t₂`) does not
depend on the parameter `π = (c', e')`. Here it is written in global coordinates: the rail surface
`Θ = railW 3 (globRail s z μ)` of the planar rails `(0, -t)` near `X`, `(1, t - 1)` near `Y`,
`(s t, z t)` and `(s t, z t + 2μ)` (`z` the depth), which is injective (`injOn_globCore`: the
planar core near each end, `injOn_planarCore`, and the first coordinate separates the two halves).
Every rigid point off the arc is `Ψ(Θ b)` (the planar ends are affine pieces of the slab), and the
arc meets the slab only at `Ψ(Θ(t, 0))`. So:

* `exists_bad_core_inj_slab`: given the injectivity of the arc `α` and of the thin slab `Ψ`, and
  that `α` meets the slab only at its planar ends, the core is injective on a compact set for `π`
  outside a set of dimension `≤ 4 + dim V` (`exists_bad_core_inj`, whose three separation
  hypotheses are proved here: the rigid part, the two lift regions and `A₂ ≠ α` in the middle).
-/

noncomputable section

open Set Metric Module

namespace TopComb

namespace InjMove

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem railW_congr {n : ℕ} {A A' : ℕ → ℝ → V} {b : ℝ × ℝ} (h : ∀ i ≤ n, A i b.1 = A' i b.1) :
    railW n A b = railW n A' b := by
  unfold railW
  exact Finset.sum_congr rfl fun i hi => by
    rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]

/-! ### Global coordinates -/

/-- The linear part of the mirror `(x, y) ↦ (1 - x, y)`. -/
def mirL : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (-LinearMap.fst ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ)

/-- The mirror `(x, y) ↦ (1 - x, y)`. -/
def mir (k : ℝ × ℝ) : ℝ × ℝ := ((1 : ℝ), (0 : ℝ)) + mirL k

theorem mir_apply (k : ℝ × ℝ) : mir k = (1 - k.1, k.2) := by
  simp [mir, mirL, sub_eq_add_neg]

theorem mir_mir (k : ℝ × ℝ) : mir (mir k) = k := by
  rw [mir_apply, mir_apply]; ext <;> simp

/-- The arc in global coordinates: `(0, -t)` near `X`, `(1, t - 1)` near `Y`. -/
def endR (t : ℝ) : ℝ × ℝ := if t ≤ 1 / 2 then (0, -t) else (1, t - 1)

/-- The rails of the rigid part in global coordinates. -/
def globRail (s z : ℝ → ℝ) (μ : ℝ) (i : ℕ) (t : ℝ) : ℝ × ℝ :=
  match i with
  | 0 => endR t
  | 1 => (1 / 2 : ℝ) • (endR t + (s t, z t))
  | 2 => (s t, z t)
  | _ => (s t, z t + 2 * μ)

theorem globCore_zero (s z : ℝ → ℝ) (μ t : ℝ) : railW 3 (globRail s z μ) (t, 0) = endR t := by
  have := railW_nat (n := 3) (j := 0) (by norm_num) (globRail s z μ) t
  simpa [globRail] using this

theorem globCore_high (s z : ℝ → ℝ) (μ t : ℝ) {σ : ℝ} (hσ : σ ∈ Icc (2 : ℝ) 3) :
    railW 3 (globRail s z μ) (t, σ) = (s t, z t + 2 * μ * (σ - 2)) := by
  rw [railW_band (j := 2) (by norm_num) _ t (by norm_num; exact hσ), railU]
  simp only [globRail, Nat.cast_ofNat]
  ext <;> simp; ring

section Planar

variable {R : ℕ → ℝ → ℝ × ℝ} {I : Set ℝ} {s z : ℝ → ℝ} {μ : ℝ}

theorem planarCore_bounds (hR0 : ∀ t ∈ I, R 0 t = (0, -t)) (hR2 : ∀ t ∈ I, R 2 t = (s t, z t))
    (hR3 : ∀ t ∈ I, R 3 t = (s t, z t + 2 * μ))
    (hR1 : ∀ t ∈ I, R 1 t = (1 / 2 : ℝ) • (R 0 t + R 2 t)) (hμ : 0 ≤ μ) {t : ℝ} (ht : t ∈ I)
    (hs0 : 0 ≤ s t) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 3) :
    (railW 3 R (t, σ)).1 ∈ Icc 0 (s t) ∧ |(railW 3 R (t, σ)).2| ≤ |t| + |z t| + 2 * μ := by
  have a1 := neg_abs_le t
  have a2 := le_abs_self t
  have a3 := neg_abs_le (z t)
  have a4 := le_abs_self (z t)
  rcases le_total σ 2 with h | h
  · rw [planarCore_low hR0 hR2 hR1 ht ⟨hσ.1, h⟩]
    have w0 : 0 ≤ σ / 2 := by linarith [hσ.1]
    have w1 : σ / 2 ≤ 1 := by linarith
    refine ⟨⟨mul_nonneg w0 hs0, mul_le_of_le_one_left hs0 w1⟩, abs_le.2 ⟨?_, ?_⟩⟩
    · nlinarith [mul_le_mul_of_nonneg_left a3 w0, mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 w1)]
    · nlinarith [mul_le_mul_of_nonneg_left a4 w0, mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 w1)]
  · rw [planarCore_high hR2 hR3 ht ⟨h, hσ.2⟩]
    refine ⟨⟨hs0, le_rfl⟩, abs_le.2 ⟨?_, ?_⟩⟩
    · nlinarith [hσ.2, abs_nonneg t]
    · nlinarith [hσ.2, abs_nonneg t]

end Planar

/-- The rail surface of the mirrored rails near `Y`. -/
theorem globCore_mir (s z : ℝ → ℝ) (μ t : ℝ) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 3) :
    railW 3 (globRail s z μ) (t, σ) =
      mir (railW 3 (fun i t' => mir (globRail s z μ i (1 - t'))) (1 - t, σ)) := by
  have e : railW 3 (globRail s z μ) (t, σ) =
      railW 3 (fun i t'' => ((1 : ℝ), (0 : ℝ)) +
        mirL ((fun i t' => mir (globRail s z μ i (1 - t'))) i (1 - t''))) (t, σ) :=
    railW_congr fun i _ => by
      change _ = mir (mir _)
      rw [mir_mir, sub_sub_cancel]
  rw [e, railW_affine (by norm_num) _ mirL _ (b := (t, σ)) (by simpa using hσ)]
  rfl

/-- **The global coordinates of the rigid part are injective.** -/
theorem injOn_globCore {s z : ℝ → ℝ} {μ a b : ℝ} (hμ : 0 < μ) (ha : a ≤ 0) (hb : 1 ≤ b)
    (hs : StrictMonoOn s (Icc a b)) (hs01 : ∀ t ∈ Icc a b, 0 < s t ∧ s t < 1)
    (hzX : AntitoneOn z (Icc a (1 / 2))) (hzY : MonotoneOn z (Icc (1 / 2) b))
    (hzX' : ∀ t ∈ Icc a (1 / 2), 0 < z t + t) (hzY' : ∀ t ∈ Icc (1 / 2) b, 0 < z t + (1 - t)) :
    InjOn (railW 3 (globRail s z μ)) (Icc a b ×ˢ Icc 0 3) ∧
      ∀ t ∈ Icc a b, ∀ σ ∈ Icc (0 : ℝ) 3,
        (t ≤ 1 / 2 → (railW 3 (globRail s z μ) (t, σ)).1 ∈ Icc 0 (s t) ∧
          |(railW 3 (globRail s z μ) (t, σ)).2| ≤ |t| + |z t| + 2 * μ) ∧
        (1 / 2 < t → (railW 3 (globRail s z μ) (t, σ)).1 ∈ Icc (s t) 1 ∧
          |(railW 3 (globRail s z μ) (t, σ)).2| ≤ |1 - t| + |z t| + 2 * μ) := by
  -- the half near `X`
  have hIab : Icc a (1 / 2 : ℝ) ⊆ Icc a b := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have hR0 : ∀ t ∈ Icc a (1 / 2 : ℝ), globRail s z μ 0 t = (0, -t) := fun t ht => by
    simp only [globRail, endR, ht.2, ↓reduceIte]
  have hR1 : ∀ t ∈ Icc a (1 / 2 : ℝ), globRail s z μ 1 t =
      (1 / 2 : ℝ) • (globRail s z μ 0 t + globRail s z μ 2 t) := fun t ht => rfl
  have hR2 : ∀ t ∈ Icc a (1 / 2 : ℝ), globRail s z μ 2 t = (s t, z t) := fun _ _ => rfl
  have hR3 : ∀ t ∈ Icc a (1 / 2 : ℝ), globRail s z μ 3 t = (s t, z t + 2 * μ) := fun _ _ => rfl
  have hXinj := injOn_planarCore hR0 hR2 hR3 hR1 hμ (hs.mono hIab)
    (fun t ht => (hs01 t (hIab ht)).1) hzX hzX'
  -- the half near `Y`, mirrored
  set R' : ℕ → ℝ → ℝ × ℝ := fun i t' => mir (globRail s z μ i (1 - t')) with hR'
  have hI' : ∀ t' ∈ Ico (1 - b) (1 / 2 : ℝ), 1 - t' ∈ Icc a b ∧ 1 - t' ∈ Icc (1 / 2 : ℝ) b ∧
      ¬ (1 - t' ≤ 1 / 2) := fun t' ht' =>
    ⟨⟨by linarith [ht'.2], by linarith [ht'.1]⟩, ⟨by linarith [ht'.2], by linarith [ht'.1]⟩,
      by linarith [ht'.2]⟩
  have hmid : ∀ e w : ℝ × ℝ, mir ((1 / 2 : ℝ) • (e + w)) = (1 / 2 : ℝ) • (mir e + mir w) := by
    intro e w; simp only [mir_apply]; ext <;> simp <;> ring
  have hR0' : ∀ t' ∈ Ico (1 - b) (1 / 2 : ℝ), R' 0 t' = (0, -t') := fun t' ht' => by
    simp only [hR', globRail, endR, (hI' t' ht').2.2, ↓reduceIte, mir_apply]
    ext <;> simp
  have hR1' : ∀ t' ∈ Ico (1 - b) (1 / 2 : ℝ), R' 1 t' = (1 / 2 : ℝ) • (R' 0 t' + R' 2 t') :=
    fun t' _ => hmid _ _
  have hR2' : ∀ t' ∈ Ico (1 - b) (1 / 2 : ℝ),
      R' 2 t' = ((fun t' => 1 - s (1 - t')) t', (fun t' => z (1 - t')) t') := fun t' _ => by
    show mir (globRail s z μ 2 (1 - t')) = _
    rw [mir_apply]; rfl
  have hR3' : ∀ t' ∈ Ico (1 - b) (1 / 2 : ℝ),
      R' 3 t' = ((fun t' => 1 - s (1 - t')) t', (fun t' => z (1 - t')) t' + 2 * μ) :=
    fun t' _ => by
      show mir (globRail s z μ 3 (1 - t')) = _
      rw [mir_apply]; rfl
  have hs' : StrictMonoOn (fun t' => 1 - s (1 - t')) (Ico (1 - b) (1 / 2 : ℝ)) :=
    fun t₁ h₁ t₂ h₂ h => by
      have := hs (hI' t₂ h₂).1 (hI' t₁ h₁).1 (by linarith)
      linarith
  have hYinj := injOn_planarCore hR0' hR2' hR3' hR1' hμ hs'
    (fun t' ht' => by linarith [(hs01 _ (hI' t' ht').1).2])
    (fun t₁ h₁ t₂ h₂ h => hzY (hI' t₂ h₂).2.1 (hI' t₁ h₁).2.1 (by linarith))
    (fun t' ht' => by have := hzY' _ (hI' t' ht').2.1; linarith)
  have hYb : ∀ t ∈ Icc a b, 1 / 2 < t → ∀ σ ∈ Icc (0 : ℝ) 3,
      railW 3 (globRail s z μ) (t, σ) = mir (railW 3 R' (1 - t, σ)) ∧
      (railW 3 R' (1 - t, σ)).1 ∈ Icc 0 (1 - s t) ∧
      |(railW 3 R' (1 - t, σ)).2| ≤ |1 - t| + |z t| + 2 * μ := by
    intro t ht h σ hσ
    have h1 : 1 - t ∈ Ico (1 - b) (1 / 2 : ℝ) := ⟨by linarith [ht.2], by linarith⟩
    have hb' := planarCore_bounds hR0' hR2' hR3' hR1' hμ.le h1
      (by simp only [sub_sub_cancel]; linarith [(hs01 t ht).2]) hσ
    simp only [sub_sub_cancel] at hb'
    exact ⟨globCore_mir s z μ t hσ, hb'⟩
  have hXb : ∀ t ∈ Icc a b, t ≤ 1 / 2 → ∀ σ ∈ Icc (0 : ℝ) 3,
      (railW 3 (globRail s z μ) (t, σ)).1 ∈ Icc 0 (s t) ∧
        |(railW 3 (globRail s z μ) (t, σ)).2| ≤ |t| + |z t| + 2 * μ := fun t ht h σ hσ =>
    planarCore_bounds hR0 hR2 hR3 hR1 hμ.le ⟨ht.1, h⟩ (hs01 t ht).1.le hσ
  refine ⟨?_, fun t ht σ hσ => ⟨fun h => hXb t ht h σ hσ, fun h => ?_⟩⟩
  · rintro ⟨t, σ⟩ ⟨ht, hσ⟩ ⟨t', σ'⟩ ⟨ht', hσ'⟩ he
    simp only at ht hσ ht' hσ' he
    rcases le_or_gt t (1 / 2) with h | h <;> rcases le_or_gt t' (1 / 2) with h' | h'
    · exact hXinj ⟨⟨ht.1, h⟩, hσ⟩ ⟨⟨ht'.1, h'⟩, hσ'⟩ he
    · have e1 := (hXb t ht h σ hσ).1.2
      obtain ⟨e, e2, -⟩ := hYb t' ht' h' σ' hσ'
      have := hs ht ht' (by linarith)
      have := congrArg Prod.fst he
      rw [e, mir_apply] at this
      simp only at this
      linarith [e2.2]
    · have e1 := (hXb t' ht' h' σ' hσ').1.2
      obtain ⟨e, e2, -⟩ := hYb t ht h σ hσ
      have := hs ht' ht (by linarith)
      have := congrArg Prod.fst he
      rw [e, mir_apply] at this
      simp only at this
      linarith [e2.2]
    · obtain ⟨e, -, -⟩ := hYb t ht h σ hσ
      obtain ⟨e', -, -⟩ := hYb t' ht' h' σ' hσ'
      rw [e, e'] at he
      have := @hYinj (1 - t, σ) ⟨⟨by linarith [ht.2], by linarith⟩, hσ⟩
        (1 - t', σ') ⟨⟨by linarith [ht'.2], by linarith⟩, hσ'⟩
        (by rw [← mir_mir (railW 3 R' _), he, mir_mir])
      simp only [Prod.mk.injEq] at this
      rw [Prod.mk.injEq]; exact ⟨by linarith [this.1], this.2⟩
  · obtain ⟨e, e2, e3⟩ := hYb t ht h σ hσ
    rw [e, mir_apply]
    exact ⟨⟨by linarith [e2.2], by linarith [e2.1]⟩, e3⟩

/-! ### The depth -/

theorem depth_eq_max_lo {κ μ t : ℝ} (ht : t ≤ 1 - (κ + μ)) :
    depth κ μ t = max (κ - t) (-μ) := by
  unfold depth
  split_ifs with h1
  · exact (max_eq_left (by linarith)).symm
  · exact (max_eq_right (by linarith)).symm

theorem depth_eq_max_hi {κ μ t : ℝ} (hκμ : κ + μ ≤ 1 - (κ + μ)) (ht : κ + μ ≤ t) :
    depth κ μ t = max (-μ) (t - (1 - κ)) := by
  unfold depth
  split_ifs with h1 h2
  · rw [max_eq_left (by linarith)]; linarith
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith)]

theorem abs_depth_le {κ μ a b t : ℝ} (hκ : 0 ≤ κ) (hμ : 0 ≤ μ) (ha : a ≤ 0) (ht : t ∈ Icc a b) :
    |depth κ μ t| ≤ max (-a) (b - 1) + κ + μ := by
  have m1 := le_max_left (-a) (b - 1)
  have m2 := le_max_right (-a) (b - 1)
  unfold depth
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [ht.1, ht.2]

theorem planeL_inj {g n : V} (h : ∀ x y : ℝ, x • g + y • n = 0 → x = 0 ∧ y = 0)
    {u u' : ℝ × ℝ} (e : planeL g n u = planeL g n u') : u = u' := by
  have e' : (u.1 - u'.1) • g + (u.2 - u'.2) • n = planeL g n u - planeL g n u' := by
    rw [planeL_apply, planeL_apply]; module
  rw [e, sub_self] at e'
  obtain ⟨h1, h2⟩ := h _ _ e'
  exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)

theorem eq_two_le_of_tent {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 3) (h0 : σ ≠ 0)
    (ht : tent (σ - 1) = 0) : σ ∈ Icc (2 : ℝ) 3 := by
  have : ¬ |σ - 1| < 1 := fun h => by rw [← tent_pos_iff, ht] at h; exact lt_irrefl _ h
  rw [abs_lt] at this
  push Not at this
  refine ⟨?_, hσ.2⟩
  by_contra h2
  have := this (by linarith [lt_of_le_of_ne hσ.1 (Ne.symm h0)])
  linarith

/-- **Injectivity of the core, from the rigid part.** The core `railW 3 (coreRail …)` of the
injective Whitney move, with the slab rails `βs = β ∘ s`, `nf = N ∘ s` of a slab
`Ψ(x, y) = β x + y N x` that is affine near its ends (`X + x g + y n₀`, `Y + (1 - x) g_Y + y n₁`),
and the arc `α` planar there (`X - t n₀`, `Y + (t - 1) n₁`): if `α` and the thin slab are injective
and `α` meets the slab only at its ends (`Ψ(endR t)`), then the core is injective on a compact `S`
for `π` outside a set of dimension `≤ 4 + dim V`. -/
theorem exists_bad_core_inj_slab [FiniteDimensional ℝ V] {α βs nf β N : ℝ → V} {s : ℝ → ℝ}
    {κ μ t₂ t₃ a b x₁ M : ℝ} {X Y g n₀ gY n₁ : V} (hκ : 0 < κ) (hμ : 0 < μ)
    (hκt : κ + μ ≤ t₂) (h₂₃ : t₂ < t₃) (h₃ : t₃ < 1 / 2) (ha : a ≤ 0) (hb : 1 ≤ b)
    (hs : StrictMonoOn s (Icc a b)) (hs01 : ∀ t ∈ Icc a b, 0 < s t ∧ s t < 1)
    (hsX : ∀ t ∈ Icc a t₃, s t ≤ x₁) (hsY : ∀ t ∈ Icc (1 - t₃) b, 1 - x₁ ≤ s t)
    (hβs : ∀ t, βs t = β (s t)) (hnf : ∀ t, nf t = N (s t))
    (hβX : ∀ x ∈ Icc 0 x₁, β x = X + x • g ∧ N x = n₀)
    (hβY : ∀ x ∈ Icc (1 - x₁) 1, β x = Y + (1 - x) • gY ∧ N x = n₁)
    (hαX : ∀ t ∈ Icc a t₃, α t = X + (-t) • n₀) (hαY : ∀ t ∈ Icc (1 - t₃) b, α t = Y + (t - 1) • n₁)
    (hgn : ∀ x y : ℝ, x • g + y • n₀ = 0 → x = 0 ∧ y = 0)
    (hgnY : ∀ x y : ℝ, x • gY + y • n₁ = 0 → x = 0 ∧ y = 0)
    (hM : 2 * max (-a) (b - 1) + t₃ + κ + 3 * μ ≤ M) (hα : InjOn α (Icc a b))
    (hΨ : InjOn (fun k : ℝ × ℝ => β k.1 + k.2 • N k.1) (Icc 0 1 ×ˢ Icc (-M) M))
    (hαΨ : ∀ t ∈ Icc a b, ∀ k ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-M) M, α t = β k.1 + k.2 • N k.1 →
      k = endR t)
    {S : Set (ℝ × ℝ)} (hS : IsCompact S) (hSab : S ⊆ Icc a b ×ˢ Icc 0 3) {L : NNReal}
    (hW : LipschitzOnWith L (railW 3 (coreRail α βs nf κ μ t₂ t₃ 0 0)) S) (R : ℝ) :
    ∃ B : Set (V × V), dimH B ≤ (4 + finrank ℝ V : ℕ) ∧ ∀ π : V × V, ‖π‖ ≤ R → π ∉ B →
      InjOn (railW 3 (coreRail α βs nf κ μ t₂ t₃ π.1 π.2)) S := by
  have hκμ : κ + μ ≤ 1 - (κ + μ) := by linarith
  have m1 := le_max_left (-a) (b - 1)
  have m2 := le_max_right (-a) (b - 1)
  -- the depth
  have hzX : AntitoneOn (depth κ μ) (Icc a (1 / 2)) := fun t₁ h₁ t₂' h₂ h => by
    rw [depth_eq_max_lo (t := t₁) (by linarith [h₁.2]),
      depth_eq_max_lo (t := t₂') (by linarith [h₂.2])]
    exact max_le_max (by linarith) le_rfl
  have hzY : MonotoneOn (depth κ μ) (Icc (1 / 2) b) := fun t₁ h₁ t₂' h₂ h => by
    rw [depth_eq_max_hi (t := t₁) hκμ (by linarith [h₁.1]),
      depth_eq_max_hi (t := t₂') hκμ (by linarith [h₂.1])]
    exact max_le_max le_rfl (by linarith)
  have hzX' : ∀ t ∈ Icc a (1 / 2), 0 < depth κ μ t + t := fun t ht => by
    rw [depth_eq_max_lo (by linarith [ht.2])]
    linarith [le_max_left (κ - t) (-μ)]
  have hzY' : ∀ t ∈ Icc (1 / 2) b, 0 < depth κ μ t + (1 - t) := fun t ht => by
    rw [depth_eq_max_hi hκμ (by linarith [ht.1])]
    linarith [le_max_right (-μ) (t - (1 - κ))]
  have hzb : ∀ t ∈ Icc a b, |depth κ μ t| ≤ max (-a) (b - 1) + κ + μ := fun t ht =>
    abs_depth_le hκ.le hμ.le ha ht
  obtain ⟨hΘ, hΘb⟩ := injOn_globCore hμ ha hb hs hs01 hzX hzY hzX' hzY'
  set Θ := railW 3 (globRail s (depth κ μ) μ) with hΘdef
  set W₀ := railW 3 (coreRail α βs nf κ μ t₂ t₃ 0 0) with hW₀
  set Ψ : ℝ × ℝ → V := fun k => β k.1 + k.2 • N k.1 with hΨdef
  have hsI : ∀ t ∈ Icc a b, s t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨(hs01 t ht).1.le, (hs01 t ht).2.le⟩
  -- the slab band
  have hA : ∀ t σ, σ ∈ Icc (2 : ℝ) 3 → W₀ (t, σ) = Ψ (Θ (t, σ)) := by
    intro t σ hσ
    rw [hΘdef, globCore_high s _ μ t hσ, hW₀,
      railW_band (j := 2) (by norm_num) _ t (by norm_num; exact hσ), railU]
    simp only [coreRail, hβs, hnf, hΨdef, Nat.cast_ofNat]
    module
  -- the end near `X`
  set νX : V := -((1 / 2 : ℝ) • (α t₃ + (βs t₃ + depth κ μ t₃ • nf t₃))) with hνX
  have hB : ∀ t ∈ Icc a t₃, ∀ σ ∈ Icc (0 : ℝ) 3, W₀ (t, σ) =
      X + planeL g n₀ (Θ (t, σ)) + (tent (σ - 1) * liftW t₂ t₃ t) • νX := by
    intro t ht σ hσ
    have ht' : t ≤ 1 / 2 := by linarith [ht.2]
    have htI : t ∈ Icc a b := ⟨ht.1, by linarith [ht.2]⟩
    have hx : s t ∈ Icc 0 x₁ := ⟨(hs01 t htI).1.le, hsX t ht⟩
    have eα : α t = X + planeL g n₀ (endR t) := by
      rw [hαX t ht]; simp only [endR, ht', ↓reduceIte, planeL_apply]; simp
    have e2 : βs t + depth κ μ t • nf t = X + planeL g n₀ (s t, depth κ μ t) := by
      rw [hβs, hnf, (hβX _ hx).1, (hβX _ hx).2, planeL_apply]; simp [add_assoc]
    have e3 : βs t + (depth κ μ t + 2 * μ) • nf t =
        X + planeL g n₀ (s t, depth κ μ t + 2 * μ) := by
      rw [hβs, hnf, (hβX _ hx).1, (hβX _ hx).2, planeL_apply]; simp [add_assoc]
    rw [hW₀, railW_congr (A' := liftRails X g n₀ νX (globRail s (depth κ μ) μ) (liftW t₂ t₃)),
      railW_lift (by norm_num) _ _ _ _ _ _ (by simpa using hσ)]
    intro i hi
    interval_cases i
    · simp only [coreRail, liftRails, globRail, eα]; simp
    · simp only [coreRail, liftRails, globRail, cRail, ht.2, ↓reduceIte]
      rw [eα, e2, map_smul, map_add, hνX]
      module
    · simp only [coreRail, liftRails, globRail, e2]; simp
    · simp only [coreRail, liftRails, globRail, e3]; simp
  -- the end near `Y`
  set νY : V := -((1 / 2 : ℝ) • (α (1 - t₃) + (βs (1 - t₃) + depth κ μ (1 - t₃) • nf (1 - t₃))))
    with hνY
  have hmid : ∀ e w : ℝ × ℝ, mir ((1 / 2 : ℝ) • (e + w)) = (1 / 2 : ℝ) • (mir e + mir w) := by
    intro e w; simp only [mir_apply]; ext <;> simp <;> ring
  have hC : ∀ t ∈ Icc (1 - t₃) b, ∀ σ ∈ Icc (0 : ℝ) 3, W₀ (t, σ) =
      Y + planeL gY n₁ (mir (Θ (t, σ))) + (tent (σ - 1) * liftW t₂ t₃ (1 - t)) • νY := by
    intro t ht σ hσ
    have ht' : ¬ t ≤ 1 / 2 := by linarith [ht.1]
    have htI : t ∈ Icc a b := ⟨by linarith [ht.1], ht.2⟩
    have hx : s t ∈ Icc (1 - x₁) 1 := ⟨hsY t ht, (hs01 t htI).2.le⟩
    have eα : α t = Y + planeL gY n₁ (mir (endR t)) := by
      rw [hαY t ht]; simp only [endR, ht', ↓reduceIte, mir_apply, planeL_apply]; simp
    have e2 : βs t + depth κ μ t • nf t = Y + planeL gY n₁ (mir (s t, depth κ μ t)) := by
      rw [hβs, hnf, (hβY _ hx).1, (hβY _ hx).2, mir_apply, planeL_apply]; simp [add_assoc]
    have e3 : βs t + (depth κ μ t + 2 * μ) • nf t =
        Y + planeL gY n₁ (mir (s t, depth κ μ t + 2 * μ)) := by
      rw [hβs, hnf, (hβY _ hx).1, (hβY _ hx).2, mir_apply, planeL_apply]; simp [add_assoc]
    have hmir : railW 3 (fun i t => mir (globRail s (depth κ μ) μ i t)) (t, σ) = mir (Θ (t, σ)) :=
      railW_affine (by norm_num) ((1 : ℝ), (0 : ℝ)) mirL _ (b := (t, σ)) (by simpa using hσ)
    rw [hW₀, railW_congr (A' := liftRails Y gY n₁ νY
        (fun i t => mir (globRail s (depth κ μ) μ i t)) (fun t => liftW t₂ t₃ (1 - t))),
      railW_lift (by norm_num) _ _ _ _ _ _ (by simpa using hσ), hmir]
    intro i hi
    interval_cases i
    · simp only [coreRail, liftRails, globRail, eα]; simp
    · simp only [coreRail, liftRails, globRail, cRail, (show ¬ t ≤ t₃ by linarith [ht.1]),
        ↓reduceIte]
      rw [eα, e2, hmid, map_smul, map_add, hνY]
      split_ifs with h1
      · have e : t = 1 - t₃ := le_antisymm h1 ht.1
        rw [show 1 - t = t₃ by linarith, liftW_of_ge h₂₃ le_rfl]
        subst e
        rw [eα, e2]
        module
      · module
    · simp only [coreRail, liftRails, globRail, e2]; simp
    · simp only [coreRail, liftRails, globRail, e3]; simp
  have hK : ∀ k : ℝ × ℝ, k.1 ∈ Icc (0 : ℝ) 1 → |k.2| ≤ M → k ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-M) M :=
    fun k h1 h2 => ⟨h1, abs_le.1 h2⟩
  -- the rigid points off the arc are slab points
  have hWΨ : ∀ b ∈ S, (tent (b.2 - 1) = 0 ∨ b.1 ≤ t₂ ∨ 1 - t₂ ≤ b.1) → b.2 ≠ 0 →
      W₀ b = Ψ (Θ b) ∧ Θ b ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-M) M := by
    rintro ⟨t, σ⟩ hb hr h0
    obtain ⟨ht, hσ⟩ := hSab hb
    simp only at ht hσ hr h0 ⊢
    have hzt := hzb t ht
    rcases le_or_gt t t₂ with h | h
    · have htX : t ∈ Icc a t₃ := ⟨ht.1, by linarith⟩
      obtain ⟨hx, hy⟩ := (hΘb t ht σ hσ).1 (by linarith)
      have hx' : (Θ (t, σ)).1 ∈ Icc 0 x₁ := ⟨hx.1, hx.2.trans (hsX t htX)⟩
      refine ⟨?_, hK _ ⟨hx.1, hx.2.trans (hs01 t ht).2.le⟩ ?_⟩
      · rw [hB t htX σ hσ, liftW_of_le h₂₃ h, mul_zero, zero_smul, add_zero, hΨdef]
        simp only
        rw [(hβX _ hx').1, (hβX _ hx').2, planeL_apply, add_assoc]
      · have : |t| ≤ max (-a) (b - 1) + t₂ := abs_le.2 ⟨by linarith [ht.1], by linarith⟩
        linarith
    rcases le_or_gt (1 - t₂) t with h' | h'
    · have htY : t ∈ Icc (1 - t₃) b := ⟨by linarith, ht.2⟩
      obtain ⟨hx, hy⟩ := (hΘb t ht σ hσ).2 (by linarith)
      have hx' : (Θ (t, σ)).1 ∈ Icc (1 - x₁) 1 := ⟨(hsY t htY).trans hx.1, hx.2⟩
      refine ⟨?_, hK _ ⟨(hs01 t ht).1.le.trans hx.1, hx.2⟩ ?_⟩
      · rw [hC t htY σ hσ, liftW_of_le h₂₃ (by linarith), mul_zero, zero_smul, add_zero, hΨdef]
        simp only
        rw [(hβY _ hx').1, (hβY _ hx').2, planeL_apply, mir_apply, add_assoc]
      · have : |1 - t| ≤ max (-a) (b - 1) + t₂ := abs_le.2 ⟨by linarith [ht.2], by linarith⟩
        linarith
    have hσ2 := eq_two_le_of_tent hσ h0 (by
      rcases hr with hr | hr | hr
      · exact hr
      · exact absurd hr (not_le.2 h)
      · exact absurd hr (not_le.2 h'))
    refine ⟨hA t σ hσ2, ?_⟩
    rw [hΘdef, globCore_high s _ μ t hσ2]
    refine hK _ (hsI t ht) ?_
    have : 2 * μ * (σ - 2) ≤ 2 * μ := by nlinarith [hσ2.2]
    have : 0 ≤ 2 * μ * (σ - 2) := by nlinarith [hσ2.1]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg this]; linarith)
  have hW0 : ∀ t, W₀ (t, 0) = α t := fun t => by
    have := railW_nat (n := 3) (j := 0) (by norm_num) (coreRail α βs nf κ μ t₂ t₃ 0 0) t
    simpa [coreRail] using this
  have hΘ0 : ∀ t, Θ (t, 0) = endR t := fun t => globCore_zero s _ μ t
  have h03 : (0 : ℝ) ∈ Icc (0 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  -- the rigid part is injective
  have hR : InjOn W₀ {b | b ∈ S ∧ (tent (b.2 - 1) = 0 ∨ b.1 ≤ t₂ ∨ 1 - t₂ ≤ b.1)} := by
    rintro ⟨t, σ⟩ ⟨hb, hr⟩ ⟨t', σ'⟩ ⟨hb', hr'⟩ he
    have hbI := hSab hb
    have hbI' := hSab hb'
    by_cases h0 : σ = 0 <;> by_cases h0' : σ' = 0
    · subst h0; subst h0'
      rw [hW0, hW0] at he
      have e := hα hbI.1 hbI'.1 he
      simp only at e
      rw [e]
    · subst h0
      obtain ⟨e, hk⟩ := hWΨ _ hb' hr' h0'
      rw [hW0, e] at he
      have h1 := hαΨ t hbI.1 _ hk he
      rw [← hΘ0] at h1
      exact (hΘ hbI' ⟨hbI.1, h03⟩ h1).symm
    · subst h0'
      obtain ⟨e, hk⟩ := hWΨ _ hb hr h0
      rw [hW0, e] at he
      have h1 := hαΨ t' hbI'.1 _ hk he.symm
      rw [← hΘ0] at h1
      exact hΘ hbI ⟨hbI'.1, h03⟩ h1
    · obtain ⟨e, hk⟩ := hWΨ _ hb hr h0
      obtain ⟨e', hk'⟩ := hWΨ _ hb' hr' h0'
      rw [e, e'] at he
      exact hΘ hbI hbI' (hΨ hk hk' he)
  -- the two lift regions
  have hXs : ∀ b ∈ S, ∀ b' ∈ S, b.1 ∈ Ioc t₂ t₃ → b'.1 ∈ Ioc t₂ t₃ → 0 < tent (b.2 - 1) →
      0 < tent (b'.2 - 1) →
      tent (b.2 - 1) * liftW t₂ t₃ b.1 = tent (b'.2 - 1) * liftW t₂ t₃ b'.1 →
      W₀ b = W₀ b' → b = b' := by
    rintro ⟨t, σ⟩ hb ⟨t', σ'⟩ hb' h1 h1' - - hc he
    have hbI := hSab hb
    have hbI' := hSab hb'
    simp only at h1 h1' hc he
    rw [hB t ⟨hbI.1.1, h1.2⟩ σ hbI.2, hB t' ⟨hbI'.1.1, h1'.2⟩ σ' hbI'.2, hc] at he
    exact hΘ hbI hbI' (planeL_inj hgn (add_left_cancel (add_right_cancel he)))
  have hYs : ∀ b ∈ S, ∀ b' ∈ S, b.1 ∈ Ico (1 - t₃) (1 - t₂) → b'.1 ∈ Ico (1 - t₃) (1 - t₂) →
      0 < tent (b.2 - 1) → 0 < tent (b'.2 - 1) →
      tent (b.2 - 1) * liftW t₂ t₃ (1 - b.1) = tent (b'.2 - 1) * liftW t₂ t₃ (1 - b'.1) →
      W₀ b = W₀ b' → b = b' := by
    rintro ⟨t, σ⟩ hb ⟨t', σ'⟩ hb' h1 h1' - - hc he
    have hbI := hSab hb
    have hbI' := hSab hb'
    simp only at h1 h1' hc he
    rw [hC t ⟨h1.1, hbI.1.2⟩ σ hbI.2, hC t' ⟨h1'.1, hbI'.1.2⟩ σ' hbI'.2, hc] at he
    have e := planeL_inj hgnY (add_left_cancel (add_right_cancel he))
    exact hΘ hbI hbI' (by rw [← mir_mir (Θ (t, σ)), e, mir_mir])
  -- `A₂ ≠ α` in the middle
  have hsep : ∀ t ∈ Ioo t₃ (1 - t₃),
      coreRail α βs nf κ μ t₂ t₃ 0 0 2 t ≠ coreRail α βs nf κ μ t₂ t₃ 0 0 0 t := by
    intro t ht he
    have htI : t ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hk : (s t, depth κ μ t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-M) M :=
      hK _ (hsI t htI) (by linarith [hzb t htI])
    have he' : α t = β (s t) + depth κ μ t • N (s t) := by
      have e2 : coreRail α βs nf κ μ t₂ t₃ 0 0 2 t = βs t + depth κ μ t • nf t := rfl
      have e0 : coreRail α βs nf κ μ t₂ t₃ 0 0 0 t = α t := rfl
      rw [← e0, ← he, e2, hβs, hnf]
    have h1 := hαΨ t htI _ hk he'
    have hs1 := hs01 t htI
    unfold endR at h1
    split_ifs at h1 <;> rw [Prod.mk.injEq] at h1 <;> linarith [h1.1, hs1.1, hs1.2]
  exact exists_bad_core_inj (by linarith) h₂₃ (by linarith) hS hW hR hXs hYs hsep R

end InjMove

end TopComb

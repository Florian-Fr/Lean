module

public import TopComb.Spaces.Join
public import AdmissiblePrescribable.Spaces.Model

@[expose] public section

/-!
# The join `X * Y` is the classical join `X × Y × [0, 1] / ∼` (end of Blueprint App. A)

The classical join is the quotient of `X × Y × [0, 1]` by `(x, y, 0) ∼ (x, y', 0)` and
`(x, y, 1) ∼ (x', y, 1)`. The map `(x, y, t) ↦ ((1 - t) x, t y)` induces a homeomorphism onto the
join `Join ω₁ ω₂ X Y` of Blueprint §3.3 for compact nonempty `X`, `Y`
(`ClassicalJoin.homeomorph`). The instance `classicalJoin_hocolim` is the case `𝓗 = X_{N,k₁} * Y`.
-/

noncomputable section

open unitInterval

namespace AdmissiblePrescribable
open TopComb

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]

/-- The relation of the classical join: at `t = 0` the `Y`-coordinate is forgotten, at `t = 1`
the `X`-coordinate. -/
def ClassicalJoinRel (X : Set E₁) (Y : Set E₂) (a b : X × Y × I) : Prop :=
  ((a.2.2 : ℝ) = 0 ∧ (b.2.2 : ℝ) = 0 ∧ a.1 = b.1) ∨
    ((a.2.2 : ℝ) = 1 ∧ (b.2.2 : ℝ) = 1 ∧ a.2.1 = b.2.1)

/-- The classical join `X × Y × [0, 1] / ∼`. -/
abbrev ClassicalJoin (X : Set E₁) (Y : Set E₂) : Type _ :=
  Quot (ClassicalJoinRel X Y)

namespace ClassicalJoin

variable {ω₁ : E₁ → ℝ} {ω₂ : E₂ → ℝ} {X : Set E₁} {Y : Set E₂}

/-- `(x, y, t) ↦ ((1 - t) x, t y)`. -/
def toJoinFun (a : X × Y × I) : E₁ × E₂ :=
  ((1 - (a.2.2 : ℝ)) • (a.1 : E₁), (a.2.2 : ℝ) • (a.2.1 : E₂))

theorem toJoinFun_rel {a b : X × Y × I} (h : ClassicalJoinRel X Y a b) :
    toJoinFun a = toJoinFun b := by
  rcases h with ⟨ha, hb, hx⟩ | ⟨ha, hb, hy⟩
  · simp [toJoinFun, ha, hb, hx]
  · simp [toJoinFun, ha, hb, hy]

variable (hω₁ : ∀ (c : ℝ) x, ω₁ (c • x) = c * ω₁ x) (hω₂ : ∀ (c : ℝ) y, ω₂ (c • y) = c * ω₂ y)
  (hX : ∀ x ∈ X, ω₁ x = 1) (hY : ∀ y ∈ Y, ω₂ y = 1)
include hω₁ hω₂ hX hY

/-- The map `X × Y × [0, 1] / ∼ → X * Y`. -/
def toJoin (z : ClassicalJoin X Y) : Join ω₁ ω₂ X Y :=
  Quot.lift (fun a => ⟨toJoinFun a, Join.mk_mem hω₁ hω₂ hX hY a.1.2 a.2.1.2 a.2.2.2.1 a.2.2.2.2⟩)
    (fun _ _ h => Subtype.ext (toJoinFun_rel h)) z

theorem toJoin_injective : Function.Injective (toJoin hω₁ hω₂ hX hY) := by
  intro z z'
  induction z using Quot.ind with | mk a => ?_
  induction z' using Quot.ind with | mk b => ?_
  intro h
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, t⟩ := a
  obtain ⟨⟨x', hx'⟩, ⟨y', hy'⟩, t'⟩ := b
  have h' := congrArg Subtype.val h
  simp only [toJoin, toJoinFun, Prod.mk.injEq] at h'
  obtain ⟨h1, h2⟩ := h'
  have ht : (t : ℝ) = t' := by
    have := congrArg ω₂ h2
    rwa [hω₂, hω₂, hY y hy, hY y' hy', mul_one, mul_one] at this
  have ht' : t = t' := Subtype.ext ht
  subst ht'
  by_cases h0 : (t : ℝ) = 0
  · apply Quot.sound
    refine Or.inl ⟨h0, h0, Subtype.ext ?_⟩
    simpa [h0] using h1
  by_cases h1' : (t : ℝ) = 1
  · apply Quot.sound
    refine Or.inr ⟨h1', h1', Subtype.ext ?_⟩
    simpa [h1'] using h2
  have hx'' : x = x' := smul_right_injective _ (sub_ne_zero.2 (Ne.symm h1')) h1
  have hy'' : y = y' := smul_right_injective _ h0 h2
  subst hx'' hy''
  rfl

theorem toJoin_surjective (hXn : X.Nonempty) (hYn : Y.Nonempty) :
    Function.Surjective (toJoin hω₁ hω₂ hX hY) := by
  rintro ⟨⟨A, B⟩, hAB⟩
  obtain ⟨t0, t1, hA, hA1, hB, hB0⟩ := Join.coords hω₁ hω₂ hX hY hAB
  simp only at t0 t1 hA hA1 hB hB0
  obtain ⟨x, hx, hAx⟩ : ∃ x ∈ X, A = (1 - ω₂ B) • x := by
    rcases t1.lt_or_eq with h | h
    · exact hA h
    · obtain ⟨x₀, hx₀⟩ := hXn
      exact ⟨x₀, hx₀, by rw [hA1 h, h, sub_self, zero_smul]⟩
  obtain ⟨y, hy, hBy⟩ : ∃ y ∈ Y, B = ω₂ B • y := by
    rcases t0.lt_or_eq with h | h
    · exact hB h
    · obtain ⟨y₀, hy₀⟩ := hYn
      exact ⟨y₀, hy₀, by rw [← h, zero_smul]; exact hB0 h.symm⟩
  refine ⟨Quot.mk _ (⟨x, hx⟩, ⟨y, hy⟩, ⟨ω₂ B, t0, t1⟩), Subtype.ext ?_⟩
  show toJoinFun _ = (A, B)
  simp only [toJoinFun]
  rw [← hAx, ← hBy]

variable [TopologicalSpace E₁] [TopologicalSpace E₂] [ContinuousSMul ℝ E₁] [ContinuousSMul ℝ E₂]

theorem continuous_toJoin : Continuous (toJoin hω₁ hω₂ hX hY) := by
  refine continuous_quot_lift _ (Continuous.subtype_mk ?_ _)
  unfold toJoinFun
  refine Continuous.prodMk ?_ ?_
  · exact (continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp
      continuous_snd))).smul (continuous_subtype_val.comp continuous_fst)
  · exact (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))

/-- **The join is the classical join** (end of Blueprint App. A): for compact nonempty `X`, `Y` in
Hausdorff spaces, `X × Y × [0, 1] / ∼ ≃ₜ X * Y`. -/
def homeomorph [T2Space E₁] [T2Space E₂] (hXc : IsCompact X) (hYc : IsCompact Y)
    (hXn : X.Nonempty) (hYn : Y.Nonempty) : ClassicalJoin X Y ≃ₜ Join ω₁ ω₂ X Y :=
  haveI := isCompact_iff_compactSpace.1 hXc
  haveI := isCompact_iff_compactSpace.1 hYc
  (continuous_toJoin hω₁ hω₂ hX hY).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨toJoin_injective hω₁ hω₂ hX hY,
      toJoin_surjective hω₁ hω₂ hX hY hXn hYn⟩)

end ClassicalJoin

/-- `𝓗 = X_{N,k₁} * Y` is homeomorphic to the classical join `X_{N,k₁} × Y × [0, 1] / ∼` when
`Y = |Δ(Q_{≺1̂})|` is nonempty (`s ≥ 1`) and `r ≤ N + 1`. -/
def classicalJoin_hocolim {r N : ℕ} (dd : Fin r → ℕ) (hr : 1 ≤ r) (hrN : r ≤ N + 1)
    (hY : (Y dd).Nonempty) : ClassicalJoin (X r N (k1 dd)) (Y dd) ≃ₜ Hocolim r N dd :=
  ClassicalJoin.homeomorph omega1_smul omega2_smul (fun _ hx => omega1_of_mem_X hr hx)
    (fun _ hy => omega2_of_mem_Y hy) (isCompact_X N _) (isCompact_Y dd) (X_nonempty hrN) hY

end AdmissiblePrescribable

end

module

public import HypercubeHalving.Levels

/-!
# Level sets of gauges

Let `N : ℝ^{m+1} → ℝ` be a function that is invariant under the signs of the coordinates, for
instance the maximum norm or the Euclidean norm. For a point `(s, t)` of the unit circle let
`gaugeFun N s t x = (N (s x - t e₀) - |t|) / s` for `s ≠ 0`, and `gaugeFun N 0 t x = -t x₀`.

For `s > 0` the set `{gaugeFun N s t ≤ b}` is `{x | N (s x - t e₀) ≤ |t| + b s}`, a cube or a ball
with centre `(t / s) e₀`; for `s < 0` this is the set `{gaugeFun N s t ≥ b}`, and for `s = 0` the
set `{gaugeFun N s t ≤ b}` is a half-space. These are the three cases `⟪v₀, N⟫ > 0`, `⟪v₀, N⟫ < 0`
and `⟪v₀, N⟫ = 0` in the proof of Theorem 1 of arXiv:2612.31138.

* `signRules_gaugeFun`: the rules for changes of signs.
* `exists_halving_gauge`: for `d + 1` mass assignments there are a subspace `L ⊇ L'` and a set
  `{x | N (s x - t e₀) ≤ ρ}` or a half-space with half of each of the masses, if `gaugeFun N` is
  continuous in all variables and its level sets are null sets.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open TopComb TopComb.MassPartition

namespace HypercubeHalving

variable {m d : ℕ}

/-- The vector `s x - t e₀`. -/
def shifted (s t : ℝ) (x : E (m + 1)) : E (m + 1) := s • x - EuclideanSpace.single 0 t

theorem shifted_apply (s t : ℝ) (x : E (m + 1)) (i : Fin (m + 1)) :
    shifted s t x i = s * x i - if i = 0 then t else 0 := by
  simp [shifted, PiLp.single_apply]

theorem continuous_shifted :
    Continuous fun p : ℝ × ℝ × E (m + 1) => shifted p.1 p.2.1 p.2.2 := by
  have h : Continuous fun p : ℝ × ℝ × E (m + 1) => fun i => shifted p.1 p.2.1 p.2.2 i := by
    refine continuous_pi fun i => ?_
    simp only [shifted_apply]
    by_cases h : i = 0
    · simp only [h, ↓reduceIte]; fun_prop
    · simp only [h, ↓reduceIte]; fun_prop
  exact (PiLp.continuous_toLp 2 _).comp h

/-- The function `(N (s x - t e₀) - |t|) / s`, and `-t x₀` for `s = 0`. -/
def gaugeFun (N : E (m + 1) → ℝ) (s t : ℝ) (x : E (m + 1)) : ℝ :=
  if s = 0 then -(t * x 0) else (N (shifted s t x) - |t|) / s

/-- If `N` is invariant under the signs of the coordinates, then `gaugeFun N` satisfies the rules
for changes of signs. -/
theorem signRules_gaugeFun {N : E (m + 1) → ℝ} (hneg : ∀ y, N (-y) = N y)
    (hflip : ∀ i y, N (flip i y) = N y) : SignRules (gaugeFun N) where
  neg_fst s t x := by
    have h : shifted (-s) t (flip 0 x) = -flip 0 (shifted s t x) := by
      ext i
      by_cases hi : i = 0 <;> simp [shifted_apply, flip_apply, hi]
    by_cases hs : s = 0
    · subst hs; simp [gaugeFun, flip_apply]
    · simp only [gaugeFun, neg_eq_zero, hs, ↓reduceIte, h, hneg, hflip, div_neg]
  neg_snd s t x := by
    have h : shifted s (-t) (flip 0 x) = flip 0 (shifted s t x) := by
      ext i
      by_cases hi : i = 0
      · simp [shifted_apply, flip_apply, hi]; ring
      · simp [shifted_apply, flip_apply, hi]
    simp [gaugeFun, h, hflip, flip_apply]
  flip_succ s t x j hj := by
    have h : shifted s t (flip j x) = flip j (shifted s t x) := by
      ext i
      by_cases hi : i = j
      · subst hi; simp [shifted_apply, flip_apply, hj]
      · simp [shifted_apply, flip_apply, hi]
    simp [gaugeFun, h, hflip, flip_apply, Ne.symm hj]

/-- Continuity of `gaugeFun N` at the points with `s ≠ 0`. -/
theorem continuousAt_gaugeFun {N : E (m + 1) → ℝ} (hN : Continuous N) {s₀ t₀ : ℝ} (hs : s₀ ≠ 0)
    (x₀ : E (m + 1)) :
    ContinuousAt (fun p : ℝ × ℝ × E (m + 1) => gaugeFun N p.1 p.2.1 p.2.2) (s₀, t₀, x₀) := by
  have hev : ∀ᶠ p : ℝ × ℝ × E (m + 1) in nhds (s₀, t₀, x₀), p.1 ≠ 0 :=
    (continuous_fst.tendsto _).eventually (isOpen_ne.mem_nhds hs)
  refine ContinuousAt.congr (f := fun p => (N (shifted p.1 p.2.1 p.2.2) - |p.2.1|) / p.1) ?_
    (hev.mono fun p hp => by simp [gaugeFun, hp])
  exact ((hN.comp continuous_shifted).sub continuous_snd.fst.abs).continuousAt.div
    continuousAt_fst hs

/-- **Halving by the sublevel sets of a gauge.** Let `N` be invariant under the signs of the
coordinates of `ℝ^{m+1}`, such that `gaugeFun N` is continuous in all variables and has null level
sets for `d + 1` mass assignments on the `(m + 1)`-dimensional subspaces of `ℝ^d`. Let `L'` be a
subspace of dimension `m`. Then there are an orthonormal frame `v` whose span contains `L'` and
`s, t` with `s² + t² = 1` such that one of the following holds: `s = 0`, and a half-space
`{x | a ≤ t x₀}` has half of each mass; or `s ≠ 0`, and a set `{x | N (s x - t e₀) ≤ ρ}` has half
of each mass; or all masses for the frame `v` are zero. -/
theorem exists_halving_gauge (hmd : m + 1 ≤ d) {N : E (m + 1) → ℝ} (hneg : ∀ y, N (-y) = N y)
    (hflip : ∀ i y, N (flip i y) = N y)
    (hc : ContinuousOn (fun p : ℝ × ℝ × E (m + 1) => gaugeFun N p.1 p.2.1 p.2.2)
      {p | p.1 ^ 2 + p.2.1 ^ 2 = 1}) (μ : Fin (d + 1) → MassAssignment (m + 1) d)
    (hnull : ∀ i v s t b, s ^ 2 + t ^ 2 = 1 →
      (μ i v : Measure (E (m + 1))) {x | gaugeFun N s t x = b} = 0)
    (L' : Submodule ℝ (E d)) (hL' : finrank ℝ L' = m) :
    ∃ (v : Stiefel (m + 1) d) (s t : ℝ), L' ≤ LinearMap.range (frameMap v).toLinearMap ∧
      s ^ 2 + t ^ 2 = 1 ∧
      ((s = 0 ∧ t ≠ 0 ∧ ∃ a, ∀ i, (μ i v : Measure (E (m + 1))).real {x | a ≤ t * x 0} =
          (μ i v : Measure (E (m + 1))).real univ / 2) ∨
        (s ≠ 0 ∧ ∃ ρ, ∀ i, (μ i v : Measure (E (m + 1))).real {x | N (shifted s t x) ≤ ρ} =
          (μ i v : Measure (E (m + 1))).real univ / 2) ∨
        ∀ i, (μ i v : Measure (E (m + 1))).real univ = 0) := by
  obtain ⟨v, s, t, hL, hst, h⟩ := exists_common_halving_level hmd hc
    (signRules_gaugeFun hneg hflip) μ hnull L' hL'
  refine ⟨v, s, t, hL, hst, ?_⟩
  rcases h with ⟨b, hb⟩ | h
  swap
  · exact Or.inr (Or.inr h)
  have hlevel (i) : (μ i v : Measure (E (m + 1))).real {x | gaugeFun N s t x ≤ b} =
      (μ i v : Measure (E (m + 1))).real univ / 2 ∧
      (μ i v : Measure (E (m + 1))).real {x | b ≤ gaugeFun N s t x} =
      (μ i v : Measure (E (m + 1))).real univ / 2 := by
    rw [← (hb i).1]
    have e0 := hnull i v s t b hst
    constructor
    · refine measureReal_congr (ae_eq_set.2 ⟨measure_mono_null (fun x hx => ?_) e0, ?_⟩)
      · exact le_antisymm hx.1 (not_lt.1 hx.2)
      · exact measure_mono_null (fun x hx => (hx.2 (show _ ≤ b from le_of_lt hx.1)).elim)
          measure_empty
    · rw [(hb i).1, ← (hb i).2]
      refine measureReal_congr (ae_eq_set.2 ⟨measure_mono_null (fun x hx => ?_) e0, ?_⟩)
      · exact le_antisymm (not_lt.1 hx.2) hx.1
      · exact measure_mono_null (fun x hx => (hx.2 (show b ≤ _ from le_of_lt hx.1)).elim)
          measure_empty
  by_cases hs : s = 0
  · subst hs
    refine Or.inl ⟨rfl, fun h => by simp [h] at hst, -b, fun i => ?_⟩
    rw [← (hlevel i).1]
    congr 1
    ext x
    simp only [gaugeFun, ↓reduceIte, mem_ofPred_eq]
    exact neg_le
  · refine Or.inr (Or.inl ⟨hs, |t| + b * s, fun i => ?_⟩)
    rcases Ne.lt_or_gt hs with h | h
    · rw [← (hlevel i).2]
      congr 1
      ext x
      simp only [gaugeFun, hs, ↓reduceIte, mem_ofPred_eq, le_div_iff_of_neg h]
      constructor <;> intro _ <;> linarith
    · rw [← (hlevel i).1]
      congr 1
      ext x
      simp only [gaugeFun, hs, ↓reduceIte, mem_ofPred_eq, div_le_iff₀ h]
      constructor <;> intro _ <;> linarith

end HypercubeHalving

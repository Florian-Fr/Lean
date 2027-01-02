module

public import HypercubeHalving.Gauges

/-!
# The gauge of cubes

The maximum norm `cubeNorm y = max |yᵢ|` on `ℝ^{m+1}` satisfies the assumptions of
`exists_halving_gauge`: `gaugeFun cubeNorm` is continuous in all variables on `s² + t² = 1`
(`continuousOn_cubeFun`), and its level sets are in finitely many hyperplanes (`null_cubeFun`). For
`s ≠ 0` and `ρ > 0` the set `{x | cubeNorm (s x - t e₀) ≤ ρ}` is a cube (`setOf_cubeNorm_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open TopComb TopComb.MassPartition

namespace HypercubeHalving

variable {m : ℕ}

/-- The maximum norm on `ℝ^{m+1}`. -/
def cubeNorm (y : E (m + 1)) : ℝ := ‖WithLp.ofLp y‖

theorem continuous_cubeNorm : Continuous (cubeNorm (m := m)) :=
  (PiLp.continuous_ofLp 2 _).norm

theorem cubeNorm_neg (y : E (m + 1)) : cubeNorm (-y) = cubeNorm y := norm_neg _

theorem abs_apply_le_cubeNorm (y : E (m + 1)) (i : Fin (m + 1)) : |y i| ≤ cubeNorm y :=
  norm_le_pi_norm (WithLp.ofLp y) i

theorem cubeNorm_flip (i : Fin (m + 1)) (y : E (m + 1)) : cubeNorm (flip i y) = cubeNorm y := by
  have key (y : E (m + 1)) : cubeNorm (flip i y) ≤ cubeNorm y := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => le_trans (le_of_eq ?_)
      (norm_le_pi_norm (WithLp.ofLp y) j)
    rw [flip_apply]
    split_ifs <;> simp
  exact le_antisymm (key y) (by simpa [flip_flip] using key (flip i y))

/-- If `t ≠ 0` and `2 |s xᵢ| ≤ |t|` for all `i`, then `gaugeFun cubeNorm s t x = -sign(t) x₀`. -/
theorem cubeFun_eq_of_small {s t : ℝ} (ht : t ≠ 0) {x : E (m + 1)}
    (h : ∀ i, 2 * |s * x i| ≤ |t|) (hs : s ≠ 0) :
    gaugeFun cubeNorm s t x = -(t / |t| * x 0) := by
  have h0 := h 0
  have hpos : 0 < |t| := abs_pos.2 ht
  have hsgn : t / |t| = 1 ∧ |t| = t ∨ t / |t| = -1 ∧ |t| = -t := by
    rcases ht.lt_or_gt with h | h
    · exact Or.inr ⟨by rw [abs_of_neg h, div_neg, div_self ht], abs_of_neg h⟩
    · exact Or.inl ⟨by rw [abs_of_pos h, div_self ht], abs_of_pos h⟩
  have hb := abs_le.1 (show |s * x 0| ≤ |t| / 2 by linarith)
  have hz : |s * x 0 - t| = |t| - t / |t| * (s * x 0) ∧
      |t| / 2 ≤ |t| - t / |t| * (s * x 0) := by
    rcases hsgn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; rw [h2] at hb hpos
      exact ⟨by rw [abs_of_nonpos (by linarith)]; ring, by linarith⟩
    · rw [h1, h2]; rw [h2] at hb hpos
      exact ⟨by rw [abs_of_nonneg (by linarith)]; ring, by linarith⟩
  have hn : cubeNorm (shifted s t x) = |t| - t / |t| * (s * x 0) := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by linarith [hz.2])).2 fun i => ?_) ?_
    · rw [shifted_apply]
      by_cases hi : i = 0
      · subst hi; simp only [↓reduceIte, Real.norm_eq_abs, hz.1, le_refl]
      · simp only [hi, ↓reduceIte, sub_zero, Real.norm_eq_abs]
        linarith [h i, hz.2]
    · rw [← hz.1]
      simpa [shifted_apply] using abs_apply_le_cubeNorm (shifted s t x) 0
  rw [gaugeFun, ite_eq_right hs, hn, div_eq_iff hs]
  ring

/-- The functions are continuous in all variables, also at `s = 0`. -/
theorem continuousOn_cubeFun :
    ContinuousOn (fun p : ℝ × ℝ × E (m + 1) => gaugeFun cubeNorm p.1 p.2.1 p.2.2)
      {p | p.1 ^ 2 + p.2.1 ^ 2 = 1} := by
  rintro ⟨s₀, t₀, x₀⟩ h₀
  have h₀ : s₀ ^ 2 + t₀ ^ 2 = 1 := h₀
  by_cases hs : s₀ = 0
  · subst hs
    have ht1 : |t₀| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; linarith
    have ht : t₀ ≠ 0 := fun h => by simp [h] at ht1
    have hc : ContinuousAt (fun p : ℝ × ℝ × E (m + 1) => -(p.2.1 / |p.2.1| * p.2.2 0))
        (0, t₀, x₀) := by
      refine ContinuousAt.neg (ContinuousAt.mul (ContinuousAt.div ?_ ?_ (abs_ne_zero.2 ht)) ?_)
      · exact continuous_snd.fst.continuousAt
      · exact continuous_snd.fst.abs.continuousAt
      · exact (by fun_prop : Continuous fun p : ℝ × ℝ × E (m + 1) => p.2.2 0).continuousAt
    refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [gaugeFun, ht1])
    have h1 : ∀ᶠ p : ℝ × ℝ × E (m + 1) in 𝓝 (0, t₀, x₀), p.2.1 ≠ 0 :=
      (continuous_snd.fst.tendsto _).eventually (isOpen_ne.mem_nhds ht)
    have h2 : ∀ᶠ p : ℝ × ℝ × E (m + 1) in 𝓝 (0, t₀, x₀),
        ∀ i, 2 * |p.1 * p.2.2 i| ≤ |p.2.1| := by
      refine eventually_all.2 fun i => ?_
      have hl : Continuous fun p : ℝ × ℝ × E (m + 1) => 2 * |p.1 * p.2.2 i| := by fun_prop
      have hr : Continuous fun p : ℝ × ℝ × E (m + 1) => |p.2.1| := by fun_prop
      exact (hl.continuousAt.eventually_lt hr.continuousAt (by simp [ht])).mono fun _ h => h.le
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds h2,
      self_mem_nhdsWithin] with p hp1 hp2 hp3
    by_cases hs : p.1 = 0
    · have hp3 : p.1 ^ 2 + p.2.1 ^ 2 = 1 := hp3
      have : |p.2.1| = 1 := by
        rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; rw [hs] at hp3; linarith
      simp [gaugeFun, hs, this]
    · exact cubeFun_eq_of_small hp1 hp2 hs
  · exact (continuousAt_gaugeFun continuous_cubeNorm hs x₀).continuousWithinAt

/-- The level sets are null sets for masses. -/
theorem null_cubeFun {μ : Measure (E (m + 1))} (hμ : NullHyperplanes μ) {s t : ℝ}
    (hst : s ^ 2 + t ^ 2 = 1) (b : ℝ) : μ {x | gaugeFun cubeNorm s t x = b} = 0 := by
  have hcoord (i : Fin (m + 1)) (c : ℝ) : μ {x | x i = c} = 0 := by
    have h := hμ (EuclideanSpace.single i 1) (by simp) c
    simpa [EuclideanSpace.inner_single_right] using h
  by_cases hs : s = 0
  · subst hs
    have ht : t ≠ 0 := fun h => by simp [h] at hst
    refine measure_mono_null (fun x hx => ?_) (hcoord 0 (-b / t))
    have hx : -(t * x 0) = b := by simpa [gaugeFun] using hx
    change x 0 = -b / t
    rw [eq_div_iff ht]
    linarith
  · refine measure_mono_null (t := ⋃ i : Fin (m + 1), ⋃ σ : Bool,
      {x : E (m + 1) | x i = ((if σ then 1 else -1) * (|t| + b * s) + if i = 0 then t else 0) / s})
      (fun x hx => ?_) (measure_iUnion_null fun i => measure_iUnion_null fun σ => hcoord i _)
    have hx : (cubeNorm (shifted s t x) - |t|) / s = b := by simpa [gaugeFun, hs] using hx
    rw [div_eq_iff hs] at hx
    obtain ⟨i, hi⟩ : ∃ i, |shifted s t x i| = cubeNorm (shifted s t x) := by
      by_contra! hne
      have hlt (i : Fin (m + 1)) : ‖shifted s t x i‖ < cubeNorm (shifted s t x) :=
        lt_of_le_of_ne (abs_apply_le_cubeNorm _ i) (hne i)
      exact lt_irrefl _ ((pi_norm_lt_iff ((norm_nonneg _).trans_lt (hlt 0))).2 hlt)
    have hi' : |s * x i - if i = 0 then t else 0| = |t| + b * s := by
      rw [← sub_eq_iff_eq_add'.1 hx, ← hi, shifted_apply]
    rcases eq_or_eq_neg_of_abs_eq hi' with h | h
    · refine mem_iUnion₂.2 ⟨i, true, ?_⟩
      change x i = _
      rw [eq_div_iff hs]
      simp only [↓reduceIte]
      linarith
    · refine mem_iUnion₂.2 ⟨i, false, ?_⟩
      change x i = _
      rw [eq_div_iff hs]
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith

/-- For `s ≠ 0` and `ρ > 0` the set `{x | cubeNorm (s x - t e₀) ≤ ρ}` is a cube. -/
theorem setOf_cubeNorm_le {s t ρ : ℝ} (hs : s ≠ 0) (hρ : 0 < ρ) :
    {x : E (m + 1) | cubeNorm (shifted s t x) ≤ ρ} =
      {x | ∀ i, |x i - (EuclideanSpace.single 0 (t / s) : E (m + 1)) i| ≤ ρ / |s|} := by
  ext x
  simp only [mem_ofPred_eq, cubeNorm, pi_norm_le_iff_of_nonneg hρ.le, Real.norm_eq_abs]
  refine forall_congr' fun i => ?_
  rw [le_div_iff₀ (abs_pos.2 hs), ← abs_mul, shifted_apply]
  have : s * x i - (if i = 0 then t else 0) =
      (x i - (EuclideanSpace.single 0 (t / s) : E (m + 1)) i) * s := by
    by_cases hi : i = 0
    · subst hi; simp; field_simp
    · simp [hi, mul_comm]
  rw [this]

end HypercubeHalving

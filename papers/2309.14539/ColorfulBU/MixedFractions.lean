module

public import ColorfulBU.SeparatedMasses

@[expose] public section

/-!
# Corollary 5.4 for arbitrary fractions

Corollary 5.4 of arXiv:2309.14539 prescribes fractions `αᵢ ∈ (0, 1)` of `d` measures in `ℝ^d`.
`corollary_5_4_mixed` proves it for all such `αᵢ`, under the hypotheses of `corollary_5_4`:
fractions below, equal to and above `1/2` may occur together.

Let `Dᵢ(u)` be the measure of the positive half-space of `u ∈ Sᵈ` minus that of the negative one,
and let `h : Sᵈ → [-1, 1]` be the truncated signed offset of the hyperplane from the point `x` of
the separation hypothesis. The map with coordinates `Dᵢ - cᵢ h`, `cᵢ = (2αᵢ - 1) μᵢ(ℝᵈ)`, is odd,
so it has a zero `u`. There `|Dᵢ| ≤ |cᵢ| < μᵢ(ℝᵈ)`, so the hyperplane of `u` cuts the convex hull of
every support; hence `h(u) = ±1`. One choice of the orientation then gives `Dᵢ = cᵢ` for all `i`.
-/

noncomputable section

open Set MeasureTheory TopComb.Examples TopComb.MassPartition

namespace ColorfulBU

/-- **Prescribed half-space differences.** Let `μ₁, …, μ_d` be finite measures on `ℝ^d` with bounded
supports that vanish on hyperplanes, such that every hyperplane through `x` misses the convex hull
of the support of some `μᵢ`. If `|cᵢ| < μᵢ(ℝ^d)` for all `i`, then there is a hyperplane for which
the measures of the two half-spaces differ by `cᵢ`, for every `i`. The `cᵢ` may have different
signs, and some may be zero. -/
theorem exists_halfDiff_of_abs_lt {d : ℕ} (hd : 0 < d)
    (μ : Fin d → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsFiniteMeasure (μ i)] (hμ : ∀ i, NullHyperplanes (μ i))
    (hbounded : ∀ i, Bornology.IsBounded (μ i).support)
    (x : EuclideanSpace ℝ (Fin d)) (hsep : SeparatedConvexSupports μ x)
    (c : Fin d → ℝ) (hc : ∀ i, |c i| < (μ i).real univ) :
    ∃ z : EuclideanSpace ℝ (Fin d), z ≠ 0 ∧ ∃ b : ℝ, ∀ i, halfDiff (μ i) z b = c i := by
  obtain ⟨δ, hδ, hmargin⟩ := exists_separation_margin hd μ hbounded x hsep
  let D : Sphere d → ℝ := fun u => inner ℝ x (sphereNormal u) - sphereOffset u
  let h : Sphere d → ℝ := fun u => signedClamp (D u / δ)
  have hD : Continuous D := (continuous_const.inner continuous_sphereNormal).sub
    continuous_sphereOffset
  have hcont : Continuous h := continuous_signedClamp.comp (hD.div_const δ)
  have hodd (u : Sphere d) : h (-u) = -h u := by
    have : D (-u) = -D u := by
      simp only [D, sphereNormal_neg, sphereOffset_neg, inner_neg_right]
      ring
    simp only [h, this, neg_div, signedClamp_neg]
  let f : C(Sphere d, Fin d → ℝ) :=
    ⟨fun u i => halfDiff (μ i) (sphereNormal u) (sphereOffset u) - c i * h u,
      continuous_pi fun i => (continuous_halfDiff (hμ i)).sub (continuous_const.mul hcont)⟩
  obtain ⟨u, hu⟩ := theorem_2_1_a f (fun u => by
    ext i
    simp only [f, ContinuousMap.coe_mk, sphereNormal_neg, sphereOffset_neg, halfDiff_neg, hodd,
      Pi.neg_apply]
    ring)
  have hdiff (i : Fin d) : halfDiff (μ i) (sphereNormal u) (sphereOffset u) = c i * h u :=
    sub_eq_zero.1 (congrFun hu i)
  have hstraddle (i : Fin d) : Straddles (μ i).support u := by
    refine straddles_support_of_abs_halfDiff_lt (hμ i) u (lt_of_le_of_lt ?_ (hc i))
    rw [hdiff i, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_signedClamp_le _)
  have hz : sphereNormal u ≠ 0 := by
    intro hz
    obtain ⟨a, -, b, -, hlow, hhigh⟩ := hstraddle ⟨0, hd⟩
    rw [hz, inner_zero_right] at hlow hhigh
    exact sphereOffset_ne_zero_of_sphereNormal_eq_zero hz (le_antisymm hhigh hlow)
  have hunit : |h u| = 1 := by
    refine abs_signedClamp_eq_one ?_
    rw [abs_div, abs_of_pos hδ, le_div_iff₀ hδ, one_mul]
    exact hmargin u hstraddle
  rcases eq_or_eq_neg_of_abs_eq hunit with h1 | h1
  · exact ⟨sphereNormal u, hz, sphereOffset u, fun i => by rw [hdiff i, h1, mul_one]⟩
  · refine ⟨-sphereNormal u, neg_ne_zero.2 hz, -sphereOffset u, fun i => ?_⟩
    rw [halfDiff_neg, hdiff i, h1]
    ring

/-- **Corollary 5.4 of arXiv:2309.14539, for all fractions.** Let `μ₁, …, μ_d` be finite Borel
measures of positive total mass on `ℝ^d` with bounded supports that vanish on hyperplanes, and let
`x` be a point such that every hyperplane through `x` misses the convex hull of the support of some
`μᵢ`. Then for all `α₁, …, α_d ∈ (0, 1)` there is a hyperplane with `μᵢ(H⁺) = αᵢ μᵢ(ℝ^d)` for all
`i`.

The fractions have the printed range: some may be below, some equal to and some above `1/2`. The
hypotheses on the measures and on `x` are those of `corollary_5_4`, which is the case of fractions
that are all above, all below, or all equal to `1/2`. As there, the separation hypothesis refers to
the convex hulls of the supports, and all total masses are positive. -/
theorem corollary_5_4_mixed {d : ℕ} (hd : 0 < d)
    (μ : Fin d → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsFiniteMeasure (μ i)] (hμ : ∀ i, NullHyperplanes (μ i))
    (hpositive : ∀ i, 0 < (μ i).real univ)
    (hbounded : ∀ i, Bornology.IsBounded (μ i).support)
    (x : EuclideanSpace ℝ (Fin d)) (hsep : SeparatedConvexSupports μ x)
    (α : Fin d → ℝ) (hα : ∀ i, 0 < α i ∧ α i < 1) :
    ∃ z : EuclideanSpace ℝ (Fin d), z ≠ 0 ∧ ∃ b : ℝ,
      ∀ i, (μ i).real (upperHalf z b) = α i * (μ i).real univ := by
  obtain ⟨z, hz, b, hb⟩ := exists_halfDiff_of_abs_lt hd μ hμ hbounded x hsep
    (fun i => (2 * α i - 1) * (μ i).real univ) (fun i => by
      rw [abs_mul, abs_of_pos (hpositive i)]
      refine mul_lt_of_lt_one_left (hpositive i) (abs_lt.2 ⟨?_, ?_⟩)
      · linarith [(hα i).1]
      · linarith [(hα i).2])
  refine ⟨z, hz, b, fun i => ?_⟩
  have hsum := measure_upperHalf_add_lowerHalf (hμ i) (b := b) (Or.inl hz)
  have hi := hb i
  dsimp only [halfDiff] at hi
  linarith

end ColorfulBU

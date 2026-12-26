module

public import MetricGeometry.Chapter2.Section4IntrinsicMetrics
public import TopComb.TangentCones.ApproximateMidpoints

/-!
# Chapter 9, Section 1: curvature bounds without shortest paths

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 9.1.1, p. 309:
Definition 9.1.2 and Proposition 9.1.3.

Definition 9.1.1 is the class `CurvatureLE κ X`. The `ε`-midpoints are those of Section 2.4. The
number `cevianDist κ a b p q` is the distance of a vertex of a triangle in the `κ`-plane from the
point that divides the opposite side into segments of the lengths `p` and `q`; the sides at the
vertex are `a` and `b`. For `p = q` it is the median.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces
open scoped Topology

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] {κ : ℝ}

/-- The `ε`-midpoints of Section 2.4 (p. 41) in a space with finite distances. -/
theorem isApproxMidpoint_ofReal_iff {ε : ℝ} (hε : 0 ≤ ε) {a c d : X} :
    IsApproxMidpoint (ENNReal.ofReal ε) a c d ↔ TopComb.TangentCones.IsApproxMidpoint ε a c d := by
  have h (x y : X) (z w : X) : 2 * edist x y ≤ edist z w + ENNReal.ofReal ε ↔
      2 * dist x y ≤ dist z w + ε := by
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg hε, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by positivity)]
  have h' (x y : X) (z w : X) : edist z w ≤ 2 * edist x y + ENNReal.ofReal ε ↔
      dist z w ≤ 2 * dist x y + ε := by
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) hε, ENNReal.ofReal_le_ofReal_iff (by positivity)]
  rw [IsApproxMidpoint, h, h', h, h']
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h1, h2⟩
    rw [abs_le] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **Definition 9.1.2** (p. 309): the condition on the covering of a length space `X` of curvature
at most `κ` in the general sense. The space is covered by open sets `U`. For three points `a`, `b`,
`c` of `U` there is a function `f` with `f ε → 0` as `ε → 0`, such that the distance of `b` from
every `ε`-midpoint `d` of `a` and `c` is at most `f ε` plus the median at `b` in the comparison
triangle in the `κ`-plane. The triangle has perimeter less than `2π / √κ`, so that there is a
comparison triangle. -/
def IsCoveredWithApproxMidpointComparison (κ : ℝ) (X : Type*) [MetricSpace X] : Prop :=
  ∃ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = univ ∧ ∀ U ∈ 𝒰, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U,
    √κ * (dist a c + dist c b + dist b a) < 2 * π → ∃ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 0) ∧
      ∀ ε > 0, ∀ d, IsApproxMidpoint (ENNReal.ofReal ε) a c d →
        dist b d ≤ cevianDist κ (dist b a) (dist b c) (dist a c / 2) (dist a c / 2) + f ε

/-- **Definition 9.1.2** (p. 309) in the notation of the library. -/
theorem definition_9_1_2 : IsCoveredWithApproxMidpointComparison κ X ↔
    ∀ p : X, ∃ U, IsOpen U ∧ p ∈ U ∧ TopComb.TangentCones.IsCATOnApprox κ U := by
  have key (U : Set X) : TopComb.TangentCones.IsCATOnApprox κ U ↔ ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U,
      √κ * (dist a c + dist c b + dist b a) < 2 * π → ∃ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 0) ∧
        ∀ ε > 0, ∀ d, IsApproxMidpoint (ENNReal.ofReal ε) a c d →
          dist b d ≤ cevianDist κ (dist b a) (dist b c) (dist a c / 2) (dist a c / 2) + f ε := by
    rw [TopComb.TangentCones.isCATOnApprox_iff_exists_tendsto]
    refine forall₂_congr fun a _ => forall₂_congr fun b _ => forall₂_congr fun c _ =>
      imp_congr_right fun _ => exists_congr fun f => and_congr_right fun _ =>
        forall₂_congr fun ε hε => forall_congr' fun d => ?_
    rw [isApproxMidpoint_ofReal_iff (le_of_lt hε)]
  constructor
  · rintro ⟨𝒰, h1, h2, h3⟩ p
    obtain ⟨U, hU, hp⟩ := mem_sUnion.1 (h2 ▸ mem_univ p)
    exact ⟨U, h1 U hU, hp, (key U).2 (h3 U hU)⟩
  · intro h
    choose U h1 h2 h3 using h
    refine ⟨range U, forall_mem_range.2 h1, eq_univ_of_forall fun p =>
      mem_sUnion.2 ⟨U p, mem_range_self p, h2 p⟩, forall_mem_range.2 fun p => (key _).1 (h3 p)⟩

/-- **Proposition 9.1.3** (p. 309): for a locally complete length space Definitions 9.1.1 and 9.1.2
are equivalent. Locally complete means that every point has a complete neighbourhood. -/
theorem proposition_9_1_3 [IsLengthSpace X] (hX : ∀ p : X, ∃ V ∈ 𝓝 p, IsComplete V) :
    CurvatureLE κ X ↔ IsCoveredWithApproxMidpointComparison κ X :=
  (TopComb.TangentCones.curvatureLE_iff_exists_isCATOnApprox hX).trans definition_9_1_2.symm

/-- **Proposition 9.1.3** (p. 309) for complete length spaces. -/
theorem proposition_9_1_3_complete [IsLengthSpace X] [CompleteSpace X] :
    CurvatureLE κ X ↔ IsCoveredWithApproxMidpointComparison κ X :=
  proposition_9_1_3 fun _ => ⟨univ, univ_mem, completeSpace_iff_isComplete_univ.1 inferInstance⟩

/-- **Proposition 9.1.3** (p. 309), one direction for all metric spaces: Definition 9.1.1 implies
the condition of Definition 9.1.2. -/
theorem proposition_9_1_3_of_curvatureLE [CurvatureLE κ X] :
    IsCoveredWithApproxMidpointComparison κ X :=
  definition_9_1_2.2 fun p => CurvatureLE.exists_isCATOnApprox p

end MetricGeometry

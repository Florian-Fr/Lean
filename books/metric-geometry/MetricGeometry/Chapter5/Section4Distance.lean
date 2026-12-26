module

public import TopComb.CarnotCaratheodory.PenalizedDistance
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Chapter 5, Section 4: Carnot–Carathéodory distances

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.4.1, pp. 178–179: the
distance of a distribution, and Exercise 5.4.1 on the approximation by Riemannian metrics.

The distance `horizontalDistance H Ω` of the library is the infimum of the lengths of the admissible
paths in `Ω`, with the value `∞` if there is none (`carnotCaratheodory_distance_lt_iff`).
-/

@[expose] public section

open Set Filter MeasureTheory TopComb.CarnotCaratheodory TopComb.LengthStructures
open scoped Topology ENNReal

namespace MetricGeometry

/-- **The Carnot–Carathéodory metric** (p. 179) of a distribution `H` of class `C²` on `Ω`: the
distance of `p` and `q` is less than `r` if and only if a piecewise continuously differentiable path
in `Ω` from `p` to `q` with the velocity in `H` at almost all times has a length less than `r`. -/
theorem carnotCaratheodory_distance_lt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : E → Submodule ℝ E} {Ω : Set E} (hH : HasLocalFrames H Ω) {p q : Ω}
    {r : ℝ≥0∞} : horizontalDistance H Ω p q < r ↔ ∃ (γ : ℝ → E) (a b : ℝ), IsPiecewiseC1 γ a b ∧
      MapsTo γ (Icc a b) Ω ∧ γ a = p ∧ γ b = q ∧
      (∀ᵐ t, t ∈ Ioc a b → deriv γ t ∈ H (γ t)) ∧ eVariationOn γ (Icc a b) < r :=
  horizontalDistance_lt_iff hH

/-- **Exercise 5.4.1** (p. 179) for a Riemannian metric `g` on an open subset `Ω` of a
finite-dimensional space, where the closed balls of finite radius of `g` are compact. Let the
positive semidefinite quadratic forms `Q p` depend continuously on `p`, and let their kernels `H p`
be a distribution of class `C²`. Then the distances of the Riemannian metrics `g + h Q` converge to
the Carnot–Carathéodory distance of `H` for the lengths measured by `g`. The limit may be `∞`. -/
theorem exercise_5_4_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} {H : E → Submodule ℝ E} {g Q : E → QuadraticForm ℝ E} (hΩ : IsOpen Ω)
    (hg : ContinuousOn (fun p : E × E => g p.1 p.2) (Ω ×ˢ univ))
    (hQ : ContinuousOn (fun p : E × E => Q p.1 p.2) (Ω ×ˢ univ))
    (hgpos : ∀ p ∈ Ω, ∀ v, v ≠ 0 → 0 < g p v) (hQpos : ∀ p ∈ Ω, ∀ v, 0 ≤ Q p v)
    (hker : ∀ p ∈ Ω, ∀ v, Q p v = 0 ↔ v ∈ H p) (hH : HasLocalFrames H Ω)
    (hcompact : ∀ (p : Ω) (r : ℝ≥0∞), r ≠ ∞ →
      IsCompact {q | (quadraticStructure g Ω).pathEDist p q ≤ r}) (p q : Ω) :
    Tendsto (fun h : ℝ => (quadraticStructure (fun x => g x + h • Q x) Ω).pathEDist p q) atTop
      (𝓝 ((tangentStructure H (fun x => quadraticSeminorm (g x)) Ω).pathEDist p q)) :=
  tendsto_pathEDist_quadraticStructure hΩ hg hQ hgpos hQpos hker hH hcompact p q

/-- **Exercise 5.4.1** (p. 179) for the Euclidean metric of the whole space, in particular of `ℝ³`:
the distances of the Riemannian metrics `⟨V, V⟩ + h Q(V, V)` converge to the Carnot–Carathéodory
distance of the distribution `H` of the kernels of `Q`. No completeness has to be assumed here, and
no condition on the brackets of the distribution. The limit is `∞` for points that are not joined by
an admissible path. -/
theorem exercise_5_4_1_euclidean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H : E → Submodule ℝ E} {Q : E → QuadraticForm ℝ E}
    (hQ : Continuous fun p : E × E => Q p.1 p.2) (hQpos : ∀ p v, 0 ≤ Q p v)
    (hker : ∀ p v, Q p v = 0 ↔ v ∈ H p) (hH : HasLocalFrames H univ) (p q : (univ : Set E)) :
    Tendsto (fun h : ℝ => (finslerOn (fun x v => ENNReal.ofReal √(inner ℝ v v + h * Q x v))
      (fun x k v => by
        rw [QuadraticMap.map_smul, inner_smul_left, inner_smul_right, smul_eq_mul,
          show (starRingEnd ℝ) k * (k * inner ℝ v v) + h * (k * k * Q x v) =
            k * k * (inner ℝ v v + h * Q x v) by simp only [conj_trivial]; ring,
          Real.sqrt_mul (mul_self_nonneg k), Real.sqrt_mul_self_eq_abs,
          ENNReal.ofReal_mul (abs_nonneg k), ← Real.norm_eq_abs, ofReal_norm]) univ).pathEDist p q)
      atTop (𝓝 (horizontalDistance H univ p q)) := by
  have hS : ContinuousOn (fun p : E × E => quadraticSeminorm (Q p.1) p.2) (univ ×ˢ univ) :=
    hQ.sqrt.continuousOn.congr fun p _ => quadraticSeminorm_apply (hQpos p.1) p.2
  have hN : ContinuousOn (fun p : E × E => normSeminorm ℝ E p.2) (univ ×ˢ univ) :=
    (continuous_norm.comp continuous_snd).continuousOn
  have hNpos : ∀ x ∈ (univ : Set E), ∀ v : E, v ≠ 0 → 0 < normSeminorm ℝ E v :=
    fun _ _ v hv => norm_pos_iff.2 hv
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  -- The closed balls of the Euclidean metric are compact.
  have hcompact : ∀ (x : (univ : Set E)) (r : ℝ≥0∞), r ≠ ∞ → IsCompact {y |
      (finslerOn (seminormCost fun _ : E => normSeminorm ℝ E) (seminormCost_smul _)
        univ).pathEDist x y ≤ r} := by
    intro x r hr
    have h1 : IsCompact {y : (univ : Set E) | (y : E) ∈ Metric.closedBall (x : E) r.toReal} :=
      isClosed_univ.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall _ _)
    refine h1.of_isClosed_subset ?_ fun y hy => ?_
    · have h2 : Continuous (finslerOn (seminormCost fun _ : E => normSeminorm ℝ E)
          (seminormCost_smul _) univ).toSpace := continuous_toSpace_seminormCost isOpen_univ hN
      exact isClosed_le (continuous_const.edist h2) continuous_const
    · have h2 := edist_le_mul_pathEDist_finslerOn (hF := seminormCost_smul _) (Ω := univ)
        ENNReal.one_ne_top (fun z _ v => by
          rw [one_mul, seminormCost, coe_normSeminorm, ofReal_norm]) x y
      rw [one_mul] at h2
      have h3 := h2.trans hy
      rw [edist_dist] at h3
      rw [mem_ofPred_eq, Metric.mem_closedBall, dist_comm]
      exact (ENNReal.ofReal_le_iff_le_toReal hr).1 h3
  have key := (tendsto_pathEDist_penalizedSeminorm (N := fun _ => normSeminorm ℝ E)
    (S := fun x => quadraticSeminorm (Q x)) isOpen_univ hN hS hNpos (fun x _ v => by
      rw [quadraticSeminorm_apply (hQpos x), Real.sqrt_eq_zero (hQpos x v), hker x])
    hH hcompact p q).comp tendsto_real_toNNReal_atTop
  rw [pathEDist_tangentStructure_normSeminorm] at key
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with h hh
  have h1 (z v : E) : seminormCost (fun x => penalizedSeminorm (normSeminorm ℝ E)
      (quadraticSeminorm (Q x)) h.toNNReal) z v = ENNReal.ofReal √(inner ℝ v v + h * Q z v) := by
    rw [seminormCost, penalizedSeminorm_apply, quadraticSeminorm_apply (hQpos z),
      Real.sq_sqrt (hQpos z v), Real.coe_toNNReal h hh, real_inner_self_eq_norm_sq]
    rfl
  exact le_antisymm (pathEDist_finslerOn_mono (fun z _ v => (h1 z v).le) p q)
    (pathEDist_finslerOn_mono (fun z _ v => (h1 z v).ge) p q)

end MetricGeometry

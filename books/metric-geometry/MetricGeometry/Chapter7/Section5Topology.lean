module

public import TopComb.Discontinuity.AngularSphere
public import TopComb.Homotopy.EuclideanRetract
public import TopComb.LengthSpaceLimits.ContinuousApproximation
public import TopComb.LengthSpaceLimits.FundamentalGroups
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import TopComb.Homotopy.EuclideanRetractExtension
import TopComb.Homotopy.ManifoldCWType

/-!
# Chapter 7, Section 5: topology of Gromov–Hausdorff limits

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 7.5.2, pp. 268, 269:
continuous approximations, and fundamental groups of limits of length spaces.

An `ε`-isometry is a map `f` with `IsApproxIsometry ε f`: it changes distances by at most `ε`, and
each point of the target has distance at most `ε` from a value. It need not be continuous. The unit
circle with its inner metric is `AddCircle (2 * π)`, and the unit sphere with the angular metric is
`AngSphere`.
-/

@[expose] public section

open Filter Metric Set Topology TauCeti TopComb TopComb.LengthSpaceLimits
  TopComb.MetricConvergence TopComb.Discontinuity
open scoped Manifold Real

namespace MetricGeometry

section Approximation

variable {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)] [∀ n, Nonempty (X n)]
  {Y : Type*} [MetricSpace Y]

/-- **Exercise 7.5.8 (g)** (p. 268): if nonempty compact metric spaces `X n` converge to a compact
metric space `Y` that is a Euclidean neighbourhood retract, that is, homeomorphic to a retract of an
open subset of a Euclidean space, then there are continuous `ε n`-isometries `X n → Y`, where
`ε n → 0`. -/
theorem exercise_7_5_8_g [CompactSpace Y] (hY : IsEuclideanNeighborhoodRetract Y)
    (h : Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0)) :
    ∃ (ε : ℕ → ℝ) (f : ∀ n, C(X n, Y)), Tendsto ε atTop (𝓝 0) ∧
      ∀ n, IsApproxIsometry (ε n) (f n) :=
  exists_seq_continuous_isApproxIsometry fun _ hε ↦
    hY.eventually_exists_continuous_isApproxIsometry h hε

/-- **Exercise 7.5.8 (f)** (p. 268): the same for a metric space `Y` that is homeomorphic to a
nonempty compact manifold `M`, with or without boundary. The manifold need not be smooth. -/
theorem exercise_7_5_8_f {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [CompactSpace M] [Nonempty M] [ChartedSpace H M] (φ : M ≃ₜ Y)
    (h : Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0)) :
    ∃ (ε : ℕ → ℝ) (f : ∀ n, C(X n, Y)), Tendsto ε atTop (𝓝 0) ∧
      ∀ n, IsApproxIsometry (ε n) (f n) :=
  have := φ.compactSpace
  have := φ.isEmbedding.t2Space
  have := φ.secondCountableTopology
  exercise_7_5_8_g ((isEuclideanNeighborhoodRetract_of_chartedSpace I M).of_homeomorph φ) h

/-- **Exercise 7.5.8 (e)** (p. 268), for a metric space that is homeomorphic to the ball. -/
theorem exercise_7_5_8_e_ball {k : ℕ} (φ : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ≃ₜ Y)
    (h : Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0)) :
    ∃ (ε : ℕ → ℝ) (f : ∀ n, C(X n, Y)), Tendsto ε atTop (𝓝 0) ∧
      ∀ n, IsApproxIsometry (ε n) (f n) :=
  have := φ.compactSpace
  exists_seq_continuous_isApproxIsometry fun _ hε ↦
    eventually_exists_continuous_isApproxIsometry_of_convex (convex_closedBall _ _)
      (isCompact_closedBall _ _) φ.symm h hε

/-- **Exercise 7.5.8 (e)** (p. 268), for a metric space that is homeomorphic to a sphere of
dimension `k`. -/
theorem exercise_7_5_8_e_sphere {k : ℕ} (φ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ≃ₜ Y)
    (h : Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0)) :
    ∃ (ε : ℕ → ℝ) (f : ∀ n, C(X n, Y)), Tendsto ε atTop (𝓝 0) ∧
      ∀ n, IsApproxIsometry (ε n) (f n) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨by simp⟩
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  exercise_7_5_8_f (𝓡 k) φ h

/-- **Exercise 7.5.8 (e)** (p. 268), for a metric space that is homeomorphic to a torus; the circle
is the case `k = 1`. -/
theorem exercise_7_5_8_e_torus {k : ℕ} (φ : (Fin k → Circle) ≃ₜ Y)
    (h : Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0)) :
    ∃ (ε : ℕ → ℝ) (f : ∀ n, C(X n, Y)), Tendsto ε atTop (𝓝 0) ∧
      ∀ n, IsApproxIsometry (ε n) (f n) :=
  exercise_7_5_8_f (ModelWithCorners.pi fun _ : Fin k ↦ 𝓡 1) φ h

/-- **Exercise 7.5.8 (a)** (p. 268): the unit ball of `ℝᵏ`. -/
theorem exercise_7_5_8_a {k : ℕ} (h : Tendsto (fun n ↦ correspondenceEGHDist (X n)
      (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)) atTop (𝓝 0)) :
    ∃ (ε : ℕ → ℝ) (f : ∀ n, C(X n, closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)),
      Tendsto ε atTop (𝓝 0) ∧ ∀ n, IsApproxIsometry (ε n) (f n) :=
  exercise_7_5_8_e_ball (.refl _) h

/-- **Exercise 7.5.8 (b)** (p. 268): the unit circle. -/
theorem exercise_7_5_8_b
    (h : Tendsto (fun n ↦ correspondenceEGHDist (X n) (AddCircle (2 * π))) atTop (𝓝 0)) :
    ∃ (ε : ℕ → ℝ) (f : ∀ n, C(X n, AddCircle (2 * π))), Tendsto ε atTop (𝓝 0) ∧
      ∀ n, IsApproxIsometry (ε n) (f n) :=
  exercise_7_5_8_f (𝓡 1) (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm h

/-- **Exercise 7.5.8 (c)** (p. 268): the unit sphere of `ℝᵏ⁺¹`. -/
theorem exercise_7_5_8_c {k : ℕ} (h : Tendsto (fun n ↦ correspondenceEGHDist (X n)
      (AngSphere (EuclideanSpace ℝ (Fin (k + 1))))) atTop (𝓝 0)) :
    ∃ (ε : ℕ → ℝ) (f : ∀ n, C(X n, AngSphere (EuclideanSpace ℝ (Fin (k + 1))))),
      Tendsto ε atTop (𝓝 0) ∧ ∀ n, IsApproxIsometry (ε n) (f n) :=
  exercise_7_5_8_e_sphere AngSphere.homeomorph.symm h

/-- **Exercise 7.5.8 (d)** (p. 268): the torus, that is, the product of `k` unit circles. -/
theorem exercise_7_5_8_d {k : ℕ} (h : Tendsto (fun n ↦ correspondenceEGHDist (X n)
      (PiLp 2 fun _ : Fin k ↦ AddCircle (2 * π))) atTop (𝓝 0)) :
    ∃ (ε : ℕ → ℝ) (f : ∀ n, C(X n, PiLp 2 fun _ : Fin k ↦ AddCircle (2 * π))),
      Tendsto ε atTop (𝓝 0) ∧ ∀ n, IsApproxIsometry (ε n) (f n) :=
  exercise_7_5_8_e_torus ((Homeomorph.piCongrRight fun _ ↦
    (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm).trans
      (PiLp.homeomorph 2 fun _ : Fin k ↦ AddCircle (2 * π)).symm) h

end Approximation

section FundamentalGroups

variable {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
  [∀ n, IsLengthSpace (X n)] {Y : Type*} [MetricSpace Y]

omit [∀ n, CompactSpace (X n)] in
/-- **Exercise 7.5.9** (p. 268): if length spaces `X n` converge to the circle, then `X n` is not
simply connected for all large `n`. This holds for every metric on the circle. -/
theorem exercise_7_5_9 (φ : Y ≃ₜ Circle)
    (h : Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ¬ SimplyConnectedSpace (X n) :=
  not_frequently.1 fun h' ↦ not_tendsto_circle_of_simplyConnectedSpace φ h' h

/-- **Remark 7.5.10** (p. 269): the arcs of length `2π - 1 / (n + 1)` with the metric of the unit
circle are compact and simply connected, and they converge to the circle. -/
theorem remark_7_5_10 :
    (∀ n : ℕ, IsCompact ((↑) '' Icc 0 (2 * π - 1 / ((n : ℝ) + 1)) : Set (AddCircle (2 * π))) ∧
      IsSimplyConnected ((↑) '' Icc 0 (2 * π - 1 / ((n : ℝ) + 1)) : Set (AddCircle (2 * π)))) ∧
    Tendsto (fun n : ℕ ↦ correspondenceEGHDist
      ((↑) '' Icc 0 (2 * π - 1 / ((n : ℝ) + 1)) : Set (AddCircle (2 * π))) (AddCircle (2 * π)))
        atTop (𝓝 0) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have h0 (n : ℕ) : 0 ≤ 2 * π - 1 / ((n : ℝ) + 1) := by
    have : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    linarith [Real.pi_gt_three]
  refine ⟨fun n ↦ ⟨isCompact_Icc.image (AddCircle.continuous_mk' _),
    isSimplyConnected_image_coe_Icc (h0 n) (sub_lt_self _ (by positivity))⟩,
    tendsto_image_coe_Icc_addCircle (.of_forall h0) ?_⟩
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

variable [CompactSpace Y] [SemilocallySimplyConnectedSpace Y]

omit [∀ n, CompactSpace (X n)] in
/-- **Exercise 7.5.11** (p. 269), with the correction by the authors: let length spaces `X n`
converge to the compact space `Y`, which is semilocally simply connected, for example locally simply
connected, and let `f n : X n → Y` be continuous `ε n`-isometries, `ε n → 0`. For all large `n` the
map `f n` induces surjective homomorphisms of the fundamental groups. -/
theorem exercise_7_5_11 {f : ∀ n, C(X n, Y)} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hf : ∀ n, IsApproxIsometry (ε n) (f n)) :
    ∀ᶠ n in atTop, ∀ x, Function.Surjective (FundamentalGroup.map (f n) x) :=
  eventually_forall_surjective_fundamentalGroup_map hε (.of_forall hf)

omit [∀ n, CompactSpace (X n)] in
/-- **Exercise 7.5.11** (p. 269), the second sentence: if the length spaces `X n` are simply
connected and converge to `Y`, then `Y` is simply connected. -/
theorem exercise_7_5_11_simplyConnected [∀ n, SimplyConnectedSpace (X n)]
    (h : Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0)) : SimplyConnectedSpace Y :=
  simplyConnectedSpace_of_tendsto (.of_forall fun _ ↦ inferInstance) h

end FundamentalGroups

end MetricGeometry

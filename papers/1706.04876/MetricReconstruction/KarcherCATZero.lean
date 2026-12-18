module

public import MetricReconstruction.KarcherLocalization
public import MetricReconstruction.KarcherReconstruction
public import TauCeti.Topology.MetricSpace.CATZero

@[expose] public section

/-!
# Karcher means in CAT(0) spaces

The CAT(0) comparison inequality gives a variance inequality for the squared-distance
functional of a finite law. Its minimizer is unique and belongs to every open or closed
ball containing the support.
-/

noncomputable section

open Set TopComb TauCeti
open scoped ContinuousMap

namespace MetricReconstruction

variable {X : Type*} [MetricSpace X] [IsCATZeroSpace X]

/-- Squared-distance energy is strongly convex along a CAT(0) geodesic segment. -/
theorem karcherFun_geodesic_le (μ : FiniteProbability X) {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    karcherFun μ (γ t) ≤
      (1 - t) * karcherFun μ x + t * karcherFun μ y -
        t * (1 - t) * dist x y ^ 2 := by
  have hmul (a : ℝ) (f : X → ℝ) : μ.linearExt (fun z => a * f z) = a * μ.linearExt f := by
    simp only [FiniteProbability.linearExt, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  have h := μ.linearExt_mono
    (f := fun z => dist (γ t) z ^ 2)
    (g := fun z => (1 - t) * dist x z ^ 2 + t * dist y z ^ 2 -
      t * (1 - t) * dist x y ^ 2) (fun z _ => by
      simpa only [dist_comm z] using hγ.dist_sq_le z ht)
  simpa only [karcherFun, FiniteProbability.linearExt_add, FiniteProbability.linearExt_sub,
    FiniteProbability.linearExt_const, hmul] using h

/-- The variance inequality for the minimum squared-distance energy of a finite law. -/
theorem karcherFun_add_dist_sq_le_of_catZero (μ : FiniteProbability X) {y : X}
    (hy : ∀ z, karcherFun μ y ≤ karcherFun μ z) (z : X) :
    karcherFun μ y + dist y z ^ 2 ≤ karcherFun μ z := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment y z
  by_contra! h
  let d := dist y z ^ 2
  let gap := karcherFun μ y + d - karcherFun μ z
  have hd : 0 ≤ d := sq_nonneg _
  have hgap : 0 < gap := sub_pos.mpr h
  let t : ℝ := min (1 / 2) (gap / (2 * (d + 1)))
  have hden : 0 < 2 * (d + 1) := by positivity
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hgap hden)
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have htbound : t * (2 * (d + 1)) ≤ gap :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have htd : t * d < gap := by
    nlinarith [mul_nonneg ht0.le hd]
  have hpos : 0 < t * (karcherFun μ y + (1 - t) * d - karcherFun μ z) := by
    apply mul_pos ht0
    dsimp [gap] at htd
    linarith [show (1 - t) * d = d - t * d by ring]
  have hconv := (hy (γ t)).trans (karcherFun_geodesic_le μ hγ ⟨ht0.le, ht1⟩)
  change karcherFun μ y ≤ (1 - t) * karcherFun μ y + t * karcherFun μ z -
    t * (1 - t) * d at hconv
  linarith [show t * (karcherFun μ y + (1 - t) * d - karcherFun μ z) =
    karcherFun μ y - ((1 - t) * karcherFun μ y + t * karcherFun μ z -
      t * (1 - t) * d) by ring]

/-- A squared-distance minimizer belongs to each closed ball containing the support. -/
theorem karcherMinimizer_mem_closedBall_of_catZero (μ : FiniteProbability X) {y c : X}
    (hy : ∀ z, karcherFun μ y ≤ karcherFun μ z) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ μ.weights.support, x ∈ Metric.closedBall c r) :
    y ∈ Metric.closedBall c r := by
  have henergy : karcherFun μ c ≤ r ^ 2 := by
    rw [karcherFun, ← FiniteProbability.linearExt_const (r ^ 2) μ]
    refine μ.linearExt_mono fun x hx => ?_
    rw [dist_comm]
    exact pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall.mp (h x hx)) 2
  have hvariance := karcherFun_add_dist_sq_le_of_catZero μ hy c
  rw [Metric.mem_closedBall]
  exact le_of_sq_le_sq (by linarith [karcherFun_nonneg μ y]) hr

/-- A squared-distance minimizer belongs to each open ball containing the finite support. -/
theorem karcherMinimizer_mem_ball_of_catZero (μ : FiniteProbability X) {y c : X}
    (hy : ∀ z, karcherFun μ y ≤ karcherFun μ z) {r : ℝ}
    (h : ∀ x ∈ μ.weights.support, x ∈ Metric.ball c r) :
    y ∈ Metric.ball c r := by
  obtain ⟨x, hx, hmax⟩ := μ.weights.support.exists_max_image (fun x => dist x c)
    μ.support_nonempty
  exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp
    (karcherMinimizer_mem_closedBall_of_catZero μ hy dist_nonneg
      (fun z hz => Metric.mem_closedBall.mpr (hmax z hz)))).trans_lt (Metric.mem_ball.mp (h x hx)))

variable [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A finite law on a proper CAT(0) space has a unique Karcher mean. -/
theorem existsUnique_karcherMean_of_catZero (μ : FiniteProbability X) :
    ∃! y, IsFrechetBarycenter 2 μ.toMeasure y := by
  obtain ⟨y, hy⟩ := exists_karcherMinimizer μ
  refine ⟨y, (isFrechetBarycenter_two_iff μ y).mpr hy, fun z hz => ?_⟩
  have hzmin := (isFrechetBarycenter_two_iff μ z).mp hz
  have hvariance := karcherFun_add_dist_sq_le_of_catZero μ hzmin y
  exact dist_eq_zero.mp (le_antisymm
    (le_of_sq_le_sq (by linarith [hy z] : dist z y ^ 2 ≤ 0 ^ 2) (le_refl 0)) dist_nonneg)

/-- At any positive scale the strict Vietoris–Rips metric thickening of a proper CAT(0) space
retracts to the space by the Karcher mean, with the Dirac embedding as homotopy inverse. -/
theorem vietorisRipsLt_karcher_of_catZero {r : ℝ} (hr : 0 < r) :
    ∃ e : ComplexThickening (vietorisRipsLt X r) ≃ₕ X,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLt hr) x := by
  refine karcherHomotopyEquiv_vietorisRipsLt hr
    (fun μ => existsUnique_karcherMean_of_catZero μ.1) fun μ y hy x hx => ?_
  have h := karcherMinimizer_mem_ball_of_catZero μ.1
    ((isFrechetBarycenter_two_iff μ.1 y).mp hy) (fun z hz => Metric.mem_ball.mpr (μ.2.2 z hz x hx))
  simpa only [Metric.mem_ball, dist_comm y x] using h

/-- The closed Vietoris–Rips metric thickening of a proper CAT(0) space retracts by the Karcher mean,
with the Dirac embedding as homotopy inverse. The scale may be zero. -/
theorem vietorisRipsLe_karcher_of_catZero {r : ℝ} (hr : 0 ≤ r) :
    ∃ e : ComplexThickening (vietorisRipsLe X r) ≃ₕ X,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLe hr) x := by
  refine karcherHomotopyEquiv_vietorisRipsLe hr
    (fun μ => existsUnique_karcherMean_of_catZero μ.1) fun μ y hy x hx => ?_
  have h := karcherMinimizer_mem_closedBall_of_catZero μ.1
    ((isFrechetBarycenter_two_iff μ.1 y).mp hy) hr
    (fun z hz => Metric.mem_closedBall.mpr (μ.2.2 z hz x hx))
  simpa only [Metric.mem_closedBall, dist_comm y x] using h

/-- At any positive scale the strict Čech metric thickening of a proper CAT(0) space retracts
by the Karcher mean, with the Dirac embedding as homotopy inverse. -/
theorem cechLt_karcher_of_catZero {r : ℝ} (hr : 0 < r) :
    ∃ e : ComplexThickening (cechLt X r) ≃ₕ X,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_cechLt hr) x := by
  refine karcherHomotopyEquiv_cechLt hr
    (fun μ => existsUnique_karcherMean_of_catZero μ.1) fun μ y hy c hc => ?_
  have h := karcherMinimizer_mem_ball_of_catZero μ.1 (c := c) (r := r)
    ((isFrechetBarycenter_two_iff μ.1 y).mp hy) (fun z hz => by
      rw [Metric.mem_ball, dist_comm]
      exact Metric.mem_ball.mp (hc z hz))
  simpa only [Metric.mem_ball, dist_comm y c] using h

/-- At any positive scale the closed Čech metric thickening of a proper CAT(0) space retracts
by the Karcher mean, with the Dirac embedding as homotopy inverse. -/
theorem cechLe_karcher_of_catZero {r : ℝ} (hr : 0 < r) :
    ∃ e : ComplexThickening (cechLe X r) ≃ₕ X,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_cechLe hr) x := by
  refine karcherHomotopyEquiv_cechLe hr
    (fun μ => existsUnique_karcherMean_of_catZero μ.1) fun μ y hy c hc => ?_
  have h := karcherMinimizer_mem_closedBall_of_catZero μ.1 (c := c)
    ((isFrechetBarycenter_two_iff μ.1 y).mp hy) hr.le (fun z hz => by
      rw [Metric.mem_closedBall, dist_comm]
      exact Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall (hc z hz)))
  rw [closure_ball_eq_closedBall_of_isGeodesicSpace _ hr]
  simpa only [Metric.mem_closedBall, dist_comm y c] using h

end MetricReconstruction

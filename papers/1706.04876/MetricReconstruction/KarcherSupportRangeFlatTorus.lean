module

public import MetricReconstruction.KarcherReconstruction
public import TopComb.Riemannian.FlatTorus
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment

@[expose] public section

/-!
# Karcher localization on a flat torus

At the convexity radius, a pair of equally weighted points on one circle factor has two
minimizers. The support ball contains one minimizer and the other lies outside it.
-/

noncomputable section

open Metric Real TopComb TauCeti TauCeti.Manifold
open scoped ENNReal Manifold

namespace MetricReconstruction

private abbrev midpointWeight : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private theorem karcherFun_mix_dirac {X : Type*} [MetricSpace X] (a b y : X) :
    karcherFun (FiniteProbability.mix midpointWeight (FiniteProbability.dirac a)
      (FiniteProbability.dirac b)) y = (dist y a ^ 2 + dist y b ^ 2) / 2 := by
  rw [karcherFun, FiniteProbability.linearExt_mix, FiniteProbability.linearExt_dirac,
    FiniteProbability.linearExt_dirac]
  change (1 - 1 / 2 : ℝ) * dist y a ^ 2 + (1 / 2 : ℝ) * dist y b ^ 2 = _
  ring

/-- At the convexity radius of the flat torus, an equally weighted two-point law has
a global minimizer at the center of its support ball and another outside the ball,
even with the upper curvature bound `1/4`. -/
theorem exists_karcherMinimizer_outside_closedBall_at_convexityRadius_flatTorus
    {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal (π / 2) = convexityRadius (FlatTorus n) ∧
    SectionalCurvatureLE 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (FlatTorus n) (1 / 4) ∧
    √(1 / 4 : ℝ) * (π / 2) ≤ π / 4 ∧
    ∃ (μ : FiniteProbability (FlatTorus n)) (c y : FlatTorus n),
      (∀ x ∈ μ.weights.support, x ∈ closedBall c (π / 2)) ∧
      (∀ z, karcherFun μ c ≤ karcherFun μ z) ∧
      (∀ z, karcherFun μ y ≤ karcherFun μ z) ∧
      π / 2 < dist y c := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let p (a : ℝ) : FlatTorus n := FlatTorus.mk (a • e)
  have he : ‖e‖ = 1 := by simp [e]
  have hp (a b : ℝ) (hab : |a - b| ≤ π) : dist (p a) (p b) = |a - b| := by
    have hd : dist (a • e) (b • e) = |a - b| := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
    exact (FlatTorus.dist_mk_eq (hd.symm ▸ hab)).trans hd
  have hlat : (2 * π) • e ∈ FlatTorus.lattice n := by
    intro j
    refine ⟨if j = i then 1 else 0, ?_⟩
    by_cases h : j = i <;> simp [e, h]
  have hwrap : p (3 * π / 2) = p (-(π / 2)) := by
    change FlatTorus.mk ((3 * π / 2) • e) = FlatTorus.mk (-(π / 2) • e)
    rw [show (3 * π / 2) • e = -(π / 2) • e + (2 * π) • e by
      rw [← add_smul]; congr 1; ring, FlatTorus.mk_add_of_mem hlat]
  let a := p (π / 2)
  let b := p (-(π / 2))
  let c := p 0
  let y := p π
  have hab : dist a b = π := by
    change dist (p (π / 2)) (p (-(π / 2))) = π
    rw [hp] <;> rw [abs_of_nonneg (by linarith [pi_pos])] <;> linarith [pi_pos]
  have hca : dist c a = π / 2 := by
    change dist (p 0) (p (π / 2)) = π / 2
    rw [hp] <;> rw [abs_of_nonpos] <;> linarith [pi_pos]
  have hcb : dist c b = π / 2 := by
    change dist (p 0) (p (-(π / 2))) = π / 2
    rw [hp] <;> rw [abs_of_nonneg] <;> linarith [pi_pos]
  have hya : dist y a = π / 2 := by
    change dist (p π) (p (π / 2)) = π / 2
    rw [hp] <;> rw [abs_of_nonneg] <;> linarith [pi_pos]
  have hyb : dist y b = π / 2 := by
    change dist (p π) (p (-(π / 2))) = π / 2
    rw [← hwrap, hp] <;> rw [abs_of_nonpos] <;> linarith [pi_pos]
  have hyc : dist y c = π := by
    change dist (p π) (p 0) = π
    rw [hp] <;> rw [abs_of_nonneg] <;> linarith [pi_pos]
  let μ := FiniteProbability.mix midpointWeight (FiniteProbability.dirac a)
    (FiniteProbability.dirac b)
  have hmin (w : FlatTorus n) (hwa : dist w a = π / 2) (hwb : dist w b = π / 2)
      (z : FlatTorus n) : karcherFun μ w ≤ karcherFun μ z := by
    have htri : π ≤ dist z a + dist z b := by
      simpa only [hab, dist_comm a z] using dist_triangle a z b
    have hp2 := mul_nonneg (sub_nonneg.mpr htri)
      (show 0 ≤ dist z a + dist z b + π by positivity)
    change karcherFun (FiniteProbability.mix midpointWeight _ _) w ≤
      karcherFun (FiniteProbability.mix midpointWeight _ _) z
    rw [karcherFun_mix_dirac, karcherFun_mix_dirac, hwa, hwb]
    nlinarith only [hp2, sq_nonneg (dist z a - dist z b)]
  refine ⟨(FlatTorus.convexityRadius_eq hn).symm, ?_, ?_, μ, c, y, ?_,
    hmin c hca hcb, hmin y hya hyb, ?_⟩
  · intro x v w hvw
    rw [FlatTorus.sectionalCurvature_eq_zero]
    norm_num
  · rw [show √(1 / 4 : ℝ) = 1 / 2 by
      rw [show (1 / 4 : ℝ) = (1 / 2)^2 by norm_num, Real.sqrt_sq_eq_abs, abs_of_nonneg]
      norm_num]
    linarith
  · intro x hx
    have h := FiniteProbability.support_mix_subset midpointWeight
      (FiniteProbability.dirac a) (FiniteProbability.dirac b)
      (show x ∈ (μ.weights.support : Set _) from hx)
    rw [FiniteProbability.support_dirac, FiniteProbability.support_dirac] at h
    have h' : x = a ∨ x = b := by simpa [or_comm] using h
    rcases h' with rfl | rfl
    · exact mem_closedBall.mpr (by rw [dist_comm, hca])
    · exact mem_closedBall.mpr (by rw [dist_comm, hcb])
  · rw [hyc]
    linarith [pi_pos]

/-- At the convexity radius, a point of the closed Čech thickening of the flat torus has
two distinct Karcher means. -/
theorem exists_nonunique_karcherMean_cechLe_at_convexityRadius_flatTorus
    {n : ℕ} (hn : 1 ≤ n) [MeasurableSpace (FlatTorus n)] [BorelSpace (FlatTorus n)] :
    ∃ μ : ComplexThickening (cechLe (FlatTorus n) (π / 2)),
      ¬ ∃! y, IsFrechetBarycenter 2 μ.1.toMeasure y := by
  obtain ⟨-, -, -, μ, c, y, hs, hc, hy, hyc⟩ :=
    exists_karcherMinimizer_outside_closedBall_at_convexityRadius_flatTorus hn
  have : IsGeodesicSpace (FlatTorus n) :=
    isGeodesicSpace_of_completeSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
  have hface : μ.weights.support ∈ cechLe (FlatTorus n) (π / 2) := by
    refine mem_cechLe.mpr ⟨μ.support_nonempty, c, fun x hx => ?_⟩
    rw [closure_ball_eq_closedBall_of_isGeodesicSpace x (by positivity), mem_closedBall, dist_comm]
    exact mem_closedBall.mp (hs x hx)
  refine ⟨⟨μ, hface⟩, ?_⟩
  rintro ⟨z, -, huniq⟩
  have hcz := huniq c ((isFrechetBarycenter_two_iff μ c).mpr hc)
  have hyz := huniq y ((isFrechetBarycenter_two_iff μ y).mpr hy)
  rw [hyz, hcz, dist_self] at hyc
  linarith [pi_pos]

end MetricReconstruction

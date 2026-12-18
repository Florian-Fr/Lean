module

public import MetricReconstruction.KarcherReconstruction
public import MetricReconstruction.KarcherRipsRadial

@[expose] public section

/-!
# Reconstruction for strict Vietoris–Rips thickenings

At the strict Vietoris–Rips scale, every atom is a center of a supporting ball. The mean
belongs to every such ball. For two candidate means, the midpoint belongs to every atom's
ball by geodesic convexity. The endpoints also lie within distance `r` of the midpoint,
so squared-distance comparison at the same radius gives the strict inequality needed for
uniqueness.
-/

noncomputable section

open Bundle Metric Real Set TopComb TopComb.Jung TauCeti.Manifold
open scoped ContDiff ContinuousMap ENNReal Manifold

namespace MetricReconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]

/-- A finite law of support diameter strictly less than the scale has a unique Karcher mean
when the scale is below the convexity radius and its double is in the comparison hemisphere. -/
theorem existsUnique_karcherMean_riemannian_of_support_diam_lt {κ r : ℝ}
    (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r < convexityRadius M) (hrκ : √κ * (2 * r) ≤ π / 2)
    {μ : FiniteProbability M}
    (hdiam : ∀ x ∈ μ.weights.support, ∀ y ∈ μ.weights.support, dist x y < r) :
    ∃! y, TauCeti.IsFrechetBarycenter 2 μ.toMeasure y := by
  have : ProperSpace M := properSpace_of_completeSpace I
  have hconv (p : M) : GeodesicallyConvex (ball p r) :=
    geodesicallyConvex_ball_of_lt_convexityRadius hr hρ p
  have hbound : r < π / (2 * √κ) := by
    apply (lt_div_iff₀ (mul_pos (by norm_num) (sqrt_pos.mpr hκ))).mpr
    calc
      r * (2 * √κ) = √κ * (2 * r) := by ring
      _ ≤ π / 2 := hrκ
      _ < π := by linarith [pi_pos]
  have hmean (y : M) (hy : TauCeti.IsFrechetBarycenter 2 μ.toMeasure y) (x : M)
      (hx : x ∈ μ.weights.support) : y ∈ ball x r :=
    mem_ball_of_karcherMinimizer_of_support_diam_lt hκ hK hρ hrκ hdiam hx
      ((isFrechetBarycenter_two_iff μ y).mp hy)
  obtain ⟨p, hp⟩ := μ.support_nonempty
  obtain ⟨y, hy⟩ := exists_isFrechetBarycenter_two μ
  refine ⟨y, hy, fun z hz => ?_⟩
  let A := {a : M | ∀ x ∈ μ.weights.support, a ∈ ball x r}
  refine eq_of_karcherMinimizer_of_forall_support_sq_lt (A := A) ?_ (hmean z hz) (hmean y hy)
    ((isFrechetBarycenter_two_iff μ z).mp hz) ((isFrechetBarycenter_two_iff μ y).mp hy)
  intro a ha b hb hab
  have hap := ha p hp
  have hbp := hb p hp
  obtain ⟨γ, hγ, _⟩ := (hconv p a hap b hbp).1
  let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let m := γ t
  have habr : dist a b < 2 * r := by
    rw [two_mul]
    exact (dist_triangle a p b).trans_lt
      (add_lt_add (mem_ball.mp hap) (by rw [dist_comm]; exact mem_ball.mp hbp))
  have ham : a ∈ ball m r := by
    rw [mem_ball, hγ.dist_source t]
    change 1 / 2 * dist a b < r
    linarith
  have hmb : b ∈ ball m r := by
    have h := hγ.dist_eq t 1
    rw [hγ.target] at h
    change dist m b = |(1 / 2 : ℝ) - 1| * dist a b at h
    norm_num at h
    rw [mem_ball, dist_comm, h]
    linarith
  refine ⟨m, fun x hx => ?_⟩
  have hxm : x ∈ ball m r := by
    rw [mem_ball, dist_comm]
    exact (hconv x).mem (ha x hx) (hb x hx) hγ t
  simpa [dist_comm x] using dist_sq_midpoint_lt_of_sectionalCurvatureLE hK hr
    (fun _ => hbound) (hconv m) hxm ham hmb hab hγ rfl

/-- Strict Vietoris–Rips thickenings retract to a complete Riemannian manifold below the
convexity radius and in the comparison hemisphere. -/
theorem karcherHomotopyEquiv_riemannian_vietorisRipsLt_of_support_diam_lt {κ r : ℝ}
    (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r < convexityRadius M) (hrκ : √κ * (2 * r) ≤ π / 2) :
    ∃ e : ComplexThickening (vietorisRipsLt M r) ≃ₕ M,
      (∀ μ, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLt hr) x := by
  have : ProperSpace M := properSpace_of_completeSpace I
  refine karcherHomotopyEquiv_vietorisRipsLt hr (fun μ => ?_) (fun μ y hy x hx => ?_)
  · exact existsUnique_karcherMean_riemannian_of_support_diam_lt hκ hr hK hρ hrκ μ.2.2
  · rw [dist_comm]
    exact mem_ball_of_karcherMinimizer_of_support_diam_lt hκ hK hρ hrκ μ.2.2 hx
      ((isFrechetBarycenter_two_iff μ.1 y).mp hy)

end MetricReconstruction

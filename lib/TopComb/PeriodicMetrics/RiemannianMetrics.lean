module

public import TopComb.PeriodicMetrics.AsymptoticVolume
public import TopComb.MetricVolume.HausdorffVolume
public import TauCeti.Geometry.Manifold.Riemannian.LengthSpace
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity

/-!
# Periodic Riemannian metrics

Let `V` be a real vector space of dimension `n` with a continuous Riemannian metric, that is, with
an inner product on every tangent space that depends continuously on the point. The metric is
periodic for a lattice `L` in `V` if the translations by the elements of `L` preserve the lengths of
tangent vectors: `IsPeriodicRiemannian L`. The Riemannian distance is then a periodic length metric,
`riemannianPeriodicMetric`.

The Riemannian volume `ν` is invariant under `L`, finite on compact sets, and has the same null sets
as the Lebesgue measure. The asymptotic volume of the metric is therefore
`ν F * μ D / covolume L μ > 0`, where `F` is a bounded fundamental domain and `D` is the unit ball
of the stable norm (`riemannian_asymptoticVolume_eq`, `riemannian_asymptoticVolume_pos`).

The vector space `V` has a norm in order to be a manifold; the norm is not related to the Riemannian
metric. It should not come from an inner product, because then `V` has already a Riemannian metric;
the space `Fin n → ℝ` is a suitable model of `ℝⁿ`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 8.5.3
-/

@[expose] public section

open Filter Module Set Topology Metric TauCeti MeasureTheory Bornology Bundle Manifold
  TauCeti.Manifold
open scoped ContDiff

namespace TopComb.PeriodicMetrics

/-- The Riemannian volume is invariant under isometric actions. -/
theorem vaddInvariantMeasure_riemannianVolume {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] (G : Type*) [AddGroup G] [AddAction G M]
    [IsIsometricVAdd G M] : VAddInvariantMeasure G M (riemannianVolume I M) := by
  rw [MetricVolume.riemannianVolume_eq_euclideanHausdorffMeasure]
  infer_instance

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [RiemannianBundle (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x)]

/-- A Riemannian metric on `V` is **periodic** for `L` if the translations by the elements of `L`
preserve the lengths of tangent vectors. The tangent spaces of `V` are identified with `V`. -/
def IsPeriodicRiemannian (L : Submodule ℤ V) : Prop :=
  ∀ a ∈ L, ∀ x v : V, ‖(show TangentSpace 𝓘(ℝ, V) (x + a) from v)‖ =
    ‖(show TangentSpace 𝓘(ℝ, V) x from v)‖

variable {L : Submodule ℤ V}

omit [FiniteDimensional ℝ V] in
/-- The Riemannian distance of a periodic Riemannian metric is invariant under the lattice. -/
theorem IsPeriodicRiemannian.riemannianEDist_add (h : IsPeriodicRiemannian L) {a : V} (ha : a ∈ L)
    (x y : V) :
    riemannianEDist 𝓘(ℝ, V) (x + a) (y + a) = riemannianEDist 𝓘(ℝ, V) x y := by
  have key (b : V) (hb : b ∈ L) (x y : V) :
      riemannianEDist 𝓘(ℝ, V) (x + b) (y + b) ≤ riemannianEDist 𝓘(ℝ, V) x y := by
    have hd (x : V) : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun x : V ↦ x + b) x =
        ContinuousLinearMap.id ℝ V := by
      rw [mfderiv_eq_fderiv, fderiv_add_const]
      exact fderiv_id
    have := riemannianEDist_le_mul (I := 𝓘(ℝ, V)) (J := 𝓘(ℝ, V)) (f := fun x : V ↦ x + b) (C := 1)
      (contDiff_id.add contDiff_const).contMDiff one_ne_zero (fun x v ↦ by
        rw [hd, NNReal.coe_one, one_mul]
        exact (h b hb x v).le) x y
    rwa [ENNReal.coe_one, one_mul] at this
  refine le_antisymm (key a ha x y) ?_
  simpa using key (-a) (L.neg_mem ha) (x + a) (y + a)

variable [IsContinuousRiemannianBundle V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x)]

/-- **The Riemannian distance of a periodic Riemannian metric**, as a periodic metric. -/
noncomputable def riemannianPeriodicMetric (h : IsPeriodicRiemannian L) : PeriodicMetric L where
  toMetricSpace := MetricSpace.ofRiemannianMetric 𝓘(ℝ, V) V
  topology_eq := rfl
  dist_add_right' _ ha x y := congrArg ENNReal.toReal (h.riemannianEDist_add ha x y)

omit [FiniteDimensional ℝ V] in
theorem riemannianPeriodicMetric_dist (h : IsPeriodicRiemannian L) (x y : V) :
    (riemannianPeriodicMetric h).dist x y = (riemannianEDist 𝓘(ℝ, V) x y).toReal := rfl

instance isLengthSpace_riemannianPeriodicMetric (h : IsPeriodicRiemannian L) :
    IsLengthSpace (riemannianPeriodicMetric h).Space :=
  letI : MetricSpace V := MetricSpace.ofRiemannianMetric 𝓘(ℝ, V) V
  isLengthSpace (M := V) 𝓘(ℝ, V)

variable [MeasurableSpace V] [BorelSpace V]

/-- The Riemannian volume of a periodic Riemannian metric is invariant under the lattice. -/
theorem IsPeriodicRiemannian.vaddInvariantMeasure (h : IsPeriodicRiemannian L) :
    VAddInvariantMeasure L V (riemannianVolume 𝓘(ℝ, V) V) :=
  letI : MetricSpace V := MetricSpace.ofRiemannianMetric 𝓘(ℝ, V) V
  haveI : IsIsometricVAdd L V :=
    inferInstanceAs (IsIsometricVAdd L (riemannianPeriodicMetric h).Space)
  vaddInvariantMeasure_riemannianVolume 𝓘(ℝ, V) V L

/-- The Riemannian volume of a Riemannian metric on `V` is absolutely continuous with respect to
every Haar measure. -/
theorem riemannianVolume_absolutelyContinuous (μ : Measure V) [μ.IsAddHaarMeasure] :
    riemannianVolume 𝓘(ℝ, V) V ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hμ ↦ ?_
  rw [riemannianVolume_eq_zero_iff_image_of_subset (α := (0 : V)) (by simp) μ]
  simpa using hμ

variable (V) in
theorem riemannianVolume_ne_zero : riemannianVolume 𝓘(ℝ, V) V ≠ 0 := by
  have h := lintegral_riemannianVolume_pos (I := 𝓘(ℝ, V)) (M := V) (f := fun _ ↦ 1)
    continuous_const ⟨0, one_pos⟩
  intro h0
  rw [h0, lintegral_zero_measure] at h
  exact lt_irrefl _ h

variable [DiscreteTopology L] [IsZLattice ℝ L] {F : Set V}

/-- **The asymptotic volume of a periodic Riemannian metric**: the volumes of the balls of radius
`r` about any point, divided by `r ^ n`, tend to `ν F * μ D / covolume L μ`. Here `ν` is the
Riemannian volume, `F` a bounded fundamental domain of `L`, `D` the unit ball of the stable norm,
and `μ` any Haar measure. -/
theorem tendsto_riemannianVolume_ball_div_pow (h : IsPeriodicRiemannian L)
    (hF : IsAddFundamentalDomain L F (riemannianVolume 𝓘(ℝ, V) V)) (hFb : IsBounded F)
    (μ : Measure V) [μ.IsAddHaarMeasure] (x : V) :
    Tendsto (fun r : ℝ ↦ (riemannianVolume 𝓘(ℝ, V) V).real
        {y | (riemannianPeriodicMetric h).dist x y < r} / r ^ finrank ℝ V) atTop
      (𝓝 ((riemannianVolume 𝓘(ℝ, V) V).real F *
        μ.real {v | (riemannianPeriodicMetric h).stableNorm v ≤ 1} / ZLattice.covolume L μ)) :=
  haveI := h.vaddInvariantMeasure
  (riemannianPeriodicMetric h).tendsto_measureReal_ball_div_pow hF hFb μ x

theorem riemannian_asymptoticVolume_eq (h : IsPeriodicRiemannian L)
    (hF : IsAddFundamentalDomain L F (riemannianVolume 𝓘(ℝ, V) V)) (hFb : IsBounded F)
    (μ : Measure V) [μ.IsAddHaarMeasure] :
    (riemannianPeriodicMetric h).asymptoticVolume (riemannianVolume 𝓘(ℝ, V) V) =
      (riemannianVolume 𝓘(ℝ, V) V).real F *
        μ.real {v | (riemannianPeriodicMetric h).stableNorm v ≤ 1} / ZLattice.covolume L μ :=
  haveI := h.vaddInvariantMeasure
  (riemannianPeriodicMetric h).asymptoticVolume_eq hF hFb μ

/-- The asymptotic volume of a periodic Riemannian metric is positive. -/
theorem riemannian_asymptoticVolume_pos (h : IsPeriodicRiemannian L) :
    0 < (riemannianPeriodicMetric h).asymptoticVolume (riemannianVolume 𝓘(ℝ, V) V) := by
  have := h.vaddInvariantMeasure
  obtain ⟨F, hFb, -, hF⟩ := exists_isAddFundamentalDomain L (riemannianVolume 𝓘(ℝ, V) V)
  exact (riemannianPeriodicMetric h).asymptoticVolume_pos hF hFb
    (hF.measure_ne_zero (riemannianVolume_ne_zero V))

end TopComb.PeriodicMetrics

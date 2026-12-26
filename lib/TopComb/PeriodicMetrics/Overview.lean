module

public import TopComb.PeriodicMetrics.DegenerateStableNorm
public import TopComb.PeriodicMetrics.MinimalLoops
public import TopComb.PeriodicMetrics.RiemannianMetrics
public import TopComb.PeriodicMetrics.WordMetrics

/-!
# Periodic metrics: overview

This module imports the theory of invariant metrics on lattices and of periodic metrics on vector
spaces. The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Section 8.5.

`V` is a real vector space of finite dimension `n` with a norm, and `L : Submodule ℤ V` is a lattice
in `V`, with the assumptions `[DiscreteTopology L] [IsZLattice ℝ L]`; for example `integerLattice n`
is the lattice `ℤⁿ` in `ℝⁿ`. The norm of `V` is an auxiliary one.

## Invariant metrics on lattices

An invariant metric on `L` is written as a seminorm `p : AddGroupSeminorm L`, with `p g = d (0, g)`;
see `ofInvariantDist`.

* `stableNorm p`: the stable norm, the only seminorm on `V` with `p (n • g) / n → stableNorm p g`
  for `g ∈ L` (`existsUnique_stableNorm`).
* `exists_abs_div_stableNorm_sub_one_le`: if the stable norm is a norm, then `p g / stableNorm p g`
  tends to `1`. `exists_le_stableNorm_add` holds for every stable norm.
* `eventually_smul_approx`: if the stable norm is a norm, then `(V, stableNorm p)` is the asymptotic
  cone of `L`. For actions of `L` on metric spaces see `exists_asymptoticCone`.
* `exists_le_stableNorm_add_const`: if `p` is roughly geodesic, then `p` and its stable norm differ
  by a bounded function.
* `closedBall_stableNorm_wordSeminorm`: for word metrics the unit ball of the stable norm is the
  convex hull of the generators and their negatives.
* `exists_sqrtSeminorm_eq_two_mul`, `not_exists_approx_isometry`: an example whose stable norm is
  not a norm.

## Periodic metrics

A `PeriodicMetric L` is a metric on `V` that induces the topology of `V` and is invariant under `L`;
it is a length metric if `[IsLengthSpace d.Space]`. Periodic Riemannian metrics are
`riemannianPeriodicMetric`.

* `PeriodicMetric.exists_abs_dist_sub_stableNorm_le`: a periodic length metric differs from its
  stable norm by a bounded function (theorem of D. Burago).
* `PeriodicMetric.translationLength_nsmul`, `PeriodicMetric.stableNorm_eq_translationLength`: in the
  plane the length `ℓ v` of shortest loops with the rotation vector `v` satisfies
  `ℓ (n • v) = n * ℓ v` and is the stable norm of `v`.
* `exists_self_intersection`: loops in two-dimensional tori with a rotation vector `n • v`.
* `PeriodicMetric.exists_line`: periodic lines.
* `PeriodicMetric.tendsto_asymptoticVolume`, `PeriodicMetric.asymptoticVolume_eq`: the asymptotic
  volume.

## Example

The metric of a norm is a periodic metric for every lattice. It is equal to its stable norm, and its
asymptotic volume is the volume of the unit ball.
-/

public section

open Filter Module Set Topology MeasureTheory TauCeti

namespace TopComb.PeriodicMetrics

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (L : Submodule ℤ V)

instance isLengthSpace_ofNorm : IsLengthSpace (PeriodicMetric.ofNorm L).Space :=
  inferInstanceAs (IsLengthSpace V)

variable [DiscreteTopology L] [IsZLattice ℝ L]

/-- The stable norm of the metric of a norm is the norm. -/
theorem stableNorm_ofNorm (v : V) : (PeriodicMetric.ofNorm L).stableNorm v = ‖v‖ := by
  have h : normSeminorm ℝ V = (PeriodicMetric.ofNorm L).stableNorm := by
    refine eq_stableNorm _ fun g ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [PeriodicMetric.orbitSeminorm_toSpace, PeriodicMetric.ofNorm_dist, zero_add, zero_sub,
      norm_neg]
    change ‖(g : V)‖ = ‖n • (g : V)‖ / n
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast, mul_div_cancel_left₀ _ hn']
  exact (DFunLike.congr_fun h v).symm

/-- The asymptotic volume of the metric of a norm is the volume of the unit ball. -/
theorem asymptoticVolume_ofNorm [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] :
    (PeriodicMetric.ofNorm L).asymptoticVolume μ = μ.real (Metric.closedBall 0 1) := by
  have : VAddInvariantMeasure L V μ := inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup V μ)
  obtain ⟨F, hFb, -, hF⟩ := exists_isAddFundamentalDomain L μ
  have h : {v : V | (PeriodicMetric.ofNorm L).stableNorm v ≤ 1} = Metric.closedBall 0 1 := by
    ext v
    simp [stableNorm_ofNorm]
  rw [PeriodicMetric.asymptoticVolume_eq _ hF hFb μ, h,
    ZLattice.covolume_eq_measure_fundamentalDomain L μ hF, mul_div_cancel_left₀]
  rw [← ZLattice.covolume_eq_measure_fundamentalDomain L μ hF]
  exact (ZLattice.covolume_pos L μ).ne'

end TopComb.PeriodicMetrics

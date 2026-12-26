module

public import TopComb.LengthSpaces.Geodesics
public import TopComb.LengthSpaces.Midpoints
public import TopComb.MetricConvergence.Convergence
import TopComb.LengthSpaces.HopfRinow
import TopComb.LengthStructures.FiniteDistance
import TopComb.PointedConvergence.Limits

/-!
# Gromov–Hausdorff limits of length spaces

A complete Gromov–Hausdorff limit of length spaces is a length space, because the images of
approximate midpoints under approximate isometries are approximate midpoints. For compact spaces
this means that the length spaces form a closed subset of the Gromov–Hausdorff space.

## Main results

* `isLengthSpace_of_forall_isApproxIsometry`: a complete space that is approximated by length spaces
  is a length space.
* `isLengthSpace_of_tendsto`: complete limits along any filter are length spaces;
  `isGeodesicSpace_of_tendsto`: compact limits are geodesic spaces.
* `isClosed_setOf_isLengthSpace`: the length spaces are a closed subset of `GHSpace`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 7.5.
-/

@[expose] public section

open Filter Metric Set Topology TauCeti GromovHausdorff TopComb.LengthSpaces
  TopComb.MetricConvergence

namespace TopComb.LengthSpaceLimits

universe u

/-- A complete metric space is a length space if for each `ε > 0` there is an `ε`-isometry from a
length space to it. -/
theorem isLengthSpace_of_forall_isApproxIsometry {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (h : ∀ ε > 0, ∃ (X : Type u) (_ : PseudoMetricSpace X) (_ : IsLengthSpace X) (f : X → Y),
      IsApproxIsometry ε f) : IsLengthSpace Y := by
  refine isLengthSpace_of_exists_approx_midpoint fun y z ε hε ↦ ?_
  obtain ⟨X, _, _, f, hf⟩ := h (ε / 6) (by positivity)
  obtain ⟨y', hy⟩ := hf.exists_dist_le y
  obtain ⟨z', hz⟩ := hf.exists_dist_le z
  have h1 : dist y' z' ≤ dist y z + 3 * (ε / 6) := by
    linarith [hf.dist_le' y' z', dist_triangle4 (f y') y z (f z'), dist_comm z (f z')]
  obtain ⟨m, hm1, hm2⟩ := PointedConvergence.exists_dist_eq_and_dist_lt y' z' (t := dist y' z' / 2)
    ⟨by positivity, half_le_self dist_nonneg⟩ (show 0 < ε / 6 by positivity)
  exact ⟨f m, by linarith [dist_triangle_left y (f m) (f y'), hf.dist_le y' m],
    by linarith [dist_triangle (f m) (f z') z, hf.dist_le m z']⟩

/-- **Limits of length spaces are length spaces** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Theorem 7.5.1): if the spaces `X i` converge to the complete space `Y` in
the sense of Gromov–Hausdorff, along any filter, and `X i` is a length space for `i` in a set that
meets every set of the filter, then `Y` is a length space. No space has to be compact. -/
theorem isLengthSpace_of_tendsto {ι : Type*} {l : Filter ι} {X : ι → Type u}
    [∀ i, PseudoMetricSpace (X i)] {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (h : Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0))
    (hX : ∃ᶠ i in l, IsLengthSpace (X i)) : IsLengthSpace Y :=
  isLengthSpace_of_forall_isApproxIsometry fun ε hε ↦
    let ⟨i, hi, f, hf⟩ := (hX.and_eventually (tendsto_correspondenceEGHDist_iff.1 h ε hε)).exists
    ⟨X i, _, hi, f, hf⟩

/-- Compact limits of length spaces are geodesic spaces: any two points are joined by a shortest
path. -/
theorem isGeodesicSpace_of_tendsto {ι : Type*} {l : Filter ι} {X : ι → Type u}
    [∀ i, PseudoMetricSpace (X i)] {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (h : Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0))
    (hX : ∃ᶠ i in l, IsLengthSpace (X i)) : IsGeodesicSpace Y :=
  have := isLengthSpace_of_tendsto h hX
  isGeodesicSpace_of_completeSpace

/-- **The length spaces form a closed subset of the Gromov–Hausdorff space.** -/
theorem isClosed_setOf_isLengthSpace : IsClosed {p : GHSpace | IsLengthSpace p.Rep} := by
  refine isClosed_of_closure_subset fun p hp ↦ ?_
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.1 hp
  refine isLengthSpace_of_tendsto (l := atTop) (X := fun n ↦ (q n).Rep) ?_ (.of_forall hq)
  rw [← tendsto_toGHSpace_iff]
  simpa only [GHSpace.toGHSpace_rep] using hlim

/-- The isometry class of a nonempty compact space belongs to this closed set if and only if the
space is a length space. -/
theorem isLengthSpace_rep_toGHSpace_iff (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    IsLengthSpace (toGHSpace X).Rep ↔ IsLengthSpace X := by
  obtain ⟨e⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 (toGHSpace X).toGHSpace_rep
  exact ⟨fun _ ↦ LengthStructures.isLengthSpace_of_isometryEquiv e.symm,
    fun _ ↦ LengthStructures.isLengthSpace_of_isometryEquiv e⟩

end TopComb.LengthSpaceLimits

module

public import TopComb.AlexandrovLimits.Collapse
public import TopComb.AlexandrovLimits.Compactness
public import TopComb.AlexandrovLimits.PointedCompactness

/-!
# Limits of Alexandrov spaces and Gromov's compactness theorem

Sections 10.7, 10.8 and 10.9.1 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001: lower curvature bounds and bounds for the dimension pass to limits, and the Alexandrov spaces
of curvature at least `κ`, dimension at most `n` and diameter at most `D` form a compact set.

## Definitions

* `ApproximatesFiniteSets X l Y`: finite subsets of `Y` have almost isometric copies in the spaces
  `X i`. Gromov–Hausdorff limits and limits of pointed spaces have this property.
* `alexandrovClass κ n`, `alexandrovClassDiam κ n D`: classes of compact Alexandrov spaces in the
  Gromov–Hausdorff space.
* `CollapsingTorus a c`: a flat torus that is the product of the circle of length `a` with the same
  circle scaled by `c`.

## Limits

* `isAlexandrov_of_tendsto`, `isAlexandrov_of_tendstoPointed`: **limits of Alexandrov spaces are
  Alexandrov spaces** (Proposition 10.7.1), also for curvature bounds that converge;
  `curvatureGE_of_tendsto`, `curvatureGE_of_tendstoPointed` for the local definition of the bound.
* `isAlexandrov_and_dimH_le_of_tendsto`, `isAlexandrov_and_dimH_le_of_tendstoPointed`: **limits of
  spaces of dimension at most `n` have dimension at most `n`** (Corollary 10.8.25).
* `ApproximatesFiniteSets.eventually_le_dimH`: the dimension is lower semicontinuous.

## Compactness

* `IsAlexandrov.card_le_of_dimH_le`: the packing estimate with an explicit constant
  (Lemma 10.9.2); `exists_forall_ballHasNet`: finite nets in balls.
* `isCompact_alexandrovClassDiam`, `isCompact_alexandrovClass`: **Gromov's compactness theorem**
  (Theorem 10.7.2); `properSpace_alexandrovClass`; `exists_subseq_tendsto_isAlexandrov` for
  sequences.
* `exists_subseq_tendstoPointed_isAlexandrov`: compactness for pointed spaces, without a bound for
  the diameters; `exists_subseq_tendstoPointed_scaledSpace` for rescaled spaces `c X`, `c → ∞`;
  `isAlexandrov_and_dimH_le_of_isTangentCone`: tangent cones have curvature at least `0`.
* `CollapsingTorus.dimH_eq`, `CollapsingTorus.tendsto`: two-dimensional flat tori that converge to a
  circle (Remark 10.7.6).

The examples below show that the bound for the dimension in the compactness theorem is an inequality
for a reason: thin flat tori of dimension `2` lie in a compact class, and their limit is a circle.
-/

public section

open Set Filter TauCeti GromovHausdorff TopComb.LengthSpaces TopComb.AlexandrovSpaces
open scoped Topology

namespace TopComb.AlexandrovLimits

/-- The Alexandrov spaces of curvature at least `1` and dimension at most `2` form a compact set. -/
example : IsCompact (alexandrovClass 1 2) := isCompact_alexandrovClass one_pos 2

/-- Every thin torus belongs to the class of the spaces of curvature at least `0` and dimension at
most `2`, and so does the limit, a circle. -/
example (a : ℝ) [Fact (0 < a)] (c : ℝ) [NeZero c] :
    toGHSpace (CollapsingTorus a c) ∈ alexandrovClass 0 2 ∧
      toGHSpace (AddCircle a) ∈ alexandrovClass 0 2 := by
  refine ⟨(toGHSpace_mem_alexandrovClass_iff _).2 ⟨CollapsingTorus.isAlexandrov a c, ?_⟩,
    (toGHSpace_mem_alexandrovClass_iff _).2 ⟨isAlexandrov_zero_addCircle a, ?_⟩⟩
  · rw [CollapsingTorus.dimH_eq]; norm_num
  · rw [dimH_univ_addCircle]; norm_num

/-- The dimension of the thin tori is not continuous: it is `2` for all of them, and `1` for the
limit. -/
example (a : ℝ) [Fact (0 < a)] :
    (∀ (c : ℝ) [NeZero c], dimH (univ : Set (CollapsingTorus a c)) = 2) ∧
      dimH (univ : Set (AddCircle a)) = 1 ∧
      Tendsto (fun c : ℝ => Metric.correspondenceEGHDist (CollapsingTorus a c) (AddCircle a)) (𝓝 0)
        (𝓝 0) :=
  ⟨fun c _ => CollapsingTorus.dimH_eq a c, dimH_univ_addCircle a, CollapsingTorus.tendsto a⟩

end TopComb.AlexandrovLimits

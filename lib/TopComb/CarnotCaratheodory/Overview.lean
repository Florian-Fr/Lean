module

public import TopComb.CarnotCaratheodory.ManifoldPaths
public import TopComb.CarnotCaratheodory.PenalizedDistance
public import TopComb.CarnotCaratheodory.ShortestPaths
public import TopComb.CarnotCaratheodory.SmoothPaths
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Carnot–Carathéodory distances: overview

This module imports the theory of Carnot–Carathéodory distances and the theorem of Chow and
Rashevsky. The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Section 5.4.

All distances have values in `[0, ∞]`, and they are the distances of length structures
(`TopComb.LengthStructures.LengthStructure`). For a length structure `L` the type `L.Space` carries
the distance.

## The distances

* `controlDistance V Ω`: the distance of finitely many vector fields `V i` on a subset `Ω` of a
  normed space. The length of a path with `γ' = Σ uᵢ Vᵢ(γ)` is the integral of the smallest norm of
  the controls, `controlNorm`. The fields may be linearly dependent.
* `horizontalDistance H Ω`: the distance of a distribution `H` of linear subspaces, with the length
  for the norm (`horizontalDistance_lt_iff`). For other norms see `tangentStructure`.
* `mcontrolDistance I V`: the distance of vector fields on a manifold.
* `finslerOn`, `finslerManifold`: the length structures of functions `F(x, v)` with values in
  `[0, ∞]` and `F(x, k v) = |k| F(x, v)`.

## The theorem of Chow and Rashevsky

The hypothesis `IsBracketGenerating V Ω`, or `IsMBracketGenerating I V` on manifolds, says that the
iterated Lie brackets of the fields span the tangent space at each point. The number of the brackets
is not bounded.

* `controlDistance_ne_top`, `horizontalDistance_ne_top`, `mcontrolDistance_ne_top`: the distances
  are finite on connected open sets and on connected manifolds.
* `controlHomeomorph`, `horizontalHomeomorph`, `mcontrolHomeomorph`: the distances induce the
  topology.
* `joinedByControls_of_isBracketGenerating`, `mjoinedByControls_of_isMBracketGenerating`,
  `exists_contMDiff_horizontal`: any two points are joined by a smooth admissible path.
* `eventually_lt_of_isBracketGenerating`: the local theorem, for all functions of two points that
  satisfy the triangle inequality and are small along the integral curves of the fields.

## Shortest paths and limits

* `isStrictlyIntrinsic_controlStructure`, `isStrictlyIntrinsic_mcontrolStructure`: shortest paths
  exist if the distance is complete.
* `isStrictlyIntrinsic_controlStructure_univ`: the distance is complete for fields of linear growth
  on the whole space.
* `isStrictlyIntrinsic_mcontrolStructure_of_compactSpace`: the distance is complete on compact
  manifolds.
* `exists_shortest_horizontal_curve`: shortest Lipschitz curves tangent to a distribution, without a
  condition on the brackets.
* `tendsto_pathEDist_quadraticStructure`: Carnot–Carathéodory distances are limits of Riemannian
  distances.

## Example

The *Grushin plane* is `ℝ²` with the fields `(1, 0)` and `(0, x)`. The second field vanishes on the
line `x = 0`, and there the bracket `(0, 1)` of the two fields gives the missing direction. The
distance is finite and induces the topology of the plane, and any two points are joined by a
shortest path.
-/

public section

open Set VectorField TopComb.LengthStructures
open scoped ENNReal

namespace TopComb.CarnotCaratheodory

/-- The fields `(1, 0)` and `(0, x)` of the Grushin plane. -/
def grushinField : Fin 2 → ℝ × ℝ → ℝ × ℝ :=
  ![fun _ => (1, 0), fun p => (0, p.1)]

theorem contDiff_grushinField (i : Fin 2) : ContDiff ℝ 2 (grushinField i) := by
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const.prodMk contDiff_fst

/-- The fields of the Grushin plane and their bracket span the plane at each point. -/
theorem isBracketGenerating_grushinField : IsBracketGenerating grushinField univ := by
  intro p _
  have hd (i : Fin 2) : Differentiable ℝ (grushinField i) :=
    (contDiff_grushinField i).differentiable (by simp)
  have hb : lieBracket ℝ (grushinField 0) (grushinField 1) p = (0, 1) := by
    have h0 : HasFDerivAt (grushinField 0) (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := hasFDerivAt_const _ p
    have h1 : HasFDerivAt (grushinField 1)
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      (hasFDerivAt_const (0 : ℝ) p).prodMk hasFDerivAt_fst
    rw [lieBracket, h0.fderiv, h1.fderiv]
    simp [grushinField]
  refine eq_top_iff.2 fun w _ => ?_
  have hw : w = w.1 • grushinField 0 p +
      w.2 • lieBracket ℝ (grushinField 0) (grushinField 1) p := by
    rw [hb]
    simp [grushinField]
  rw [hw]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .of 0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .bracket (.of 0) (.of 1)
      (hd 0).differentiableOn (hd 1).differentiableOn, rfl⟩))

/-- The distances of the Grushin plane are finite. -/
theorem controlDistance_grushinField_ne_top (p q : (univ : Set (ℝ × ℝ))) :
    controlDistance grushinField univ p q ≠ ∞ :=
  controlDistance_ne_top isOpen_univ isPreconnected_univ
    (fun i => (contDiff_grushinField i).contDiffOn) isBracketGenerating_grushinField p q

/-- Any two points of the Grushin plane are joined by a shortest path. -/
theorem isStrictlyIntrinsic_grushinField :
    IsStrictlyIntrinsic (controlStructure grushinField univ).Space :=
  isStrictlyIntrinsic_controlStructure_univ contDiff_grushinField isBracketGenerating_grushinField
    (C := 1) fun p => by simp [Fin.sum_univ_two, grushinField, Prod.norm_def]

end TopComb.CarnotCaratheodory

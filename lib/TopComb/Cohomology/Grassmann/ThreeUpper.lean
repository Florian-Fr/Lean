module

public import TopComb.Cohomology.Grassmann.InteriorUpper
public import TopComb.Cohomology.Grassmann.TriplePower
public import TopComb.Cohomology.Grassmann.TripleChart
import all TopComb.Cohomology.Grassmann.BundleInjective

public section

/-! # The exceptional upper bound for three-planes in dimension `2^s + 1` -/

noncomputable section
namespace TopComb.Geometry

open TauCeti ProjectiveConf Examples Height CategoryTheory
open TopComb.Postnikov (pull)

/-- Splitting first a line, then its two-dimensional complement, detects the
vanishing of the exceptional power on the Grassmannian itself. -/
theorem grassmannOrientationClass_three_pow_pred_zero {s : ℕ} (hs : 2 ≤ s) :
    mono (grassmannOrientationClass 3 (2^s+1)) (2^(s+1)-1) = 0 := by
  let n := 2 ^ s
  let d := 2 ^ (s + 1) - 1
  obtain ⟨w, hw⟩ := three_charts n
  have he : (planeRest 2 n).comp (threeFst n) =
      (flagPlaneIn (n := n) (N := n+1) le_rfl).comp (threeSnd n) :=
    ContinuousMap.ext fun z => z.property
  have split : pull (planeBase 2 n) R 1 (grassmannOrientationClass 3 (n+1)) =
      pull (planeLine 2 n) R 1 (rpClass n) +
      pull (planeRest 2 n) R 1 (grassmannOrientationClass 2 (n+1)) :=
    pull_orientation_split (r := 2) (planeBase 2 n) (planeLine 2 n) (planeRest 2 n)
      planeRest_le planeLine_mem
  have rest : pull (threeFst n) R 1
      (pull (planeRest 2 n) R 1 (grassmannOrientationClass 2 (n+1))) =
      pull (threeSnd n) R 1 (flClass n) := by
    refine (Postnikov.pull_comp (threeFst n) (planeRest 2 n) R 1
      (grassmannOrientationClass 2 (n+1))).symm.trans ?_
    rw [he]
    exact (Postnikov.pull_comp (threeSnd n) _ _ _ _).trans
      (congrArg (pull (threeSnd n) R 1) (pull_flagPlaneIn le_rfl))
  apply planeBase_injective 2 n d
  refine Eq.trans ?_ (map_zero _).symm
  refine (pull_mono (planeBase 2 n) (grassmannOrientationClass 3 (n+1)) d).trans ?_
  rw [split]
  apply projective_pull_injective (threeFst n) 1 w hw d
  rw [pull_mono, map_zero, map_add, rest, ← Postnikov.pull_comp,
    flClass, xClass, map_add, map_add,
    ← add_assoc, ← Postnikov.pull_comp, ← Postnikov.pull_comp, ← Postnikov.pull_comp,
    ← Postnikov.pull_comp]
  exact power_eq_zero_triple hs _ _ _ (fun z => (three_orthogonal n z).1)
    (fun z => (three_orthogonal n z).2) (fun z => (threeSnd n z).property)

end TopComb.Geometry

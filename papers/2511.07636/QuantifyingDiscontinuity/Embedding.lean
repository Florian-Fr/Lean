module

public import QuantifyingDiscontinuity.Defs
public import TopComb.Discontinuity.SphereMap
public import Mathlib.Topology.Metrizable.Uniformity

@[expose] public section

/-!
# The general embedding obstruction

Theorem 3.3 of arXiv:2511.07636 for metrizable spaces: the absence of an odd continuous map
from the configuration space to the unit sphere gives a lower bound for the scale-invariant
modulus of every injection. The local convex approximation argument applies without a
compactness assumption on the configuration space or on the original space.
-/

noncomputable section

open TopComb TopComb.Discontinuity
open scoped ENNReal

namespace QuantifyingDiscontinuity

/-- Theorem 3.3 of arXiv:2511.07636 for metrizable spaces. -/
theorem theorem_3_3 {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {d : ℕ}
    (hX : ¬ ∃ g : C(Conf₂ X, Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      ∀ z, g (Conf₂.swap z) = -g z)
    (f : X → EuclideanSpace ℝ (Fin d)) (hf : Function.Injective f) :
    ENNReal.ofReal (Real.arccos (-1 / (d : ℝ))) ≤ alpha f hf := by
  classical
  cases d with
  | zero =>
    have hempty (z : Conf₂ X) : False := z.2 (hf (Subsingleton.elim _ _))
    exact False.elim (hX ⟨⟨fun z => (hempty z).elim,
      continuous_iff_continuousAt.mpr (fun z => (hempty z).elim)⟩,
      fun z => (hempty z).elim⟩)
  | succ d =>
    let := TopologicalSpace.metrizableSpaceMetric X
    by_contra hbound
    obtain ⟨g, hg⟩ := exists_continuous_odd_sphereMap (Conf₂.swap (X := X))
      Conf₂.swap_swap Conf₂.isometry_swap (normalizedDiff f hf) (normalizedDiff_swap f hf)
      (by simp : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))))
      (by simpa [alpha] using lt_of_not_ge hbound)
    apply hX
    refine ⟨⟨fun z => (g z).toSphere,
      AngSphere.homeomorph.continuous.comp g.continuous⟩, fun z => ?_⟩
    change (g (Conf₂.swap z)).toSphere = -(g z).toSphere
    rw [hg, AngSphere.toSphere_neg]

end QuantifyingDiscontinuity

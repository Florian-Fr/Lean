module

public import PaperLib.Topology.MetricSpace.Correspondence

@[expose] public section

/-! # The distortion of a relation with bounded displacement -/

noncomputable section
namespace GHSpheres

open scoped ENNReal

/-- The four-point estimate underlying Lemma 6.1. Each end of a pair can
move by its own distance. The two copies of the subspace may be presented by
any isometric embedding. -/
theorem displacement_bound {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {e : Y → X} (he : Isometry e) (x x' : X) (y y' : Y) :
    |dist x x' - dist y y'| ≤ dist x (e y) + dist x' (e y') := by
  simpa only [Real.dist_eq, he.dist_eq] using dist_dist_dist_le x x' (e y) (e y')

/-- **Lemma 6.1.** The distortion of a relation is at most twice the supremum
of its displacements. Extended distances cover both empty and unbounded relations. -/
theorem lemma61 {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : Y → X)
    (he : Isometry e) (R : Set (X × Y)) :
    Metric.edistortion R ≤ 2 * ⨆ p : R, edist p.val.1 (e p.val.2) := by
  apply Metric.edistortion_le_iff.mpr
  intro p hp q hq
  calc
    edist (dist p.1 q.1) (dist p.2 q.2) ≤ ENNReal.ofReal (dist p.1 (e p.2) + dist q.1 (e q.2)) := by
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (displacement_bound he _ _ _ _)
    _ = edist p.1 (e p.2) + edist q.1 (e q.2) := by rw [ENNReal.ofReal_add dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist]
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add (le_iSup (fun z : R => edist z.val.1 (e z.val.2)) ⟨p,hp⟩)
        (le_iSup (fun z : R => edist z.val.1 (e z.val.2)) ⟨q,hq⟩)

/-- The real-valued bound for a relation whose displacement is at most ε. -/
theorem distortion_le_twice_of_displacement_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {e : Y → X} (he : Isometry e) (R : Set (X × Y)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ p ∈ R, dist p.1 (e p.2) ≤ ε) : Metric.distortion R ≤ 2*ε := by
  have upper : Metric.edistortion R ≤ ENNReal.ofReal (2*ε) := by
    apply Metric.edistortion_le_iff.mpr
    intro p hp q hq
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    have := displacement_bound he p.1 q.1 p.2 q.2
    linarith [h p hp, h q hq]
  simpa only [Metric.distortion_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*ε)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top upper

end GHSpheres

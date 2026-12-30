module

public import TopComb.ZigzagDistance.Distortion
public import TopComb.ZigzagDistance.Extended
public import TopComb.ZigzagDistance.Fold

/-!
# Comparing neighborhoods in a metric graph

Corollaries 5 and 6 of arXiv:1903.08298 with the extended-persistence
description from Section 4. The two homological degrees have separate
matchings. The comparison uses arbitrary points of the metric realization.
-/

@[expose] public section

noncomputable section

open TopComb.PersistenceModules
open scoped NNReal ENNReal

universe u

namespace TopComb.ZigzagDistance

namespace Extended

variable {X : Type u} [TopologicalSpace X] {R : ℝ} {k : Type u} [Field k]
  {f g : Height X R} {i : ℕ} (D : Extended f k i) (E : Extended g k i)

/-- Endpoints in the original function values, sorted into increasing order. -/
def folded (a : D.Label) := (D.point a).fold R

/-- Stability in original function values, before projection to the window. -/
theorem stable {δ : ℝ≥0} (h : ∀ x, |f.val x - g.val x| ≤ δ) :
    distance D.folded E.folded ≤ δ := by
  obtain ⟨m, hm⟩ := D.matching E δ.2 h
  exact distance_fold_le R D.active E.active hm

/-- Stability of the projected points. -/
theorem stable_local {δ : ℝ≥0} (h : ∀ x, |f.val x - g.val x| ≤ δ) (w : Point) :
    distance (fun a => (D.folded a).project w) (fun b => (E.folded b).project w) ≤ δ :=
  (distance_project D.folded E.folded w).trans (D.stable E h)

end Extended

variable {G H : Type u} [MetricSpace G] [MetricSpace H] {R S : ℝ}
  {k : Type u} [Field k]

/-- Distance from an arbitrary basepoint, with a common transition height. -/
def radial (h : ∀ x y : G, dist x y ≤ R) (u : G) : Height G R :=
  ⟨fun x => dist x u, fun x => h x u⟩

/-- The diagram at a basepoint in the extended-persistence convention of
Section 4 of arXiv:1903.08298. Degrees zero and one are kept separate. -/
abbrev RadialDiagram (k : Type u) [Field k] (h : ∀ x y : G, dist x y ≤ R) (u : G) :=
  ∀ i : Fin 2, Extended (radial h u) k i.val

/-- Corollary 5 of arXiv:1903.08298 for metric graph diagrams in the
extended-persistence description. The argument applies in any metric
space with the stated diagrams. -/
theorem basepoint_distance {h : ∀ x y : G, dist x y ≤ R} {u v : G}
    (D : RadialDiagram k h u) (E : RadialDiagram k h v) (w : Point) :
    (⨆ i, distance (fun a => ((D i).folded a).project w)
      (fun b => ((E i).folded b).project w)) ≤ ENNReal.ofReal (dist u v) := by
  apply iSup_le
  intro i
  rw [ENNReal.ofReal_eq_coe_nnreal (show 0 ≤ dist u v from dist_nonneg)]
  exact (D i).stable_local (E i) (δ := nndist u v)
    (fun x => by
      change |dist x u - dist x v| ≤ dist u v
      rw [dist_comm x u, dist_comm x v]
      exact abs_dist_sub_le u v x) w

/-- The family of diagrams indexed by all points of the realization. -/
def radialFamily {h : ∀ x y : G, dist x y ≤ R} (D : ∀ u : G, RadialDiagram k h u) :
    Family G (Fin 2) where
  Label u i := (D u i).Label
  bars u i a := ((D u i).folded a).bar
  connected _ _ _ := Point.bar_connected _

/-- Corollary 6 of arXiv:1903.08298 using the bar encoding of endpoint costs. -/
theorem local_distortion {h : ∀ x y : G, dist x y ≤ R} {h' : ∀ x y : H, dist x y ≤ S}
    (D : ∀ u : G, RadialDiagram k h u) (E : ∀ v : H, RadialDiagram k h' v)
    {r r' : ℝ} (hr : r ≤ r') :
    distortion (radialFamily D) (radialFamily E) (Set.Ico 0 r) ≤
      distortion (radialFamily D) (radialFamily E) (Set.Ico 0 r') :=
  hausdorff_mono fun u v => iSup_mono fun i =>
    nested (Set.Ico_subset_Ico le_rfl hr) Set.ordConnected_Ico Set.ordConnected_Ico
      ((radialFamily D).connected u i) ((radialFamily E).connected v i)

end TopComb.ZigzagDistance

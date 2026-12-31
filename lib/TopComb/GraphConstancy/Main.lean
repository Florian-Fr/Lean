module

public import TopComb.GraphConstancy.Pair

/-!
# Constructibility at the critical and reflected heights

For closed radial sets, all changes of extended persistence occur at the
critical heights or their reflections. An interval (s,t] can start at
a critical height. All degrees and all basepoints are allowed. See §4
of Gasparovic et al., arXiv:1903.08298.
-/

@[expose] public section

noncomputable section

open Set TopComb.GraphDiagrams TopComb.ThinBands TopComb.ZigzagDistance
open CategoryTheory AlgebraicTopology TauCeti
open scoped ContinuousMap Classical

universe u

namespace TopComb.GraphConstancy

variable (G : Network.{u}) (v : G.Space) {R : ℝ}
    (k : Type u) [Field k] (p : ℕ) {s t : ℝ}

/-- Clipped heights on both halves of the extended sequence. -/
def events (R : ℝ) := cuts G v ∪ (fun x => 2 * R - x) '' cuts G v

theorem events_finite (R : ℝ) : (events G v R).Finite :=
  (cuts_finite G v).union ((cuts_finite G v).image _)

/-- The real persistence map is an isomorphism for any common height
bound, including a bound that is attained. -/
theorem extended_iso_clipped (hR : ∀ x y : G.Space, dist x y ≤ R)
    (h : s ≤ t) (he : Disjoint (Ioc s t) (events G v R)) :
    IsIso (((radial hR v).extended k p).map (homOfLE h)) := by
  refine comparison k p _ h ?_ ?_
  · exact lower G v h (he.mono_right subset_union_left) _
  exact reflected G v h (he.mono_right subset_union_right) _

/-- A strict transition height with all irrelevant exceptional values removed. -/
theorem extended_iso_of_bound (hR : ∀ x y : G.Space, dist x y < R)
    (k : Type u) [Field k] (p : ℕ) (h : s ≤ t)
    (he : Disjoint (Ioc s t) ((G.exceptional v ∩ Icc 0 (Metric.diam (univ : Set G.Space))) ∪
      (fun x => 2 * R - x) '' (G.exceptional v ∩ Icc 0 (Metric.diam (univ : Set G.Space))))) :
    IsIso (((radial (fun x y => (hR x y).le) v).extended k p).map (homOfLE h)) :=
  extended_iso_clipped G v k p (fun x y => (hR x y).le) h he

/-- The same criterion using all exceptional values and a larger height bound. -/
theorem extended_iso (hR : G.height < R)
    (k : Type u) [Field k] (p : ℕ) (h : s ≤ t)
    (he : Disjoint (Ioc s t) (G.exceptional v ∪ (fun x => 2 * R - x) '' G.exceptional v)) :
    IsIso (((radial (fun x y => (G.bound x y).trans hR.le) v).extended k p).map
      (homOfLE h)) :=
  extended_iso_clipped G v k p (fun x y => (G.bound x y).trans hR.le) h
    (he.mono_right (union_subset_union inter_subset_left (image_mono inter_subset_left)))

end TopComb.GraphConstancy

module

public import LecturesOnDiscreteGeometry.Chapter10.SetSystems
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TopComb.ArtGallery.GuardNumber

/-!
# Chapter 10: An art gallery problem

J. Matoušek, *Lectures on Discrete Geometry*, Section 10.3, pp. 246–249.

An art gallery is a compact set `X` in the plane. No condition on the boundary of `X` is made. A
point `x` sees a point `y` if the segment `xy` is contained in `X`. As in the book, the gallery is
called simply connected if the complement of `X` is connected.
-/

public section

open MeasureTheory TopComb.ArtGallery TopComb.VCDimension

namespace LecturesOnDiscreteGeometry

/-- **The visibility region** (p. 247). Let `X` be an art gallery and `x ∈ X`. The visibility region
`V(x)` consists of the points `y ∈ X` for which the segment `xy` is contained in `X`. It contains
`x`, it is a closed subset of `X` and in particular measurable, and `y ∈ V(x)` holds if and only if
`x ∈ V(y)`. So every point of `X` is seen from a point of `G` if and only if the set `G` meets all
regions `V(x)`, `x ∈ X`. -/
theorem page_247_visibility {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : IsCompact X) :
    (∀ x, visibilityRegion X x = {y ∈ X | segment ℝ x y ⊆ X}) ∧
    (∀ x ∈ X, x ∈ visibilityRegion X x) ∧
    (∀ x, IsClosed (visibilityRegion X x) ∧ MeasurableSet (visibilityRegion X x)) ∧
    (∀ x y, y ∈ visibilityRegion X x ↔ x ∈ visibilityRegion X y) ∧
    ∀ G : Set (EuclideanSpace ℝ (Fin 2)), (∀ y ∈ X, ∃ x ∈ G, segment ℝ x y ⊆ X) ↔
      ∀ x ∈ X, G ∩ visibilityRegion X x ≠ ∅ := by
  refine ⟨fun x => Set.ext fun y => ⟨fun h => ⟨visibilityRegion_subset X x h, h⟩, fun h => h.2⟩,
    fun x hx => self_mem_visibilityRegion hx, fun x => ?_, fun x y => mem_visibilityRegion_comm,
    fun G => forall₂_congr fun y _ => ?_⟩
  · have h := isClosed_visibilityRegion hX.isClosed x
    exact ⟨h, h.measurableSet⟩
  · rw [← Set.nonempty_iff_ne_empty]
    exact exists_congr fun x => and_congr_right fun _ => mem_visibilityRegion_comm

/-- **The Vapnik–Chervonenkis dimension of visibility regions** (p. 249). For every simply connected
art gallery `X` the system of the regions `V(x)`, `x ∈ X`, has the dimension at most `2^40`, which
is about `10^12`. -/
theorem page_249_dimension {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : IsCompact X)
    (hc : IsConnected Xᶜ) : HasVCDimLE {V | ∃ x ∈ X, V = visibilityRegion X x} (2 ^ 40) := by
  have h : {V | ∃ x ∈ X, V = visibilityRegion X x} = visibilityRegion X '' X :=
    Set.ext fun V => exists_congr fun x => and_congr_right fun _ => eq_comm
  rw [h]
  exact vcDimLE_iff.1 (vcDimLE_visibilityRegions hX.isBounded hc.isPreconnected)

/-- **Theorem 10.3.5** (p. 247). Let `X` be a simply connected art gallery of Lebesgue measure `1`,
that is, a compact set in the plane whose complement is connected. Let `r ≥ 2` be a real number such
that the visibility region of every point of `X` has measure at least `1 / r`. Then `X` can be
guarded by at most `C r ln r` points of `X`, where `C = 94 · 2^40` does not depend on `X` and `r`.
-/
theorem theorem_10_3_5 {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : IsCompact X)
    (hc : IsConnected Xᶜ) (hvol : volume X = 1) {r : ℝ} (hr : 2 ≤ r)
    (h : ∀ x ∈ X, 1 / r ≤ volume.real (visibilityRegion X x)) :
    ∃ G : Finset (EuclideanSpace ℝ (Fin 2)), ↑G ⊆ X ∧
      (G.card : ℝ) ≤ 94 * 2 ^ 40 * r * Real.log r ∧ ∀ y ∈ X, ∃ x ∈ G, segment ℝ x y ⊆ X :=
  exists_guards hX hc.isPreconnected volume hvol hr h

end LecturesOnDiscreteGeometry

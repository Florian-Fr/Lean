module

public import TopComb.Planar.DrawingExamples
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Algebra.Affine

/-!
# Drawings of graphs with straight edges

* `TopComb.IsStraightDrawing G p`: the points `p v` for the vertices `v` of the simple graph `G` are
  different, a vertex lies on the segment of an edge only if it is an end of the edge, and the
  segments of two different edges have at most a common end in common.
* `TopComb.IsStraightDrawing.drawing`: the drawing of the graph with these segments;
  `TopComb.IsStraightDrawing.support_drawing` describes its support.
* `TopComb.IsStraightDrawing.comp_hom`, `TopComb.IsStraightDrawing.map`: subgraphs, and images under
  affine maps that are injective on the segments.
* `TopComb.IsStraightDrawing.isPlanarGraph`: a graph with a straight drawing in the plane is planar.
-/

@[expose] public section

open Set

namespace TopComb

variable {V W X Y : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- **Straight drawings.** The vertices of the simple graph `G` have different points `p v`, a
vertex lies on the segment of an edge only if it is an end of the edge, and a common point of the
segments of two different edges is the point of a common end. -/
structure IsStraightDrawing [AddCommGroup X] [Module ℝ X] (G : SimpleGraph V) (p : V → X) :
    Prop where
  injective : Function.Injective p
  eq_or_eq : ∀ a b v, G.Adj a b → p v ∈ segment ℝ (p a) (p b) → v = a ∨ v = b
  exists_common : ∀ a b c d, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
    ∀ x ∈ segment ℝ (p a) (p b), x ∈ segment ℝ (p c) (p d) →
      ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ x = p v

namespace IsStraightDrawing

section Module

variable [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] {p : V → X}

theorem notMem_openSegment (h : IsStraightDrawing G p) (a b v : V) (hab : G.Adj a b) :
    p v ∉ openSegment ℝ (p a) (p b) := by
  intro hv
  have hne : p a ≠ p b := h.injective.ne hab.ne
  rcases h.eq_or_eq a b v hab (openSegment_subset_segment ℝ _ _ hv) with rfl | rfl
  · exact hne (left_mem_openSegment_iff.1 hv)
  · exact hne (right_mem_openSegment_iff.1 hv)

theorem disjoint_openSegment (h : IsStraightDrawing G p) (a b c d : V) (hab : G.Adj a b)
    (hcd : G.Adj c d) (hne : s(a, b) ≠ s(c, d)) :
    Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p c) (p d)) := by
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨v, -, -, rfl⟩ := h.exists_common a b c d hab hcd hne x
    (openSegment_subset_segment ℝ _ _ hx) (openSegment_subset_segment ℝ _ _ hx')
  exact h.notMem_openSegment a b v hab hx

/-- It is enough that the open segments of the edges contain no vertex and are disjoint. -/
theorem of_openSegment (hp : Function.Injective p)
    (h₁ : ∀ a b v, G.Adj a b → p v ∉ openSegment ℝ (p a) (p b))
    (h₂ : ∀ a b c d, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
      Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p c) (p d))) :
    IsStraightDrawing G p := by
  have hends {a b v : V} (hab : G.Adj a b) (hv : p v ∈ segment ℝ (p a) (p b)) :
      v = a ∨ v = b := by
    rw [← insert_endpoints_openSegment] at hv
    rcases hv with hv | hv | hv
    · exact Or.inl (hp hv)
    · exact Or.inr (hp hv)
    · exact (h₁ a b v hab hv).elim
  refine ⟨hp, fun a b v => hends, fun a b c d hab hcd hne x hx hx' => ?_⟩
  have hvert {v : V} (hx : p v ∈ segment ℝ (p a) (p b)) (hx' : p v ∈ segment ℝ (p c) (p d)) :
      ∃ w, (w = a ∨ w = b) ∧ (w = c ∨ w = d) ∧ p v = p w :=
    ⟨v, hends hab hx, hends hcd hx', rfl⟩
  have h1 := hx
  have h2 := hx'
  rw [← insert_endpoints_openSegment] at h1 h2
  rcases h1 with rfl | rfl | h1
  · exact hvert hx hx'
  · exact hvert hx hx'
  · rcases h2 with rfl | rfl | h2
    · exact hvert hx hx'
    · exact hvert hx hx'
    · exact (disjoint_left.1 (h₂ a b c d hab hcd hne) h1 h2).elim

/-- **Subgraphs** have straight drawings. -/
theorem comp_hom {p : W → X} (h : IsStraightDrawing H p) (f : G →g H)
    (hf : Function.Injective f) : IsStraightDrawing G (p ∘ f) := by
  refine of_openSegment (h.injective.comp hf)
    (fun a b v hab => h.notMem_openSegment _ _ _ (f.map_adj hab)) fun a b c d hab hcd hne =>
      h.disjoint_openSegment _ _ _ _ (f.map_adj hab) (f.map_adj hcd) fun h' => hne ?_
  exact Sym2.map.injective hf h'

/-- **The image of a straight drawing** under an affine map that is injective on a convex set that
contains the drawing. -/
theorem map (h : IsStraightDrawing G p) (A : X →ᵃ[ℝ] Y) {S : Set X} (hS : Convex ℝ S)
    (hpS : ∀ v, p v ∈ S) (hA : InjOn A S) : IsStraightDrawing G (A ∘ p) := by
  have hsub (a b : V) : openSegment ℝ (p a) (p b) ⊆ S := hS.openSegment_subset (hpS a) (hpS b)
  refine of_openSegment (fun u v huv => h.injective (hA (hpS u) (hpS v) huv))
    (fun a b v hab hv => ?_) fun a b c d hab hcd hne => ?_
  · rw [Function.comp_apply, Function.comp_apply, ← image_openSegment] at hv
    obtain ⟨x, hx, hxv⟩ := hv
    rw [hA (hsub a b hx) (hpS v) hxv] at hx
    exact h.notMem_openSegment a b v hab hx
  · simp only [Function.comp_apply, ← image_openSegment]
    exact (h.disjoint_openSegment a b c d hab hcd hne).image hA (hsub a b) (hsub c d)

end Module

variable [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [ContinuousSMul ℝ X] {p : V → X}

/-- The drawing of a graph with straight edges. -/
noncomputable def drawing (h : IsStraightDrawing G p) :
    GraphDrawing (Subtype.val : G.edgeSet → Sym2 V) X :=
  GraphDrawing.ofSegments G p h.injective h.notMem_openSegment h.disjoint_openSegment

@[simp] theorem point_drawing (h : IsStraightDrawing G p) (v : V) : h.drawing.point v = p v := rfl

/-- The edges of the drawing are segments. -/
theorem range_arc_drawing (h : IsStraightDrawing G p) {a b : V} (hab : G.Adj a b) :
    range (h.drawing.arc ⟨s(a, b), hab⟩) = segment ℝ (p a) (p b) := by
  have h1 : range (h.drawing.arc ⟨s(a, b), hab⟩) =
      segment ℝ (p (Quot.out s(a, b)).1) (p (Quot.out s(a, b)).2) := by
    rw [segment_eq_image_lineMap, ← Subtype.range_coe (s := Icc (0 : ℝ) 1), ← range_comp]
    rfl
  have h2 : s((Quot.out s(a, b)).1, (Quot.out s(a, b)).2) = s(a, b) := Quot.out_eq _
  rw [h1]
  rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h3, h4]
  · rw [h3, h4, segment_symm]

/-- The support of the drawing is the union of the vertices and the segments of the edges. -/
theorem mem_support_drawing (h : IsStraightDrawing G p) {x : X} : x ∈ h.drawing.support univ ↔
    (∃ v, x = p v) ∨ ∃ a b, G.Adj a b ∧ x ∈ segment ℝ (p a) (p b) := by
  refine or_congr ⟨fun ⟨v, hv⟩ => ⟨v, hv.symm⟩, fun ⟨v, hv⟩ => ⟨v, hv.symm⟩⟩ ⟨fun hx => ?_, ?_⟩
  · obtain ⟨⟨e, he⟩, -, hx⟩ := mem_iUnion₂.1 hx
    induction e using Sym2.ind with
    | _ a b =>
      rw [h.range_arc_drawing he] at hx
      exact ⟨a, b, he, hx⟩
  · rintro ⟨a, b, hab, hx⟩
    rw [← h.range_arc_drawing hab] at hx
    exact mem_iUnion₂.2 ⟨_, mem_univ _, hx⟩

omit [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] in
/-- **A graph with a straight drawing in a plane is planar.** -/
theorem isPlanarGraph [FiniteDimensional ℝ X] (h : IsStraightDrawing G p)
    (hX : Module.finrank ℝ X = 2) : IsPlanarGraph G := by
  have e : X ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hX, finrank_euclideanSpace_fin])
  exact ⟨(h.map e.toLinearMap.toAffineMap convex_univ (fun _ => mem_univ _)
    e.injective.injOn).drawing⟩

end IsStraightDrawing

end TopComb

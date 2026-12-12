module

public import ReayThrackles.Thrackle.PlanarRays
public import ReayThrackles.Thrackle.PlanarBlocker
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Convex thrackles with disjoint polygon vertices

Endpoint and polygon selection give the bound in Theorem 4.3 of arXiv:1608.04279.
Polygon coverage follows from the determinant tournament of intersecting rays.
-/

noncomputable section

namespace ReayThrackles

/-- A family of finite planar hulls with a unique transversal point in each pairwise
intersection. Supports have at least two points, and supports other than pairs are disjoint. -/
structure PlanarHullFamily (ι : Type*) where
  support : ι → Finset PlanarPoint
  transversal : Finset PlanarPoint
  vertices : Finset PlanarPoint
  vertices_subset : vertices ⊆ transversal
  support_subset : ∀ i, support i ⊆ vertices
  support_card : ∀ i, 2 ≤ (support i).card
  pairwise_trace : ∀ i j, i ≠ j →
    (convexHull ℝ (support i : Set PlanarPoint) ∩
      convexHull ℝ (support j : Set PlanarPoint) ∩ (transversal : Set PlanarPoint)).ncard = 1
  polygon_disjoint : ∀ i j, i ≠ j → (support i).card ≠ 2 → (support j).card ≠ 2 →
    Disjoint (support i) (support j)

namespace PlanarHullFamily

variable {ι : Type*} (F : PlanarHullFamily ι)

/-- The convex set corresponding to an index. -/
def hull (i : ι) : Set PlanarPoint := convexHull ℝ (F.support i : Set PlanarPoint)

/-- Indices whose supports are pairs. -/
def Edge := {i : ι // (F.support i).card = 2}

theorem edge_pair (e : F.Edge) :
    ∃ u v : PlanarPoint, u ≠ v ∧ F.support e.val = {u, v} :=
  Finset.card_eq_two.mp e.property

/-- The two endpoints of a segment in the family. -/
def edgePoints (e : F.Edge) : Bool → PlanarPoint :=
  fun b => if b then (F.edge_pair e).choose_spec.choose else (F.edge_pair e).choose

theorem edgePoints_ne (e : F.Edge) : F.edgePoints e false ≠ F.edgePoints e true := by
  exact (F.edge_pair e).choose_spec.choose_spec.1

theorem support_edge (e : F.Edge) :
    F.support e.val = {F.edgePoints e false, F.edgePoints e true} := by
  exact (F.edge_pair e).choose_spec.choose_spec.2

theorem hull_edge (e : F.Edge) : F.hull e.val = planarSegment (F.edgePoints e) := by
  rw [hull, F.support_edge, Finset.coe_pair, convexHull_pair]
  rfl

theorem hull_edge_eq (e : F.Edge) (b : Bool) :
    F.hull e.val = segment ℝ (F.edgePoints e b) (F.edgePoints e (!b)) := by
  rw [F.hull_edge, planarSegment_eq]

theorem edgePoints_mem (e : F.Edge) (b : Bool) : F.edgePoints e b ∈ F.support e.val := by
  rw [F.support_edge]
  cases b <;> simp

theorem mem_hull {i : ι} {v : PlanarPoint} (hv : v ∈ F.support i) : v ∈ F.hull i :=
  subset_convexHull ℝ _ hv

theorem mem_transversal {i : ι} {v : PlanarPoint} (hv : v ∈ F.support i) :
    v ∈ F.transversal := F.vertices_subset (F.support_subset i hv)

theorem hull_nonempty (i : ι) : (F.hull i).Nonempty := by
  have hn : (F.support i).Nonempty := Finset.card_pos.mp (by have := F.support_card i; omega)
  obtain ⟨v, hv⟩ := hn
  exact ⟨v, F.mem_hull hv⟩

theorem eq_of_mem_pair {i j : ι} (hij : i ≠ j) {u v : PlanarPoint}
    (hui : u ∈ F.hull i) (huj : u ∈ F.hull j) (huW : u ∈ F.transversal)
    (hvi : v ∈ F.hull i) (hvj : v ∈ F.hull j) (hvW : v ∈ F.transversal) : u = v := by
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (F.pairwise_trace i j hij)
  have hu : u ∈ ({w} : Set PlanarPoint) := hw ▸ ⟨⟨hui, huj⟩, huW⟩
  have hv : v ∈ ({w} : Set PlanarPoint) := hw ▸ ⟨⟨hvi, hvj⟩, hvW⟩
  exact (Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm

theorem intersection_point {i j : ι} (hij : i ≠ j) :
    ∃ w, w ∈ F.hull i ∧ w ∈ F.hull j ∧ w ∈ F.transversal := by
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (F.pairwise_trace i j hij)
  have hh : w ∈ F.hull i ∩ F.hull j ∩ (F.transversal : Set PlanarPoint) :=
    hw.symm ▸ Set.mem_singleton w
  exact ⟨w, hh.1.1, hh.1.2, hh.2⟩

theorem hulls_meet (i j : ι) : (F.hull i ∩ F.hull j).Nonempty := by
  by_cases hij : i = j
  · subst j
    obtain ⟨v, hv⟩ := F.hull_nonempty i
    exact ⟨v, hv, hv⟩
  · obtain ⟨v, hi, hj, -⟩ := F.intersection_point hij
    exact ⟨v, hi, hj⟩

/-- Polygon selection: every incident segment has the remaining polygon vertices
strictly on its left. -/
def PolygonSelected (i : ι) (v : PlanarPoint) : Prop :=
  v ∈ F.support i ∧ ∀ (e : F.Edge) (b : Bool), F.edgePoints e b = v →
    ∀ u ∈ F.support i, u ≠ v →
      0 < planeCross (F.edgePoints e (!b) - v) (u - v)

/-- Segment selection includes the clockwise rule for other segments and requires a
point of every incident polygon strictly to the right. -/
def EdgeSelected (e : F.Edge) (b : Bool) : Prop :=
  SegmentSelected F.edgePoints e b ∧
    ∀ j, (F.support j).card ≠ 2 → F.edgePoints e b ∈ F.support j →
      ∃ u ∈ F.support j,
        planeCross (F.edgePoints e (!b) - F.edgePoints e b) (u - F.edgePoints e b) < 0

/-- Selection of a convex set at one of its support points. -/
def Selected (i : ι) (v : PlanarPoint) : Prop :=
  (∃ (e : F.Edge) (b : Bool), e.val = i ∧ F.edgePoints e b = v ∧ F.EdgeSelected e b) ∨
    ((F.support i).card ≠ 2 ∧ F.PolygonSelected i v)

theorem Selected.mem_support {i : ι} {v : PlanarPoint} (h : F.Selected i v) :
    v ∈ F.support i := by
  rcases h with ⟨e, b, rfl, rfl, -⟩ | ⟨-, hv, -⟩
  · exact F.edgePoints_mem e b
  · exact hv

private theorem edge_polygon_not_selected {e : F.Edge} {b : Bool} {j : ι}
    (he : F.EdgeSelected e b) (hj : (F.support j).card ≠ 2)
    (hv : F.PolygonSelected j (F.edgePoints e b)) : False := by
  obtain ⟨u, hu, hneg⟩ := he.2 j hj hv.1
  have hne : u ≠ F.edgePoints e b := by intro hh; simp [hh] at hneg
  exact (hv.2 e b rfl u hu hne).not_gt hneg

theorem Selected.eq_of_point_eq {i j : ι} {v : PlanarPoint}
    (hi : F.Selected i v) (hj : F.Selected j v) : i = j := by
  rcases hi with ⟨e, b, rfl, rfl, he⟩ | ⟨hin, hi⟩
  · rcases hj with ⟨f, c, rfl, hfc, hf⟩ | ⟨hjn, hj⟩
    · exact congrArg Subtype.val (he.1.eq_of_endpoint_eq hf.1 hfc.symm)
    · exact False.elim (F.edge_polygon_not_selected he hjn hj)
  · rcases hj with ⟨f, c, rfl, hfc, hf⟩ | ⟨hjn, hj⟩
    · exact False.elim (F.edge_polygon_not_selected hf hin (hfc ▸ hi))
    · by_contra hij
      exact Finset.disjoint_left.mp (F.polygon_disjoint i j hij hin hjn) hi.1 hj.1

end PlanarHullFamily

end ReayThrackles

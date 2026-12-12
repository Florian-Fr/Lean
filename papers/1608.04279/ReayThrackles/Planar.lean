module

public import ReayThrackles.Incidence
public import ReayThrackles.Thrackle.PlanarClassification
public import ReayThrackles.Thrackle.PlanarFamily

@[expose] public section

/-!
# Convex thrackles with disjoint polygon vertices

Theorem 4.3 of arXiv:1608.04279 proves the planar convex thrackle bound when the
two-dimensional members have pairwise disjoint sets of extreme points.
-/

noncomputable section

namespace ReayThrackles

namespace Conj41Hyp

variable {m : ℕ} {W V : Finset PlanarPoint} {S : Fin m → Finset PlanarPoint}

/-- A point member of a convex thrackle supplies a common prescribed vertex.
This is the point case of Theorem 4.3 of arXiv:1608.04279. -/
theorem card_le_of_singleton_hull (h : Conj41Hyp W V S) (i : Fin m) {u : PlanarPoint}
    (hi : planarHull (S i) = {u}) : m ≤ V.card := by
  obtain ⟨v, hv⟩ := h.nonempty i
  have hvu : v = u := Set.mem_singleton_iff.mp (hi ▸ mem_hull i hv)
  have huV : u ∈ V := hvu ▸ h.support_subset i hv
  apply h.card_le_of_common_vertex huV
  intro j
  by_cases hij : i = j
  · subst j
    rw [hi]
    exact Set.mem_singleton u
  · obtain ⟨x, hxi, hxj⟩ := h.pairwise_inter_nonempty i j hij
    have hxu : x = u := Set.mem_singleton_iff.mp (hi ▸ hxi)
    exact hxu ▸ hxj

/-- A member other than a point has at least two extreme points. -/
theorem two_le_card_extremePoints (h : Conj41Hyp W V S) (i : Fin m)
    (hnosingle : ∀ u : PlanarPoint, planarHull (S i) ≠ {u}) :
    2 ≤ (finite_extremePoints_convexHull (S i)).toFinset.card := by
  let E := (finite_extremePoints_convexHull (S i)).toFinset
  have hhull : convexHull ℝ (E : Set PlanarPoint) = planarHull (S i) := by
    dsimp only [E]
    rw [Set.Finite.coe_toFinset]
    exact convexHull_extremePoints_finite (S i)
  have hne : E.Nonempty := by
    apply Finset.coe_nonempty.mp
    apply (convexHull_nonempty_iff (𝕜 := ℝ)).mp
    rw [hhull]
    exact h.hull_nonempty i
  change 2 ≤ E.card
  by_contra hcard
  have hpos := Finset.card_pos.mpr hne
  have hone : E.card = 1 := by omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hone
  apply hnosingle u
  rw [← hhull, hu, Finset.coe_singleton, convexHull_singleton]

private def extremeFamily (h : Conj41Hyp W V S)
    (hdisj : ∀ i j, i ≠ j → (interior (planarHull (S i))).Nonempty →
      (interior (planarHull (S j))).Nonempty →
      Disjoint ((planarHull (S i)).extremePoints ℝ) ((planarHull (S j)).extremePoints ℝ))
    (hnosingle : ∀ i (u : PlanarPoint), planarHull (S i) ≠ {u}) :
    PlanarHullFamily (Fin m) where
  support i := (finite_extremePoints_convexHull (S i)).toFinset
  transversal := W
  vertices := V
  vertices_subset := h.vertices_subset
  support_subset i x hx :=
    h.extremePoints_subset_vertices i ((finite_extremePoints_convexHull (S i)).mem_toFinset.mp hx)
  support_card i := h.two_le_card_extremePoints i (hnosingle i)
  pairwise_trace i j hij := by
    simpa only [Set.Finite.coe_toFinset, convexHull_extremePoints_finite, planarHull]
      using h.pairwise_trace i j hij
  polygon_disjoint i j hij hi hj := by
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have hinti := interior_nonempty_of_extreme_card_ne_two (S i) (h.nonempty i) hi
      (hnosingle i)
    have hintj := interior_nonempty_of_extreme_card_ne_two (S j) (h.nonempty j) hj
      (hnosingle j)
    exact Set.disjoint_left.mp (hdisj i j hij hinti hintj)
      ((finite_extremePoints_convexHull (S i)).mem_toFinset.mp hxi)
      ((finite_extremePoints_convexHull (S j)).mem_toFinset.mp hxj)

end Conj41Hyp

/-- Theorem 4.3 of arXiv:1608.04279: Conjecture 4.1 holds when the two-dimensional convex
sets have pairwise disjoint sets of extreme points. -/
theorem theorem_4_3 {m : ℕ} {W V : Finset PlanarPoint}
    {S : Fin m → Finset PlanarPoint} (h : Conj41Hyp W V S)
    (hdisj : ∀ i j, i ≠ j → (interior (planarHull (S i))).Nonempty →
      (interior (planarHull (S j))).Nonempty →
      Disjoint ((planarHull (S i)).extremePoints ℝ) ((planarHull (S j)).extremePoints ℝ)) :
    m ≤ V.card := by
  classical
  by_cases hsingle : ∃ (i : Fin m) (u : PlanarPoint), planarHull (S i) = {u}
  · obtain ⟨i, u, hi⟩ := hsingle
    exact h.card_le_of_singleton_hull i hi
  · have hnosingle : ∀ i (u : PlanarPoint), planarHull (S i) ≠ {u} := by
      intro i u hi
      exact hsingle ⟨i, u, hi⟩
    let F := h.extremeFamily hdisj hnosingle
    have hbound := card_le_of_planar_hulls F.support F.transversal F.vertices
      F.vertices_subset F.support_subset F.support_card F.pairwise_trace F.polygon_disjoint
    simpa only [F, Conj41Hyp.extremeFamily, Fintype.card_fin] using hbound

end ReayThrackles

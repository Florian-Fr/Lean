module

public import TopComb.Geometry.AlmostDisjointTrianglesGeometry
import Mathlib.Tactic.FunProp

/-!
# Quadratically many almost disjoint triangles in three dimensions

Theorem 1.1 of Igor Pak, *Quadratically many almost disjoint triangles in three
dimensions*, [Hexagon 2612.06757v2](https://hexagonmath.org/pdf/2612.06757v2).
We give the lower bound by an explicit family of closed triangles. The three
indices record a diagonal, a row and a column, with zero-based numbering.
Compared with (2.2), the base parameter is 1/u, the normalized horizontal
offset is 1 + 16uj and the exponents are shifted by constants. The estimates
use only that adjacent offsets differ by 16u, that they lie in [1,2] and that
adjacent powers differ by a factor u².
-/

@[expose] public section

noncomputable section

namespace TopComb.AlmostDisjointTriangles

open Filter Finset Topology

private theorem exists_parameter {ε : ℝ} (hε : 0 < ε) (m r : ℕ) :
    ∃ u : ℝ, 0 < u ∧ 16 * u ≤ 1 ∧ 16 * u * m ≤ 1 ∧
      ∀ i ∈ cells m r, NearEquilateral ε (apex r i.1 u) (left m r (row r i) u)
        (right m (col r i) u) := by
  have h : ∀ᶠ u in 𝓝 0, ∀ i ∈ cells m r, NearEquilateral ε (apex r i.1 u)
      (left m r (row r i) u) (right m (col r i) u) := by
    apply (eventually_all_finset _).mpr
    exact fun i _ => eventually_near hε m r i.1 (row r i) (col r i)
  have h₁ : Tendsto (fun u : ℝ => 16 * u) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun u : ℝ => 16 * u) 0 by fun_prop).tendsto
  have h₂ : Tendsto (fun u : ℝ => 16 * u * m) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun u : ℝ => 16 * u * m) 0 by fun_prop).tendsto
  have hp : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  have hh := (h₁.eventually_le_const zero_lt_one).and ((h₂.eventually_le_const zero_lt_one).and h)
  exact (hp.and (hh.filter_mono nhdsWithin_le_nhds)).exists

private theorem exists_points (m r : ℕ) (u : ℝ) :
    ∃ S : Finset Point, S.card = 2 * m + r ∧
      ∀ i ∈ cells m r, apex r i.1 u ∈ S ∧ left m r (row r i) u ∈ S ∧ right m (col r i) u ∈ S := by
  classical
  let A := (range r).image (fun t => apex r t u)
  let B := (range m).image (fun j => left m r j u)
  let C := (range m).image (fun k => right m k u)
  have ha : A.card ≤ r := card_image_le.trans_eq (card_range _)
  have hb : B.card ≤ m := card_image_le.trans_eq (card_range _)
  have hc : C.card ≤ m := card_image_le.trans_eq (card_range _)
  have h : (A ∪ B ∪ C).card ≤ 2 * m + r := by
    have hab := card_union_le A B
    have habc := card_union_le (A ∪ B) C
    omega
  obtain ⟨S, hS, hcard⟩ := Infinite.exists_superset_card_eq _ _ h
  refine ⟨S, hcard, ?_⟩
  intro i hi
  obtain ⟨ht, hj, hk, -⟩ := cell_bounds hi
  refine ⟨hS (mem_union_left _ (mem_union_left _ ?_)), hS (mem_union_left _ (mem_union_right _ ?_)),
    hS (mem_union_right _ ?_)⟩
  · exact mem_image_of_mem (fun t => apex r t u) (mem_range.mpr ht)
  · exact mem_image_of_mem (fun j => left m r j u) (mem_range.mpr hj)
  · exact mem_image_of_mem (fun k => right m k u) (mem_range.mpr hk)

/-- A nondegenerate triangle and a triangle almost disjoint from it are distinct
even as closed subsets of Euclidean space. -/
theorem AlmostDisjoint.hulls_ne {A B C : Point} {T : Set Point}
    (hd : AlmostDisjoint {A, B, C} T) (hn : ¬ Collinear ℝ ({A, B, C} : Set Point)) :
    convexHull ℝ ({A, B, C} : Set Point) ≠ convexHull ℝ T := by
  intro he
  have h (v : Point) (hv : v ∈ ({A, B, C} : Set Point)) :
      v ∈ convexHull ℝ ({A, B, C} : Set Point) ∩ convexHull ℝ T := by
    rw [← he]
    exact ⟨subset_convexHull ℝ _ hv, subset_convexHull ℝ _ hv⟩
  have hab := (hd B (h B (by simp))).2.2 A (h A (by simp))
  apply hn
  rw [EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
  exact Or.inl hab

/-- **Theorem 1.1** of I. Pak, Hexagon 2612.06757v2. For any n ≥ 3 and ε > 0, some
n points in Euclidean 3-space span ⌊(n² + 3) / 12⌋ distinct, pairwise almost disjoint
closed triangles. Each is noncollinear and all three angles are within ε of π/3. -/
theorem exists_almostDisjoint_triangles (n : ℕ) (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset Point) (A B C : Fin ((n ^ 2 + 3) / 12) → Point), S.card = n ∧
      (∀ i, A i ∈ S ∧ B i ∈ S ∧ C i ∈ S ∧ NearEquilateral ε (A i) (B i) (C i)) ∧
      (∀ i i', i ≠ i' → AlmostDisjoint {A i, B i, C i} {A i', B i', C i'}) ∧
      Function.Injective (fun i => convexHull ℝ ({A i, B i, C i} : Set Point)) := by
  let m := (n + 1) / 3
  let r := n - 2 * m
  have he : 2 * m + r = n := by unfold r m; omega
  have hc : (cells m r).card = (n ^ 2 + 3) / 12 := by
    rw [card_cells (by unfold r m; omega) (by unfold r m; omega), he]
  obtain ⟨u, hu, hu', hm, hnear⟩ := exists_parameter hε m r
  obtain ⟨S, hS, hmem⟩ := exists_points m r u
  let e := (Finset.equivFinOfCardEq hc).symm
  let A := fun i => apex r (e i).val.1 u
  let B := fun i => left m r (row r (e i).val) u
  let C := fun i => right m (col r (e i).val) u
  have hd (i i' : Fin ((n ^ 2 + 3) / 12)) (hne : i ≠ i') :
      AlmostDisjoint {A i, B i, C i} {A i', B i', C i'} :=
    almostDisjoint_cells hu hu' hm (e i).property (e i').property
      (fun h => hne (e.injective (Subtype.ext h)))
  refine ⟨S, A, B, C, hS.trans he, ?_, hd, ?_⟩
  · intro i
    obtain ⟨ha, hb, hc⟩ := hmem _ (e i).property
    exact ⟨ha, hb, hc, hnear _ (e i).property⟩
  · intro i i' h
    by_contra hne
    exact (hd i i' hne).hulls_ne (hnear _ (e i).property).1 h

end TopComb.AlmostDisjointTriangles

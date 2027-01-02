import SphericalRips.RipsKatzCount
import SphericalRips.RipsKatzPlanar
import TopComb.Polytopes.Graph

/-!
# Connectivity of the tight graph and of its double cover, and the graph interface

Manuscript, Appendix A ("Reduction to graphs"): the tight graph `G` of a positively stressed set
`S ⊂ S²` with `a ∈ [a₇, a₉]` has these properties:
1. `2q - 2` edges;
2. minimum degree three;
3. at most two common neighbours for any two vertices;
4. a connected planar bipartite double cover.

Given Katz's tiling lemma (`KatzTiling`), every edge of `conv S` lies in a facet `F_x`. Since the
graph of a polytope is connected (`TopComb.Polytopes.connected_graph`), the double cover is
connected; it is the vertex–facet incidence graph of `conv S`.

* `tightGraph S a`: the tight graph on `S`.
* `IsStressedSet.connected_tightCover`, `IsStressedSet.connected_tightGraph`: connectivity,
  given `KatzTiling`.
* `IsStressedSet.tightGraph_reduction`: properties (1)–(4) together, given `KatzTiling`; (2), (3)
  and planarity in (4) are unconditional.
-/

noncomputable section

open Finset Real
open Convex TopComb.Polytopes
open scoped RealInnerProductSpace

namespace SphericalRips

variable {S : Finset (Eu 3)} {a : ℝ}

/-- The **tight graph** of `S` at pair bound `-a`: the points of `S`, joined when tight. -/
def tightGraph (S : Finset (Eu 3)) (a : ℝ) : SimpleGraph S where
  Adj x y := x ≠ y ∧ ⟪(x : Eu 3), y⟫ = -a
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem tightGraph_adj_iff {x y : S} :
    (tightGraph S a).Adj x y ↔ (y : Eu 3) ∈ tightNbrs S a x := by
  rw [mem_tightNbrs]
  exact ⟨fun h => ⟨y.2, fun e => h.1 (Subtype.ext e).symm, h.2⟩,
    fun h => ⟨fun e => h.2.1 (congrArg Subtype.val e).symm, h.2.2⟩⟩

/-- The projection of the double cover to the tight graph. -/
def tightCoverProj (S : Finset (Eu 3)) (a : ℝ) : tightCover S a →g tightGraph S a where
  toFun := Sum.elim id id
  map_rel' {u v} h := by
    obtain ⟨y, x, hyx, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := tightCover_adj_cases h
    · exact (tightGraph_adj_iff.2 hyx).symm
    · exact tightGraph_adj_iff.2 hyx

theorem tightCover_adj_inl_inr {y x : S} (h : (y : Eu 3) ∈ tightNbrs S a x) :
    (tightCover S a).Adj (Sum.inl y) (Sum.inr x) :=
  ⟨Sum.inl_ne_inr, Or.inl h⟩

/-- **The double cover is connected**, given `KatzTiling`: it contains the vertex–facet incidence
graph of `conv S`, whose facets are the `F_x`. -/
theorem IsStressedSet.connected_tightCover (hK : KatzTiling) (hS : IsStressedSet S a)
    (ha : a < 1 / 2) : (tightCover S a).Connected := by
  classical
  set P := convexHull ℝ (S : Set (Eu 3))
  have hP := isPolytope_convexHull S
  have hPne : P.Nonempty := hS.1.coe_sort.elim fun x => ⟨x, subset_convexHull ℝ _ x.2⟩
  have hext := extremePoints_convexHull hS.2.1
  have hmemS (v : P.extremePoints ℝ) : (v : Eu 3) ∈ S := by
    exact_mod_cast (hext.subset v.2 : (v : Eu 3) ∈ (S : Set (Eu 3)))
  -- every vertex has a tight neighbour
  have hnbr : ∀ x : S, ∃ y : S, (y : Eu 3) ∈ tightNbrs S a x := by
    intro x
    obtain ⟨y, hy⟩ := (card_pos (s := tightNbrs S a x)).1
      (by have := hS.three_le_card_tightNbrs ha x.2; omega)
    exact ⟨⟨y, (mem_tightNbrs.1 hy).1⟩, hy⟩
  -- an edge of `conv S` lies in some `F_x`
  have hedge : ∀ u v : P.extremePoints ℝ, (graph P).Adj u v →
      (tightCover S a).Reachable (Sum.inl ⟨u, hmemS u⟩) (Sum.inl ⟨v, hmemS v⟩) := by
    intro u v huv
    obtain ⟨hne, hface⟩ := huv
    have hseg_ne : segment ℝ (u : Eu 3) v ≠ P := by
      intro h
      have h1 : affineDim (segment ℝ (u : Eu 3) v) ≤ 1 := by
        rw [affineDim_eq_finrank_direction_affineSpan, ← convexHull_pair, affineSpan_convexHull,
          direction_affineSpan]
        have := finrank_vectorSpan_image_finset_le ℝ (id : Eu 3 → Eu 3)
          ({(u : Eu 3), (v : Eu 3)} : Finset (Eu 3)) (n := 1)
          (card_pair fun e => hne (Subtype.ext e))
        rw [image_id, coe_insert, coe_singleton] at this
        exact this
      rw [h, hS.affineDim_convexHull ha] at h1
      omega
    obtain ⟨H, hH, hsub⟩ := exists_isFacet_superset hP hface
      ⟨u, left_mem_segment _ _ _⟩ hseg_ne
    obtain ⟨x, hx, rfl⟩ := exists_eq_tightFace_of_isFacet hK hS ha hH
    have hT (w : P.extremePoints ℝ) (hw : (w : Eu 3) ∈ tightFace S a x) :
        (w : Eu 3) ∈ tightNbrs S a x := by
      rw [← hS.filter_mem_tightFace hx]
      exact mem_filter.2 ⟨hmemS w, hw⟩
    have h1 := tightCover_adj_inl_inr (S := S) (a := a) (x := ⟨x, hx⟩)
      (y := ⟨u, hmemS u⟩) (hT u (hsub (left_mem_segment _ _ _)))
    have h2 := tightCover_adj_inl_inr (S := S) (a := a) (x := ⟨x, hx⟩)
      (y := ⟨v, hmemS v⟩) (hT v (hsub (right_mem_segment _ _ _)))
    exact h1.reachable.trans h2.reachable.symm
  have hreach : ∀ u v : P.extremePoints ℝ, (graph P).Reachable u v →
      (tightCover S a).Reachable (Sum.inl ⟨u, hmemS u⟩) (Sum.inl ⟨v, hmemS v⟩) := by
    intro u v ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hedge _ _ h).trans ih
  have hconn := connected_graph hP hPne
  have hvert (y : S) : (y : Eu 3) ∈ P.extremePoints ℝ := by rw [hext]; exact_mod_cast y.2
  have hinl : ∀ y y' : S, (tightCover S a).Reachable (Sum.inl y) (Sum.inl y') := by
    intro y y'
    have := hreach ⟨y, hvert y⟩ ⟨y', hvert y'⟩ (hconn.preconnected _ _)
    exact this
  let y₀ : S := ⟨hS.1.choose, hS.1.choose_spec⟩
  have hall : ∀ w : S ⊕ S, (tightCover S a).Reachable (Sum.inl y₀) w := by
    rintro (y | x)
    · exact hinl _ _
    · obtain ⟨y, hy⟩ := hnbr x
      exact (hinl _ y).trans (tightCover_adj_inl_inr hy).reachable
  have : Nonempty (S ⊕ S) := ⟨Sum.inl y₀⟩
  exact ⟨fun u v => (hall u).symm.trans (hall v)⟩

/-- **The tight graph is connected**, given `KatzTiling` (Katz, remark after Corollary 3.3). -/
theorem IsStressedSet.connected_tightGraph (hK : KatzTiling) (hS : IsStressedSet S a)
    (ha : a < 1 / 2) : (tightGraph S a).Connected :=
  (hS.connected_tightCover hK ha).map (tightCoverProj S a) fun x => ⟨Sum.inl x, rfl⟩

/-- **The reduction to graphs** (manuscript, Appendix A, properties (1)–(4)), for a positively
stressed set on `S²` at `a < 1/2`, given `KatzTiling`:
1. there are `4q - 4` ordered tight pairs, i.e. `2q - 2` edges;
2. every point has at least three tight neighbours;
3. two distinct points have at most two common tight neighbours;
4. the bipartite double cover is connected and planar, and the tight graph is connected.

(2), (3) and the planarity in (4) do not use `KatzTiling`. -/
theorem IsStressedSet.tightGraph_reduction (hK : KatzTiling) (hS : IsStressedSet S a)
    (ha : a < 1 / 2) :
    ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ⟪p.1, p.2⟫ = -a).card = 4 * S.card - 4 ∧
      (∀ x ∈ S, 3 ≤ (tightNbrs S a x).card) ∧
      (∀ y ∈ S, ∀ z ∈ S, y ≠ z → (tightNbrs S a y ∩ tightNbrs S a z).card ≤ 2) ∧
      TopComb.IsPlanarGraph (tightCover S a) ∧ (tightCover S a).Connected ∧
      (tightGraph S a).Connected :=
  ⟨hS.card_tightPairs_eq hK ha, fun _ hx => hS.three_le_card_tightNbrs ha hx,
    fun _ _ _ _ hyz => card_inter_tightNbrs_le_two hS.2.1 hS.alpha_pos.ne' hyz,
    hS.isPlanarGraph_tightCover ha, hS.connected_tightCover hK ha,
    hS.connected_tightGraph hK ha⟩

end SphericalRips

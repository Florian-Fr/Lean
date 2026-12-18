module

public import GeodesicComplexity.OctaSurface
public import Mathlib.Analysis.InnerProductSpace.Convex

@[expose] public section

/-! # A geodesic cannot revisit a convex face

If a segment lies in the surface, its length equals the intrinsic distance between its
endpoints. Strict convexity forces every shortest path with these endpoints to stay on the
segment. This gives Lemma 2.3 of arXiv:2508.19362 for all surfaces in Euclidean three-space.
-/

namespace GeodesicComplexity

open Octahedron Set TauCeti
open scoped unitInterval ENNReal

/-- Lemma 2.3 of arXiv:2508.19362. A geodesic cannot leave a convex face and return to it.
The ambient subset can be any subset of Euclidean three-space. The hypothesis on the path
uses only additivity of intrinsic distances on ordered triples of times. -/
theorem lemma_2_3 {S F : Set Octahedron.E} (hF : Convex ℝ F) (hFS : F ⊆ S)
    (γ : I → S) (hγ : ∀ s t u, s ≤ t → t ≤ u →
      intrinsicEDist (γ s) (γ t) + intrinsicEDist (γ t) (γ u) = intrinsicEDist (γ s) (γ u)) :
    OrdConnected {t : I | (γ t).val ∈ F} := by
  constructor
  intro s hs u hu t ht
  have hs' : (γ s).val ∈ F := hs
  have hu' : (γ u).val ∈ F := hu
  have he := (hγ s t u ht.1 ht.2).trans
    (intrinsicEDist_eq_of_lineMap _ _ (fun _ h => hFS (hF.lineMap_mem hs' hu' h)))
  have hle := (add_le_add (edist_le_intrinsicEDist (γ s) (γ t))
    (edist_le_intrinsicEDist (γ t) (γ u))).trans_eq he
  rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hle
  exact hF.segment_subset hs' hu' (mem_segment_iff_wbtw.mpr
    (dist_add_dist_eq_iff.mp (le_antisymm hle (dist_triangle _ _ _))))

/-- Lemma 2.3 of arXiv:2508.19362 applied to any convex subset of the octahedron. -/
theorem Octahedron.ordConnected_geodesic_face {F : Set Octahedron.E} (hF : Convex ℝ F)
    (hFS : F ⊆ {x | ∑ i, |x i| = Real.sqrt 6}) (γ : GX Surface) :
    OrdConnected {t : I | pos (γ.val t) ∈ F} := by
  apply lemma_2_3 hF hFS (fun t => γ.val t)
  intro s t u hst htu
  change intrinsicEDist (X := Chord) (γ.val s) (γ.val t) +
    intrinsicEDist (X := Chord) (γ.val t) (γ.val u) =
    intrinsicEDist (X := Chord) (γ.val s) (γ.val u)
  rw [← edist_surface, ← edist_surface, ← edist_surface, edist_dist, edist_dist, edist_dist,
    ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
  obtain ⟨c, hc⟩ := γ.property
  change (s : ℝ) ≤ t at hst
  change (t : ℝ) ≤ u at htu
  rw [hc, hc, hc, abs_of_nonpos (sub_nonpos.mpr hst), abs_of_nonpos (sub_nonpos.mpr htu),
    abs_of_nonpos (sub_nonpos.mpr (hst.trans htu))]
  congr 1
  ring

namespace Octahedron

private lemma product_interp_nonneg {x y : ℝ} (h : 0 ≤ x * y) (s t : I) :
    0 ≤ ((1 - (s : ℝ)) * x + s * y) * ((1 - (t : ℝ)) * x + t * y) := by
  rcases mul_nonneg_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact mul_nonneg
      (add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) hx) (mul_nonneg s.2.1 hy))
      (add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) hx) (mul_nonneg t.2.1 hy))
  · have hn (u : I) := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr u.2.2) hx)
      (mul_nonpos_of_nonneg_of_nonpos u.2.1 hy)
    exact mul_nonneg_of_nonpos_of_nonpos (hn s) (hn t)

noncomputable section

private def interp {x y : Surface} (h : ∀ i, 0 ≤ pos x i * pos y i) (s : I) : Surface :=
  ⟨AffineMap.lineMap (pos x) (pos y) (s : ℝ), by
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      abs_line s.2 (h _), ← Finset.mul_sum, Finset.sum_add_distrib, sum_abs_pos]
    ring⟩

private lemma pos_interp {x y : Surface} (h : ∀ i, 0 ≤ pos x i * pos y i) (s : I) :
    pos (interp h s) = AffineMap.lineMap (pos x) (pos y) (s : ℝ) := rfl

private lemma interp_dist {x y : Surface} (h : ∀ i, 0 ≤ pos x i * pos y i) (s u : I) :
    dist (interp h s) (interp h u) = dist (pos x) (pos y) * |(s : ℝ) - u| := by
  have hsame (i : Fin 3) : 0 ≤ pos (interp h s) i * pos (interp h u) i := by
    simp only [pos_interp, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    exact product_interp_nonneg (h i) s u
  rw [dist_eq_of_same _ _ hsame, pos_interp, pos_interp, mul_comm]
  exact (isGeodesicSegment_lineMap (pos x) (pos y)).dist_eq _ s.2 _ u.2

private lemma interp_ends {x y : Surface} (h : ∀ i, 0 ≤ pos x i * pos y i) :
    (interp h 0, interp h 1) = (x, y) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact AffineMap.lineMap_apply_zero (pos x) (pos y)
  · exact AffineMap.lineMap_apply_one (pos x) (pos y)

/-- Endpoints that vary continuously and lie pairwise in a common face admit a continuous
choice of shortest paths on the octahedron of Section 3.3 of arXiv:2508.19362. -/
theorem exists_family_geodesics {T : Type*} [TopologicalSpace T] {x y : T → Surface}
    (hx : Continuous x) (hy : Continuous y) (hs : ∀ t i, 0 ≤ pos (x t) i * pos (y t) i) :
    ∃ f : T → GX Surface, Continuous f ∧ ∀ t, π (f t) = (x t, y t) := by
  have ha : Continuous (fun u : T × I => interp (hs u.1) u.2) := by
    apply continuous_of_pos
    simp only [pos_interp, AffineMap.lineMap_apply_module]
    fun_prop
  let G : C(T, C(I, Surface)) := ContinuousMap.curry
    (⟨fun u => interp (hs u.1) u.2, ha⟩ : C(T × I, Surface))
  have hg (t : T) : IsGeodesic (G t) := ⟨dist (pos (x t)) (pos (y t)), interp_dist (hs t)⟩
  have hc : Continuous G := G.continuous
  exact ⟨fun t => ⟨G t, hg t⟩, hc.subtype_mk hg, fun t => interp_ends (hs t)⟩

end

end Octahedron

end GeodesicComplexity

module

public import TopComb.Geometry.AlmostDisjointTrianglesGeometry
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Abel

/-!
# Stability of almost disjoint triangles

The remark after Theorem 1.1 of Hexagon 2612.06757v2 uses strict separation
of the two sets of directions at a common vertex. Translate that vertex to the
origin and reverse one of the opposite edges. The origin lies outside the
convex hull of these edges, giving a separating linear functional. Its strict
inequalities on the other vertices persist under small perturbations.
-/

@[expose] public section

open Set Filter Topology

namespace TopComb.AlmostDisjointTriangles

variable {S T : Set Point} {x : Point}

private theorem sdiff_nonempty (hx : x ∈ S) (hn : ¬ Collinear ℝ S) :
    (S \ {x}).Nonempty := by
  by_contra h
  have he : S = {x} := Subset.antisymm (fun y hy => by
    by_contra hne
    exact h ⟨y, hy, hne⟩) (singleton_subset_iff.mpr hx)
  exact hn (he ▸ collinear_singleton ℝ x)

private theorem notMem_opposite (hx : x ∈ S) (hi : AffineIndepOn ℝ id S) :
    x ∉ convexHull ℝ (S \ {x}) := by
  have h := hi.notMem_affineSpan_sdiff hx
  rw [image_id, id_eq] at h
  exact fun he => h (convexHull_subset_affineSpan _ he)

/-- The convex hull of the translated first edge and the reversed second
edge avoids zero. A zero convex combination would give a second point in the
intersection of the original triangles. -/
private theorem zero_notMem_hull (hd : AlmostDisjoint S T)
    (hxs : x ∈ S) (hxt : x ∈ T)
    (hs : (S \ {x}).Nonempty) (ht : (T \ {x}).Nonempty)
    (hsi : AffineIndepOn ℝ id S) (hti : AffineIndepOn ℝ id T) :
    (0 : Point) ∉ convexHull ℝ
      (((fun y => y - x) '' (S \ {x})) ∪ ((fun z => x - z) '' (T \ {x}))) := by
  let F : Point →ᵃ[ℝ] Point := AffineMap.id ℝ Point - AffineMap.const ℝ Point x
  let G : Point →ᵃ[ℝ] Point := AffineMap.const ℝ Point x - AffineMap.id ℝ Point
  change (0 : Point) ∉ convexHull ℝ ((F '' (S \ {x})) ∪ (G '' (T \ {x})))
  rw [convexHull_union (hs.image F) (ht.image G), ← F.image_convexHull,
    ← G.image_convexHull, mem_convexJoin]
  rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, a, b, ha, hb, hab, he⟩
  change a • (y - x) + b • (x - z) = (0 : Point) at he
  have heq : a • y + b • x = a • x + b • z := by
    rw [smul_sub, smul_sub] at he
    apply sub_eq_zero.mp
    exact (show a • y + b • x - (a • x + b • z) = a • y - a • x + (b • x - b • z)
      by abel).trans he
  have hxs' := subset_convexHull ℝ S hxs
  have hxt' := subset_convexHull ℝ T hxt
  have hm : a • y + b • x ∈ convexHull ℝ S ∩ convexHull ℝ T := by
    constructor
    · exact convex_convexHull ℝ S (convexHull_mono sdiff_subset hy) hxs' ha hb hab
    · rw [heq]
      exact convex_convexHull ℝ T hxt' (convexHull_mono sdiff_subset hz) ha hb hab
  have hh := (hd x ⟨hxs', hxt'⟩).2.2 _ hm
  have hsum : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
  have hzero : a • (y - x) = 0 := by
    rw [smul_sub, sub_eq_zero]
    exact add_right_cancel (hh.trans hsum.symm)
  rcases smul_eq_zero.mp hzero with rfl | h
  · rw [zero_add] at hab
    subst b
    simp only [zero_smul, zero_add, one_smul] at heq
    exact notMem_opposite hxt hti (heq.symm ▸ hz)
  · exact notMem_opposite hxs hsi ((sub_eq_zero.mp h) ▸ hy)

private theorem separate_at_vertex (hd : AlmostDisjoint S T)
    (hxs : x ∈ S) (hxt : x ∈ T)
    (hs : (S \ {x}).Nonempty) (ht : (T \ {x}).Nonempty)
    (hsi : AffineIndepOn ℝ id S) (hti : AffineIndepOn ℝ id T)
    (hsf : S.Finite) (htf : T.Finite) :
    ∃ f : StrongDual ℝ Point,
      (∀ y ∈ S \ {x}, f y < f x) ∧ (∀ z ∈ T \ {x}, f x < f z) := by
  have hf : (((fun y => y - x) '' (S \ {x})) ∪ ((fun z => x - z) '' (T \ {x}))).Finite :=
    (hsf.sdiff.image _).union (htf.sdiff.image _)
  obtain ⟨f, _, hlt, h0⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (hf.isCompact_convexHull ℝ).isClosed
    (zero_notMem_hull hd hxs hxt hs ht hsi hti)
  rw [map_zero] at h0
  refine ⟨f, ?_, ?_⟩
  · intro y hy
    have h := (hlt _ (subset_convexHull ℝ _ (Or.inl ⟨y, hy, rfl⟩))).trans h0
    rwa [map_sub, sub_neg] at h
  · intro z hz
    have h := (hlt _ (subset_convexHull ℝ _ (Or.inr ⟨z, hz, rfl⟩))).trans h0
    rwa [map_sub, sub_neg] at h

/-- A strict maximum at one vertex is a strict maximum on the entire hull. -/
private theorem hull_strict_max (g : Point → Point) (f : StrongDual ℝ Point)
    (hx : x ∈ S) (hs : (S \ {x}).Nonempty) (hlt : ∀ y ∈ S \ {x}, f (g y) < f (g x))
    {p : Point} (hp : p ∈ convexHull ℝ (g '' S)) : p = g x ∨ f p < f (g x) := by
  have he : g '' S = insert (g x) (g '' (S \ {x})) := by
    rw [← image_insert_eq, insert_sdiff_singleton, insert_eq_of_mem hx]
  have hsub : g '' (S \ {x}) ⊆ {y | f y < f (g x)} := by
    rintro _ ⟨y, hy, rfl⟩
    exact hlt y hy
  rw [he, convexHull_insert (hs.image g), mem_convexJoin] at hp
  obtain ⟨y, hy, z, hz, a, b, ha, hb, hab, rfl⟩ := hp
  rw [mem_singleton_iff] at hy
  subst y
  have hzl : f z < f (g x) :=
    convexHull_min hsub (convex_halfSpace_lt f.toLinearMap.isLinear _) hz
  rcases hb.eq_or_lt with e | e
  · subst b
    simp only [add_zero] at hab
    simp [hab]
  · right
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact (add_lt_add_right (mul_lt_mul_of_pos_left hzl e) _).trans_eq
      (by rw [← add_mul, hab, one_mul])

private theorem tendsto_eval (f : StrongDual ℝ Point) (x : Point) :
    Tendsto (fun g : Point → Point => f (g x)) (𝓝 id) (𝓝 (f x)) :=
  (f.continuous.comp (continuous_apply x)).tendsto id

private theorem stable_at_vertex (hd : AlmostDisjoint S T)
    (hxs : x ∈ S) (hxt : x ∈ T)
    (hs : (S \ {x}).Nonempty) (ht : (T \ {x}).Nonempty)
    (hsi : AffineIndepOn ℝ id S) (hti : AffineIndepOn ℝ id T)
    (hsf : S.Finite) (htf : T.Finite) :
    ∀ᶠ g in 𝓝 (id : Point → Point), AlmostDisjoint (g '' S) (g '' T) := by
  obtain ⟨f, hl, hr⟩ := separate_at_vertex hd hxs hxt hs ht hsi hti hsf htf
  have hl' : ∀ᶠ g in 𝓝 (id : Point → Point), ∀ y ∈ S \ {x}, f (g y) < f (g x) :=
    (eventually_all_finite hsf.sdiff).mpr fun y hy =>
      (tendsto_eval f y).eventually_lt (tendsto_eval f x) (hl y hy)
  have hr' : ∀ᶠ g in 𝓝 (id : Point → Point), ∀ y ∈ T \ {x}, f (g x) < f (g y) :=
    (eventually_all_finite htf.sdiff).mpr fun y hy =>
      (tendsto_eval f x).eventually_lt (tendsto_eval f y) (hr y hy)
  filter_upwards [hl', hr'] with g hgl hgr
  have hmax (p : Point) (hp : p ∈ convexHull ℝ (g '' S) ∩ convexHull ℝ (g '' T)) :
      p = g x := by
    rcases hull_strict_max g f hxs hs hgl hp.1 with e|hlp
    · exact e
    have hh (y : Point) (hy : y ∈ T \ {x}) : (-f) (g y) < (-f) (g x) :=
      neg_lt_neg (hgr y hy)
    rcases hull_strict_max g (-f) hxt ht hh hp.2 with e|hrp
    · exact e
    exact (lt_asymm hlp (neg_lt_neg_iff.mp hrp)).elim
  intro v hv
  rw [hmax v hv]
  exact ⟨mem_image_of_mem g hxs, mem_image_of_mem g hxt, hmax⟩

private theorem stable_disjoint (hd : Disjoint (convexHull ℝ S) (convexHull ℝ T))
    (hsf : S.Finite) (htf : T.Finite) :
    ∀ᶠ g in 𝓝 (id : Point → Point), AlmostDisjoint (g '' S) (g '' T) := by
  obtain ⟨f, u, v, hl, huv, hr⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ S) (hsf.isCompact_convexHull ℝ)
    (convex_convexHull ℝ T) (htf.isCompact_convexHull ℝ).isClosed hd
  have hl' : ∀ᶠ g in 𝓝 (id : Point → Point), ∀ y ∈ S, f (g y) < u :=
    (eventually_all_finite hsf).mpr fun y hy =>
      (tendsto_eval f y).eventually_lt_const (hl _ (subset_convexHull ℝ S hy))
  have hr' : ∀ᶠ g in 𝓝 (id : Point → Point), ∀ y ∈ T, v < f (g y) :=
    (eventually_all_finite htf).mpr fun y hy =>
      (tendsto_eval f y).eventually_const_lt (hr _ (subset_convexHull ℝ T hy))
  filter_upwards [hl', hr'] with g hgl hgr
  have hs : g '' S ⊆ {y | f y < u} := image_subset_iff.mpr fun y hy => hgl y hy
  have ht : g '' T ⊆ {y | v < f y} := image_subset_iff.mpr fun y hy => hgr y hy
  intro p hp
  have hpu : f p < u := convexHull_min hs (convex_halfSpace_lt f.toLinearMap.isLinear _) hp.1
  have hvp : v < f p := convexHull_min ht (convex_halfSpace_gt f.toLinearMap.isLinear _) hp.2
  exact (lt_asymm (hpu.trans huv) hvp).elim

private theorem triangle_indep {A B C : Point} (h : ¬ Collinear ℝ ({A, B, C} : Set Point)) :
    AffineIndepOn ℝ id {A, B, C} := by
  have hr : Set.range ![A, B, C] = ({A, B, C} : Set Point) := by
    ext x
    simp [Matrix.range_cons, or_comm, or_left_comm]
  rw [← hr]
  exact (affineIndependent_iff_not_collinear_set.mpr h).affineIndepOn_id

/-- Two almost disjoint, nondegenerate closed triangles remain almost disjoint
under all sufficiently small perturbations of their vertices. The same map
acts on both triples, so a common vertex moves to a common vertex. -/
theorem AlmostDisjoint.eventually {A B C A' B' C' : Point}
    (hd : AlmostDisjoint {A, B, C} {A', B', C'})
    (hs : ¬ Collinear ℝ ({A, B, C} : Set Point))
    (ht : ¬ Collinear ℝ ({A', B', C'} : Set Point)) :
    ∀ᶠ g in 𝓝 (id : Point → Point),
      AlmostDisjoint {g A, g B, g C} {g A', g B', g C'} := by
  have hsf : ({A, B, C} : Set Point).Finite := by simp
  have htf : ({A', B', C'} : Set Point).Finite := by simp
  suffices ∀ᶠ g in 𝓝 (id : Point → Point),
      AlmostDisjoint (g '' {A, B, C}) (g '' {A', B', C'}) by
    simpa using this
  by_cases h : Disjoint (convexHull ℝ ({A, B, C} : Set Point))
      (convexHull ℝ ({A', B', C'} : Set Point))
  · exact stable_disjoint h hsf htf
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp h
  obtain ⟨hxs, hxt, -⟩ := hd x ⟨hx, hx'⟩
  exact stable_at_vertex hd hxs hxt (sdiff_nonempty hxs hs) (sdiff_nonempty hxt ht)
    (triangle_indep hs) (triangle_indep ht) hsf htf

end TopComb.AlmostDisjointTriangles

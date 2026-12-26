module

public import TopComb.FlatQuadrangles.IsometricHull
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The boundary of a convex quadrangle in the plane

Let `a`, `b`, `c`, `d` be points of a two-dimensional normed space, consecutive ones different, such
that the diagonals `[a, c]` and `[b, d]` meet. The boundary of the convex hull of the four points is
the union of the four sides `[a, b]`, `[b, c]`, `[c, d]`, `[d, a]`
(`frontier_convexHull_quadrangle`). If the points are on a line, then the convex hull is equal to
its boundary, and the statement holds as well.

`image_frontier_quadrangle` transports this to a map to a CAT(0) space that preserves the distances
in the quadrangle: the image of the boundary is the union of the shortest paths between the images
of consecutive vertices.
-/

@[expose] public section

open Set TauCeti Module TopComb.LengthSpaces TopComb.NormalBalls

namespace TopComb.FlatQuadrangles

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b c d x p : V}

/-- Three points of a plane at which a nonzero linear functional has the same value are on a line.
-/
private theorem collinear_of_apply_eq (hV : finrank ℝ V = 2) {φ : V →L[ℝ] ℝ} (hφ : φ ≠ 0)
    (hb : φ b = φ a) (hc : φ c = φ a) : Collinear ℝ {a, b, c} := by
  have := finite_of_finrank_eq_succ hV
  have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero (f := φ.toLinearMap)
    fun h => hφ (ContinuousLinearMap.coe_injective h)
  have h2 : finrank ℝ (LinearMap.ker φ.toLinearMap) = 1 := by omega
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 h2
  have key {y : V} (hy : φ y = φ a) : ∃ r : ℝ, y = r • (v : V) +ᵥ a := by
    obtain ⟨r, hr⟩ := hv ⟨y - a, by
      rw [LinearMap.mem_ker]
      exact (map_sub φ y a).trans (sub_eq_zero.2 hy)⟩
    exact ⟨r, by rw [← Submodule.coe_smul, hr, vadd_eq_add, sub_add_cancel]⟩
  refine (collinear_iff_of_mem (p₀ := a) (by simp)).2 ⟨v, ?_⟩
  rintro y (rfl | rfl | rfl)
  · exact key rfl
  · exact key hb
  · exact key hc

/-- A triangle with vertices on a line is the union of two sides. -/
private theorem convexHull_subset_of_collinear (h : Collinear ℝ {a, b, c}) :
    convexHull ℝ {a, b, c} ⊆ segment ℝ a b ∪ segment ℝ b c := by
  have key {u v w : V} (h : w ∈ segment ℝ u v) : convexHull ℝ {u, v, w} ⊆ segment ℝ u v := by
    refine convexHull_min ?_ (convex_segment _ _)
    rintro y (rfl | rfl | rfl)
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _, h]
  rcases h.wbtw_or_wbtw_or_wbtw with h | h | h <;> rw [← mem_segment_iff_wbtw] at h
  · rw [show ({a, b, c} : Set V) = {a, c, b} by rw [pair_comm b c]]
    exact (key h).trans (segment_subset_union h)
  · rw [show ({a, b, c} : Set V) = {b, a, c} from insert_comm a b {c}, segment_symm ℝ a b]
    exact (key (segment_symm ℝ b a ▸ h : c ∈ segment ℝ b a)).trans subset_union_left
  · rw [show ({a, b, c} : Set V) = {b, c, a} by rw [insert_comm a b {c}, pair_comm a c],
      segment_symm ℝ b c] at *
    exact ((segment_symm ℝ b c ▸ key (segment_symm ℝ c b ▸ h : a ∈ segment ℝ b c))).trans
      subset_union_right

/-- A nonzero linear functional has no maximum in the interior of a set. -/
private theorem notMem_interior {φ : V →L[ℝ] ℝ} (hφ : φ ≠ 0) {S : Set V}
    (h : ∀ y ∈ S, φ y ≤ φ p) : p ∉ interior S := fun hp =>
  hφ (IsLocalMax.hasFDerivAt_eq_zero (f := φ) (a := p)
    (Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hp) h) φ.hasFDerivAt)

/-- A side of the quadrangle is contained in the boundary. -/
private theorem segment_subset_frontier (hV : finrank ℝ V = 2) (h1 : x ∈ segment ℝ a c)
    (h2 : x ∈ segment ℝ b d) (hab : a ≠ b) :
    segment ℝ a b ⊆ frontier (convexHull ℝ {a, b, c, d}) := by
  have := finite_of_finrank_eq_succ hV
  intro p hp
  refine ⟨subset_closure (segment_subset_convexHull (by simp) (by simp) hp), ?_⟩
  -- a linear functional that is constant on the side
  obtain ⟨φ, hφ, hab'⟩ : ∃ φ : V →L[ℝ] ℝ, φ ≠ 0 ∧ φ b = φ a := by
    have h3 : Submodule.span ℝ {b - a} < ⊤ := by
      refine lt_top_iff_ne_top.2 fun h => ?_
      have h4 := finrank_span_singleton (K := ℝ) (sub_ne_zero.2 hab.symm)
      rw [h, finrank_top, hV] at h4
      omega
    obtain ⟨φ, hφ, h4⟩ := Submodule.exists_le_ker_of_lt_top _ h3
    refine ⟨LinearMap.toContinuousLinearMap φ, fun h => hφ ?_, ?_⟩
    · exact LinearMap.toContinuousLinearMap.map_eq_zero_iff.1 h
    · have := h4 (Submodule.mem_span_singleton_self (b - a))
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
      exact this
  have hpa : φ p = φ a := by
    obtain ⟨s, t, -, -, hst, rfl⟩ := hp
    rw [map_add, map_smul, map_smul, hab', ← add_smul, hst, one_smul]
  -- the other two vertices are on the same side of the line
  have hcd : 0 ≤ (φ c - φ a) * (φ d - φ a) := by
    obtain ⟨r, r', hr, hr', hrr, rfl⟩ := h1
    obtain ⟨s, s', hs, hs', hss, h⟩ := h2
    have h3 : r' * (φ c - φ a) = s' * (φ d - φ a) := by
      have h4 := congrArg φ h
      simp only [map_add, map_smul, smul_eq_mul, hab'] at h4
      linear_combination φ a * (hss - hrr) - h4
    rcases hr'.eq_or_lt with h0 | h0
    · -- the diagonals meet in `a`
      subst h0
      have h5 : s' * (φ d - φ a) = 0 := by rw [← h3, zero_mul]
      rcases mul_eq_zero.1 h5 with h6 | h6
      · subst h6
        refine absurd ?_ hab
        rw [add_zero] at hrr hss
        rw [hrr, hss] at h
        simpa using h.symm
      · rw [h6, mul_zero]
    · have h5 : 0 ≤ r' * ((φ c - φ a) * (φ d - φ a)) := by
        rw [← mul_assoc, h3, mul_assoc]
        exact mul_nonneg hs' (mul_self_nonneg _)
      exact nonneg_of_mul_nonneg_right h5 h0
  have key {ψ : V →L[ℝ] ℝ} (hψ : ψ ≠ 0) (hb : ψ b = ψ a) (hp' : ψ p = ψ a) (hc : ψ c ≤ ψ a)
      (hd : ψ d ≤ ψ a) : p ∉ interior (convexHull ℝ {a, b, c, d}) := by
    refine notMem_interior hψ fun y hy => ?_
    have h3 : convexHull ℝ {a, b, c, d} ⊆ {y | ψ y ≤ ψ p} := by
      refine convexHull_min ?_ (convex_halfSpace_le ψ.toLinearMap.isLinear _)
      rintro y (rfl | rfl | rfl | rfl)
      exacts [hp'.ge, (hb.trans hp'.symm).le, hc.trans hp'.ge, hd.trans hp'.ge]
    exact h3 hy
  rcases nonneg_and_nonneg_or_nonpos_and_nonpos_of_mul_nonneg hcd with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · refine key (neg_ne_zero.2 hφ) ?_ ?_ ?_ ?_ <;>
      simp only [neg_apply, neg_inj, neg_le_neg_iff]
    exacts [hab', hpa, sub_nonneg.1 h3, sub_nonneg.1 h4]
  · exact key hφ hab' hpa (sub_nonpos.1 h3) (sub_nonpos.1 h4)

/-- A point of the triangle `a b c` in the boundary of the quadrangle is on a side. -/
private theorem mem_sides_of_mem_triangle (hV : finrank ℝ V = 2) (h1 : x ∈ segment ℝ a c)
    (h2 : x ∈ segment ℝ b d) (hp : p ∈ convexHull ℝ {a, b, c})
    (hp' : p ∉ interior (convexHull ℝ {a, b, c, d})) :
    p ∈ segment ℝ a b ∪ segment ℝ b c ∪ (segment ℝ c d ∪ segment ℝ d a) := by
  have := finite_of_finrank_eq_succ hV
  by_cases hcol : Collinear ℝ {a, b, c}
  · exact .inl (convexHull_subset_of_collinear hcol hp)
  -- a linear functional with maximum at `p`
  have hsub : convexHull ℝ {a, b, c} ⊆ convexHull ℝ {a, b, c, d} := by
    refine convexHull_mono ?_
    rintro y (rfl | rfl | rfl) <;> simp
  have hne : (interior (convexHull ℝ {a, b, c, d})).Nonempty := by
    refine .mono (interior_mono hsub) ?_
    rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
    have h3 := (affineIndependent_iff_not_collinear_set).2 hcol
    have h4 := h3.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [hV])
    rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
      singleton_union, singleton_union] at h4
  obtain ⟨φ, hφ, hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point (convex_convexHull ℝ _)
    hp' hne
  have ha := hmax a (subset_convexHull ℝ _ (by simp))
  have hb := hmax b (subset_convexHull ℝ _ (by simp))
  have hc := hmax c (subset_convexHull ℝ _ (by simp))
  have hd := hmax d (subset_convexHull ℝ _ (by simp))
  obtain ⟨α, β, γ, h3, h4, h5, h6, h7⟩ := mem_convexHull_triple.1 hp
  have h8 : α * φ a + β * φ b + γ * φ c = φ p := by rw [← h7]; simp
  rcases h3.eq_or_lt with h0 | hα
  · subst h0
    exact .inl (.inr ⟨β, γ, h4, h5, by linarith, by rw [← h7]; module⟩)
  rcases h5.eq_or_lt with h0 | hγ
  · subst h0
    exact .inl (.inl ⟨α, β, h3, h4, by linarith, by rw [← h7]; module⟩)
  have h9 : α * (φ p - φ a) + β * (φ p - φ b) + γ * (φ p - φ c) = 0 := by
    linear_combination φ p * h6 - h8
  have k1 := mul_nonneg h3 (sub_nonneg.2 ha)
  have k2 := mul_nonneg h4 (sub_nonneg.2 hb)
  have k3 := mul_nonneg h5 (sub_nonneg.2 hc)
  have ea : φ p - φ a = 0 := (mul_eq_zero.1 (by linarith : α * (φ p - φ a) = 0)).resolve_left hα.ne'
  have ec : φ p - φ c = 0 := (mul_eq_zero.1 (by linarith : γ * (φ p - φ c) = 0)).resolve_left hγ.ne'
  have hb' : φ b < φ p := hb.lt_of_ne fun h =>
    hcol (collinear_of_apply_eq hV hφ (by linarith) (by linarith))
  have h10 : β = 0 :=
    (mul_eq_zero.1 (by linarith : β * (φ p - φ b) = 0)).resolve_right (sub_pos.2 hb').ne'
  subst h10
  have hpac : p ∈ segment ℝ a c := ⟨α, γ, h3, h5, by linarith, by rw [← h7]; module⟩
  -- the diagonals meet in `d`
  have hx : φ x = φ p := by
    obtain ⟨r, r', -, -, hrr, rfl⟩ := h1
    simp only [map_add, map_smul, smul_eq_mul]
    linear_combination φ p * hrr - r * ea - r' * ec
  have hdx : d = x := by
    obtain ⟨s, s', hs, hs', hss, rfl⟩ := h2
    simp only [map_add, map_smul, smul_eq_mul] at hx
    have h11 : s * (φ p - φ b) + s' * (φ p - φ d) = 0 := by linear_combination φ p * hss - hx
    have h12 := mul_nonneg hs (sub_nonneg.2 hb)
    have h13 := mul_nonneg hs' (sub_nonneg.2 hd)
    have h14 : s = 0 :=
      (mul_eq_zero.1 (by linarith : s * (φ p - φ b) = 0)).resolve_right (sub_pos.2 hb').ne'
    subst h14
    rw [zero_add] at hss
    rw [hss]
    simp
  rw [← hdx] at h1
  rcases segment_subset_union h1 hpac with h | h
  · exact .inr (.inr (segment_symm ℝ a d ▸ h))
  · exact .inr (.inl (segment_symm ℝ d c ▸ h))

/-- **The boundary of a convex quadrangle in the plane is the union of its sides.** The convex hull
of four points `a`, `b`, `c`, `d`, consecutive ones different, is considered in a two-dimensional
space, and the quadrangle is convex in the sense that the diagonals `[a, c]` and `[b, d]` meet. -/
theorem frontier_convexHull_quadrangle (hV : finrank ℝ V = 2)
    (hx : (segment ℝ a c ∩ segment ℝ b d).Nonempty) (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d)
    (hda : d ≠ a) : frontier (convexHull ℝ {a, b, c, d}) =
      segment ℝ a b ∪ segment ℝ b c ∪ (segment ℝ c d ∪ segment ℝ d a) := by
  obtain ⟨x, h1, h2⟩ := hx
  have e1 : ({a, b, c, d} : Set V) = {b, c, d, a} := by
    ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  have e2 : ({a, b, c, d} : Set V) = {c, d, a, b} := by
    ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  have e3 : ({a, b, c, d} : Set V) = {d, a, b, c} := by
    ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  have e4 : ({a, c, d} : Set V) = {c, d, a} := by
    ext y; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  have h1' : x ∈ segment ℝ c a := segment_symm ℝ a c ▸ h1
  have h2' : x ∈ segment ℝ d b := segment_symm ℝ b d ▸ h2
  refine Subset.antisymm (fun p hp => ?_) (union_subset (union_subset ?_ ?_) (union_subset ?_ ?_))
  · have := finite_of_finrank_eq_succ hV
    have hcl : IsClosed (convexHull ℝ ({a, b, c, d} : Set V)) :=
      (toFinite ({a, b, c, d} : Set V)).isClosed_convexHull ℝ
    rw [hcl.frontier_eq] at hp
    obtain ⟨hp, hp'⟩ := hp
    rw [convexHull_quadrangle h1 h2] at hp
    rcases hp with hp | hp
    · exact mem_sides_of_mem_triangle hV h1 h2 hp hp'
    · rw [e2] at hp'
      rw [e4] at hp
      exact (mem_sides_of_mem_triangle hV h1' h2' hp hp').symm
  · exact segment_subset_frontier hV h1 h2 hab
  · rw [e1]
    exact segment_subset_frontier hV h2 h1' hbc
  · rw [e2]
    exact segment_subset_frontier hV h1' h2' hcd
  · rw [e3]
    exact segment_subset_frontier hV h2' h1 hda

/-! ### The image in a CAT(0) space -/

section Image

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {a b c d p q : V}
  {X : Type*} [MetricSpace X] [IsCATZeroSpace X] {f : V → X}

/-- A map to a CAT(0) space that preserves the distances in a convex set takes the segments in this
set onto the shortest paths between the images of the ends. -/
theorem image_segment_eq {C : Set V} (hC : Convex ℝ C)
    (hf : ∀ p ∈ C, ∀ q ∈ C, dist (f p) (f q) = dist p q) (hp : p ∈ C) (hq : q ∈ C) :
    f '' segment ℝ p q = {m | dist (f p) m + dist m (f q) = dist (f p) (f q)} := by
  have hs := hC.segment_subset hp hq
  refine Subset.antisymm ?_ fun m hm => ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [mem_ofPred_eq, hf p hp y (hs hy), hf y (hs hy) q hq, hf p hp q hq]
    exact dist_add_dist_eq_iff.2 (mem_segment_iff_wbtw.1 hy)
  · exact isGeodConvex_image (convex_segment p q) (fun u hu v hv => hf u (hs hu) v (hs hv))
      (mem_image_of_mem f (left_mem_segment ℝ p q)) (mem_image_of_mem f (right_mem_segment ℝ p q))
      hm

/-- **A flat quadrangle is bounded by the shortest paths between consecutive vertices.** Let `f` be
a map from a Euclidean plane to a CAT(0) space that preserves the distances in the convex hull of a
quadrangle whose diagonals meet. Then the image of the boundary is the union of the shortest paths
between the images of consecutive vertices. -/
theorem image_frontier_quadrangle (hV : finrank ℝ V = 2)
    (hx : (segment ℝ a c ∩ segment ℝ b d).Nonempty) (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d)
    (hda : d ≠ a) (hf : ∀ p ∈ convexHull ℝ {a, b, c, d}, ∀ q ∈ convexHull ℝ {a, b, c, d},
      dist (f p) (f q) = dist p q) :
    f '' frontier (convexHull ℝ {a, b, c, d}) =
      {m | dist (f a) m + dist m (f b) = dist (f a) (f b)} ∪
      {m | dist (f b) m + dist m (f c) = dist (f b) (f c)} ∪
      ({m | dist (f c) m + dist m (f d) = dist (f c) (f d)} ∪
      {m | dist (f d) m + dist m (f a) = dist (f d) (f a)}) := by
  have hC := convex_convexHull ℝ ({a, b, c, d} : Set V)
  have ha : a ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  have hd : d ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  rw [frontier_convexHull_quadrangle hV hx hab hbc hcd hda, image_union, image_union, image_union,
    image_segment_eq hC hf ha hb, image_segment_eq hC hf hb hc, image_segment_eq hC hf hc hd,
    image_segment_eq hC hf hd ha]

end Image

end TopComb.FlatQuadrangles

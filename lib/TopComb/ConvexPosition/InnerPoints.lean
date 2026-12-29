module

public import TopComb.ConvexPosition.ConvexPolygons
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TopComb.ConvexPosition.Holes
import TopComb.KSets.Planar

/-!
# The number of points in the interior of a convex polygon

Let `X` be a finite set of points in the plane, no three on a line, and `Y ⊆ X`. The function
`TopComb.ConvexPosition.innerCount X Y` is the number of the points of `X` that belong to the convex
hull of `Y` but not to `Y`. If `Y` is convex independent, then these are the points of `X` in the
interior of the convex hull of `Y`.

## Main results

* `TopComb.ConvexPosition.convexHull_insert_of_edge`: the convex hull of a polygon and a point `z`
  that sees only the edge `a b` is the union of the polygon and the triangle `a z b`.
* `TopComb.ConvexPosition.innerCount_insert`: the numbers of inner points are added.
* `TopComb.ConvexPosition.innerCount_eq_sum`: the number of inner points of a convex polygon is the
  sum of the numbers for the triangles of the fan at its first vertex.
* `TopComb.ConvexPosition.card_interior_eq_innerCount`: the inner points of a convex independent
  set are the points in the interior.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Incidences

namespace TopComb.ConvexPosition

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped Classical in
/-- The number of the points of `X` that belong to the convex hull of `Y` but not to `Y`. -/
def innerCount (X Y : Finset ℝ²) : ℕ :=
  #{x ∈ X | x ∈ convexHull ℝ (Y : Set ℝ²) \ Y}

variable {X Y : Finset ℝ²} {a b z : ℝ²}

theorem innerCount_eq (X Y : Finset ℝ²)
    [DecidablePred fun x => x ∈ convexHull ℝ (Y : Set ℝ²) \ (Y : Set ℝ²)] :
    innerCount X Y = #{x ∈ X | x ∈ convexHull ℝ (Y : Set ℝ²) \ Y} := by
  unfold innerCount
  congr

theorem innerCount_eq_zero_iff :
    innerCount X Y = 0 ↔ ∀ x ∈ X, x ∈ convexHull ℝ (Y : Set ℝ²) → x ∈ Y := by
  classical
  rw [innerCount_eq, card_eq_zero, filter_eq_empty_iff]
  simp only [Set.mem_sdiff, mem_coe, not_and, not_not]

/-- The signed area is an affine function of the third point. -/
theorem signedArea_lineMap (a b x y : ℝ²) (r : ℝ) :
    signedArea a b (x + r • (y - x)) = (1 - r) * signedArea a b x + r * signedArea a b y := by
  simp only [signedArea, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- A set to the left of a directed line has its convex hull there. -/
theorem signedArea_nonneg_of_mem_convexHull {S : Set ℝ²} (h : ∀ y ∈ S, 0 ≤ signedArea a b y)
    {x : ℝ²} (hx : x ∈ convexHull ℝ S) : 0 ≤ signedArea a b x := by
  have h1 : S ⊆ {z | 0 ≤ signedArea a b z} := fun y hy => by simpa using h y hy
  simpa using convexHull_min h1 (convex_setOf_signedArea_nonneg a b) hx

/-- **A polygon and a point that sees one edge.** Let the set `Y` lie to the left of `a b`, `a z`
and `z b`, where `a, b ∈ Y` and `a`, `z`, `b` are in counterclockwise order. Then the convex hull of
`Y ∪ {z}` is the union of the convex hull of `Y` and the triangle `a z b`. -/
theorem convexHull_insert_of_edge {Y : Set ℝ²} (ha : a ∈ Y) (hb : b ∈ Y)
    (h1 : ∀ y ∈ Y, 0 ≤ signedArea a b y) (h2 : ∀ y ∈ Y, 0 ≤ signedArea a z y)
    (h3 : ∀ y ∈ Y, 0 ≤ signedArea z b y) (hz : 0 < signedArea a z b) :
    convexHull ℝ (insert z Y) = convexHull ℝ Y ∪ convexHull ℝ {a, z, b} := by
  refine Set.Subset.antisymm (fun x hx => ?_) (Set.union_subset
    (convexHull_mono (Set.subset_insert _ _)) (convexHull_mono ?_))
  swap
  · simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Set.mem_insert_of_mem _ ha, Set.mem_insert _ _, Set.mem_insert_of_mem _ hb⟩
  rw [convexHull_insert ⟨a, ha⟩, convexJoin_singleton_left] at hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨y, hy, hx⟩ := hx
  rw [segment_eq_image'] at hx
  obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := hx
  change z + r • (y - z) ∈ _
  have g1 : 0 ≤ signedArea a b y := signedArea_nonneg_of_mem_convexHull h1 hy
  have g2 : 0 ≤ signedArea a z y := signedArea_nonneg_of_mem_convexHull h2 hy
  have g3 : 0 ≤ signedArea z b y := signedArea_nonneg_of_mem_convexHull h3 hy
  have gz : signedArea a b z < 0 := by
    rw [signedArea_swap_right]
    linarith
  -- the points of the segment on the side of `z`
  have key {s : ℝ} (hs0 : 0 ≤ s) (hs : signedArea a b (z + s • (y - z)) ≤ 0) :
      z + s • (y - z) ∈ convexHull ℝ {a, z, b} := by
    refine mem_convexHull_of_signedArea hz ?_ ?_ ?_
    · rw [signedArea_lineMap, signedArea_self_right]
      nlinarith
    · rw [signedArea_lineMap, signedArea_self_left]
      nlinarith
    · rw [KSets.signedArea_swap]
      linarith
  rcases le_or_gt (signedArea a b (z + r • (y - z))) 0 with h | h
  · exact Or.inr (key hr0 h)
  left
  have hd : 0 < signedArea a b y - signedArea a b z := by linarith
  set s := -signedArea a b z / (signedArea a b y - signedArea a b z) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hd.le
  have hsw : signedArea a b (z + s • (y - z)) = 0 := by
    rw [signedArea_lineMap, hs]
    field_simp
    ring
  have hsr : s < r := by
    rw [hs, div_lt_iff₀ hd]
    rw [signedArea_lineMap] at h
    linarith
  -- the point of the segment on the edge `a b`
  have hw : z + s • (y - z) ∈ convexHull ℝ Y := by
    have h4 := signedArea_smul_eq a z b (z + s • (y - z))
    have h5 : signedArea b a (z + s • (y - z)) = 0 := by
      rw [KSets.signedArea_swap, hsw, neg_zero]
    rw [h5, zero_smul, add_zero] at h4
    have h6 : 0 ≤ signedArea z b (z + s • (y - z)) := by
      rw [signedArea_lineMap, signedArea_self_left]
      nlinarith
    have h7 : 0 ≤ signedArea a z (z + s • (y - z)) := by
      rw [signedArea_lineMap, signedArea_self_right]
      nlinarith
    have h8 : signedArea z b (z + s • (y - z)) + signedArea a z (z + s • (y - z)) =
        signedArea a z b := by
      have : signedArea z b (z + s • (y - z)) + signedArea b a (z + s • (y - z)) +
          signedArea a z (z + s • (y - z)) = signedArea a z b := by
        unfold signedArea
        ring
      linarith
    rw [(inv_smul_eq_iff₀ hz.ne').2 h4.symm |>.symm, smul_add, smul_smul, smul_smul]
    refine convex_convexHull ℝ Y (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)
      (mul_nonneg (inv_nonneg.2 hz.le) h6) (mul_nonneg (inv_nonneg.2 hz.le) h7) ?_
    rw [← mul_add, h8, inv_mul_cancel₀ hz.ne']
  have h1s : 0 < 1 - s := by linarith
  have h9 : z + r • (y - z) = ((1 - r) / (1 - s)) • (z + s • (y - z)) +
      ((r - s) / (1 - s)) • y := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
    ring
  rw [h9]
  refine convex_convexHull ℝ Y hw hy (div_nonneg (by linarith) h1s.le)
    (div_nonneg (by linarith) h1s.le) ?_
  rw [← add_div, div_eq_one_iff_eq h1s.ne']
  ring

/-- Two points have no inner points between them, if no three points lie on a line. -/
theorem innerCount_pair [DecidableEq ℝ²]
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (ha : a ∈ X) (hb : b ∈ X) : innerCount X {a, b} = 0 := by
  rw [innerCount_eq_zero_iff]
  intro x hx hxc
  by_contra hxY
  simp only [mem_insert, mem_singleton, not_or] at hxY
  rw [coe_pair, convexHull_pair] at hxc
  rcases eq_or_ne a b with rfl | hab
  · rw [segment_same] at hxc
    exact hxY.1 hxc
  · refine hX a ha x hx b hb (Ne.symm hxY.1) hab hxY.2 ?_
    exact (mem_segment_iff_wbtw.1 hxc).collinear

/-- **The inner points of a polygon and of a triangle at one of its edges** are the inner points of
the union. -/
theorem innerCount_insert [DecidableEq ℝ²]
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (hYX : Y ⊆ X) (ha : a ∈ Y) (hb : b ∈ Y)
    (h1 : ∀ y ∈ Y, 0 ≤ signedArea a b y) (h2 : ∀ y ∈ Y, 0 ≤ signedArea a z y)
    (h3 : ∀ y ∈ Y, 0 ≤ signedArea z b y) (hz : 0 < signedArea a z b) :
    innerCount X (insert z Y) = innerCount X Y + innerCount X {a, z, b} := by
  classical
  have hh := convexHull_insert_of_edge (Y := (Y : Set ℝ²)) ha hb h1 h2 h3 hz
  have gz : signedArea a b z < 0 := by
    rw [signedArea_swap_right]
    linarith
  have g1 {x} (hx : x ∈ convexHull ℝ (Y : Set ℝ²)) : 0 ≤ signedArea a b x :=
    signedArea_nonneg_of_mem_convexHull h1 hx
  have g2 {x} (hx : x ∈ convexHull ℝ {a, z, b}) : 0 ≤ signedArea b a x := by
    refine signedArea_nonneg_of_mem_convexHull ?_ hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      signedArea_self_left, signedArea_self_right, le_refl, true_and, and_true]
    rw [KSets.signedArea_swap]
    linarith
  have hab : a ≠ b := by
    rintro rfl
    simp at hz
  have g3 {x} (hxX : x ∈ X) (hx : x ∈ convexHull ℝ (Y : Set ℝ²))
      (hx' : x ∈ convexHull ℝ {a, z, b}) : x = a ∨ x = b := by
    have h4 := g2 hx'
    rw [KSets.signedArea_swap] at h4
    by_contra! h5
    exact hX a (hYX ha) b (hYX hb) x hxX hab h5.1.symm h5.2.symm
      (collinear_of_signedArea_eq_zero hab (le_antisymm (by linarith) (g1 hx)))
  simp only [innerCount_eq]
  rw [← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_filter, mem_union, coe_insert, coe_singleton, hh, Set.mem_union, Set.mem_sdiff,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or, mem_coe]
    constructor
    · rintro ⟨hx, h4 | h4, h5, h6⟩
      · exact Or.inl ⟨hx, h4, h6⟩
      · exact Or.inr ⟨hx, h4, fun h => h6 (h ▸ ha), h5, fun h => h6 (h ▸ hb)⟩
    · rintro (⟨hx, h4, h5⟩ | ⟨hx, h4, h5, h6, h7⟩)
      · refine ⟨hx, Or.inl h4, ?_, h5⟩
        rintro rfl
        exact (g1 h4).not_gt gz
      · exact ⟨hx, Or.inr h4, h6, fun h =>
          (g3 hx (subset_convexHull ℝ _ h) h4).elim h5 h7⟩
  · rw [disjoint_left]
    intro x hx hx'
    obtain ⟨hxX, hx, -⟩ := mem_filter.1 hx
    obtain ⟨-, hx', h4⟩ := mem_filter.1 hx'
    simp only [coe_insert, coe_singleton] at hx'
    simp only [mem_coe, mem_insert, mem_singleton, not_or] at h4
    exact (g3 hxX hx hx').elim h4.1 h4.2.2

/-- **The inner points of a convex polygon.** Their number is the sum of the numbers for the
triangles that are formed by the first vertex and the sides that do not contain it. -/
theorem innerCount_eq_sum [DecidableEq ℝ²]
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    {n : ℕ} {p : Fin (n + 2) → ℝ²} (hp : IsConvexPolygon p) (hpX : ∀ i, p i ∈ X) :
    innerCount X (univ.image p) =
      ∑ i : Fin n, innerCount X {p 0, p i.castSucc.succ, p i.succ.succ} := by
  induction n with
  | zero =>
    have h : univ.image p = {p 0, p 1} := by
      ext x
      simp [Fin.exists_fin_two, eq_comm]
    rw [h, innerCount_pair hX (hpX 0) (hpX 1)]
    simp
  | succ n ih =>
    have h1 := ih (hp.comp_strictMono (Fin.strictMono_castSucc)) fun i => hpX _
    have h2 : univ.image p = insert (p (Fin.last (n + 2))) (univ.image (p ∘ Fin.castSucc)) := by
      ext x
      simp only [mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ', Function.comp]
      tauto
    have hlt : (Fin.last n).succ.castSucc < Fin.last (n + 2) := Fin.castSucc_lt_last _
    have h0 : (0 : Fin (n + 3)) < (Fin.last n).succ.castSucc := by
      simp [Fin.lt_def]
    have hq (i : Fin (n + 2)) : i.castSucc = (Fin.last n).succ.castSucc ∨
        i.castSucc < (Fin.last n).succ.castSucc := by
      rw [← le_iff_eq_or_lt, Fin.castSucc_le_castSucc_iff]
      exact Fin.le_last i
    have hq0 (i : Fin (n + 2)) : i.castSucc = 0 ∨ 0 < i.castSucc := by
      rw [eq_comm, ← le_iff_eq_or_lt]
      exact Fin.zero_le _
    rw [h2, innerCount_insert (a := p (Fin.last n).succ.castSucc) (b := p 0) hX, h1,
      Fin.sum_univ_castSucc]
    · refine congrArg₂ (· + ·) rfl (congrArg _ ?_)
      ext x
      simp only [mem_insert, mem_singleton, Fin.succ_last, Fin.succ_castSucc]
      tauto
    · exact image_subset_iff.2 fun i _ => hpX _
    · exact mem_image.2 ⟨_, mem_univ _, rfl⟩
    · exact mem_image.2 ⟨0, mem_univ _, rfl⟩
    · simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff,
        Function.comp]
      intro i
      rcases hq i with hi | hi
      · rw [hi, signedArea_self_left]
      rcases hq0 i with hi0 | hi0
      · rw [hi0, signedArea_self_right]
      · exact (hp.pos (Or.inr (Or.inl ⟨hi0, hi⟩))).le
    · simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff,
        Function.comp]
      intro i
      rcases hq i with hi | hi
      · rw [hi, signedArea_self_left]
      · exact (hp.pos (Or.inr (Or.inr ⟨hi, hlt⟩))).le
    · simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff,
        Function.comp]
      intro i
      rcases hq0 i with hi0 | hi0
      · rw [hi0, signedArea_self_right]
      · exact (hp.pos (Or.inr (Or.inl ⟨hi0, Fin.castSucc_lt_last i⟩))).le
    · exact hp.pos (Or.inr (Or.inr ⟨h0, hlt⟩))

/-- A point strictly to the left of the three directed sides of a triangle in counterclockwise order
is an interior point. -/
theorem mem_interior_of_signedArea {a b c x : ℝ²} (h1 : 0 < signedArea a b x)
    (h2 : 0 < signedArea b c x) (h3 : 0 < signedArea c a x) :
    x ∈ interior (convexHull ℝ {a, b, c}) := by
  have hcont (u v : ℝ²) : Continuous fun z : ℝ² => signedArea u v z := by
    unfold signedArea
    fun_prop
  have ho : IsOpen {z | 0 < signedArea a b z ∧ 0 < signedArea b c z ∧ 0 < signedArea c a z} :=
    (isOpen_lt continuous_const (hcont a b)).inter
      ((isOpen_lt continuous_const (hcont b c)).inter (isOpen_lt continuous_const (hcont c a)))
  refine interior_maximal (fun z hz => ?_) ho ⟨h1, h2, h3⟩
  have hs : signedArea a b z + signedArea b c z + signedArea c a z = signedArea a b c := by
    unfold signedArea
    ring
  exact mem_convexHull_of_signedArea (by linarith [hz.1, hz.2.1, hz.2.2]) hz.1.le hz.2.1.le
    hz.2.2.le

/-- The signs for an inner point of a triangle in counterclockwise order. -/
theorem signedArea_pos_of_mem_convexHull {a b c x : ℝ²}
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hx : x ∈ X) (h : 0 < signedArea a b c)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxT : x ∈ convexHull ℝ {a, b, c}) :
    0 < signedArea a b x ∧ 0 < signedArea b c x ∧ 0 < signedArea c a x := by
  have key {u v w : ℝ²} (hu : u ∈ X) (hv : v ∈ X) (huv : 0 < signedArea u v w)
      (hxu : x ≠ u) (hxv : x ≠ v) (hT : x ∈ convexHull ℝ {u, v, w}) : 0 < signedArea u v x := by
    have h1 : 0 ≤ signedArea u v x := by
      refine signedArea_nonneg_of_mem_convexHull ?_ hT
      simp [huv.le]
    have huv' : u ≠ v := by
      rintro rfl
      simp [signedArea] at huv
    exact lt_of_le_of_ne h1
      (signedArea_ne_zero huv' (hX u hu v hv x hx huv' hxu.symm hxv.symm)).symm
  refine ⟨key ha hb h hxa hxb hxT, key (w := a) hb hc (by rwa [signedArea_rotate]) hxb hxc ?_,
    key (w := b) hc ha (by rwa [← signedArea_rotate]) hxc hxa ?_⟩
  · convert hxT using 2
    ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · convert hxT using 2
    ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

/-- A point of `X` in the convex hull of `Y ⊆ X` is an interior point or belongs to `Y`, if no three
points of `X` lie on a line. -/
theorem mem_interior_of_mem_convexHull
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (hYX : Y ⊆ X) {x : ℝ²} (hx : x ∈ X) (hxY : x ∉ Y) (h : x ∈ convexHull ℝ (Y : Set ℝ²)) :
    x ∈ interior (convexHull ℝ (Y : Set ℝ²)) := by
  classical
  rw [convexHull_eq_union] at h
  simp only [Set.mem_iUnion] at h
  obtain ⟨T, hTY, hT, hxT⟩ := h
  have hTY' : T ⊆ Y := coe_subset.1 hTY
  have hT3 : #T ≤ 3 := by
    have h1 := hT.card_le_finrank_succ
    have h2 := (vectorSpan ℝ (Set.range ((↑) : T → ℝ²))).finrank_le
    rw [finrank_euclideanSpace_fin] at h2
    rw [Fintype.card_coe] at h1
    omega
  have hxT' : x ∉ T := fun h => hxY (hTY' h)
  have hT3' : #T = 3 := by
    by_contra h3
    have hT2 : #T ≤ 2 := by omega
    rcases (by omega : #T = 0 ∨ #T = 1 ∨ #T = 2) with h0 | h0 | h0
    · simp [card_eq_zero.1 h0] at hxT
    · obtain ⟨y, rfl⟩ := card_eq_one.1 h0
      simp at hxT hxT'
      exact hxT' hxT
    · obtain ⟨y, w, -, rfl⟩ := card_eq_two.1 h0
      have h4 := innerCount_pair hX (hYX (hTY' (mem_insert_self _ _)))
        (hYX (hTY' (mem_insert_of_mem (mem_singleton_self w))))
      exact hxT' (innerCount_eq_zero_iff.1 h4 x hx hxT)
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := card_eq_three.1 hT3'
  simp only [insert_subset_iff, singleton_subset_iff] at hTY'
  simp only [mem_insert, mem_singleton, not_or] at hxT'
  rw [coe_insert, coe_insert, coe_singleton] at hTY hxT
  refine interior_mono (convexHull_mono hTY) ?_
  have hu := hYX hTY'.1
  have hv := hYX hTY'.2.1
  have hw := hYX hTY'.2.2
  rcases (signedArea_ne_zero huv (hX u hu v hv w hw huv huw hvw)).lt_or_gt with h1 | h1
  · have h2 : ({u, v, w} : Set ℝ²) = {u, w, v} := by
      rw [Set.pair_comm v w]
    rw [h2] at hxT ⊢
    have h3 := signedArea_pos_of_mem_convexHull hX hu hw hv hx (by
      rw [signedArea_swap_right]
      linarith) hxT'.1 hxT'.2.2 hxT'.2.1 hxT
    exact mem_interior_of_signedArea h3.1 h3.2.1 h3.2.2
  · have h3 := signedArea_pos_of_mem_convexHull hX hu hv hw hx h1 hxT'.1 hxT'.2.1 hxT'.2.2 hxT
    exact mem_interior_of_signedArea h3.1 h3.2.1 h3.2.2

open scoped Classical in
/-- **The inner points of a convex independent set** `Y ⊆ X` are the points of `X` in the interior
of its convex hull, if no three points of `X` lie on a line. -/
theorem card_interior_eq_innerCount
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (hYX : Y ⊆ X) (hY : ConvexIndependent ℝ ((↑) : Y → ℝ²)) :
    #{x ∈ X | x ∈ interior (convexHull ℝ (Y : Set ℝ²))} = innerCount X Y := by
  rw [innerCount_eq]
  refine congrArg _ (filter_congr fun x hx => ⟨fun h => ⟨interior_subset h, fun hxY => ?_⟩, fun h =>
    mem_interior_of_mem_convexHull hX hYX hx h.2 h.1⟩)
  have hY' : ConvexIndependent ℝ ((↑) : ↥(Y : Set ℝ²) → ℝ²) := hY
  have h1 : x ∈ (convexHull ℝ (Y : Set ℝ²)).extremePoints ℝ := by
    refine (convex_convexHull ℝ _).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.2
      ⟨interior_subset h, fun h1 => ?_⟩
    exact (mem_of_mem_convexHull_of_subset hY' Set.sdiff_subset hxY h1).2 rfl
  exact (Set.disjoint_left.1 (disjoint_interior_extremePoints _)) h h1

end TopComb.ConvexPosition

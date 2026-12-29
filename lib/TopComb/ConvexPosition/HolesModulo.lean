module

public import Mathlib.Analysis.Normed.Module.Convex
public import TopComb.ConvexPosition.InnerPoints
import Mathlib.Data.ZMod.Basic
import TopComb.ConvexPosition.RelativeCups
import TopComb.KSets.Planar
import TopComb.Por.Ramsey

/-!
# Convex polygons whose number of interior points is divisible by `q`

Let `q ≥ 1` and `k ≥ q + 2`. Every sufficiently large finite set `X` of points in the plane, no
three on a line, contains `k` convex independent points such that the number of points of `X` in the
interior of their convex hull is divisible by `q`.

By the theorem of Erdős and Szekeres and Ramsey's theorem for triples there is a large convex
polygon with vertices in `X` such that the numbers of inner points of all triangles formed by its
vertices have the same residue `c`. If `c = 0`, then every `k` vertices will do. Otherwise let
`k = m q + 2 + r` with `r < q`. A convex polygon with `m q + 2` of the vertices is divided into
`m q` triangles, so the number of its inner points is divisible by `q`. If one further vertex
between two consecutive vertices `a`, `b` is available, then its triangle with `a` and `b` contains
points of `X`, and the one closest to the line `a b` can be added to the polygon without changing
the number of inner points. This is done at `r` sides.

## Main results

* `TopComb.ConvexPosition.convexIndependent_insert_of_edge`: a convex independent set together with
  a point that sees only one edge.
* `TopComb.ConvexPosition.exists_homogeneous_polygon`: Ramsey's theorem for the triangles of a
  convex polygon.
* `TopComb.ConvexPosition.exists_convexIndependent_dvd_innerPoints`: the statement above.

## References

* A. Bialostocki, P. Dierker, B. Voxman, *Some notes on the Erdős–Szekeres theorem*, Discrete Math.
  91 (1991), 231–238.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 3.2, Exercise 3.2.6.
-/

public section

noncomputable section

open Finset TopComb.Incidences

namespace TopComb.ConvexPosition

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {X Y : Finset ℝ²} {a b m z : ℝ²}

/-- **A convex independent set and a point that sees one edge.** Let `a, b ∈ Y`, let the points of
`Y` other than `a` and `b` lie strictly to the left of `a b`, `a z` and `z b`, and let `a`, `z`, `b`
be in counterclockwise order. If `Y` is convex independent, then so is `Y ∪ {z}`. -/
theorem convexIndependent_insert_of_edge {Y : Set ℝ²} (hY : ConvexIndependent ℝ ((↑) : Y → ℝ²))
    (ha : a ∈ Y) (hb : b ∈ Y) (h1 : ∀ y ∈ Y, y ≠ a → y ≠ b → 0 < signedArea a b y)
    (h2 : ∀ y ∈ Y, y ≠ a → y ≠ b → 0 < signedArea a z y)
    (h3 : ∀ y ∈ Y, y ≠ a → y ≠ b → 0 < signedArea z b y) (hz : 0 < signedArea a z b) :
    ConvexIndependent ℝ ((↑) : ↥(insert z Y) → ℝ²) := by
  have hab : a ≠ b := by
    rintro rfl
    simp at hz
  have hza : z ≠ a := by
    rintro rfl
    simp [signedArea] at hz
  have hzb : z ≠ b := by
    rintro rfl
    simp at hz
  have hz' : 0 < signedArea z b a := by rwa [signedArea_rotate a]
  have gz : signedArea a b z < 0 := by
    rw [signedArea_swap_right]
    linarith
  have hle (f : ℝ² → ℝ) (hf : ∀ y ∈ Y, y ≠ a → y ≠ b → 0 < f y) (ha : 0 ≤ f a) (hb : 0 ≤ f b) :
      ∀ y ∈ Y, 0 ≤ f y := fun y hy => by
    by_cases hya : y = a
    · rwa [hya]
    by_cases hyb : y = b
    · rwa [hyb]
    · exact (hf y hy hya hyb).le
  have h1' := hle _ h1 (by simp) (by simp)
  have h2' := hle _ h2 (by simp) hz.le
  have h3' := hle _ h3 hz'.le (by simp)
  have hzY : z ∉ convexHull ℝ Y := fun h =>
    (signedArea_nonneg_of_mem_convexHull h1' h).not_gt gz
  -- an endpoint of the edge is not in the convex hull of the other points
  have key {u : ℝ²} (huz : z ≠ u) (g : ℝ² → ℝ)
      (hg : ∀ x y r, g (x + r • (y - x)) = (1 - r) * g x + r * g y) (hgu : g u = 0) (hgz : g z = 0)
      (hgc : ∀ S : Set ℝ², (∀ y ∈ S, 0 < g y) → ∀ y ∈ convexHull ℝ S, 0 < g y)
      (hgY : ∀ y ∈ Y, y ≠ u → 0 < g y) (hne : (Y \ {u}).Nonempty) :
      u ∉ convexHull ℝ (insert z Y \ {u}) := fun h => by
    rw [Set.insert_sdiff_of_notMem _ (by simpa using huz), convexHull_insert hne,
      convexJoin_singleton_left] at h
    simp only [Set.mem_iUnion] at h
    obtain ⟨y, hy, h⟩ := h
    rw [segment_eq_image'] at h
    obtain ⟨r, -, h⟩ := h
    have h4 : 0 < g y := hgc (Y \ {u}) (fun y hy => hgY y hy.1 hy.2) y hy
    have h5 := hg z y r
    have h' : z + r • (y - z) = u := h
    rw [h', hgu, hgz, mul_zero, zero_add, eq_comm, mul_eq_zero] at h5
    rw [h5.resolve_right h4.ne', zero_smul, add_zero] at h'
    exact huz h'
  have hpos (u v : ℝ²) (S : Set ℝ²) (hS : ∀ y ∈ S, 0 < signedArea u v y) :
      ∀ y ∈ convexHull ℝ S, 0 < signedArea u v y := fun y hy => by
    have h4 : S ⊆ {z | 0 < signedArea u v z} := fun y hy => by simpa using hS y hy
    simpa using convexHull_min h4 (convex_setOf_signedArea_pos u v) hy
  rw [convexIndependent_set_iff_notMem_convexHull_sdiff]
  intro y hy
  rcases Set.mem_insert_iff.1 hy with rfl | hyY
  · intro h
    refine hzY (convexHull_mono (fun w hw => ?_) h)
    exact (Set.mem_insert_iff.1 hw.1).resolve_left hw.2
  rcases eq_or_ne y a with rfl | hya
  · refine key hza (signedArea y z) (signedArea_lineMap _ _) (by simp) (by simp)
      (hpos y z) (fun w hw hwy => ?_) ⟨b, hb, hab.symm⟩
    rcases eq_or_ne w b with rfl | hwb
    exacts [hz, h2 w hw hwy hwb]
  rcases eq_or_ne y b with rfl | hyb
  · refine key hzb (signedArea z y) (signedArea_lineMap _ _) (by simp) (by simp)
      (hpos z y) (fun w hw hwy => ?_) ⟨a, ha, hab⟩
    rcases eq_or_ne w a with rfl | hwa
    exacts [hz', h3 w hw hwa hwy]
  · have hzy : z ≠ y := by
      rintro rfl
      exact hzY (subset_convexHull ℝ _ hyY)
    rw [Set.insert_sdiff_of_notMem _ (by simpa using hzy),
      convexHull_insert_of_edge (Y := Y \ {y}) (a := a) (b := b)
      ⟨ha, hya.symm⟩ ⟨hb, hyb.symm⟩ (fun w hw => h1' w hw.1) (fun w hw => h2' w hw.1)
      (fun w hw => h3' w hw.1) hz]
    rintro (h | h)
    · exact convexIndependent_set_iff_notMem_convexHull_sdiff.1 hY y hyY h
    · have h4 : 0 ≤ signedArea b a y := by
        refine signedArea_nonneg_of_mem_convexHull ?_ h
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
          signedArea_self_left, signedArea_self_right, le_refl, true_and, and_true]
        rw [KSets.signedArea_swap]
        linarith
      rw [KSets.signedArea_swap] at h4
      linarith [h1 y hyY hya hyb]

/-- **The inner point closest to a side.** If the triangle `a m b` has inner points, then for one of
them, `x`, the triangle `a x b` has no inner points. -/
theorem exists_innerCount_eq_zero [DecidableEq ℝ²]
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (ha : a ∈ X) (hm : m ∈ X) (hb : b ∈ X) (h : 0 < signedArea a m b)
    (h0 : innerCount X {a, m, b} ≠ 0) :
    ∃ x ∈ X, 0 < signedArea a m x ∧ 0 < signedArea m b x ∧ 0 < signedArea b a x ∧
      innerCount X {a, x, b} = 0 := by
  classical
  have hsum (a m b x : ℝ²) :
      signedArea a m x + signedArea m b x + signedArea b a x = signedArea a m b := by
    unfold signedArea
    ring
  set S := {x ∈ X | 0 < signedArea a m x ∧ 0 < signedArea m b x ∧ 0 < signedArea b a x} with hS
  have hS0 : S.Nonempty := by
    rw [Ne, innerCount_eq_zero_iff] at h0
    push Not at h0
    obtain ⟨x, hx, hxT, hxY⟩ := h0
    simp only [mem_insert, mem_singleton, not_or] at hxY
    rw [coe_insert, coe_insert, coe_singleton] at hxT
    exact ⟨x, mem_filter.2
      ⟨hx, signedArea_pos_of_mem_convexHull hX ha hm hb hx h hxY.1 hxY.2.1 hxY.2.2 hxT⟩⟩
  obtain ⟨x, hx, hmin⟩ := S.exists_min_image (signedArea b a) hS0
  obtain ⟨hxX, h1, h2, h3⟩ := mem_filter.1 hx
  have h4 : 0 < signedArea a x b := by rwa [signedArea_rotate b a x]
  refine ⟨x, hxX, h1, h2, h3, innerCount_eq_zero_iff.2 fun y hy hyT => ?_⟩
  by_contra hyY
  simp only [mem_insert, mem_singleton, not_or] at hyY
  rw [coe_insert, coe_insert, coe_singleton] at hyT
  obtain ⟨g1, g2, g3⟩ :=
    signedArea_pos_of_mem_convexHull hX ha hxX hb hy h4 hyY.1 hyY.2.1 hyY.2.2 hyT
  have h5 : signedArea b a y < signedArea b a x := by
    rw [← signedArea_rotate b a x, ← hsum a x b y]
    linarith
  refine (hmin y (mem_filter.2 ⟨hy, ?_⟩)).not_gt h5
  have hyT' : y ∈ convexHull ℝ {a, m, b} := by
    refine convexHull_min ?_ (convex_convexHull ℝ _) hyT
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨subset_convexHull ℝ _ (by simp), mem_convexHull_of_signedArea h h1.le h2.le h3.le,
      subset_convexHull ℝ _ (by simp)⟩
  refine signedArea_pos_of_mem_convexHull hX ha hm hb hy h hyY.1 ?_ hyY.2.2 hyT'
  rintro rfl
  have h6 : signedArea b a y = signedArea a y b := (signedArea_rotate b a y).symm
  linarith [hsum a y b x]

/-- The value of an affine function at an inner point of a triangle. -/
private theorem pos_of_inner {u v w x s t : ℝ²} (h1 : 0 < signedArea u v x)
    (h2 : 0 < signedArea v w x) (h3 : 0 < signedArea w u x) (hu : 0 ≤ signedArea s t u)
    (hv : 0 < signedArea s t v) (hw : 0 ≤ signedArea s t w) : 0 < signedArea s t x := by
  have h4 : signedArea u v x + signedArea v w x + signedArea w u x = signedArea u v w := by
    unfold signedArea
    ring
  have h5 := signedArea_mul_signedArea s t u v w x
  have h6 : 0 < signedArea u v w * signedArea s t x := by
    rw [h5]
    have := mul_nonneg h2.le hu
    have := mul_pos h3 hv
    have := mul_nonneg h1.le hw
    linarith
  exact pos_of_mul_pos_right h6 (by linarith)

/-- **Adding points at sides.** Let `P 0, P 1, …, P (2 j - 1)` be the vertices of a convex polygon
such that every triangle of three consecutive vertices has inner points. For `r < j` there is a
convex independent set of `j + r` points with as many inner points as the polygon with the vertices
`P 0, P 2, …, P (2 j - 2)`. -/
private theorem exists_insert_points [DecidableEq ℝ²]
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) {j : ℕ}
    {P : ℕ → ℝ²} (hP : ∀ i k l, i < k → k < l → l < 2 * j → 0 < signedArea (P i) (P k) (P l))
    (hPX : ∀ i < 2 * j, P i ∈ X)
    (h0 : ∀ i, 2 * i + 2 < 2 * j →
      innerCount X {P (2 * i), P (2 * i + 1), P (2 * i + 2)} ≠ 0)
    (hc : ConvexIndependent ℝ ((↑) : ((range j).image fun i => P (2 * i)) → ℝ²))
    (hcard : #((range j).image fun i => P (2 * i)) = j) {r : ℕ} (hr : r < j) :
    ∃ Y ⊆ X, #Y = j + r ∧ ConvexIndependent ℝ ((↑) : Y → ℝ²) ∧
      innerCount X Y = innerCount X ((range j).image fun i => P (2 * i)) := by
  have hex (i : ℕ) : ∃ x : ℝ², 2 * i + 2 < 2 * j → x ∈ X ∧
      0 < signedArea (P (2 * i)) (P (2 * i + 1)) x ∧
      0 < signedArea (P (2 * i + 1)) (P (2 * i + 2)) x ∧
      0 < signedArea (P (2 * i + 2)) (P (2 * i)) x ∧
      innerCount X {P (2 * i), x, P (2 * i + 2)} = 0 := by
    by_cases hi : 2 * i + 2 < 2 * j
    · obtain ⟨x, hx, h⟩ := exists_innerCount_eq_zero hX (hPX (2 * i) (by omega))
        (hPX (2 * i + 1) (by omega)) (hPX _ hi) (hP _ _ _ (by omega) (by omega) hi) (h0 i hi)
      exact ⟨x, fun _ => ⟨hx, h⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose x hx using hex
  -- three vertices in cyclic order
  have hcyc {i k l : ℕ} (hi : i < 2 * j) (hk : k < 2 * j) (hl : l < 2 * j)
      (h : i < k ∧ k < l ∨ k < l ∧ l < i ∨ l < i ∧ i < k) :
      0 < signedArea (P i) (P k) (P l) := by
    rcases h with h | h | h
    · exact hP i k l h.1 h.2 hl
    · rw [← signedArea_rotate]
      exact hP k l i h.1 h.2 hi
    · rw [signedArea_rotate (P l)]
      exact hP l i k h.1 h.2 hk
  suffices H : ∀ r < j,
      ((range j).image (fun i => P (2 * i)) ∪ (range r).image x) ⊆ X ∧
      #((range j).image (fun i => P (2 * i)) ∪ (range r).image x) = j + r ∧
      ConvexIndependent ℝ
        ((↑) : ↥((range j).image (fun i => P (2 * i)) ∪ (range r).image x) → ℝ²) ∧
      innerCount X ((range j).image (fun i => P (2 * i)) ∪ (range r).image x) =
        innerCount X ((range j).image fun i => P (2 * i)) from
    ⟨_, (H r hr).1, (H r hr).2.1, (H r hr).2.2.1, (H r hr).2.2.2⟩
  intro r hr
  induction r with
  | zero =>
    simp only [range_zero, image_empty, union_empty, add_zero, and_true]
    refine ⟨image_subset_iff.2 fun i hi => hPX _ (by have := mem_range.1 hi; omega), hcard, ?_⟩
    rwa [union_empty]
  | succ r ih =>
    obtain ⟨g1, g2, g3, g4⟩ := ih (by omega)
    set Y := (range j).image (fun i => P (2 * i)) ∪ (range r).image x with hY
    have hins : (range j).image (fun i => P (2 * i)) ∪ (range (r + 1)).image x =
        insert (x r) Y := by
      rw [range_add_one, image_insert, union_insert]
    rw [hins]
    obtain ⟨hzX, z1, z2, z3, z4⟩ := hx r (by omega)
    have hz : 0 < signedArea (P (2 * r)) (x r) (P (2 * r + 2)) := by
      rwa [signedArea_rotate (P (2 * r + 2))]
    -- the signs for the other vertices
    have hW {l : ℕ} (hl : l < 2 * j) (h : l < 2 * r ∨ 2 * r + 2 < l) :
        0 < signedArea (P (2 * r)) (P (2 * r + 2)) (P l) ∧
        0 < signedArea (P (2 * r)) (x r) (P l) ∧ 0 < signedArea (x r) (P (2 * r + 2)) (P l) := by
      have w1 := hcyc (i := 2 * r) (k := 2 * r + 2) (l := l) (by omega) (by omega) hl (by omega)
      have w2 := hcyc (i := 2 * r) (k := 2 * r + 1) (l := l) (by omega) (by omega) hl (by omega)
      have w3 := hcyc (i := 2 * r + 1) (k := 2 * r + 2) (l := l) (by omega) (by omega) hl (by omega)
      refine ⟨w1, ?_, ?_⟩
      · rw [signedArea_rotate (P l)]
        refine pos_of_inner z1 z2 z3 (by simp) ?_ ?_
        · rwa [← signedArea_rotate (P l)]
        · rw [← signedArea_rotate (P l)]
          exact w1.le
      · rw [← signedArea_rotate]
        refine pos_of_inner z1 z2 z3 ?_ ?_ (by simp)
        · rw [signedArea_rotate (P (2 * r))]
          exact w1.le
        · rwa [signedArea_rotate (P (2 * r + 1))]
    have hS : ∀ y ∈ Y, y ≠ P (2 * r) → y ≠ P (2 * r + 2) →
        0 < signedArea (P (2 * r)) (P (2 * r + 2)) y ∧
        0 < signedArea (P (2 * r)) (x r) y ∧ 0 < signedArea (x r) (P (2 * r + 2)) y := by
      intro y hy hya hyb
      rcases mem_union.1 hy with hy | hy
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
        have hi := mem_range.1 hi
        refine hW (by omega) ?_
        by_contra h
        rcases (by omega : i = r ∨ i = r + 1) with rfl | rfl
        exacts [hya rfl, hyb rfl]
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
        have hi := mem_range.1 hi
        obtain ⟨-, y1, y2, y3, -⟩ := hx i (by omega)
        obtain ⟨a1, a2, a3⟩ := hW (l := 2 * i) (by omega) (by omega)
        obtain ⟨b1, b2, b3⟩ := hW (l := 2 * i + 1) (by omega) (by omega)
        have hlast : 0 ≤ signedArea (P (2 * r)) (P (2 * r + 2)) (P (2 * i + 2)) ∧
            0 ≤ signedArea (P (2 * r)) (x r) (P (2 * i + 2)) ∧
            0 ≤ signedArea (x r) (P (2 * r + 2)) (P (2 * i + 2)) := by
          rcases (by omega : i + 1 = r ∨ 2 * i + 2 < 2 * r) with rfl | h
          · rw [show 2 * i + 2 = 2 * (i + 1) by ring]
            refine ⟨by simp, by simp, ?_⟩
            rw [signedArea_rotate (P (2 * (i + 1)))]
            exact hz.le
          · obtain ⟨c1, c2, c3⟩ := hW (l := 2 * i + 2) (by omega) (Or.inl h)
            exact ⟨c1.le, c2.le, c3.le⟩
        exact ⟨pos_of_inner y1 y2 y3 a1.le b1 hlast.1, pos_of_inner y1 y2 y3 a2.le b2 hlast.2.1,
          pos_of_inner y1 y2 y3 a3.le b3 hlast.2.2⟩
    have haY : P (2 * r) ∈ Y := mem_union_left _ (mem_image.2 ⟨r, mem_range.2 (by omega), rfl⟩)
    have hbY : P (2 * r + 2) ∈ Y :=
      mem_union_left _ (mem_image.2 ⟨r + 1, mem_range.2 (by omega), rfl⟩)
    have hzY : x r ∉ Y := fun h => by
      have h1 : x r ≠ P (2 * r) := by
        intro h1
        simp [h1] at z3
      have h2 : x r ≠ P (2 * r + 2) := by
        intro h2
        simp [h2] at z3
      have h3 := (hS _ h h1 h2).2.1
      simp at h3
    refine ⟨insert_subset hzX g1, by rw [card_insert_of_notMem hzY, g2]; ring, ?_, ?_⟩
    · have g3' : ConvexIndependent ℝ ((↑) : ↥(Y : Set ℝ²) → ℝ²) := g3
      have h1 := convexIndependent_insert_of_edge (z := x r) g3' haY hbY
        (fun y hy h h' => (hS y hy h h').1) (fun y hy h h' => (hS y hy h h').2.1)
        (fun y hy h h' => (hS y hy h h').2.2) hz
      rw [← coe_insert] at h1
      exact h1
    · have hS' (f : ℝ² → ℝ) (hf : ∀ y ∈ Y, y ≠ P (2 * r) → y ≠ P (2 * r + 2) → 0 < f y)
          (ha : 0 ≤ f (P (2 * r))) (hb : 0 ≤ f (P (2 * r + 2))) : ∀ y ∈ Y, 0 ≤ f y := by
        intro y hy
        by_cases h1 : y = P (2 * r)
        · rwa [h1]
        by_cases h2 : y = P (2 * r + 2)
        · rwa [h2]
        · exact (hf y hy h1 h2).le
      rw [innerCount_insert hX g1 haY hbY
        (hS' _ (fun y hy h h' => (hS y hy h h').1) (by simp) (by simp))
        (hS' _ (fun y hy h h' => (hS y hy h h').2.1) (by simp) hz.le)
        (hS' _ (fun y hy h h' => (hS y hy h h').2.2)
          (by rw [signedArea_rotate (P (2 * r))]; exact hz.le) (by simp)) hz, z4, g4, add_zero]

/-- **Ramsey's theorem for the triangles of a convex polygon.** For every `n` and every finite set
of colors every sufficiently large set of points, no three on a line, contains the vertices of a
convex polygon with `n` vertices such that all triangles formed by its vertices have the same color.
-/
theorem exists_homogeneous_polygon [DecidableEq ℝ²] (n : ℕ) (C : Type*) [Fintype C] :
    ∃ N : ℕ, ∀ X : Finset ℝ², N ≤ #X →
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) →
      ∀ χ : Finset ℝ² → C, ∃ p : Fin n → ℝ², IsConvexPolygon p ∧ (∀ i, p i ∈ X) ∧
        ∃ c : C, ∀ i j k, i < j → j < k → χ {p i, p j, p k} = c := by
  obtain ⟨R, hR⟩ := ramsey_fin 3 C n
  refine ⟨(2 * (R + 3) - 5).choose (R + 3 - 2) + 2, fun X hc hX χ => ?_⟩
  obtain ⟨Y, hYX, hYc, hY⟩ := exists_convexIndependent_of_choose_le (k := R + 3) (by omega) hX hc
  obtain ⟨p, hp, hpY⟩ := exists_isConvexPolygon_range_eq hYc (fun x hx y hy z hz =>
    hX x (hYX hx) y (hYX hy) z (hYX hz)) hY
  have hpX (i) : p i ∈ X := hYX (mem_coe.1 (hpY ▸ Set.mem_range_self i))
  obtain ⟨e, c, hc⟩ := hR (R + 3) (by omega) fun s => χ {p (s 0), p (s 1), p (s 2)}
  refine ⟨p ∘ e, hp.comp_strictMono e.strictMono, fun i => hpX _, c, fun i j k hij hjk => ?_⟩
  exact hc (OrderEmbedding.ofStrictMono ![i, j, k] (by
    rw [Fin.strictMono_iff_lt_succ]
    intro l
    fin_cases l
    exacts [hij, hjk]))

/-- **Convex polygons whose number of interior points is divisible by `q`** (A. Bialostocki,
P. Dierker, B. Voxman, *Some notes on the Erdős–Szekeres theorem*, 1991). Let `q ≥ 1` and
`k ≥ q + 2`. Every sufficiently large finite set `X` of points in the plane, no three on a line,
contains `k` convex independent points such that the number of points of `X` in the interior of
their convex hull is divisible by `q`. J. Matoušek, *Lectures on Discrete Geometry*, Exercise 3.2.6.
-/
theorem exists_convexIndependent_dvd_innerPoints {q k : ℕ} (hq : 1 ≤ q) (hk : q + 2 ≤ k) :
    ∃ N : ℕ, ∀ X : Finset ℝ², N ≤ #X →
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) →
      ∃ Y ⊆ X, #Y = k ∧ ConvexIndependent ℝ ((↑) : Y → ℝ²) ∧
        q ∣ {x | x ∈ X ∧ x ∈ interior (convexHull ℝ (Y : Set ℝ²))}.ncard := by
  classical
  have : NeZero q := ⟨by omega⟩
  -- `k = j + r`, where `j - 2` is divisible by `q`
  obtain ⟨j, r, hjk, hrj, hj, i, hi⟩ :
      ∃ j r, k = (j + 2) + r ∧ r < j + 2 ∧ 1 ≤ j ∧ q ∣ j := by
    have h1 := Nat.mod_lt (k - 2) hq
    have h2 : q * 1 ≤ q * ((k - 2) / q) :=
      Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hq).2 (by omega))
    have h3 := Nat.div_add_mod (k - 2) q
    exact ⟨q * ((k - 2) / q), (k - 2) % q, by omega, by omega, by omega, dvd_mul_right _ _⟩
  obtain ⟨N, hN⟩ := exists_homogeneous_polygon (2 * (j + 2) + k) (ZMod q)
  refine ⟨N, fun X hXN hX => ?_⟩
  obtain ⟨p, hp, hpX, c, hc⟩ := hN X hXN hX fun Y => (innerCount X Y : ZMod q)
  suffices H : ∃ Y ⊆ X, #Y = k ∧ ConvexIndependent ℝ ((↑) : Y → ℝ²) ∧
      (innerCount X Y : ZMod q) = 0 by
    obtain ⟨Y, h1, h2, h3, h4⟩ := H
    refine ⟨Y, h1, h2, h3, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff, ← h4, ← card_interior_eq_innerCount hX h1 h3]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext
    simp
  -- the inner points of a polygon with some of the vertices
  have hpoly {n : ℕ} (e : Fin (n + 2) → Fin (2 * (j + 2) + k)) (he : StrictMono e) :
      (innerCount X (univ.image (p ∘ e)) : ZMod q) = n * c := by
    rw [innerCount_eq_sum hX (hp.comp_strictMono he) fun i => hpX _, Nat.cast_sum]
    refine (sum_congr rfl fun i _ => hc _ _ _ (he (Fin.succ_pos _))
      (he (Fin.succ_lt_succ_iff.2 (Fin.castSucc_lt_succ)))).trans ?_
    simp
  rcases eq_or_ne c 0 with rfl | hc0
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
    have he : StrictMono (Fin.castLE (by omega : n + 2 ≤ 2 * (j + 2) + (n + 2))) :=
      Fin.strictMono_castLE _
    have hpe := hp.comp_strictMono he
    exact ⟨_, image_subset_iff.2 fun i _ => hpX _, hpe.card_image (by omega),
      hpe.convexIndependent_image (by omega), (hpoly _ he).trans (mul_zero _)⟩
  · let P : ℕ → ℝ² := fun i => if h : i < 2 * (j + 2) + k then p ⟨i, h⟩ else 0
    have hP {i : ℕ} (h : i < 2 * (j + 2)) : P i = p ⟨i, by omega⟩ := dite_eq_left (by omega)
    let e : Fin (j + 2) → Fin (2 * (j + 2) + k) := fun i => ⟨2 * i, by omega⟩
    have he : StrictMono e := fun i l h => by
      simp only [e, Fin.lt_def] at *
      omega
    have himg : (range (j + 2)).image (fun i => P (2 * i)) = univ.image (p ∘ e) := by
      ext x
      simp only [mem_image, mem_range, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, (hP (by omega)).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i, i.2, hP (by omega)⟩
    have hpe := hp.comp_strictMono he
    obtain ⟨Y, h1, h2, h3, h4⟩ := exists_insert_points (j := j + 2) (P := P) hX
      (fun i l n h1 h2 h3 => by
        rw [hP (by omega), hP (by omega), hP h3]
        exact hp _ _ _ h1 h2)
      (fun i hi => by rw [hP hi]; exact hpX _)
      (fun i hi h => by
        rw [hP (by omega), hP (by omega), hP hi] at h
        have h5 := hc ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ⟨2 * i + 2, by omega⟩
          (by simp [Fin.lt_def]) (by simp [Fin.lt_def])
        rw [h, Nat.cast_zero] at h5
        exact hc0 h5.symm)
      (by rw [himg]; exact hpe.convexIndependent_image (by omega))
      (by rw [himg]; exact hpe.card_image (by omega)) hrj
    refine ⟨Y, h1, h2.trans hjk.symm, h3, ?_⟩
    rw [h4, himg, hpoly e he, hi, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]

end TopComb.ConvexPosition

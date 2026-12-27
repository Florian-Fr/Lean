module

public import TopComb.ConvexPosition.ConvexPolygons

/-!
# Cups and caps relative to a point

Let `X` be a finite set of points in the plane, no three on a line, and let `t` be a vertex of its
convex hull. A cup with respect to `t` is a set `Y` of other points of `X` such that `Y ∪ {t}` is
convex independent, and a cap with respect to `t` is a set `Y` of other points such that no three
points of `Y` are convex independent together with `t`. If the points of `Y` are ordered by their
directions from `t`, then these are the cups and caps in the coordinate system that a projective
map gives which sends `t` to the infinite point of the vertical lines. So the bound for cups and
caps holds for the relative notions as well. Since also the caps with respect to `t` are convex
independent, the Erdős–Szekeres theorem follows with a smaller number of points.

## Main results

* `TopComb.ConvexPosition.exists_cup_or_cap_relative`: among more than `C(a + b, a)` points of
  `X \ {t}` there are `a + 2` points that are a cup with respect to `t`, or `b + 2` points that are
  a cap with respect to `t`.
* `TopComb.ConvexPosition.exists_convexIndependent_of_choose_le`: **the bound of Tóth and Valtr**.
  Among `C(2 k - 5, k - 2) + 2` points, no three on a line, there are `k` convex independent points,
  for `k ≥ 3`.
* `TopComb.ConvexPosition.exists_four_convexIndependent`: among five points, no three on a line,
  there are four convex independent points.

## References

* G. Tóth, P. Valtr, *Note on the Erdős–Szekeres theorem*, Discrete Comput. Geom. 19 (1998),
  457–459.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 3.1 and Exercise 3.1.5.
-/

public section

noncomputable section

open Finset TopComb.Incidences

namespace TopComb.ConvexPosition

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {X : Finset ℝ²} {t : ℝ²} {a b : ℝ}

/-- A point that is the middle one, by its direction from `t`, of three points that make a right
turn belongs to the triangle that is formed by `t` and the other two. -/
private theorem not_convexIndependent_of_neg {x y z : ℝ²} (h1 : 0 < signedArea t x y)
    (h2 : 0 < signedArea t y z) (h3 : 0 < signedArea t x z) (h4 : signedArea x y z < 0)
    {S : Finset ℝ²} (hS : t ∈ S ∧ x ∈ S ∧ y ∈ S ∧ z ∈ S) :
    ¬ ConvexIndependent ℝ ((↑) : S → ℝ²) := fun hc => by
  have hc' : ConvexIndependent ℝ ((↑) : ↥(S : Set ℝ²) → ℝ²) := hc
  refine convexIndependent_set_iff_notMem_convexHull_sdiff.1 hc' y hS.2.2.1 ?_
  refine convexHull_mono ?_ (mem_convexHull_of_signedArea h3 h1.le ?_ ?_)
  · simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨⟨hS.1, fun h => ?_⟩, ⟨hS.2.1, fun h => ?_⟩, ⟨hS.2.2.2, fun h => ?_⟩⟩
    · obtain rfl : t = y := h
      simp at h1
    · obtain rfl : x = y := h
      simp at h1
    · obtain rfl : z = y := h
      simp at h2
  · rw [signedArea_swap_right]
    linarith
  · rw [← signedArea_rotate]
    exact h2.le

/-- **Cups and caps relative to a point** (G. Tóth, P. Valtr, *Note on the Erdős–Szekeres theorem*,
1998). Let no three points of `X` lie on a line, and let all points of `X` other than `t ∈ X` lie
strictly on one side of a line through `t`. If there are more than `C(a + b, a)` of them, then there
are `a + 2` of them that are convex independent together with `t`, or `b + 2` of them that are
convex independent such that no three of them are convex independent together with `t`. -/
theorem exists_cup_or_cap_relative
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (ht : t ∈ X) (h : ∀ x ∈ X, x ≠ t → 0 < a * (x 0 - t 0) + b * (x 1 - t 1)) (k l : ℕ)
    (hc : (k + l).choose k + 1 < #X) [DecidableEq ℝ²] :
    (∃ Y ⊆ X, t ∉ Y ∧ #Y = k + 2 ∧ ConvexIndependent ℝ ((↑) : ↥(insert t Y) → ℝ²)) ∨
      ∃ Y ⊆ X, t ∉ Y ∧ #Y = l + 2 ∧ ConvexIndependent ℝ ((↑) : Y → ℝ²) ∧
        ∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ Y, x ≠ y → x ≠ z → y ≠ z →
          ¬ ConvexIndependent ℝ ((↑) : ↥({x, y, z, t} : Finset ℝ²) → ℝ²) := by
  have hinj := injOn_direction ht hX h
  have hXt : ((X.erase t : Finset ℝ²) : Set ℝ²) = {x | x ∈ X ∧ x ≠ t} := by
    ext x
    simp [and_comm]
  rw [← hXt] at hinj
  -- the points as a function of their direction
  let e : ℝ → ℝ² := Function.invFunOn (direction a b t) (X.erase t : Finset ℝ²)
  have he {x} (hx : x ∈ X.erase t) : e (direction a b t x) = x := hinj.leftInvOn_invFunOn hx
  let g : ℝ → ℝ := fun s => (a * (e s 0 - t 0) + b * (e s 1 - t 1))⁻¹
  have hg {x} (hx : x ∈ X.erase t) :
      g (direction a b t x) = (a * (x 0 - t 0) + b * (x 1 - t 1))⁻¹ := by
    simp only [g, he hx]
  have hpos {x} (hx : x ∈ X.erase t) := h x (mem_of_mem_erase hx) (ne_of_mem_erase hx)
  have hlt {x y} (hx : x ∈ X.erase t) (hy : y ∈ X.erase t) := direction_lt_iff (hpos hx) (hpos hy)
  have hleft {x y z} (hx : x ∈ X.erase t) (hy : y ∈ X.erase t) (hz : z ∈ X.erase t) :=
    isLeftTurn_direction_iff (hpos hx) (hpos hy) (hpos hz) (hg hx) (hg hy) (hg hz)
  have hright {x y z} (hx : x ∈ X.erase t) (hy : y ∈ X.erase t) (hz : z ∈ X.erase t) :=
    isLeftTurn_neg_direction_iff (hpos hx) (hpos hy) (hpos hz) (hg hx) (hg hy) (hg hz)
  have hgen {x y z} (hx : x ∈ X.erase t) (hy : y ∈ X.erase t) (hz : z ∈ X.erase t)
      (hxy : direction a b t x < direction a b t y) (hyz : direction a b t y < direction a b t z) :
      signedArea x y z ≠ 0 := by
    have h1 : x ≠ y := fun h0 => hxy.ne (by rw [h0])
    have h2 : y ≠ z := fun h0 => hyz.ne (by rw [h0])
    have h3 : x ≠ z := fun h0 => (hxy.trans hyz).ne (by rw [h0])
    exact signedArea_ne_zero h1 (hX x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) z
      (mem_of_mem_erase hz) h1 h3 h2)
  -- the points with directions in `S`, in this order
  have key {S : Finset ℝ} (hS : S ⊆ (X.erase t).image (direction a b t)) {n : ℕ} (hn : #S = n) :
      (∀ i, e (S.orderEmbOfFin hn i) ∈ X.erase t) ∧
      (∀ i, direction a b t (e (S.orderEmbOfFin hn i)) = S.orderEmbOfFin hn i) ∧
      #(univ.image fun i => e (S.orderEmbOfFin hn i)) = n := by
    have h1 (i) : ∃ x ∈ X.erase t, direction a b t x = S.orderEmbOfFin hn i :=
      mem_image.1 (hS (S.orderEmbOfFin_mem hn i))
    have h2 (i) : direction a b t (e (S.orderEmbOfFin hn i)) = S.orderEmbOfFin hn i := by
      obtain ⟨x, hx, hxi⟩ := h1 i
      rw [← hxi, he hx]
    refine ⟨fun i => ?_, h2, ?_⟩
    · obtain ⟨x, hx, hxi⟩ := h1 i
      rwa [← hxi, he hx]
    · rw [card_image_of_injective _ fun i j hij => (S.orderEmbOfFin hn).injective (by
        rw [← h2 i, ← h2 j]; exact congrArg _ hij), card_univ, Fintype.card_fin]
  have hcard : (k + l).choose k < #((X.erase t).image (direction a b t)) := by
    rw [card_image_of_injOn hinj, card_erase_of_mem ht]
    omega
  rcases exists_cup_or_cap g k l _ (by
    simp only [mem_image, forall_exists_index, and_imp]
    rintro _ x hx rfl _ y hy rfl _ z hz rfl hxy hyz h0
    rcases (hgen hx hy hz hxy hyz).lt_or_gt with h1 | h1
    · have h2 := (hright hx hy hz).2 h1
      unfold IsLeftTurn at h2
      linarith
    · exact ((hleft hx hy hz).2 h1).ne h0) hcard with ⟨S, hS, hSn, hm⟩ | ⟨S, hS, hSn, hm⟩
  · obtain ⟨h1, h2, h3⟩ := key hS hSn
    refine Or.inl ⟨_, image_subset_iff.2 fun i _ => mem_of_mem_erase (h1 i), fun h0 => ?_, h3, ?_⟩
    · obtain ⟨i, -, hi⟩ := mem_image.1 h0
      exact ne_of_mem_erase (h1 i) hi
    have hp : IsConvexPolygon
        (Fin.cons t (fun i => e (S.orderEmbOfFin hSn i)) : Fin (k + 2 + 1) → ℝ²) := by
      intro i j r hij hjr
      obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hjr)
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
      have hjr := (S.orderEmbOfFin hSn).strictMono (Fin.succ_lt_succ_iff.1 hjr)
      refine Fin.cases (fun _ => ?_) (fun i hij => ?_) i hij
      · simp only [Fin.cons_succ, Fin.cons_zero]
        rwa [← hlt (h1 j) (h1 r), h2, h2]
      have hij := (S.orderEmbOfFin hSn).strictMono (Fin.succ_lt_succ_iff.1 hij)
      simp only [Fin.cons_succ]
      rw [← hleft (h1 i) (h1 j) (h1 r), h2, h2, h2]
      exact hm _ (S.orderEmbOfFin_mem hSn i) _ (S.orderEmbOfFin_mem hSn j) _
        (S.orderEmbOfFin_mem hSn r) hij hjr
    have h4 := hp.convexIndependent_image (by omega)
    have h5 : univ.image (Fin.cons t (fun i => e (S.orderEmbOfFin hSn i)) : Fin (k + 2 + 1) → ℝ²) =
        insert t (univ.image fun i => e (S.orderEmbOfFin hSn i)) := by
      ext x
      simp [Fin.exists_fin_succ, eq_comm]
    rwa [h5] at h4
  · obtain ⟨h1, h2, h3⟩ := key hS hSn
    have hneg {i j r} (hij : i < j) (hjr : j < r) : signedArea (e (S.orderEmbOfFin hSn i))
        (e (S.orderEmbOfFin hSn j)) (e (S.orderEmbOfFin hSn r)) < 0 := by
      rw [← hright (h1 i) (h1 j) (h1 r), h2, h2, h2]
      exact hm _ (S.orderEmbOfFin_mem hSn i) _ (S.orderEmbOfFin_mem hSn j) _
        (S.orderEmbOfFin_mem hSn r) ((S.orderEmbOfFin hSn).strictMono hij)
        ((S.orderEmbOfFin hSn).strictMono hjr)
    refine Or.inr ⟨_, image_subset_iff.2 fun i _ => mem_of_mem_erase (h1 i), fun h0 => ?_, h3,
      ?_, ?_⟩
    · obtain ⟨i, -, hi⟩ := mem_image.1 h0
      exact ne_of_mem_erase (h1 i) hi
    · obtain rfl | hl := Nat.eq_zero_or_pos l
      · exact convexIndependent_of_card_le_two h3.le
      have hp : IsConvexPolygon fun i => e (S.orderEmbOfFin hSn (Fin.rev i)) := by
        intro i j r hij hjr
        have h5 := hneg (Fin.rev_lt_rev.2 hjr) (Fin.rev_lt_rev.2 hij)
        rw [signedArea_reverse] at h5
        exact neg_lt_zero.1 h5
      have h4 := hp.convexIndependent_image (by omega)
      have h5 : (univ.image fun i => e (S.orderEmbOfFin hSn (Fin.rev i))) =
          univ.image fun i => e (S.orderEmbOfFin hSn i) := by
        ext x
        simp only [mem_image, mem_univ, true_and]
        exact (Fin.rev_surjective.exists (p := fun i => e (S.orderEmbOfFin hSn i) = x)).symm
      rwa [h5] at h4
    · simp only [mem_image, mem_univ, true_and, forall_exists_index]
      rintro _ i rfl _ j rfl _ r rfl hxy hxz hyz
      have hij : i ≠ j := fun h0 => hxy (by rw [h0])
      have hir : i ≠ r := fun h0 => hxz (by rw [h0])
      have hjr : j ≠ r := fun h0 => hyz (by rw [h0])
      have key2 {i j r : Fin (l + 2)} (hij : i < j) (hjr : j < r) {T : Finset ℝ²}
          (hT : t ∈ T ∧ e (S.orderEmbOfFin hSn i) ∈ T ∧ e (S.orderEmbOfFin hSn j) ∈ T ∧
            e (S.orderEmbOfFin hSn r) ∈ T) : ¬ ConvexIndependent ℝ ((↑) : T → ℝ²) := by
        have h5 {i j : Fin (l + 2)} (hij : i < j) :
            0 < signedArea t (e (S.orderEmbOfFin hSn i)) (e (S.orderEmbOfFin hSn j)) := by
          rw [← hlt (h1 i) (h1 j), h2, h2]
          exact (S.orderEmbOfFin hSn).strictMono hij
        exact not_convexIndependent_of_neg (h5 hij) (h5 hjr) (h5 (hij.trans hjr)) (hneg hij hjr) hT
      rcases hij.lt_or_gt with h4 | h4 <;> rcases hjr.lt_or_gt with h5 | h5 <;>
        rcases hir.lt_or_gt with h6 | h6
      · exact key2 h4 h5 (by simp)
      · exact absurd (h4.trans h5) h6.not_gt
      · exact key2 h6 h5 (by simp)
      · exact key2 h6 h4 (by simp)
      · exact key2 h4 h6 (by simp)
      · exact key2 h5 h6 (by simp)
      · exact absurd (h5.trans h4) h6.not_gt
      · exact key2 h5 h4 (by simp)

/-- **The bound of Tóth and Valtr** (*Note on the Erdős–Szekeres theorem*, 1998). For `k ≥ 3`, among
`C(2 k - 5, k - 2) + 2` points in the plane, no three on a line, there are `k` convex independent
points. -/
theorem exists_convexIndependent_of_choose_le {k : ℕ} (hk : 3 ≤ k)
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (hc : (2 * k - 5).choose (k - 2) + 2 ≤ #X) :
    ∃ Y ⊆ X, #Y = k ∧ ConvexIndependent ℝ ((↑) : Y → ℝ²) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨t, ht, a, b, h⟩ := exists_forall_pos (card_pos.1 (by omega : 0 < #X))
  have h1 : (2 * (k + 3) - 5).choose (k + 3 - 2) = (k + (k + 1)).choose k := by
    rw [show 2 * (k + 3) - 5 = k + (k + 1) by omega, show k + 3 - 2 = k + 1 by omega,
      Nat.choose_symm_add]
  rcases exists_cup_or_cap_relative hX ht h k (k + 1) (by omega) with
    ⟨Y, hY, htY, hYk, hc⟩ | ⟨Y, hY, -, hYk, hc, -⟩
  · exact ⟨insert t Y, insert_subset ht hY, by rw [card_insert_of_notMem htY, hYk], hc⟩
  · exact ⟨Y, hY, by omega, hc⟩

/-- **Five points** (E. Klein). Among five points in the plane, no three on a line, there are four
convex independent points. -/
theorem exists_four_convexIndependent
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (hc : 5 ≤ #X) : ∃ Y ⊆ X, #Y = 4 ∧ ConvexIndependent ℝ ((↑) : Y → ℝ²) :=
  exists_convexIndependent_of_choose_le (by norm_num) hX hc

end TopComb.ConvexPosition

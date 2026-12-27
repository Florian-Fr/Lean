module

public import TopComb.ConvexPosition.SignedAreas
import TopComb.KSets.Planar

/-!
# Convex polygons in the plane

A sequence of points in the plane is the sequence of the vertices of a convex polygon, in
counterclockwise order, if every three of them are in counterclockwise order
(`TopComb.ConvexPosition.IsConvexPolygon`).

## Main results

* `TopComb.ConvexPosition.IsConvexPolygon.convexIndependent`: these points are convex independent.
* `TopComb.ConvexPosition.exists_isConvexPolygon_range_eq`: every convex independent finite set
  without three points on a line consists of the vertices of a convex polygon.
* `TopComb.ConvexPosition.exists_isConvexPolygon_cons`: the points are ordered by their directions
  from a vertex of the convex hull. The directions are compared by the function `direction`.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Incidences

namespace TopComb.ConvexPosition

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The points `p 0, p 1, …` are the vertices of a convex polygon in counterclockwise order: every
three of them are in counterclockwise order. For at most two points there is no condition. -/
def IsConvexPolygon {n : ℕ} (p : Fin n → ℝ²) : Prop :=
  ∀ i j k, i < j → j < k → 0 < signedArea (p i) (p j) (p k)

namespace IsConvexPolygon

variable {n : ℕ} {p : Fin n → ℝ²}

/-- Three vertices in cyclic order are in counterclockwise order. -/
theorem pos (hp : IsConvexPolygon p) {i j k : Fin n}
    (h : i < j ∧ j < k ∨ j < k ∧ k < i ∨ k < i ∧ i < j) :
    0 < signedArea (p i) (p j) (p k) := by
  rcases h with h | h | h
  · exact hp i j k h.1 h.2
  · rw [← signedArea_rotate]
    exact hp j k i h.1 h.2
  · rw [signedArea_rotate (p k)]
    exact hp k i j h.1 h.2

theorem comp_strictMono (hp : IsConvexPolygon p) {m : ℕ} {e : Fin m → Fin n} (he : StrictMono e) :
    IsConvexPolygon (p ∘ e) :=
  fun _ _ _ hij hjk => hp _ _ _ (he hij) (he hjk)

/-- **The vertices of a convex polygon are convex independent.** -/
theorem convexIndependent (hp : IsConvexPolygon p) (hn : 3 ≤ n) : ConvexIndependent ℝ p := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i s hi
  -- the neighbours of the vertex
  obtain ⟨a, b, hab, ha, hb, ha', hb'⟩ : ∃ a b : Fin n, b ≠ a ∧ a ≠ i ∧ b ≠ i ∧
      (∀ j, j ≠ i → j ≠ a → (a < i ∧ i < j ∨ i < j ∧ j < a ∨ j < a ∧ a < i)) ∧
      ∀ j, j ≠ i → j ≠ b → (i < b ∧ b < j ∨ b < j ∧ j < i ∨ j < i ∧ i < b) := by
    have hi := i.isLt
    simp only [ne_eq, Fin.ext_iff, Fin.lt_def]
    by_cases h0 : i.val = 0
    · exact ⟨⟨n - 1, by omega⟩, ⟨1, by omega⟩, by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, fun j _ _ => by dsimp only at *; omega,
        fun j _ _ => by dsimp only at *; omega⟩
    by_cases h1 : i.val + 1 < n
    · exact ⟨⟨i.val - 1, by omega⟩, ⟨i.val + 1, h1⟩, by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, fun j _ _ => by dsimp only at *; omega,
        fun j _ _ => by dsimp only at *; omega⟩
    · exact ⟨⟨i.val - 1, by omega⟩, ⟨0, by omega⟩, by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, fun j _ _ => by dsimp only at *; omega,
        fun j _ _ => by dsimp only at *; omega⟩
  have hC : Convex ℝ {z | 0 < signedArea (p a) (p i) z + signedArea (p i) (p b) z} := by
    have h := (convex_Ioi (0 : ℝ)).affine_preimage
      (KSets.orientationForm ![p a, p i] + KSets.orientationForm ![p i, p b])
    simpa only [Set.preimage, FunLike.coe_add, Pi.add_apply, KSets.orientationForm_plane,
      Set.mem_Ioi] using h
  have h1 : p '' (s \ {i}) ⊆ {z | 0 < signedArea (p a) (p i) z + signedArea (p i) (p b) z} := by
    rintro _ ⟨j, ⟨-, hj⟩, rfl⟩
    have hj : j ≠ i := hj
    rcases eq_or_ne j a with rfl | hja
    · simpa using hp.pos (hb' j hj hab.symm)
    rcases eq_or_ne j b with rfl | hjb
    · simpa using hp.pos (ha' j hj hja)
    · exact add_pos (hp.pos (ha' j hj hja)) (hp.pos (hb' j hj hjb))
  simpa using convexHull_min h1 hC hi

theorem injective (hp : IsConvexPolygon p) (hn : 3 ≤ n) : Function.Injective p :=
  (hp.convexIndependent hn).injective

/-- The set of the vertices of a convex polygon. -/
theorem convexIndependent_image (hp : IsConvexPolygon p) (hn : 3 ≤ n) [DecidableEq ℝ²] :
    ConvexIndependent ℝ ((↑) : ↥(univ.image p) → ℝ²) := by
  have h : ConvexIndependent ℝ ((↑) : ((univ.image p : Finset ℝ²) : Set ℝ²) → ℝ²) := by
    rw [coe_image, coe_univ, Set.image_univ]
    exact (hp.convexIndependent hn).range
  exact h

theorem card_image (hp : IsConvexPolygon p) (hn : 3 ≤ n) [DecidableEq ℝ²] :
    #(univ.image p) = n := by
  rw [card_image_of_injective _ (hp.injective hn), card_univ, Fintype.card_fin]

end IsConvexPolygon

/-- At most two points are convex independent. -/
theorem convexIndependent_of_card_le_two {Y : Finset ℝ²} (hY : #Y ≤ 2) :
    ConvexIndependent ℝ ((↑) : Y → ℝ²) := by
  have h : ConvexIndependent ℝ ((↑) : ↥(Y : Set ℝ²) → ℝ²) := by
    refine convexIndependent_set_iff_notMem_convexHull_sdiff.2 fun x hx hx' => ?_
    obtain ⟨y, hy⟩ := convexHull_nonempty_iff.1 ⟨x, hx'⟩
    have h1 : (Y : Set ℝ²) \ {x} ⊆ {y} := fun z hz => by
      by_contra hzy
      have h2 : #({x, y, z} : Finset ℝ²) = 3 :=
        card_eq_three.2 ⟨x, y, z, Ne.symm hy.2, Ne.symm hz.2, Ne.symm hzy, rfl⟩
      have h3 := card_le_card (show ({x, y, z} : Finset ℝ²) ⊆ Y by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨hx, hy.1, hz.1⟩)
      omega
    have h2 := convexHull_mono h1 hx'
    rw [convexHull_singleton] at h2
    exact hy.2 h2.symm
  exact h

/-! ### Directions from a vertex of the convex hull -/

section Direction

variable {a b : ℝ} {t x y z : ℝ²}

/-- The slope of the direction from `t` to `x` in the coordinate system whose first axis has the
direction `(a, b)`. -/
def direction (a b : ℝ) (t x : ℝ²) : ℝ :=
  (a * (x 1 - t 1) - b * (x 0 - t 0)) / (a * (x 0 - t 0) + b * (x 1 - t 1))

/-- On one side of a line through `t` the directions are ordered counterclockwise. -/
theorem direction_lt_iff (hx : 0 < a * (x 0 - t 0) + b * (x 1 - t 1))
    (hy : 0 < a * (y 0 - t 0) + b * (y 1 - t 1)) :
    direction a b t x < direction a b t y ↔ 0 < signedArea t x y := by
  have hab : 0 < a ^ 2 + b ^ 2 := by
    by_contra! h
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [ha, hb] at hx
  have key : (a * (y 1 - t 1) - b * (y 0 - t 0)) * (a * (x 0 - t 0) + b * (x 1 - t 1)) -
      (a * (x 1 - t 1) - b * (x 0 - t 0)) * (a * (y 0 - t 0) + b * (y 1 - t 1)) =
      (a ^ 2 + b ^ 2) * signedArea t x y := by
    unfold signedArea
    ring
  rw [direction, direction, div_lt_div_iff₀ hx hy, ← sub_pos, key, mul_pos_iff_of_pos_left hab]

/-- The turn of three points in the coordinates `direction a b t x` and the inverse of the distance
from a line through `t`. -/
private theorem turn_mul_eq {h : ℝ → ℝ} (hx : 0 < a * (x 0 - t 0) + b * (x 1 - t 1))
    (hy : 0 < a * (y 0 - t 0) + b * (y 1 - t 1)) (hz : 0 < a * (z 0 - t 0) + b * (z 1 - t 1))
    (hx' : h (direction a b t x) = (a * (x 0 - t 0) + b * (x 1 - t 1))⁻¹)
    (hy' : h (direction a b t y) = (a * (y 0 - t 0) + b * (y 1 - t 1))⁻¹)
    (hz' : h (direction a b t z) = (a * (z 0 - t 0) + b * (z 1 - t 1))⁻¹) :
    ∃ c > 0, ((h (direction a b t z) - h (direction a b t y)) *
      (direction a b t y - direction a b t x) - (h (direction a b t y) - h (direction a b t x)) *
      (direction a b t z - direction a b t y)) = c * signedArea x y z := by
  have hab : 0 < a ^ 2 + b ^ 2 := by
    by_contra! h
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [ha, hb] at hx
  refine ⟨_, div_pos hab (mul_pos (mul_pos hx hy) hz), ?_⟩
  rw [hx', hy', hz', direction, direction, direction]
  have hx0 := hx.ne'
  have hy0 := hy.ne'
  have hz0 := hz.ne'
  obtain ⟨X, hX⟩ : ∃ X, X = a * (x 0 - t 0) + b * (x 1 - t 1) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = a * (y 0 - t 0) + b * (y 1 - t 1) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = a * (z 0 - t 0) + b * (z 1 - t 1) := ⟨_, rfl⟩
  rw [← hX] at hx0 ⊢
  rw [← hY] at hy0 ⊢
  rw [← hZ] at hz0 ⊢
  field_simp
  rw [hX, hY, hZ]
  unfold signedArea
  ring

section Turn

variable {h : ℝ → ℝ} (hx : 0 < a * (x 0 - t 0) + b * (x 1 - t 1))
  (hy : 0 < a * (y 0 - t 0) + b * (y 1 - t 1)) (hz : 0 < a * (z 0 - t 0) + b * (z 1 - t 1))
  (hx' : h (direction a b t x) = (a * (x 0 - t 0) + b * (x 1 - t 1))⁻¹)
  (hy' : h (direction a b t y) = (a * (y 0 - t 0) + b * (y 1 - t 1))⁻¹)
  (hz' : h (direction a b t z) = (a * (z 0 - t 0) + b * (z 1 - t 1))⁻¹)

include hx hy hz hx' hy' hz'

/-- The points whose coordinates are the direction from `t` and the inverse of the distance from a
line through `t` make a left turn if and only if the points make a left turn. -/
theorem isLeftTurn_direction_iff :
    IsLeftTurn h (direction a b t x) (direction a b t y) (direction a b t z) ↔
      0 < signedArea x y z := by
  obtain ⟨c, hc, h1⟩ := turn_mul_eq hx hy hz hx' hy' hz'
  rw [IsLeftTurn, ← sub_pos, h1, mul_pos_iff_of_pos_left hc]

/-- The points whose coordinates are the direction from `t` and the inverse of the distance from a
line through `t` make a right turn if and only if the points make a right turn. -/
theorem isLeftTurn_neg_direction_iff :
    IsLeftTurn (fun s => -h s) (direction a b t x) (direction a b t y) (direction a b t z) ↔
      signedArea x y z < 0 := by
  obtain ⟨c, hc, h1⟩ := turn_mul_eq hx hy hz hx' hy' hz'
  have h2 : c * signedArea x y z < 0 ↔ signedArea x y z < 0 :=
    ⟨fun h2 => by_contra fun h3 => h2.not_ge (mul_nonneg hc.le (not_lt.1 h3)),
      mul_neg_of_pos_of_neg hc⟩
  rw [← h2, ← h1, IsLeftTurn]
  constructor <;> intro h3 <;> linarith

end Turn

/-- Every nonempty finite set in the plane has a point `t` such that all other points lie strictly
on one side of a line through `t`. -/
theorem exists_forall_pos {X : Finset ℝ²} (hX : X.Nonempty) : ∃ t ∈ X, ∃ a b : ℝ, ∀ x ∈ X, x ≠ t →
    0 < a * (x 0 - t 0) + b * (x 1 - t 1) := by
  obtain ⟨c, hc⟩ := exists_injOn_add_mul X
  obtain ⟨t, ht, h⟩ := X.exists_min_image (fun x => x 0 + c * x 1) hX
  refine ⟨t, ht, 1, c, fun x hx hxt => ?_⟩
  have := lt_of_le_of_ne (h x hx) fun h => hxt (hc hx ht h.symm)
  dsimp only at this
  linarith

/-- The directions from `t` to the points of a set without three points on a line. -/
theorem injOn_direction {X : Finset ℝ²} (ht : t ∈ X)
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (h : ∀ x ∈ X, x ≠ t → 0 < a * (x 0 - t 0) + b * (x 1 - t 1)) :
    Set.InjOn (direction a b t) {x | x ∈ X ∧ x ≠ t} := by
  rintro x ⟨hx, hxt⟩ y ⟨hy, hyt⟩ hxy
  by_contra hne
  have h0 := signedArea_ne_zero hxt.symm (hX t ht x hx y hy hxt.symm hyt.symm hne)
  rcases h0.lt_or_gt with h1 | h1
  · have h2 := (direction_lt_iff (h y hy hyt) (h x hx hxt)).2 (by
      rw [signedArea_swap_right]
      linarith)
    exact h2.ne' hxy
  · exact ((direction_lt_iff (h x hx hxt) (h y hy hyt)).2 h1).ne hxy

end Direction

/-- **The vertices of a polygon in the order of their directions from one of them.** Let `Y` be a
convex independent set of `n + 1` points, no three on a line, and let all points other than `t ∈ Y`
lie strictly on one side of a line through `t`. Then `Y` is the set of the vertices of a convex
polygon that begins with `t`. -/
theorem exists_isConvexPolygon_cons {Y : Finset ℝ²} {n : ℕ} (hn : #Y = n + 1)
    (hY : ∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ Y, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (hc : ConvexIndependent ℝ ((↑) : Y → ℝ²)) {t : ℝ²} (ht : t ∈ Y) {a b : ℝ}
    (h : ∀ x ∈ Y, x ≠ t → 0 < a * (x 0 - t 0) + b * (x 1 - t 1)) :
    ∃ q : Fin n → ℝ², IsConvexPolygon (Fin.cons t q : Fin (n + 1) → ℝ²) ∧
      Set.range (Fin.cons t q : Fin (n + 1) → ℝ²) = Y := by
  classical
  have hinj := injOn_direction ht hY h
  have hYt : ((Y.erase t : Finset ℝ²) : Set ℝ²) = {x | x ∈ Y ∧ x ≠ t} := by
    ext x
    simp [and_comm]
  set S := (Y.erase t).image (direction a b t) with hS
  have hSn : #S = n := by
    rw [hS, card_image_of_injOn (hYt ▸ hinj), card_erase_of_mem ht, hn, Nat.add_sub_cancel]
  have hmem (i : Fin n) : ∃ x ∈ Y.erase t, direction a b t x = S.orderEmbOfFin hSn i :=
    mem_image.1 (S.orderEmbOfFin_mem hSn i)
  choose q hq hqi using hmem
  have hqY (i) : q i ∈ Y := mem_of_mem_erase (hq i)
  have hqt (i) : q i ≠ t := ne_of_mem_erase (hq i)
  have hlt {i j : Fin n} (hij : i < j) : 0 < signedArea t (q i) (q j) := by
    rw [← direction_lt_iff (h _ (hqY i) (hqt i)) (h _ (hqY j) (hqt j)), hqi, hqi]
    exact (S.orderEmbOfFin hSn).strictMono hij
  have hne {i j : Fin n} (hij : i < j) : q i ≠ q j := fun h0 => by
    have := hlt hij
    simp [h0] at this
  refine ⟨q, fun i j k hij hjk => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hjk)
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
    have hjk := Fin.succ_lt_succ_iff.1 hjk
    refine Fin.cases (fun _ => ?_) (fun i hij => ?_) i hij
    · simpa using hlt hjk
    have hij := Fin.succ_lt_succ_iff.1 hij
    simp only [Fin.cons_succ]
    have h0 := signedArea_ne_zero (hne hij) (hY _ (hqY i) _ (hqY j) _ (hqY k) (hne hij)
      (hne (hij.trans hjk)) (hne hjk))
    refine h0.lt_or_gt.resolve_left fun h1 => ?_
    have hc' : ConvexIndependent ℝ ((↑) : ↥(Y : Set ℝ²) → ℝ²) := hc
    refine convexIndependent_set_iff_notMem_convexHull_sdiff.1 hc' (q j) (hqY j) ?_
    refine convexHull_mono ?_
      (mem_convexHull_of_signedArea (hlt (hij.trans hjk)) (hlt hij).le ?_ ?_)
    · simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨⟨ht, (hqt j).symm⟩, ⟨hqY i, hne hij⟩, ⟨hqY k, (hne hjk).symm⟩⟩
    · rw [signedArea_swap_right]
      linarith
    · rw [← signedArea_rotate]
      exact (hlt hjk).le
  · ext x
    rw [Fin.range_cons]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      exacts [ht, hqY i]
    · intro hx
      rcases eq_or_ne x t with rfl | hxt
      · exact Set.mem_insert _ _
      · right
        have h1 : direction a b t x ∈ S := mem_image_of_mem _ (mem_erase.2 ⟨hxt, hx⟩)
        obtain ⟨i, hi⟩ := (S.range_orderEmbOfFin hSn).symm ▸ mem_coe.2 h1
        exact ⟨i, hinj ⟨hqY i, hqt i⟩ ⟨hx, hxt⟩ ((hqi i).trans hi)⟩

/-- **Convex independent sets are the vertex sets of convex polygons**, if no three of the points
lie on a line. -/
theorem exists_isConvexPolygon_range_eq {Y : Finset ℝ²} {n : ℕ} (hn : #Y = n)
    (hY : ∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ Y, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (hc : ConvexIndependent ℝ ((↑) : Y → ℝ²)) :
    ∃ p : Fin n → ℝ², IsConvexPolygon p ∧ Set.range p = Y := by
  obtain _ | n := n
  · exact ⟨Fin.elim0, fun i => i.elim0, by simp [card_eq_zero.1 hn]⟩
  · obtain ⟨t, ht, a, b, h⟩ := exists_forall_pos (card_pos.1 (by omega : 0 < #Y))
    obtain ⟨q, h1, h2⟩ := exists_isConvexPolygon_cons hn hY hc ht h
    exact ⟨_, h1, h2⟩

end TopComb.ConvexPosition

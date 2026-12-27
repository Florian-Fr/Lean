module

public import TopComb.KSets.HalvingGraph
import TopComb.ConvexPosition.SignedAreas
import TopComb.KSets.Planar
import TopComb.OrderTypes.DeterminantForms

/-!
# Mutations of planar point configurations

Let two families `p` and `q` of points in general position have the same order type, except that the
orientation of the points with the indices of one set `T` differs. If the points of `p` move
continuously to the points of `q`, then this happens when the points of `T` become collinear at one
moment. In the plane one of the three points then passes over the segment between the other two
ones. This can be seen from the orientations before the change: for all other points `w` the lines
through two points of `T` have `w` on corresponding sides.

A halving edge can appear or disappear only between two points of `T`. If `z` passes over the
segment between `x` and `y`, then either `{x, y}` is replaced by `{x, z}` and `{y, z}`, or
conversely, or there is no halving edge between the three points before and after the change.

## Main definitions

* `TopComb.KSets.IsMutation p q T`: exactly the orientation of the points of `T` changes.
* `TopComb.KSets.PassesSegment p q x y z`: this holds for `T = {x, y, z}`, and `z` passes over the
  segment between `x` and `y`.

## Main results

* `TopComb.KSets.IsMutation.exists_passesSegment`: **in every mutation in the plane one point passes
  over the segment between the other two points**.
* `TopComb.KSets.IsMutation.passesSegment_of_mem_openSegment`: this is the point that lies on the
  segment between the other two points at the moment of collinearity.
* `TopComb.KSets.PassesSegment.halvingGraph_adj_iff`: the other halving edges do not change.
* `TopComb.KSets.PassesSegment.halvingGraph_adj`: **the three cases for the halving edges between
  the three points**.
* `TopComb.KSets.PassesSegment.ncard_neighborSet_eq_add_two`,
  `TopComb.KSets.PassesSegment.ncard_neighborSet_eq`: **the change of the degrees**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.4.
-/

public section

open Finset EuclideanSpace TopComb.Incidences TopComb.OrderTypes SignType

namespace TopComb.KSets

variable {ι : Type*} {d : ℕ}

/-- **A mutation** at the set `T` of `d + 1` indices: the orientations of the points with the
indices `t 0, …, t d` in the families `p` and `q` differ if and only if these are the indices of
`T`. -/
@[expose] def IsMutation (p q : ι → EuclideanSpace ℝ (Fin d)) (T : Finset ι) : Prop :=
  #T = d + 1 ∧ ∀ t : Fin (d + 1) → ι, orderType p t ≠ orderType q t ↔ Set.range t = T

theorem IsMutation.symm {p q : ι → EuclideanSpace ℝ (Fin d)} {T : Finset ι}
    (h : IsMutation p q T) : IsMutation q p T :=
  ⟨h.1, fun t => ne_comm.trans (h.2 t)⟩

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {p q : ι → ℝ²} {x y z w i j k : ι}

/-- The order type in the plane consists of the signs of the areas of the triangles. -/
theorem orderType_plane (p : ι → ℝ²) (i j k : ι) :
    orderType p ![i, j, k] = sign (signedArea (p i) (p j) (p k)) := by
  rw [orderType_apply, orientation, ← orientationDet_plane]
  congr 2

/-- **A point passes over a segment.** Between the families `p` and `q` only the orientation of the
points `x`, `y`, `z` changes, and every other point `w` lies on corresponding sides of the directed
lines from `x` to `y`, from `x` to `z` and from `z` to `y`. So `z` passes over the segment between
`x` and `y`. -/
structure PassesSegment (p q : ι → ℝ²) (x y z : ι) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  /-- The orientation of the three points changes. -/
  flip : signedArea (p x) (p y) (p z) * signedArea (q x) (q y) (q z) < 0
  /-- The orientation of three points with another point `w` does not change. -/
  agree : ∀ i j w, w ≠ x → w ≠ y → w ≠ z →
    sign (signedArea (p i) (p j) (p w)) = sign (signedArea (q i) (q j) (q w))
  /-- The sides of the lines from `y` to `z` and from `z` to `x`. -/
  pos : ∀ w, w ≠ x → w ≠ y → w ≠ z →
    0 < signedArea (p y) (p z) (p w) * signedArea (p z) (p x) (p w)
  /-- The sides of the lines from `x` to `y` and from `y` to `z`. -/
  neg : ∀ w, w ≠ x → w ≠ y → w ≠ z →
    signedArea (p x) (p y) (p w) * signedArea (p y) (p z) (p w) < 0

/-! ### Signs -/

private theorem mul_nonneg_of_sign_eq {a b : ℝ} (h : sign a = sign b) : 0 ≤ a * b := by
  rcases lt_trichotomy a 0 with h1 | rfl | h1
  · rw [sign_neg h1] at h
    exact (mul_pos_of_neg_of_neg h1 (sign_eq_neg_one_iff.1 h.symm)).le
  · simp
  · rw [sign_pos h1] at h
    exact (mul_pos h1 (sign_eq_one_iff.1 h.symm)).le

/-- The sign of a product depends only on the signs of the factors. -/
theorem mul_neg_congr_of_sign {a a' b b' : ℝ} (ha : sign a = sign a') (hb : sign b = sign b') :
    a * b < 0 ↔ a' * b' < 0 := by
  rw [← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff, sign_mul, sign_mul, ha, hb]

/-- The sign of a product depends only on the signs of the factors. -/
theorem mul_pos_congr_of_sign {a a' b b' : ℝ} (ha : sign a = sign a') (hb : sign b = sign b') :
    0 < a * b ↔ 0 < a' * b' := by
  rw [← sign_eq_one_iff, ← sign_eq_one_iff, sign_mul, sign_mul, ha, hb]

private theorem sub_mul_sub_pos {u v u' v' : ℝ} (hu : sign u = sign u') (hv : sign v = sign v')
    (h : u * v < 0) : 0 < (u - v) * (u' - v') := by
  have h' := (mul_neg_congr_of_sign hu hv).1 h
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [sign_pos h1] at hu
    have h3 := sign_eq_one_iff.1 hu.symm
    have h4 : v' < 0 := by by_contra! h4; nlinarith [mul_nonneg h3.le h4]
    exact mul_pos (by linarith) (by linarith)
  · rw [sign_neg h1] at hu
    have h3 := sign_eq_neg_one_iff.1 hu.symm
    have h4 : 0 < v' := by by_contra! h4; nlinarith [mul_nonneg_of_nonpos_of_nonpos h3.le h4]
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-! ### The point that passes over a segment -/

/-- The part of the definition of `PassesSegment` that is invariant under permutations. -/
private structure Changes (p q : ι → ℝ²) (x y z : ι) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  flip : signedArea (p x) (p y) (p z) * signedArea (q x) (q y) (q z) < 0
  agree : ∀ i j w, w ≠ x → w ≠ y → w ≠ z →
    sign (signedArea (p i) (p j) (p w)) = sign (signedArea (q i) (q j) (q w))

private theorem Changes.rotate (h : Changes p q x y z) : Changes p q y z x where
  xy := h.yz
  xz := h.xy.symm
  yz := h.xz.symm
  flip := by
    rw [ConvexPosition.signedArea_rotate, ConvexPosition.signedArea_rotate (q x)]
    exact h.flip
  agree i j w h1 h2 h3 := h.agree i j w h3 h1 h2

/-- The sides of the lines from `y` to `z` and from `z` to `x` coincide for all points `w`, or for
none. -/
private theorem Changes.pos_of_pos (h : Changes p q x y z) (hp : InGeneralPosition p) {v w : ι}
    (hv : v ≠ x ∧ v ≠ y ∧ v ≠ z) (hw : w ≠ x ∧ w ≠ y ∧ w ≠ z)
    (h1 : 0 < signedArea (p y) (p z) (p v) * signedArea (p z) (p x) (p v)) :
    0 < signedArea (p y) (p z) (p w) * signedArea (p z) (p x) (p w) := by
  by_contra! h2
  have h2 : signedArea (p y) (p z) (p w) * signedArea (p z) (p x) (p w) < 0 :=
    h2.lt_of_ne (mul_ne_zero (signedArea_ne_zero hp h.yz hw.2.1.symm hw.2.2.symm)
      (signedArea_ne_zero hp h.xz.symm hw.2.2.symm hw.1.symm))
  have e1 := h.agree y z v hv.1 hv.2.1 hv.2.2
  have e2 := h.agree z x v hv.1 hv.2.1 hv.2.2
  have e3 := h.agree y z w hw.1 hw.2.1 hw.2.2
  have e4 := h.agree z x w hw.1 hw.2.1 hw.2.2
  have e5 := mul_nonneg_of_sign_eq (h.agree z v w hw.1 hw.2.1 hw.2.2)
  -- the relation between the areas of the triangles with the vertex `z`
  have key : ∀ r : ι → ℝ², signedArea (r z) (r x) (r w) * signedArea (r y) (r z) (r v) -
      signedArea (r z) (r x) (r v) * signedArea (r y) (r z) (r w) =
        signedArea (r x) (r y) (r z) * signedArea (r z) (r v) (r w) := fun r => by
    simp only [signedArea]
    ring
  have h3 := sub_mul_sub_pos
    (u := signedArea (p z) (p x) (p w) * signedArea (p y) (p z) (p v))
    (v := signedArea (p z) (p x) (p v) * signedArea (p y) (p z) (p w))
    (u' := signedArea (q z) (q x) (q w) * signedArea (q y) (q z) (q v))
    (v' := signedArea (q z) (q x) (q v) * signedArea (q y) (q z) (q w))
    (by rw [sign_mul, sign_mul, e4, e1]) (by rw [sign_mul, sign_mul, e2, e3])
    (by nlinarith [mul_neg_of_pos_of_neg h1 h2])
  rw [key, key] at h3
  nlinarith [mul_nonneg_of_nonpos_of_nonpos h.flip.le (neg_nonpos.2 e5)]

/-- Not all three sides coincide. -/
private theorem Changes.neg_of_pos (h : Changes p q x y z) (hp : InGeneralPosition p)
    (hw : w ≠ x ∧ w ≠ y ∧ w ≠ z)
    (h1 : 0 < signedArea (p y) (p z) (p w) * signedArea (p z) (p x) (p w)) :
    signedArea (p x) (p y) (p w) * signedArea (p y) (p z) (p w) < 0 := by
  by_contra! h2
  have h2 : 0 < signedArea (p x) (p y) (p w) * signedArea (p y) (p z) (p w) :=
    h2.lt_of_ne (mul_ne_zero (signedArea_ne_zero hp h.xy hw.1.symm hw.2.1.symm)
      (signedArea_ne_zero hp h.yz hw.2.1.symm hw.2.2.symm)).symm
  have e1 := h.agree x y w hw.1 hw.2.1 hw.2.2
  have e2 := h.agree y z w hw.1 hw.2.1 hw.2.2
  have e3 := h.agree z x w hw.1 hw.2.1 hw.2.2
  have h1' := (mul_pos_congr_of_sign e2 e3).1 h1
  have h2' := (mul_pos_congr_of_sign e1 e2).1 h2
  have e4 := mul_nonneg_of_sign_eq e2
  have key : ∀ r : ι → ℝ², signedArea (r x) (r y) (r z) = signedArea (r x) (r y) (r w) +
      signedArea (r y) (r z) (r w) + signedArea (r z) (r x) (r w) := fun r => by
    simp only [signedArea]
    ring
  have h3 := h.flip
  rw [key p, key q] at h3
  rcases mul_pos_iff.1 h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases mul_pos_iff.1 h1' with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · have := pos_of_mul_pos_left h2 a1.le
    have := pos_of_mul_pos_left h2' b1.le
    exact absurd h3 (by positivity : (0 : ℝ) < _).not_gt
  · nlinarith [mul_neg_of_pos_of_neg a1 b1]
  · nlinarith [mul_neg_of_neg_of_pos a1 b1]
  · have h4 : signedArea (p x) (p y) (p w) < 0 := by by_contra! h4; nlinarith
    have h5 : signedArea (q x) (q y) (q w) < 0 := by by_contra! h5; nlinarith
    exact absurd h3 (mul_pos_of_neg_of_neg (by linarith) (by linarith)).not_gt

private theorem Changes.passesSegment (h : Changes p q x y z) (hp : InGeneralPosition p) {v : ι}
    (hv : v ≠ x ∧ v ≠ y ∧ v ≠ z)
    (h1 : 0 < signedArea (p y) (p z) (p v) * signedArea (p z) (p x) (p v)) :
    PassesSegment p q x y z where
  xy := h.xy
  xz := h.xz
  yz := h.yz
  flip := h.flip
  agree := h.agree
  pos _ h2 h3 h4 := h.pos_of_pos hp hv ⟨h2, h3, h4⟩ h1
  neg _ h2 h3 h4 := h.neg_of_pos hp ⟨h2, h3, h4⟩ (h.pos_of_pos hp hv ⟨h2, h3, h4⟩ h1)

private theorem IsMutation.changes [DecidableEq ι] (h : IsMutation p q {x, y, z})
    (hp : InGeneralPosition p) (hq : InGeneralPosition q) : Changes p q x y z := by
  have hxy : x ≠ y := by
    rintro rfl
    have h1 := h.1
    rw [insert_eq_of_mem (mem_insert_self _ _)] at h1
    exact absurd (h1 ▸ card_le_two) (by decide)
  have hxz : x ≠ z := by
    rintro rfl
    have h1 := h.1
    rw [insert_eq_of_mem (mem_insert_of_mem (mem_singleton_self _))] at h1
    exact absurd (h1 ▸ card_le_two) (by decide)
  have hyz : y ≠ z := by
    rintro rfl
    have h1 := h.1
    rw [pair_eq_singleton] at h1
    exact absurd (h1 ▸ card_le_two) (by decide)
  have hr : ∀ i j k : ι, Set.range ![i, j, k] = {i, j, k} := fun i j k => by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
      Set.union_empty]
    rfl
  refine ⟨hxy, hxz, hyz, ?_, fun i j w h1 h2 h3 => ?_⟩
  · have h1 := (h.2 ![x, y, z]).2 (by rw [hr]; simp)
    rw [orderType_plane, orderType_plane] at h1
    have h2 := signedArea_ne_zero hp hxy hxz hyz
    have h3 := signedArea_ne_zero hq hxy hxz hyz
    rcases h2.lt_or_gt with h2 | h2 <;> rcases h3.lt_or_gt with h3 | h3
    · exact absurd (by rw [sign_neg h2, sign_neg h3]) h1
    · exact mul_neg_of_neg_of_pos h2 h3
    · exact mul_neg_of_pos_of_neg h2 h3
    · exact absurd (by rw [sign_pos h2, sign_pos h3]) h1
  · rw [← orderType_plane, ← orderType_plane]
    by_contra h4
    have h5 : w ∈ Set.range ![i, j, w] := by rw [hr]; simp
    rw [(h.2 _).1 h4] at h5
    simp [h1, h2, h3] at h5

/-- **The moment of collinearity.** Let the family `p` change to `q` by a mutation at the points
`x`, `y`, `z`, and let `r` be the family at the moment when these points are collinear: the
orientations of all triples with another point are the same for `p` and `r`. If the point `r z` lies
on the segment between `r x` and `r y`, then `z` passes over the segment between `x` and `y`. -/
theorem IsMutation.passesSegment_of_mem_openSegment [DecidableEq ι] {r : ι → ℝ²}
    (h : IsMutation p q {x, y, z}) (hp : InGeneralPosition p) (hq : InGeneralPosition q)
    (hr : ∀ i j w, w ≠ x → w ≠ y → w ≠ z →
      sign (signedArea (p i) (p j) (p w)) = sign (signedArea (r i) (r j) (r w)))
    (hz : r z ∈ openSegment ℝ (r x) (r y)) : PassesSegment p q x y z := by
  have hc := h.changes hp hq
  by_cases hw : ∃ w, w ≠ x ∧ w ≠ y ∧ w ≠ z
  · obtain ⟨w, hw⟩ := hw
    refine hc.passesSegment hp hw ?_
    obtain ⟨s, t, hs, ht, hst, hz⟩ := hz
    have e1 : signedArea (r y) (r z) (r w) = -(s * signedArea (r x) (r y) (r w)) := by
      rw [← hz, show t = 1 - s by linarith]
      simp only [signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have e2 : signedArea (r z) (r x) (r w) = -(t * signedArea (r x) (r y) (r w)) := by
      rw [← hz, show s = 1 - t by linarith]
      simp only [signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [mul_pos_congr_of_sign (hr y z w hw.1 hw.2.1 hw.2.2) (hr z x w hw.1 hw.2.1 hw.2.2), e1, e2]
    have h1 : signedArea (r x) (r y) (r w) ≠ 0 := by
      rw [← sign_ne_zero, ← hr x y w hw.1 hw.2.1 hw.2.2, sign_ne_zero]
      exact signedArea_ne_zero hp hc.xy hw.1.symm hw.2.1.symm
    have h2 := mul_pos (mul_pos hs ht) (mul_self_pos.2 h1)
    linarith
  · have h1 : ∀ w, w ≠ x → w ≠ y → w ≠ z → False := fun w h1 h2 h3 => hw ⟨w, h1, h2, h3⟩
    exact ⟨hc.xy, hc.xz, hc.yz, hc.flip, hc.agree, fun w h2 h3 h4 => (h1 w h2 h3 h4).elim,
      fun w h2 h3 h4 => (h1 w h2 h3 h4).elim⟩

/-- **In every mutation in the plane one point passes over the segment between the other two
points.** -/
theorem IsMutation.exists_passesSegment [DecidableEq ι] {T : Finset ι} (h : IsMutation p q T)
    (hp : InGeneralPosition p) (hq : InGeneralPosition q) :
    ∃ x y z, T = {x, y, z} ∧ PassesSegment p q x y z := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 h.1
  have hc := h.changes hp hq
  by_cases hw : ∃ w, w ≠ x ∧ w ≠ y ∧ w ≠ z
  · obtain ⟨w, hw⟩ := hw
    have a := signedArea_ne_zero hp hxy hw.1.symm hw.2.1.symm
    have b := signedArea_ne_zero hp hyz hw.2.1.symm hw.2.2.symm
    have c := signedArea_ne_zero hp hxz.symm hw.2.2.symm hw.1.symm
    -- two of three signs coincide
    have key : 0 < signedArea (p y) (p z) (p w) * signedArea (p z) (p x) (p w) ∨
        0 < signedArea (p z) (p x) (p w) * signedArea (p x) (p y) (p w) ∨
        0 < signedArea (p x) (p y) (p w) * signedArea (p y) (p z) (p w) := by
      by_contra! h1
      have h2 := h1.1.lt_of_ne (mul_ne_zero b c)
      have h3 := h1.2.1.lt_of_ne (mul_ne_zero c a)
      have h4 := h1.2.2.lt_of_ne (mul_ne_zero a b)
      nlinarith [mul_pos_of_neg_of_neg h2 h3, mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg h2 h3) h4, sq_nonneg (signedArea (p x) (p y) (p w) *
          signedArea (p y) (p z) (p w) * signedArea (p z) (p x) (p w))]
    rcases key with h1 | h1 | h1
    · exact ⟨x, y, z, rfl, hc.passesSegment hp hw h1⟩
    · refine ⟨y, z, x, ?_, hc.rotate.passesSegment hp ⟨hw.2.1, hw.2.2, hw.1⟩ h1⟩
      ext a
      simp only [mem_insert, mem_singleton]
      tauto
    · refine ⟨z, x, y, ?_, hc.rotate.rotate.passesSegment hp ⟨hw.2.2, hw.1, hw.2.1⟩ h1⟩
      ext a
      simp only [mem_insert, mem_singleton]
      tauto
  · have h1 : ∀ w, w ≠ x → w ≠ y → w ≠ z → False := fun w h1 h2 h3 => hw ⟨w, h1, h2, h3⟩
    exact ⟨x, y, z, rfl, hxy, hxz, hyz, hc.flip, hc.agree, fun w h2 h3 h4 => (h1 w h2 h3 h4).elim,
      fun w h2 h3 h4 => (h1 w h2 h3 h4).elim⟩

namespace PassesSegment

/-- The reverse motion. -/
theorem symm (h : PassesSegment p q x y z) : PassesSegment q p x y z where
  xy := h.xy
  xz := h.xz
  yz := h.yz
  flip := by
    rw [mul_comm]
    exact h.flip
  agree i j w h1 h2 h3 := (h.agree i j w h1 h2 h3).symm
  pos w h1 h2 h3 := (mul_pos_congr_of_sign (h.agree _ _ w h1 h2 h3) (h.agree _ _ w h1 h2 h3)).1
    (h.pos w h1 h2 h3)
  neg w h1 h2 h3 := (mul_neg_congr_of_sign (h.agree _ _ w h1 h2 h3) (h.agree _ _ w h1 h2 h3)).1
    (h.neg w h1 h2 h3)

/-- The sides of the lines from `x` to `y` and from `z` to `x`. -/
theorem neg' (h : PassesSegment p q x y z) (h1 : w ≠ x) (h2 : w ≠ y) (h3 : w ≠ z) :
    signedArea (p x) (p y) (p w) * signedArea (p z) (p x) (p w) < 0 := by
  have h4 := h.pos w h1 h2 h3
  have h5 := h.neg w h1 h2 h3
  by_contra! h6
  nlinarith [mul_nonneg h4.le h6, sq_nonneg (signedArea (p z) (p x) (p w)),
    mul_neg_of_neg_of_pos h5 h4, sq_nonneg (signedArea (p y) (p z) (p w)), mul_nonneg h6 h4.le,
    mul_neg_of_pos_of_neg h4 h5]

/-- The orientation of three points does not change if the first one is another point `w`. -/
theorem agree_left (h : PassesSegment p q x y z) (h1 : w ≠ x) (h2 : w ≠ y) (h3 : w ≠ z)
    (i j : ι) : sign (signedArea (p w) (p i) (p j)) = sign (signedArea (q w) (q i) (q j)) := by
  rw [← ConvexPosition.signedArea_rotate, ← ConvexPosition.signedArea_rotate (q w)]
  exact h.agree i j w h1 h2 h3

/-- The orientation of three points does not change if the second one is another point `w`. -/
theorem agree_mid (h : PassesSegment p q x y z) (h1 : w ≠ x) (h2 : w ≠ y) (h3 : w ≠ z)
    (i j : ι) : sign (signedArea (p i) (p w) (p j)) = sign (signedArea (q i) (q w) (q j)) := by
  rw [← ConvexPosition.signedArea_rotate, ← ConvexPosition.signedArea_rotate (q i)]
  exact h.agree_left h1 h2 h3 j i

end PassesSegment

/-! ### Halving edges -/

section Halving

variable [Fintype ι] [DecidableEq ι]

/-- The number of points to the left minus the number of points to the right of the directed line
from `p i` to `p j`. -/
private noncomputable def balance (p : ι → ℝ²) (i j : ι) : ℤ :=
  ∑ l, (sign (signedArea (p i) (p j) (p l)) : ℤ)

private theorem adj_iff_balance (hp : InGeneralPosition p) (hij : i ≠ j) :
    (halvingGraph p).Adj i j ↔ balance p i j = 0 := by
  rw [halvingGraph_adj_iff_signedArea hp, and_iff_right hij]
  have h1 : balance p i j = ({l | 0 < signedArea (p i) (p j) (p l)}.ncard : ℤ) -
      {l | signedArea (p i) (p j) (p l) < 0}.ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
      Set.toFinset_ofPred, card_filter, card_filter, Nat.cast_sum, Nat.cast_sum, balance,
      ← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    rcases lt_trichotomy (signedArea (p i) (p j) (p l)) 0 with h | h | h
    · simp [sign_neg h, h, h.not_gt]
    · simp [h]
    · simp [sign_pos h, h, h.not_gt]
  rw [h1, sub_eq_zero, Nat.cast_inj]

namespace PassesSegment

/-- **The other halving edges do not change**: if `i` is none of the three points, then the halving
edges at `i` are the same before and after the mutation. -/
theorem halvingGraph_adj_iff (h : PassesSegment p q x y z) (hp : InGeneralPosition p)
    (hq : InGeneralPosition q) (h1 : i ≠ x) (h2 : i ≠ y) (h3 : i ≠ z) (j : ι) :
    (halvingGraph p).Adj i j ↔ (halvingGraph q).Adj i j := by
  by_cases hij : i = j
  · subst hij
    simp
  rw [adj_iff_balance hp hij, adj_iff_balance hq hij, balance, balance]
  simp only [h.agree_left h1 h2 h3]

/-- The balances of the three lines through two of the three points. -/
private theorem exists_balance (h : PassesSegment p q x y z) : ∃ S s : ℤ, s ≠ 0 ∧
    (balance p x y = S + s ∧ balance p y z = -S + s ∧ balance p z x = -S + s) ∧
    balance q x y = S - s ∧ balance q y z = -S - s ∧ balance q z x = -S - s := by
  classical
  let U : Finset ι := {w | w ≠ x ∧ w ≠ y ∧ w ≠ z}
  have hU : (univ : Finset ι) = insert x (insert y (insert z U)) := by
    ext w
    simp only [mem_univ, mem_insert, mem_filter, true_and, true_iff, U]
    tauto
  have hsum : ∀ f : ι → ℤ, ∑ w, f w = f x + (f y + (f z + ∑ w ∈ U, f w)) := fun f => by
    rw [hU, sum_insert (by simp [U, h.xy, h.xz]), sum_insert (by simp [U, h.yz]),
      sum_insert (by simp [U])]
  have hmem : ∀ {w}, w ∈ U → w ≠ x ∧ w ≠ y ∧ w ≠ z := fun hw => (mem_filter.1 hw).2
  have hopp : ∀ {a b : ℝ}, a * b < 0 → (sign b : ℤ) = -(sign a : ℤ) := fun {a b} hab => by
    rcases mul_neg_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [sign_pos h1, sign_neg h2]
    · simp [sign_neg h1, sign_pos h2]
  have hflip := hopp h.flip
  have key : ∀ r : ι → ℝ², (∀ w ∈ U, signedArea (r x) (r y) (r w) *
      signedArea (r y) (r z) (r w) < 0) → (∀ w ∈ U, signedArea (r x) (r y) (r w) *
      signedArea (r z) (r x) (r w) < 0) →
      balance r x y = ∑ w ∈ U, (sign (signedArea (r x) (r y) (r w)) : ℤ) +
          sign (signedArea (r x) (r y) (r z)) ∧
        balance r y z = -∑ w ∈ U, (sign (signedArea (r x) (r y) (r w)) : ℤ) +
          sign (signedArea (r x) (r y) (r z)) ∧
        balance r z x = -∑ w ∈ U, (sign (signedArea (r x) (r y) (r w)) : ℤ) +
          sign (signedArea (r x) (r y) (r z)) := by
    intro r h1 h2
    have e1 : signedArea (r y) (r z) (r x) = signedArea (r x) (r y) (r z) :=
      ConvexPosition.signedArea_rotate _ _ _
    have e2 : signedArea (r z) (r x) (r y) = signedArea (r x) (r y) (r z) := by
      rw [ConvexPosition.signedArea_rotate, e1]
    refine ⟨?_, ?_, ?_⟩ <;> rw [balance, hsum]
    · simp only [ConvexPosition.signedArea_self_left, ConvexPosition.signedArea_self_right,
        sign_zero, coe_zero]
      ring
    · simp only [ConvexPosition.signedArea_self_left, ConvexPosition.signedArea_self_right,
        sign_zero, coe_zero, e1]
      rw [sum_congr rfl fun w hw => hopp (h1 w hw), sum_neg_distrib]
      ring
    · simp only [ConvexPosition.signedArea_self_left, ConvexPosition.signedArea_self_right,
        sign_zero, coe_zero, e2]
      rw [sum_congr rfl fun w hw => hopp (h2 w hw), sum_neg_distrib]
      ring
  refine ⟨∑ w ∈ U, (sign (signedArea (p x) (p y) (p w)) : ℤ), sign (signedArea (p x) (p y) (p z)),
    ?_, ?_, ?_⟩
  · have h1 : signedArea (p x) (p y) (p z) ≠ 0 := fun h0 => by
      have := h.flip
      rw [h0, zero_mul] at this
      exact this.false
    rcases h1.lt_or_gt with h1 | h1
    · simp [sign_neg h1]
    · simp [sign_pos h1]
  · exact key p (fun w hw => h.neg w (hmem hw).1 (hmem hw).2.1 (hmem hw).2.2)
      fun w hw => h.neg' (hmem hw).1 (hmem hw).2.1 (hmem hw).2.2
  · have h1 := key q (fun w hw => h.symm.neg w (hmem hw).1 (hmem hw).2.1 (hmem hw).2.2)
      fun w hw => h.symm.neg' (hmem hw).1 (hmem hw).2.1 (hmem hw).2.2
    rw [hflip, sum_congr rfl fun w hw => by
      rw [← h.agree x y w (hmem hw).1 (hmem hw).2.1 (hmem hw).2.2]] at h1
    exact h1

/-- **Halving edges between the three points of a mutation**, where `z` passes over the segment
between `x` and `y`. Either `{x, y}` is a halving edge before the mutation and the other two pairs
are halving edges after it, or conversely, or there is no halving edge between the three points
before and after the mutation. -/
theorem halvingGraph_adj (h : PassesSegment p q x y z) (hp : InGeneralPosition p)
    (hq : InGeneralPosition q) :
    (((halvingGraph p).Adj x y ∧ ¬ (halvingGraph p).Adj x z ∧ ¬ (halvingGraph p).Adj y z) ∧
      ¬ (halvingGraph q).Adj x y ∧ (halvingGraph q).Adj x z ∧ (halvingGraph q).Adj y z) ∨
    ((¬ (halvingGraph p).Adj x y ∧ (halvingGraph p).Adj x z ∧ (halvingGraph p).Adj y z) ∧
      (halvingGraph q).Adj x y ∧ ¬ (halvingGraph q).Adj x z ∧ ¬ (halvingGraph q).Adj y z) ∨
    ((¬ (halvingGraph p).Adj x y ∧ ¬ (halvingGraph p).Adj x z ∧ ¬ (halvingGraph p).Adj y z) ∧
      ¬ (halvingGraph q).Adj x y ∧ ¬ (halvingGraph q).Adj x z ∧ ¬ (halvingGraph q).Adj y z) := by
  obtain ⟨S, s, hs, ⟨h1, h2, h3⟩, h4, h5, h6⟩ := h.exists_balance
  rw [(halvingGraph p).adj_comm x z, (halvingGraph q).adj_comm x z, adj_iff_balance hp h.xy,
    adj_iff_balance hp h.yz, adj_iff_balance hp h.xz.symm, adj_iff_balance hq h.xy,
    adj_iff_balance hq h.yz, adj_iff_balance hq h.xz.symm, h1, h2, h3, h4, h5, h6]
  omega

/-- **The degree of the point `z`**: if `z` passes over the halving edge `{x, y}`, then the degree
of `z` increases by two. -/
theorem ncard_neighborSet_eq_add_two (h : PassesSegment p q x y z) (hp : InGeneralPosition p)
    (hq : InGeneralPosition q) (hxy : (halvingGraph p).Adj x y) :
    ((halvingGraph q).neighborSet z).ncard = ((halvingGraph p).neighborSet z).ncard + 2 := by
  have h1 : (((halvingGraph p).Adj x y ∧ ¬ (halvingGraph p).Adj x z ∧ ¬ (halvingGraph p).Adj y z) ∧
      ¬ (halvingGraph q).Adj x y ∧ (halvingGraph q).Adj x z ∧ (halvingGraph q).Adj y z) := by
    have := h.halvingGraph_adj hp hq
    tauto
  obtain ⟨⟨-, h2, h3⟩, -, h4, h5⟩ := h1
  have h6 : (halvingGraph q).neighborSet z =
      insert x (insert y ((halvingGraph p).neighborSet z)) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff]
    by_cases hx : w = x
    · subst hx
      simp [h4.symm]
    by_cases hy : w = y
    · subst hy
      simp [h5.symm]
    by_cases hz : w = z
    · subst hz
      simp [hx, hy]
    · rw [(halvingGraph p).adj_comm, (halvingGraph q).adj_comm,
        h.halvingGraph_adj_iff hp hq hx hy hz]
      simp [hx, hy]
  rw [h6, Set.ncard_insert_of_notMem _ (Set.toFinite _),
    Set.ncard_insert_of_notMem _ (Set.toFinite _)]
  · rw [SimpleGraph.mem_neighborSet, SimpleGraph.adj_comm]
    exact h3
  · rw [Set.mem_insert_iff, SimpleGraph.mem_neighborSet, SimpleGraph.adj_comm]
    exact not_or.2 ⟨h.xy, h2⟩

/-- **The degrees of the other points** do not change. -/
theorem ncard_neighborSet_eq (h : PassesSegment p q x y z) (hp : InGeneralPosition p)
    (hq : InGeneralPosition q) (hi : i ≠ z) :
    ((halvingGraph q).neighborSet i).ncard = ((halvingGraph p).neighborSet i).ncard := by
  have h1 := h.halvingGraph_adj hp hq
  -- at `x` and `y` one halving edge is replaced by another one
  have key : ∀ {a b : ι} {G G' : SimpleGraph ι}, a ≠ b → a ≠ z → b ≠ z →
      (∀ w, w ≠ a → w ≠ b → w ≠ z → (G.Adj w a ↔ G'.Adj w a)) →
      (G.Adj a b ∧ ¬ G.Adj a z ∧ ¬ G'.Adj a b ∧ G'.Adj a z ∨
        ¬ G.Adj a b ∧ G.Adj a z ∧ G'.Adj a b ∧ ¬ G'.Adj a z ∨
        ¬ G.Adj a b ∧ ¬ G.Adj a z ∧ ¬ G'.Adj a b ∧ ¬ G'.Adj a z) →
      (G'.neighborSet a).ncard = (G.neighborSet a).ncard := by
    intro a b G G' hab haz hbz hw hc
    have h2 : G'.neighborSet a = Equiv.swap b z '' G.neighborSet a := by
      ext w
      rw [Equiv.image_eq_preimage_symm, Equiv.symm_swap, Set.mem_preimage,
        SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet]
      by_cases h3 : w = b
      · subst h3
        rw [Equiv.swap_apply_left]
        tauto
      by_cases h4 : w = z
      · subst h4
        rw [Equiv.swap_apply_right]
        tauto
      rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
      by_cases h5 : w = a
      · subst h5
        simp
      · rw [G.adj_comm, G'.adj_comm, hw w h5 h3 h4]
    rw [h2, Set.ncard_image_of_injective _ (Equiv.injective _)]
  by_cases hx : i = x
  · subst hx
    refine key h.xy h.xz h.yz (fun w h2 h3 h4 => h.halvingGraph_adj_iff hp hq h2 h3 h4 _) ?_
    tauto
  by_cases hy : i = y
  · subst hy
    refine key h.xy.symm h.yz h.xz (fun w h2 h3 h4 => h.halvingGraph_adj_iff hp hq h3 h2 h4 _) ?_
    rw [(halvingGraph p).adj_comm i x, (halvingGraph q).adj_comm i x]
    tauto
  · congr 1
    ext w
    exact (h.halvingGraph_adj_iff hp hq hx hy hi w).symm

end PassesSegment

end Halving

end TopComb.KSets

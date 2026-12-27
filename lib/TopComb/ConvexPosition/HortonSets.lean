module

public import TopComb.ConvexPosition.SignedAreas
public import TopComb.Incidences.ErdosSzekeresExamples
import Mathlib.Order.Filter.AtTopBot.Field
import TopComb.KSets.Planar

/-!
# Horton sets

Let `X` and `Y` be finite sets in the plane such that no two points of `X ∪ Y` have the same first
coordinate. The set `X` lies high above `Y` if every line through two points of `X` lies above all
points of `Y`, and every line through two points of `Y` lies below all points of `X`
(`TopComb.ConvexPosition.HighAbove`).

Let `x 1, x 2, …` be the points of a finite set `X` in the order of their first coordinates. The set
is divided into the points `x 1, x 3, …` with odd numbers and the points `x 2, x 4, …` with even
numbers (`oddPoints X` and `evenPoints X`). A set with at most one point is a Horton set, and a
larger set is a Horton set if both parts are Horton sets and one of them lies high above the other
(`TopComb.ConvexPosition.IsHorton`).

## Main results

* `TopComb.ConvexPosition.IsHorton.isGeneric`: the points of a Horton set have different first
  coordinates, and no three of them lie on a line.
* `TopComb.ConvexPosition.IsHorton.filter_lt`: the points of a Horton set to the left of a vertical
  line form a Horton set.
* `TopComb.ConvexPosition.exists_isHorton_card_eq`: **there is a Horton set with `n` points for
  every `n`**. By `exists_isHorton_image` it can be chosen with the first coordinates
  `0, 1, …, n - 1`.

## References

* J. D. Horton, *Sets with no empty convex 7-gons*, Canad. Math. Bull. 26 (1983), 482–484.
* P. Valtr, *Convex independent sets and 7-holes in restricted planar point sets*, Discrete Comput.
  Geom. 7 (1992), 135–152.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 3.2.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Incidences

namespace TopComb.ConvexPosition

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {X Y U L H : Finset ℝ²}

/-! ### Sets that lie high above others -/

/-- The set `X` lies **high above** the set `Y`: no two points of the union have the same first
coordinate, every line through two points of `X` lies above all points of `Y`, and every line
through two points of `Y` lies below all points of `X`. The position of a point with respect to the
line is given by the sign of the area; see `highAbove_iff`. -/
structure HighAbove (X Y : Finset ℝ²) : Prop where
  injOn : Set.InjOn (fun p : ℝ² => p 0) (X ∪ Y : Set ℝ²)
  signedArea_neg : ∀ p ∈ X, ∀ q ∈ X, p 0 < q 0 → ∀ y ∈ Y, signedArea p q y < 0
  signedArea_pos : ∀ p ∈ Y, ∀ q ∈ Y, p 0 < q 0 → ∀ x ∈ X, 0 < signedArea p q x

private theorem signedArea_eq_mul {p q : ℝ²} (x : ℝ²) (h : p 0 < q 0) : signedArea p q x =
    (q 0 - p 0) * (x 1 - (p 1 + (q 1 - p 1) / (q 0 - p 0) * (x 0 - p 0))) := by
  have h1 : q 0 - p 0 ≠ 0 := (sub_pos.2 h).ne'
  field_simp
  unfold signedArea
  ring

/-- A point lies above a line that is not vertical if and only if the signed area is positive. -/
theorem signedArea_pos_iff {p q x : ℝ²} (h : p 0 < q 0) :
    0 < signedArea p q x ↔ p 1 + (q 1 - p 1) / (q 0 - p 0) * (x 0 - p 0) < x 1 := by
  rw [signedArea_eq_mul x h, mul_pos_iff_of_pos_left (sub_pos.2 h), sub_pos]

/-- A point lies below a line that is not vertical if and only if the signed area is negative. -/
theorem signedArea_neg_iff {p q x : ℝ²} (h : p 0 < q 0) :
    signedArea p q x < 0 ↔ x 1 < p 1 + (q 1 - p 1) / (q 0 - p 0) * (x 0 - p 0) := by
  rw [signedArea_eq_mul x h, ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left (sub_pos.2 h), neg_sub,
    sub_pos]

/-- **The definition with lines**: the line through two points `p`, `q` with different first
coordinates is the graph of `s ↦ p 1 + (q 1 - p 1) / (q 0 - p 0) * (s - p 0)`. -/
theorem highAbove_iff : HighAbove X Y ↔ Set.InjOn (fun p : ℝ² => p 0) (X ∪ Y : Set ℝ²) ∧
    (∀ p ∈ X, ∀ q ∈ X, p ≠ q → ∀ y ∈ Y,
      y 1 < p 1 + (q 1 - p 1) / (q 0 - p 0) * (y 0 - p 0)) ∧
    ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → ∀ x ∈ X,
      p 1 + (q 1 - p 1) / (q 0 - p 0) * (x 0 - p 0) < x 1 := by
  have hsymm {p q : ℝ²} (h : p 0 ≠ q 0) (s : ℝ) :
      p 1 + (q 1 - p 1) / (q 0 - p 0) * (s - p 0) =
        q 1 + (p 1 - q 1) / (p 0 - q 0) * (s - q 0) := by
    have h1 := sub_ne_zero.2 h
    have h2 := sub_ne_zero.2 h.symm
    field_simp
    ring
  refine ⟨fun h => ⟨h.injOn, fun p hp q hq hpq y hy => ?_, fun p hp q hq hpq x hx => ?_⟩,
    fun ⟨h, h1, h2⟩ => ⟨h, fun p hp q hq hpq y hy => ?_, fun p hp q hq hpq x hx => ?_⟩⟩
  · have h0 : p 0 ≠ q 0 := fun h0 => hpq (h.injOn (Or.inl hp) (Or.inl hq) h0)
    rcases h0.lt_or_gt with h1 | h1
    · exact (signedArea_neg_iff h1).1 (h.signedArea_neg p hp q hq h1 y hy)
    · rw [hsymm h0]
      exact (signedArea_neg_iff h1).1 (h.signedArea_neg q hq p hp h1 y hy)
  · have h0 : p 0 ≠ q 0 := fun h0 => hpq (h.injOn (Or.inr hp) (Or.inr hq) h0)
    rcases h0.lt_or_gt with h1 | h1
    · exact (signedArea_pos_iff h1).1 (h.signedArea_pos p hp q hq h1 x hx)
    · rw [hsymm h0]
      exact (signedArea_pos_iff h1).1 (h.signedArea_pos q hq p hp h1 x hx)
  · exact (signedArea_neg_iff hpq).2 (h1 p hp q hq (fun h => hpq.ne (by rw [h])) y hy)
  · exact (signedArea_pos_iff hpq).2 (h2 p hp q hq (fun h => hpq.ne (by rw [h])) x hx)

theorem HighAbove.mono (h : HighAbove U L) (hX : X ⊆ U) (hY : Y ⊆ L) : HighAbove X Y where
  injOn := h.injOn.mono (Set.union_subset_union (coe_subset.2 hX) (coe_subset.2 hY))
  signedArea_neg p hp q hq hpq y hy := h.signedArea_neg p (hX hp) q (hX hq) hpq y (hY hy)
  signedArea_pos p hp q hq hpq x hx := h.signedArea_pos p (hY hp) q (hY hq) hpq x (hX hx)

/-- For points in the order of their first coordinates, `LiesBelow` is a left turn. -/
theorem liesBelow_iff_signedArea {p q r : ℝ²} : LiesBelow p q r ↔ 0 < signedArea p q r := by
  rw [LiesBelow, ← sub_pos]
  refine iff_of_eq (congrArg (0 < ·) ?_)
  unfold signedArea
  ring

/-- For points in the order of their first coordinates, `LiesAbove` is a right turn. -/
theorem liesAbove_iff_signedArea {p q r : ℝ²} : LiesAbove p q r ↔ signedArea p q r < 0 := by
  rw [LiesAbove, ← sub_neg]
  refine iff_of_eq (congrArg (· < 0) ?_)
  unfold signedArea
  ring

/-- The union of two sets, one high above the other. -/
theorem HighAbove.isGeneric [DecidableEq ℝ²] (h : HighAbove U L) (hU : IsGeneric U)
    (hL : IsGeneric L) : IsGeneric (U ∪ L) where
  injOn := by
    rw [coe_union]
    exact h.injOn
  below_or_above := by
    intro p hp q hq r hr hpq hqr
    have hpr := hpq.trans hqr
    simp only [liesBelow_iff_signedArea, liesAbove_iff_signedArea]
    rcases mem_union.1 hp with hp | hp <;> rcases mem_union.1 hq with hq | hq <;>
      rcases mem_union.1 hr with hr | hr
    · simpa only [liesBelow_iff_signedArea, liesAbove_iff_signedArea] using
        hU.below_or_above p hp q hq r hr hpq hqr
    · exact Or.inr (h.signedArea_neg p hp q hq hpq r hr)
    · have := h.signedArea_neg p hp r hr hpr q hq
      rw [signedArea_swap_right] at this
      exact Or.inl (by linarith)
    · have := h.signedArea_pos q hq r hr hqr p hp
      rw [signedArea_rotate] at this
      exact Or.inl this
    · have := h.signedArea_neg q hq r hr hqr p hp
      rw [signedArea_rotate] at this
      exact Or.inr this
    · have := h.signedArea_pos p hp r hr hpr q hq
      rw [signedArea_swap_right] at this
      exact Or.inr (by linarith)
    · exact Or.inl (h.signedArea_pos p hp q hq hpq r hr)
    · simpa only [liesBelow_iff_signedArea, liesAbove_iff_signedArea] using
        hL.below_or_above p hp q hq r hr hpq hqr

/-! ### The points with odd and even numbers -/

/-- The number of points of `X` to the left of `p`. -/
def leftCount (X : Finset ℝ²) (p : ℝ²) : ℕ :=
  #{q ∈ X | q 0 < p 0}

/-- The points `x 1, x 3, …` with odd numbers in the order of the first coordinates: an even number
of points lies to the left. -/
def oddPoints (X : Finset ℝ²) : Finset ℝ² :=
  {p ∈ X | Even (leftCount X p)}

/-- The points `x 2, x 4, …` with even numbers in the order of the first coordinates: an odd number
of points lies to the left. -/
def evenPoints (X : Finset ℝ²) : Finset ℝ² :=
  {p ∈ X | Odd (leftCount X p)}

theorem mem_oddPoints {p : ℝ²} : p ∈ oddPoints X ↔ p ∈ X ∧ Even (leftCount X p) :=
  mem_filter

theorem mem_evenPoints {p : ℝ²} : p ∈ evenPoints X ↔ p ∈ X ∧ Odd (leftCount X p) :=
  mem_filter

theorem evenPoints_union_oddPoints [DecidableEq ℝ²] (X : Finset ℝ²) :
    evenPoints X ∪ oddPoints X = X := by
  ext p
  rw [mem_union, mem_evenPoints, mem_oddPoints, ← and_or_left]
  exact and_iff_left (Nat.even_or_odd _).symm

/-- **The enumeration of the points.** Let `x 0, x 1, …` be points with increasing first
coordinates. Exactly `i` of the first `n` points lie to the left of `x i`. -/
theorem leftCount_image {x : ℕ → ℝ²} {n : ℕ} (hx : StrictMono fun i => x i 0) [DecidableEq ℝ²]
    {i : ℕ} (hi : i < n) : leftCount ((range n).image x) (x i) = i := by
  have hinj : Function.Injective x := fun i j h => hx.injective (by dsimp only; rw [h])
  have h : {q ∈ (range n).image x | q 0 < x i 0} = (range i).image x := by
    ext q
    simp only [mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨⟨j, -, rfl⟩, h⟩
      exact ⟨j, hx.lt_iff_lt.1 h, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj.trans hi, rfl⟩, hx hj⟩
  rw [leftCount, h, card_image_of_injective _ hinj, card_range]

theorem oddPoints_image {x : ℕ → ℝ²} (n : ℕ) (hx : StrictMono fun i => x i 0) [DecidableEq ℝ²] :
    oddPoints ((range n).image x) = ({i ∈ range n | Even i}).image x := by
  ext p
  simp only [mem_oddPoints, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩
    rw [leftCount_image hx (mem_range.1 hi)] at h
    exact ⟨i, ⟨hi, h⟩, rfl⟩
  · rintro ⟨i, ⟨hi, h⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, by rwa [leftCount_image hx (mem_range.1 hi)]⟩

theorem evenPoints_image {x : ℕ → ℝ²} (n : ℕ) (hx : StrictMono fun i => x i 0) [DecidableEq ℝ²] :
    evenPoints ((range n).image x) = ({i ∈ range n | Odd i}).image x := by
  ext p
  simp only [mem_evenPoints, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩
    rw [leftCount_image hx (mem_range.1 hi)] at h
    exact ⟨i, ⟨hi, h⟩, rfl⟩
  · rintro ⟨i, ⟨hi, h⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, by rwa [leftCount_image hx (mem_range.1 hi)]⟩

/-- **The two parts alternate.** Between two points of the same part, in the order of the first
coordinates, there is a point of the other part. -/
theorem exists_between_of_parity (hX : Set.InjOn (fun p : ℝ² => p 0) X) {a b : ℝ²} (ha : a ∈ X)
    (hb : b ∈ X) (hab : a 0 < b 0) (h : Even (leftCount X a) ↔ Even (leftCount X b)) :
    ∃ e ∈ X, a 0 < e 0 ∧ e 0 < b 0 ∧ (Even (leftCount X e) ↔ ¬ Even (leftCount X a)) := by
  classical
  obtain ⟨e, he, hmin⟩ := ({q ∈ X | a 0 < q 0}).exists_min_image (fun q => q 0)
    ⟨b, mem_filter.2 ⟨hb, hab⟩⟩
  obtain ⟨heX, hae⟩ := mem_filter.1 he
  have h1 : {q ∈ X | q 0 < e 0} = insert a {q ∈ X | q 0 < a 0} := by
    ext q
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hq, hqe⟩
      rcases lt_trichotomy (q 0) (a 0) with h0 | h0 | h0
      · exact Or.inr ⟨hq, h0⟩
      · exact Or.inl (hX hq ha h0)
      · exact absurd (hmin q (mem_filter.2 ⟨hq, h0⟩)) hqe.not_ge
    · rintro (rfl | ⟨hq, h0⟩)
      exacts [⟨ha, hae⟩, ⟨hq, h0.trans hae⟩]
  have h2 : leftCount X e = leftCount X a + 1 := by
    rw [leftCount, h1, card_insert_of_notMem (by simp)]
    rfl
  have h3 : Even (leftCount X e) ↔ ¬ Even (leftCount X a) := by
    rw [h2, Nat.even_add_one]
  refine ⟨e, heX, hae, lt_of_le_of_ne (hmin b (mem_filter.2 ⟨hb, hab⟩)) fun h0 => ?_, h3⟩
  rw [hX heX hb h0, ← h] at h3
  exact iff_not_self h3

/-! ### Horton sets -/

/-- **Horton sets.** A finite set in the plane is a Horton set if it has at most one point, or if
the set of its points with odd numbers and the set of its points with even numbers, in the order of
the first coordinates, are Horton sets and one of them lies high above the other. -/
inductive IsHorton : Finset ℝ² → Prop
  | of_card_le_one {H : Finset ℝ²} (h : #H ≤ 1) : IsHorton H
  | of_parts {H : Finset ℝ²} (h : 1 < #H) (h0 : IsHorton (evenPoints H))
      (h1 : IsHorton (oddPoints H))
      (h2 : HighAbove (oddPoints H) (evenPoints H) ∨ HighAbove (evenPoints H) (oddPoints H)) :
      IsHorton H

theorem isHorton_iff : IsHorton H ↔ #H ≤ 1 ∨ 1 < #H ∧ IsHorton (evenPoints H) ∧
    IsHorton (oddPoints H) ∧
      (HighAbove (oddPoints H) (evenPoints H) ∨ HighAbove (evenPoints H) (oddPoints H)) :=
  ⟨fun h => by cases h <;> simp_all, fun h => h.elim .of_card_le_one fun h => .of_parts h.1 h.2.1
    h.2.2.1 h.2.2.2⟩

private theorem isGeneric_of_card_le_one (h : #H ≤ 1) : IsGeneric H where
  injOn p hp q hq _ := card_le_one.1 h p hp q hq
  below_or_above p hp q hq _ _ hpq _ := absurd (card_le_one.1 h p hp q hq ▸ hpq) (lt_irrefl _)

/-- **General position of Horton sets**: no two points of a Horton set have the same first
coordinate, and no three points lie on a line. -/
theorem IsHorton.isGeneric (h : IsHorton H) : IsGeneric H := by
  classical
  induction h with
  | of_card_le_one h => exact isGeneric_of_card_le_one h
  | @of_parts H h _ _ h2 h3 h4 =>
    rw [← evenPoints_union_oddPoints H]
    rcases h2 with h2 | h2
    · rw [union_comm]
      exact h2.isGeneric h4 h3
    · exact h2.isGeneric h3 h4

/-- **Deletion of points from the right.** The points of a Horton set to the left of a vertical line
form a Horton set. -/
theorem IsHorton.filter_lt (h : IsHorton H) (c : ℝ) : IsHorton {p ∈ H | p 0 < c} := by
  induction h with
  | of_card_le_one h => exact .of_card_le_one ((card_filter_le _ _).trans h)
  | @of_parts H h _ _ h2 h3 h4 =>
    have hr {p : ℝ²} (hp : p 0 < c) : leftCount {p ∈ H | p 0 < c} p = leftCount H p := by
      unfold leftCount
      congr 1
      ext q
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hp⟩, h.2⟩⟩
    have e0 : evenPoints {p ∈ H | p 0 < c} = {p ∈ evenPoints H | p 0 < c} := by
      ext p
      simp only [mem_evenPoints, mem_filter]
      exact ⟨fun h => ⟨⟨h.1.1, hr h.1.2 ▸ h.2⟩, h.1.2⟩,
        fun h => ⟨⟨h.1.1, h.2⟩, (hr h.2).symm ▸ h.1.2⟩⟩
    have e1 : oddPoints {p ∈ H | p 0 < c} = {p ∈ oddPoints H | p 0 < c} := by
      ext p
      simp only [mem_oddPoints, mem_filter]
      exact ⟨fun h => ⟨⟨h.1.1, hr h.1.2 ▸ h.2⟩, h.1.2⟩,
        fun h => ⟨⟨h.1.1, h.2⟩, (hr h.2).symm ▸ h.1.2⟩⟩
    rcases le_or_gt (#{p ∈ H | p 0 < c}) 1 with h5 | h5
    · exact .of_card_le_one h5
    · refine .of_parts h5 (e0 ▸ h3) (e1 ▸ h4) ?_
      rw [e0, e1]
      exact h2.imp (fun h => h.mono (filter_subset _ _) (filter_subset _ _))
        fun h => h.mono (filter_subset _ _) (filter_subset _ _)

/-! ### Existence -/

section Maps

variable {a b c : ℝ}

/-- The map `(s, t) ↦ (a s + b, t + c)`. -/
private def stretch (a b c : ℝ) (p : ℝ²) : ℝ² := !₂[a * p 0 + b, p 1 + c]

private theorem stretch_zero (p : ℝ²) : stretch a b c p 0 = a * p 0 + b := rfl

private theorem stretch_one (p : ℝ²) : stretch a b c p 1 = p 1 + c := rfl

private theorem stretch_lt (ha : 0 < a) {p q : ℝ²} :
    stretch a b c p 0 < stretch a b c q 0 ↔ p 0 < q 0 := by
  rw [stretch_zero, stretch_zero, add_lt_add_iff_right, mul_lt_mul_iff_of_pos_left ha]

private theorem stretch_injective (ha : 0 < a) : Function.Injective (stretch a b c) := by
  intro p q h
  have h0 := congrArg (fun p : ℝ² => p 0) h
  have h1 := congrArg (fun p : ℝ² => p 1) h
  simp only [stretch_zero, stretch_one, add_left_inj, mul_right_inj' ha.ne'] at h0 h1
  ext i
  fin_cases i
  exacts [h0, h1]

private theorem signedArea_stretch (p q r : ℝ²) :
    signedArea (stretch a b c p) (stretch a b c q) (stretch a b c r) = a * signedArea p q r := by
  simp only [signedArea, stretch_zero, stretch_one]
  ring

variable [DecidableEq ℝ²]

private theorem leftCount_stretch (ha : 0 < a) (p : ℝ²) :
    leftCount (X.image (stretch a b c)) (stretch a b c p) = leftCount X p := by
  rw [leftCount, filter_image, card_image_of_injective _ (stretch_injective ha)]
  simp only [stretch_lt ha, leftCount]

private theorem oddPoints_stretch (ha : 0 < a) :
    oddPoints (X.image (stretch a b c)) = (oddPoints X).image (stretch a b c) := by
  rw [oddPoints, filter_image]
  simp only [leftCount_stretch ha, oddPoints]

private theorem evenPoints_stretch (ha : 0 < a) :
    evenPoints (X.image (stretch a b c)) = (evenPoints X).image (stretch a b c) := by
  rw [evenPoints, filter_image]
  simp only [leftCount_stretch ha, evenPoints]

private theorem HighAbove.stretch (ha : 0 < a) (h : HighAbove U L) :
    HighAbove (U.image (stretch a b c)) (L.image (stretch a b c)) where
  injOn := by
    rw [coe_image, coe_image, ← Set.image_union]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h0
    simp only [stretch_zero, add_left_inj, mul_right_inj' ha.ne'] at h0
    rw [h.injOn hp hq h0]
  signedArea_neg := by
    simp only [forall_mem_image, stretch_lt ha, signedArea_stretch]
    exact fun p hp q hq hpq y hy => mul_neg_of_pos_of_neg ha (h.signedArea_neg p hp q hq hpq y hy)
  signedArea_pos := by
    simp only [forall_mem_image, stretch_lt ha, signedArea_stretch]
    exact fun p hp q hq hpq y hy => mul_pos ha (h.signedArea_pos p hp q hq hpq y hy)

private theorem IsHorton.stretch (ha : 0 < a) (h : IsHorton H) :
    IsHorton (H.image (stretch a b c)) := by
  induction h with
  | of_card_le_one h => exact .of_card_le_one (card_image_le.trans h)
  | of_parts h _ _ h2 h3 h4 =>
    refine .of_parts (by rwa [card_image_of_injective _ (stretch_injective ha)])
      (evenPoints_stretch ha ▸ h3) (oddPoints_stretch ha ▸ h4) ?_
    rw [evenPoints_stretch ha, oddPoints_stretch ha]
    exact h2.imp (·.stretch ha) (·.stretch ha)

/-- **A vertical translate lies high above.** If no two points of the disjoint sets `U` and `L` have
the same first coordinate, then the translate of `U` by `(0, h)` lies high above `L`, for some `h`.
-/
theorem exists_highAbove (h : Set.InjOn (fun p : ℝ² => p 0) (U ∪ L : Set ℝ²))
    (hd : Disjoint U L) : ∃ h : ℝ, HighAbove (U.image fun p => !₂[p 0, p 1 + h]) L := by
  have hlin {a b : ℝ} (ha : 0 < a) : ∀ᶠ T : ℝ in Filter.atTop, b < T * a := by
    filter_upwards [Filter.eventually_gt_atTop (b / a)] with T hT
    exact (div_lt_iff₀ ha).1 hT
  obtain ⟨T, hT1, hT2⟩ : ∃ T : ℝ,
      (∀ p ∈ U, ∀ q ∈ U, ∀ y ∈ L, p 0 < q 0 → signedArea p q y < T * (q 0 - p 0)) ∧
      ∀ p ∈ L, ∀ q ∈ L, ∀ x ∈ U, p 0 < q 0 → -signedArea p q x < T * (q 0 - p 0) := by
    refine Filter.Eventually.exists (f := Filter.atTop) (Filter.Eventually.and ?_ ?_) <;>
    · simp only [Filter.eventually_all_finset, Filter.eventually_imp_distrib_left]
      exact fun p _ q _ y _ h => hlin (sub_pos.2 h)
  refine ⟨T, ⟨?_, ?_, ?_⟩⟩
  · have hUL {p q : ℝ²} (hp : p ∈ U) (hq : q ∈ L) : p 0 ≠ q 0 := fun h0 =>
      disjoint_left.1 hd hp (h (Or.inl hp) (Or.inr hq) h0 ▸ hq)
    rintro p (hp | hp) q (hq | hq) h0
    · obtain ⟨p, hp', rfl⟩ := mem_image.1 (mem_coe.1 hp)
      obtain ⟨q, hq', rfl⟩ := mem_image.1 (mem_coe.1 hq)
      rw [h (Or.inl hp') (Or.inl hq') h0]
    · obtain ⟨p, hp', rfl⟩ := mem_image.1 (mem_coe.1 hp)
      exact absurd (show p 0 = q 0 from h0) (hUL hp' hq)
    · obtain ⟨q, hq', rfl⟩ := mem_image.1 (mem_coe.1 hq)
      exact absurd (show q 0 = p 0 from h0.symm) (hUL hq' hp)
    · exact h (Or.inr hp) (Or.inr hq) h0
  · simp only [forall_mem_image]
    intro p hp q hq hpq y hy
    have h1 := hT1 p hp q hq y hy hpq
    have h2 : signedArea !₂[p 0, p 1 + T] !₂[q 0, q 1 + T] y =
        signedArea p q y - T * (q 0 - p 0) := by
      simp only [signedArea, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [h2]
    linarith
  · simp only [forall_mem_image]
    intro p hp q hq hpq x hx
    have h1 := hT2 p hp q hq x hx hpq
    have h2 : signedArea p q !₂[x 0, x 1 + T] = signedArea p q x + T * (q 0 - p 0) := by
      simp only [signedArea, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [h2]
    linarith

end Maps

/-- **Existence of Horton sets** (J. D. Horton, *Sets with no empty convex 7-gons*, 1983), with the
points on given vertical lines. For every `n` there are numbers `y 0, y 1, …` such that the points
`(i, y i)`, `i < n`, form a Horton set. -/
theorem exists_isHorton_image [DecidableEq ℝ²] (n : ℕ) :
    ∃ y : ℕ → ℝ, IsHorton ((range n).image fun i : ℕ => (!₂[(i : ℝ), y i] : ℝ²)) := by
  have hmono (y : ℕ → ℝ) : StrictMono fun i : ℕ => (!₂[(i : ℝ), y i] : ℝ²) 0 := fun i j hij =>
    show (i : ℝ) < j by exact_mod_cast hij
  have hinj (y : ℕ → ℝ) : Function.Injective fun i : ℕ => (!₂[(i : ℝ), y i] : ℝ²) := fun i j h =>
    (hmono y).injective (congrArg (fun p : ℝ² => p 0) h)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases le_or_gt n 1 with hn | hn
    · exact ⟨0, .of_card_le_one (card_image_le.trans (by simpa using hn))⟩
    obtain ⟨y₁, h1⟩ := ih ((n + 1) / 2) (by omega)
    obtain ⟨y₂, h2⟩ := ih (n / 2) (by omega)
    -- the points with odd numbers, and the others before the translation
    let y : ℕ → ℝ := fun i => if Even i then y₁ (i / 2) else y₂ (i / 2)
    set L : Finset ℝ² := ({i ∈ range n | Even i}).image fun i : ℕ => (!₂[(i : ℝ), y i] : ℝ²)
      with hL
    set U : Finset ℝ² := ({i ∈ range n | Odd i}).image fun i : ℕ => (!₂[(i : ℝ), y i] : ℝ²)
      with hU
    have hL' : IsHorton L := by
      convert h1.stretch (a := 2) (b := 0) (c := 0) two_pos using 1
      rw [hL, image_image]
      ext p
      simp only [mem_image, mem_filter, mem_range, Function.comp_apply]
      constructor
      · rintro ⟨i, ⟨hi, j, rfl⟩, rfl⟩
        refine ⟨j, by omega, ?_⟩
        have : (j + j) / 2 = j := by omega
        ext k
        fin_cases k <;> simp [stretch, y, this, two_mul]
      · rintro ⟨j, hj, rfl⟩
        refine ⟨j + j, ⟨by omega, j, rfl⟩, ?_⟩
        have : (j + j) / 2 = j := by omega
        ext k
        fin_cases k <;> simp [stretch, y, this, two_mul]
    have hU' : IsHorton U := by
      convert h2.stretch (a := 2) (b := 1) (c := 0) two_pos using 1
      rw [hU, image_image]
      ext p
      simp only [mem_image, mem_filter, mem_range, Function.comp_apply]
      have h (j : ℕ) : ¬ Even (2 * j + 1) := by simp
      have h' (j : ℕ) : (2 * j + 1) / 2 = j := by omega
      constructor
      · rintro ⟨i, ⟨hi, j, rfl⟩, rfl⟩
        refine ⟨j, by omega, ?_⟩
        ext k
        fin_cases k <;> simp [stretch, y, h', h]
      · rintro ⟨j, hj, rfl⟩
        refine ⟨2 * j + 1, ⟨by omega, j, rfl⟩, ?_⟩
        ext k
        fin_cases k <;> simp [stretch, y, h', h]
    have hcoord : ∀ p ∈ (U ∪ L : Set ℝ²), ∃ i : ℕ, p = !₂[(i : ℝ), y i] := by
      rintro p (hp | hp) <;> obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hp) <;> exact ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := exists_highAbove (U := U) (L := L)
      (by
        intro p hp q hq h0
        obtain ⟨i, rfl⟩ := hcoord p hp
        obtain ⟨j, rfl⟩ := hcoord q hq
        rw [(hmono y).injective h0])
      (by
        rw [disjoint_left]
        rintro p hp hp'
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
        obtain ⟨j, hj, h0⟩ := mem_image.1 hp'
        rw [hinj y h0] at hj
        exact Nat.not_even_iff_odd.2 (mem_filter.1 hi).2 (mem_filter.1 hj).2)
    let z : ℕ → ℝ := fun i => if Even i then y i else y i + c
    have e1 : oddPoints ((range n).image fun i : ℕ => (!₂[(i : ℝ), z i] : ℝ²)) = L := by
      rw [oddPoints_image n (hmono z), hL]
      exact image_congr fun i hi => by simp [z, (mem_filter.1 (mem_coe.1 hi)).2]
    have e2 : evenPoints ((range n).image fun i : ℕ => (!₂[(i : ℝ), z i] : ℝ²)) =
        U.image fun p => !₂[p 0, p 1 + c] := by
      rw [evenPoints_image n (hmono z), hU, image_image]
      exact image_congr fun i hi => by
        simp [z, Nat.not_even_iff_odd.2 (mem_filter.1 (mem_coe.1 hi)).2]
    refine ⟨z, .of_parts (by rwa [card_image_of_injective _ (hinj z), card_range]) (e2 ▸ ?_)
      (e1 ▸ hL') (Or.inr (by rwa [e1, e2]))⟩
    convert hU'.stretch (a := 1) (b := 0) (c := c) one_pos using 1
    refine image_congr fun p _ => ?_
    simp only [stretch, one_mul, add_zero]

/-- **Existence of Horton sets** (J. D. Horton, *Sets with no empty convex 7-gons*, 1983). For every
`n` there is a Horton set with `n` points. J. Matoušek, *Lectures on Discrete Geometry*,
Lemma 3.2.3. -/
theorem exists_isHorton_card_eq (n : ℕ) : ∃ H : Finset ℝ², #H = n ∧ IsHorton H := by
  classical
  obtain ⟨y, hy⟩ := exists_isHorton_image n
  refine ⟨_, ?_, hy⟩
  rw [card_image_of_injective, card_range]
  intro i j h
  have h0 : (i : ℝ) = j := congrArg (fun p : ℝ² => p 0) h
  exact_mod_cast h0

end TopComb.ConvexPosition

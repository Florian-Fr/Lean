module

public import TopComb.Pyramid.Reflection

/-!
# The closed-band support of a level-set interval

Position 2i is a regular level and position 2i+1 is the slab to its
right. An even endpoint represents an open end at a critical value.
Once both open ends are strictly inside the band the class occurs one
degree higher. All positions are retained with multiplicity.
-/

@[expose] public section

noncomputable section

open Module
open scoped Classical

universe u

namespace TopComb.Pyramid

/-- One occurrence of a bar in the original level-set zigzag. -/
structure Bar where
  /-- Homological degree. -/
  degree : ℕ
  /-- First occupied position. -/
  first : ℕ
  /-- Last occupied position. -/
  last : ℕ
  valid : first ≤ last

namespace Bar

variable (x : Bar) {i j l r p : ℕ}

/-- Support in the homology of the band between regular levels i and j. -/
def atBand (p i j : ℕ) : Prop :=
  (p = x.degree ∧ x.first ≤ 2*j ∧ 2*i ≤ x.last ∧
    (x.first % 2 = 1 ∨ x.first ≤ 2*i) ∧ (x.last % 2 = 1 ∨ 2*j ≤ x.last)) ∨
  (p = x.degree+1 ∧ x.first % 2 = 0 ∧ x.last % 2 = 0 ∧ 2*i < x.first ∧ x.last < 2*j)

theorem thin (h : i ≤ j) (g : j ≤ i+1) :
    x.atBand p i j ↔ p = x.degree ∧ x.first ≤ i+j ∧ i+j ≤ x.last := by
  have := x.valid
  unfold atBand
  grind

theorem convex {a b : ℕ} (ha : a ≤ i) (hb : j ≤ b) (hl : l ≤ a) (hr : b ≤ r)
    (hs : x.atBand p i j) (ht : x.atBand p l r) : x.atBand p a b := by
  unfold atBand at *
  grind

theorem shared (_h : i < j)
    (hs : x.atBand p i j) (ht : x.atBand p (i+1) (j+1)) : x.atBand p (i+1) j := by
  have := x.valid
  unfold atBand at *
  grind

theorem isolated (_h : i < j) :
    (x.atBand p (i+1) j ∧ ¬ x.atBand p i j ∧ ¬ x.atBand p (i+1) (j+1)) ↔
    (p = x.degree ∧ x.first = 2*(i+1) ∧ x.last = 2*j) := by
  have := x.valid
  unfold atBand
  grind

theorem fresh (hs : p = x.degree) (ha : x.first = 2*(i+1))
    (hb : x.last = 2*j) :
    ¬ (x.atBand (p+1) i j ∨ x.atBand (p+1) (i+1) (j+1)) := by
  unfold atBand
  grind

theorem rule (h : i < j) :
    x.atBand p i (j+1) ↔
      ((x.atBand p i j ∨ x.atBand p (i+1) (j+1)) ∧
      (x.atBand p (i+1) j → x.atBand p i j ∧ x.atBand p (i+1) (j+1))) ∨
      (p = x.degree+1 ∧ x.first = 2*(i+1) ∧ x.last = 2*j) := by
  have := x.valid
  by_cases hp : p = x.degree
  · have hq : p ≠ x.degree + 1 := by omega
    simp only [atBand,hp,true_and]
    grind
  by_cases hq : p = x.degree+1
  · simp only [atBand,hq,true_and]
    grind
  simp [atBand,hp,hq]

end Bar

end TopComb.Pyramid

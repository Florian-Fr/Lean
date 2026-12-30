module

public import TopComb.Pyramid.Pattern

/-!
# The four extended persistence intervals of a level-set bar

The first n+1 positions traverse the lower sets. The next n+1
positions traverse the upper pairs in reverse order. The two copies
of the top cut encode the same stage. In this indexing the extended
supports are half-open intervals.
-/

@[expose] public section

noncomputable section

open Module
open scoped Classical

universe u

namespace TopComb.Pyramid

namespace Bar

variable (x : Bar) {n i p : ℕ}

/-- An interval in the sweep avoids both exterior empty levels. -/
def Interior (n : ℕ) := 0 < x.first ∧ x.last < 2*n

/-- First critical index represented by the bar. -/
def low := (x.first+1)/2

/-- Last critical index represented by the bar. -/
def high := x.last/2+1

/-- Open left endpoints raise the homology degree by one. -/
def shifted := if x.first % 2 = 0 then x.degree+1 else x.degree

/-- Birth in the ordinary or relative half of the extended sequence. -/
def start (n : ℕ) :=
  if x.first % 2 = 1 then x.low
  else if x.last % 2 = 0 then x.high else 2*n+2-x.high

/-- First position after the extended interval. -/
def stop (n : ℕ) :=
  if x.first % 2 = 0 then 2*n+2-x.low
  else if x.last % 2 = 1 then 2*n+2-x.high else x.high

/-- Fold an endpoint back to the critical-level scale. -/
def fold (n t : ℕ) := if t ≤ n then t else 2*n+2-t

theorem ordered (h : x.Interior n) :
    1 ≤ x.low ∧ x.low ≤ x.high ∧ x.high ≤ n ∧
      0 < x.start n ∧ x.start n < x.stop n ∧ x.stop n ≤ 2*n+1 := by
  have := x.valid
  unfold Interior at h
  unfold start stop low high
  split_ifs <;> omega

theorem fold_endpoints (h : x.Interior n) :
    min (fold n (x.start n)) (fold n (x.stop n)) = x.low ∧
    max (fold n (x.start n)) (fold n (x.stop n)) = x.high := by
  have := x.valid
  unfold Interior at h
  unfold fold start stop low high
  split_ifs <;> omega

/-- The half-open interval indexed by the same occurrence. -/
def present (n p t : ℕ) := p = x.shifted ∧ x.start n ≤ t ∧ t < x.stop n

theorem ordinary (h : x.Interior n) (hi : i ≤ n) :
    x.atBand p 0 i ↔ x.present n p i := by
  have := x.valid
  unfold Interior at h
  unfold atBand present shifted start stop low high
  split_ifs <;> omega

end Bar

end TopComb.Pyramid

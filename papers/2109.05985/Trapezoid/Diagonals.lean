module

public import Trapezoid.Defs
public import Mathlib.Analysis.Convex.Segment

@[expose] public section

/-! # The intersecting-diagonals interpretation of the chord identity -/

namespace Trapezoid

/-- Equation (1). Positive parallel chords force the two open diagonals to
meet, with the same ratio of positive weights on both diagonals. -/
theorem parallel_chords_openDiagonals {n : ℕ} {u v x y : E n} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (h : s • (u-v) = t • (x-y)) :
    (s/(s+t)) • u + (t/(s+t)) • y = (s/(s+t)) • v + (t/(s+t)) • x ∧
      (openSegment ℝ u y ∩ openSegment ℝ v x).Nonempty := by
  have hst : 0 < s+t := add_pos hs ht
  have balance : s • u + t • y = s • v + t • x := by
    calc
      _ = s • (u-v) + (s • v + t • y) := by rw [smul_sub]; abel
      _ = _ := by rw [h, smul_sub]; abel
  let a := s/(s+t)
  let b := t/(s+t)
  have ha : 0 < a := div_pos hs hst
  have hb : 0 < b := div_pos ht hst
  have hab : a+b = 1 := by dsimp [a,b]; field_simp
  have he : a • u + b • y = a • v + b • x := by
    have hh := congrArg (fun z : E n => (s+t)⁻¹ • z) balance
    simpa [a,b,smul_add,smul_smul,div_eq_mul_inv,mul_comm] using hh
  exact ⟨he, a • u + b • y, ⟨a,b,ha,hb,hab,rfl⟩, ⟨a,b,ha,hb,hab,he.symm⟩⟩

end Trapezoid

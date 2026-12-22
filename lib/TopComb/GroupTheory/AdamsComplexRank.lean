module

public import TopComb.GroupTheory.AbelianSmith
public import TopComb.GroupTheory.ComplexDimensions
public import TauCeti.RepresentationTheory.BaseChange

/-!
# Complexification and the common denominator for complex dimensions

Scalar extension preserves each fixed dimension in characteristic zero.
Complexification therefore transfers the real common denominator for
Borel–Smith functions on nilpotent groups to complex representations.
-/

@[expose] public section

noncomputable section

open TauCeti
open scoped Classical

namespace TopComb.BorelSmith

universe u

variable {G : Type*} [Group G] [Fintype G]
variable {K : Type u} [Field K] [CharZero K] (L : Type u) [Field L] [CharZero L] [Algebra K L]

/-- Scalar extension preserves all fixed dimensions. -/
theorem dim_baseChange (V : FDRep K G) :
    dim L G (SplitK0.of (FDRep.of (Representation.baseChange L V.ρ))) =
      dim K G (SplitK0.of V) := by
  ext H
  apply Int.cast_injective (α := L)
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := L) |>.mpr (Nat.card_pos (α := H)).ne')
  have h := congrArg (algebraMap K L) (sum_character (SplitK0.of V : repRing K G) H)
  rw [map_sum, map_mul, map_natCast, map_intCast, repRingCharacter_of] at h
  rw [← sum_character, repRingCharacter_of, FDRep.character_baseChange]
  exact h

/-- Extending the field preserves realizability by virtual representations. -/
theorem dimensions_le_baseChange : dimensions K G ≤ dimensions L G := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨V, W, rfl⟩ := SplitK0.exists_eq_sub x
  refine ⟨SplitK0.of (FDRep.of (Representation.baseChange L V.ρ)) -
    SplitK0.of (FDRep.of (Representation.baseChange L W.ρ)), ?_⟩
  rw [map_sub, map_sub, dim_baseChange, dim_baseChange]

/-- Extending the field preserves realizability by actual representations. -/
theorem effectiveDimensions_le_baseChange :
    effectiveDimensions K G ≤ effectiveDimensions L G := by
  rintro _ ⟨V, rfl⟩
  exact ⟨_, dim_baseChange L V⟩

/-- One positive multiple works simultaneously for all Borel–Smith functions
on a fixed finite nilpotent group, with dimensions counted over ℂ. -/
theorem common_multiple_complex (G : Type*) [Group G] [Fintype G] [Group.IsNilpotent G] :
    ∃ n : ℕ, 0 < n ∧ ∀ f ∈ functions G, ∃ x : repRing ℂ G, dim ℂ G x = n • f := by
  obtain ⟨n, hn, h⟩ := common_multiple G
  exact ⟨n, hn, fun f hf => dimensions_le_baseChange (K := ℝ) (G := G) ℂ (h f hf)⟩

end TopComb.BorelSmith

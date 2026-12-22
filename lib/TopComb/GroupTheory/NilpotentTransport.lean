module

public import TopComb.GroupTheory.ComplexDimensions
public import TauCeti.RepresentationTheory.RepresentationRing.Restriction

/-!
# Transport of dimension functions

For the realization argument for nilpotent groups in tom Dieck III §5,
pull back a dimension table along a group isomorphism and pass from
virtual complex representations to virtual real representations.
Both steps work for arbitrary finite groups.
-/

@[expose] public section

namespace TopComb.BorelSmith

open TauCeti
open scoped Classical

/-- Pullback along a group isomorphism preserves virtual dimension functions. -/
theorem dimensions_map_equiv {k : Type*} [Field k] [CharZero k]
    {G A : Type*} [Group G] [Group A] [Fintype G] [Fintype A]
    (e : G ≃* A) {f : Subgroup A → ℤ} (hf : f ∈ dimensions k A) :
    (fun H : Subgroup G => f (H.map e.toMonoidHom)) ∈ dimensions k G := by
  obtain ⟨x, rfl⟩ := hf
  refine ⟨repRingRes k e.toMonoidHom x, funext fun H => ?_⟩
  apply Int.cast_injective (α := k)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne')
  rw [← sum_character, ← sum_character_map x e.toMonoidHom e.injective]
  exact Finset.sum_congr rfl fun g _ => repRingCharacter_repRingRes_apply e.toMonoidHom x g

/-- Realification doubles every fixed dimension of a virtual complex representation. -/
theorem complex_dimensions_real {G : Type*} [Group G] [Fintype G]
    {f : Subgroup G → ℤ} (hf : f ∈ dimensions ℂ G) :
    (2 : ℤ) • f ∈ dimensions ℝ G := by
  obtain ⟨x, rfl⟩ := hf
  obtain ⟨V, W, rfl⟩ := SplitK0.exists_eq_sub x
  rw [map_sub, smul_sub]
  exact (dimensions ℝ G).sub_mem
    (effectiveDimensions_le ℝ G (complex_realification V))
    (effectiveDimensions_le ℝ G (complex_realification W))

end TopComb.BorelSmith

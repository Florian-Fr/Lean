module

public import TopComb.SquareBraids.Mappings

/-!
# The right-angled group of Proposition 7.1

The words in (27) present the right-angled Artin group on the
complement of the path. The assertion holds for the indicated
swaps for any number of generators.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

variable {A : Type u} [Group A] {m φ i j : ℕ} {g h : ℕ → A}

theorem backward_forward :
    (backward φ m).comp (forward φ m) = MonoidHom.id (Gens φ m) := by
  apply PresentedGroup.ext
  intro j
  have he : left φ m j.val = PresentedGroup.of j := by rw [left,letter_apply]; rfl
  rw [MonoidHom.comp_apply,MonoidHom.id_apply,← he,forward_apply _ j.property.1 j.property.2,
    map_encode (backward φ m) backward_apply j.property.1 j.property.2,encode_decode]

theorem forward_backward :
    (forward φ m).comp (backward φ m) = MonoidHom.id (RightAngled m) := by
  apply PresentedGroup.ext
  intro j
  have he : right m j.val = PresentedGroup.of j := by rw [right,letter_apply]; rfl
  rw [MonoidHom.comp_apply,MonoidHom.id_apply,← he,backward_apply _ j.property.1 j.property.2,
    map_decode (forward φ m) forward_apply j.property.1 j.property.2,decode_encode]

/-- The group isomorphism of Proposition 7.1, with explicit inverse. -/
def change (φ m : ℕ) : Gens φ m ≃* RightAngled m :=
  (forward φ m).toMulEquiv (backward φ m) backward_forward forward_backward

/-- In the paper's parameters φ = n−p and m = n−1. -/
def presentation (p n : ℕ) : Gens (n-p) (n-1) ≃* RightAngled (n-1) :=
  change (n-p) (n-1)

theorem presentation_apply (p n : ℕ) (j : Index (n-1)) :
    presentation p n (PresentedGroup.of j) = encode (n-p) (right (n-1)) j.val := by
  have h := forward_apply (φ := n-p) j.val j.property.1 j.property.2
  rw [left,letter_apply] at h
  exact h

end TopComb.SquareBraids

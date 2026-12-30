module

public import TopComb.BoundaryZigzag.Corners
public import Mathlib.Basic.Finite.Sum

/-!
# The boundary cap

Definitions 3.5 and 3.7 of arXiv:2111.15058. The boundary poset has a separate
vertex for each occurrence in the path. The two zigzags meet along one arrow
from the leftmost minimal point to the leftmost maximal point. Even when the two
grid points coincide, the poset has distinct vertices.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace TopComb.BoundaryZigzag

variable (I : Interval)

/-- The positions in the boundary cap, equation (8) of arXiv:2111.15058. -/
inductive Vertex
  /-- Minimal point of the interval. -/
  | low (a : I.lower.Corner)
  /-- Join of consecutive minimal points. -/
  | join (d : I.lower.Gap)
  /-- Maximal point of the interval. -/
  | high (a : I.upper.Corner)
  /-- Meet of consecutive maximal points. -/
  | meet (d : I.upper.Gap)

namespace Vertex

instance : Nonempty (Vertex I) := ⟨low I.lower.first⟩

instance : Finite (Vertex I) := by
  let f : (I.lower.Corner ⊕ I.lower.Gap) ⊕ (I.upper.Corner ⊕ I.upper.Gap) → Vertex I :=
    Sum.elim (Sum.elim low join) (Sum.elim high meet)
  apply Finite.of_surjective f
  rintro (a | d | b | e)
  · exact ⟨.inl (.inl a), rfl⟩
  · exact ⟨.inl (.inr d), rfl⟩
  · exact ⟨.inr (.inl b), rfl⟩
  · exact ⟨.inr (.inr e), rfl⟩

variable {I}

/-- The alternating arrows and identities in equation (8) of arXiv:2111.15058. -/
inductive Rel : Vertex I → Vertex I → Prop
  | refl (v) : Rel v v
  | lowLeft (d : I.lower.Gap) : Rel (low d.left) (join d)
  | lowRight (d : I.lower.Gap) : Rel (low d.right) (join d)
  | highLeft (e : I.upper.Gap) : Rel (meet e) (high e.left)
  | highRight (e : I.upper.Gap) : Rel (meet e) (high e.right)
  | bridge : Rel (low I.lower.first) (high I.upper.first)

instance : PartialOrder (Vertex I) where
  le := Rel
  le_refl := Rel.refl
  le_trans _ _ _ h h' := by cases h <;> cases h' <;> constructor
  le_antisymm _ _ h h' := by cases h <;> cases h'; rfl

/-- The alternating path is connected by comparabilities. -/
instance : CategoryTheory.IsConnected (Vertex I) := by
  apply CategoryTheory.IsConnected.of_constant_of_preserves_morphisms
  intro α f h
  have he {a b : Vertex I} (hab : Rel a b) := h (homOfLE (show a ≤ b from hab))
  have hl (a : I.lower.Corner) : f (low a) = f (low I.lower.first) :=
    Grid.eq_of_adjacent (fun _ ↦ True) (fun _ _ _ _ ↦ trivial) (fun c _ ↦ f (low c))
      (fun d _ _ ↦ (he (.lowLeft d)).trans (he (.lowRight d)).symm) a _ trivial trivial
  have hr (a : I.upper.Corner) : f (high a) = f (high I.upper.first) :=
    Grid.eq_of_adjacent (fun _ ↦ True) (fun _ _ _ _ ↦ trivial) (fun c _ ↦ f (high c))
      (fun d _ _ ↦ (he (.highLeft d)).symm.trans (he (.highRight d))) a _ trivial trivial
  have hall : ∀ a, f a = f (high I.upper.first) := by
    rintro (a | d | b | e)
    · exact (hl a).trans (he .bridge)
    · exact (he (.lowLeft d)).symm.trans ((hl _).trans (he .bridge))
    · exact hr b
    · exact (he (.highLeft e)).trans (hr _)
  exact fun a b ↦ (hall a).trans (hall b).symm

/-- Evaluation of a position in the grid, equation (9) of arXiv:2111.15058. -/
def point : Vertex I → I.carrier
  | low a => a.val
  | join d => d.peak
  | high b => OrderDual.ofDual b.val
  | meet e => OrderDual.ofDual e.peak

theorem monotone_point : Monotone (point (I := I)) := by
  intro v w h
  change Rel v w at h
  cases h with
  | refl => exact le_rfl
  | lowLeft d => exact d.left_le
  | lowRight d => exact d.right_le
  | highLeft e => exact e.left_le
  | highRight e => exact e.right_le
  | bridge => exact I.first_le

end Vertex

/-- The order-preserving map from the boundary zigzag to the interval,
Definition 3.7 of arXiv:2111.15058. -/
def boundary : Vertex I ⥤ I.carrier := Vertex.monotone_point.functor

end TopComb.BoundaryZigzag

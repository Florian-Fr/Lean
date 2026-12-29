module

public import TopComb.Corridor.Dual

/-!
# The colored facets over a corridor, arXiv:1603.06238, §3

The two distinguished vertices at a level have the same color.
At the ends they coincide and both colors occur.
-/

@[expose] public section
noncomputable section
namespace TopComb.Corridor
open Finset

variable {V : Type} [DecidableEq V]

/-- Give each vertex of a face one color. -/
def paint (Q : Finset V) (f : V → Bool) := Q.image fun x => (x,f x)

@[simp] theorem mem_paint {Q : Finset V} {f : V → Bool} {x : V} {c : Bool} :
    (x,c) ∈ paint Q f ↔ x ∈ Q ∧ f x = c := by simp [paint]

@[simp] theorem card_paint (Q : Finset V) (f : V → Bool) : #(paint Q f) = #Q :=
  card_image_of_injective Q (fun _ _ h => congrArg Prod.fst h)

@[simp] theorem image_paint (Q : Finset V) (f : V → Bool) : (paint Q f).image Prod.fst = Q := by
  rw [paint,image_image]
  exact image_id

theorem paint_insert (Q : Finset V) (f : V → Bool) (x : V) :
    paint (insert x Q) f = insert (x,f x) (paint Q f) := image_insert ..

theorem paint_eq {Q : Finset V} {f g : V → Bool} (h : ∀ x ∈ Q, f x = g x) :
    paint Q f = paint Q g := image_congr fun x hx => by rw [h x hx]

/-- The freely colored vertices and the distinguished pair of a level. -/
structure Layer (V : Type) where
  /-- The freely colored vertices. -/
  core : Finset V
  /-- The vertex on the entrance side. -/
  x : V
  /-- The vertex on the exit side. -/
  y : V
  hx : x ∉ core
  hy : y ∉ core

namespace Layer
variable (B : Layer V)

/-- Projection of the entrance ridge. -/
def left := insert B.x B.core
/-- Projection of the exit ridge. -/
def right := insert B.y B.core
/-- Projection of the whole facet. -/
def support := insert B.x (insert B.y B.core)

/-- Color of the second distinguished vertex. -/
def mate (c : Bool) := if B.x = B.y then !c else c

@[simp] theorem mate_mate (c) : B.mate (B.mate c) = c := by simp [mate]; split <;> simp_all

/-- A facet of this level. -/
def face (f : V → Bool) (c : Bool) : Finset (V × Bool) :=
  insert (B.x,c) (insert (B.y,B.mate c) (paint B.core f))

/-- Membership among the facets of this level. -/
def Has (A : Finset (V × Bool)) := ∃ f c, B.face f c = A

theorem diff (c) : (B.x,c) ≠ (B.y,B.mate c) := by
  by_cases h : B.x = B.y <;> simp [mate,h]

@[simp] theorem card_face (f c) : #(B.face f c) = #B.core + 2 := by
  unfold face
  rw [card_insert_of_notMem,card_insert_of_notMem,card_paint]
  · simp [B.hy]
  · rw [mem_insert]
    exact not_or.mpr ⟨B.diff _,by simp [B.hx]⟩

theorem proj {B : Layer V} {A} (h : B.Has A) : A.image Prod.fst = B.support := by
  obtain ⟨f,c,rfl⟩ := h
  simp [support,face]

theorem on_core {x} (hx : x ∈ B.core) (f c t) :
    (x,t) ∈ B.face f c ↔ f x = t := by
  have h₁ : x ≠ B.x := fun e => B.hx (e ▸ hx)
  have h₂ : x ≠ B.y := fun e => B.hy (e ▸ hx)
  simp [face,h₁,h₂,hx]

theorem double {B : Layer V} {A} (h : B.Has A) {x : V} {c e : Bool}
    (hc : (x,c) ∈ A) (he : (x,e) ∈ A) (hne : c ≠ e) : B.x = x ∧ B.y = x := by
  obtain ⟨f,t,rfl⟩ := h
  simp [face] at hc he
  have h₁ := B.hx
  have h₂ := B.hy
  grind

/-- Reversing the corridor exchanges the two sides. -/
def rev : Layer V := ⟨B.core,B.y,B.x,B.hy,B.hx⟩

theorem rev_face (f c) : B.rev.face f (B.mate c) = B.face f c := by
  have hm : B.rev.mate = B.mate := by funext s; simp [mate,rev,eq_comm]
  rw [face,hm,mate_mate,face,insert_comm]
  rfl

theorem rev_has {A} : B.rev.Has A ↔ B.Has A := by
  constructor
  · rintro ⟨f,c,rfl⟩
    exact ⟨f,B.mate c,by rw [← B.rev_face,mate_mate]⟩
  · rintro ⟨f,c,rfl⟩
    exact ⟨f,B.mate c,B.rev_face f c⟩

end Layer
end TopComb.Corridor

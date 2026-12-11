module

public import TopologicalFLM.ClosureOutput

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms
open TopComb

open Table
variable {F C : Type} [Field F]

variable {A : Table F} {o : Ops F C} {D r : ℕ}

variable {V : Type} [DecidableEq V] [Fintype V] (K : AbstractSimplicialComplex V)

theorem Hom.truncation {B : Table F} (t : A.Hom B) (h : A.Truncates r D)
    (hi : ∀ d,Function.Surjective (t.induced r 1 d)) : B.Truncates r D := by
  intro d hd y hy
  obtain ⟨x,hx⟩ := hi d ⟨y,hy⟩
  have h' : t.f d x.val = y := congrArg Subtype.val hx
  rw [←h',h d hd x.val x.2,map_zero]

/-- B presents A's generated algebra up to the explicit multiplicative
linear isomorphism t. The grid stores a basis in every degree, and
entry returns the structure constants in these bases. -/
def Presentation {A B : Table F} (t : A.Hom B) (r D : ℕ) (o : Ops F C) (g : Grid C D) :=
  (∀ k d, Function.Bijective (t.induced r k d)) ∧
  (∃ w : Reads B o D,(∀ d,sp w.v d (get g 1 d) = B.space r 1 d ∧ independent w.v d (get g 1 d)) ∧
    w.TableCorrect g) ∧ Maximum (A.Nonvanishing r) (Ops.lengthOut g)

theorem present {B : Table F} (t : A.Hom B) (hi : ∀ k d,Function.Bijective (t.induced r k d))
    (hu : B.Unital) (w : Reads B o D) (hp : 0 < D) (h : A.Truncates r D) : Presentation t r D o (o.answer r D) := by
  have ht := Hom.truncation t h (fun d => (hi _ d).2)
  refine ⟨hi,⟨w,?_,w.entries hu hp ht⟩,?_⟩
  · intro d
    by_cases e : d ≤ D
    · exact w.basis 1 d le_rfl hp e
    have z : B.space r 1 d = ⊥ := by
      apply le_bot_iff.mp
      intro x hx
      exact ht d (by omega) _ hx
    have emp : get (o.answer r D) 1 d = [] := by simp [get,e]
    have hs : vectors w.v d [] = ∅ := by ext;simp [vectors]
    rw [z,emp]
    have : IsEmpty (Fin ([] : List C).length) := Fin.isEmpty
    exact ⟨by simp [sp,hs],linearIndependent_empty_type⟩
  have eq : A.Nonvanishing r = B.Nonvanishing r := funext fun k => propext (t.nonvanishing (hi k))
  rw [eq];exact w.cupLength ht

variable (u : HF F K.Realization 0)
/-- The usual unit law for the restriction of the degree-zero constant 1. -/
def UnitInput := ∀ n,(coho (restrict (inclusion K n) F 0 u)).Unital

end TopologicalFLM.Algorithms

module

public import TopComb.Index.FlagComplex

@[expose] public section

/-!
# Signed labels of a family of sets

`Signed.Label I = I ⊕ I` with its sign flip, and the family of sets `S i` and `τ⁻¹(S i)` of a family
`S` and an involution `τ` (`Signed.family`, `Signed.data`).

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/CoverBound.lean`
(general part).
-/

noncomputable section
open Set Topology
namespace TopComb

namespace Signed
variable {I : Type*}
abbrev Label (I : Type*) := I ⊕ I
abbrev flip (I : Type*) := Equiv.sumComm I I
abbrev base : Label I → I := Sum.elim id id
theorem twice (i : Label I) : flip I (flip I i) = i := by cases i <;> rfl
instance [Nonempty I] : Nontrivial (Label I) :=
  ⟨Sum.inl (Classical.arbitrary I),Sum.inr (Classical.arbitrary I),by simp⟩

variable {X : Type*} {τ : X → X}
def family (S : I → Set X) (τ : X → X) : Label I → Set X := Sum.elim S (fun i => τ ⁻¹' S i)
theorem sheet (S : I → Set X) (hi : Function.Involutive τ) (i : Label I) (x : X) :
    τ x ∈ family S τ (flip I i) ↔ x ∈ family S τ i := by
  cases i <;> simp [family, hi x]

def Meets (S : I → Set X) (τ : X → X) (i j : Label I) :=
  ∃ x, x ∈ family S τ i ∧ x ∈ family S τ j

def data (S : I → Set X) (hi : Function.Involutive τ) (h : ∀ i x, x ∈ S i → τ x ∉ S i) :
    FlagComplex.Data (Label I) where
  R := Meets S τ
  s := flip I
  ss := twice
  symm := fun _ _ ⟨x,a,b⟩ => ⟨x,b,a⟩
  swap := by
    intro i j
    have he (i j : Label I) (hh : Meets S τ i j) : Meets S τ (flip I i) (flip I j) := by
      obtain ⟨x,a,b⟩ := hh
      exact ⟨τ x, (sheet S hi i x).mpr a, (sheet S hi j x).mpr b⟩
    constructor <;> intro hh <;> simpa only [twice] using he _ _ hh
  noPair := by rintro (i|i) ⟨x,a,b⟩; exact h _ _ a b; exact h _ _ b a

theorem both {S : I → Set X} (hi : Function.Involutive τ) {i j : Label I}
    (h : Meets S τ i j) (h' : Meets S τ i (flip I j)) :
    (∃ x, x ∈ S (base i) ∧ x ∈ S (base j)) ∧ (∃ y, y ∈ S (base i) ∧ τ y ∈ S (base j)) := by
  obtain ⟨x,a,b⟩ := h
  obtain ⟨y,c,d⟩ := h'
  rcases i with i|i <;> rcases j with j|j
  · exact ⟨⟨x,a,b⟩,⟨y,c,d⟩⟩
  · exact ⟨⟨y,c,d⟩,⟨x,a,b⟩⟩
  · exact ⟨⟨τ y,c,d⟩,⟨τ x,a,by rw [hi]; exact b⟩⟩
  · exact ⟨⟨τ x,a,b⟩,⟨τ y,c,by rw [hi]; exact d⟩⟩

end Signed

end TopComb

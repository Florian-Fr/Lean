module

public import TopComb.GridBouquet.Extension
public import TopComb.GridBouquet.Petals
public import TauCeti.Topology.Homotopy.Extension.Collapse

/-!
# A circle for each attached edge

Collapsing the core sends an edge to a single summand of the wedge.
The resulting quotient map is a homotopy equivalence for a contractible core.
-/

@[expose] public section

noncomputable section

open Topology unitInterval TauCeti
open scoped Classical

namespace TopComb.GridBouquet

variable {X α : Type} [TopologicalSpace X] {A : Set X} {e : α → C(I,X)}
variable [CompactSpace ↥A] [T2Space X] [Finite α]

variable [CompactSpace X] [ContractibleSpace ↥A]

theorem quotient (a : Attachment A e) :
    ∃ g : C(X,Bouquet α), IsQuotientMap g ∧
      ∀ x y, g x = g y ↔ x = y ∨ x ∈ A ∧ y ∈ A := by
  obtain ⟨g,h₀,h₁⟩ := glue a (ContinuousMap.const A (WedgeSum.base _)) petal
    (fun i t ht => (petal_base i t).mpr ((a.ends i t).mp ht))
  have base {x : X} (hx : x ∈ A) : g x = WedgeSum.base _ := h₀ ⟨x,hx⟩
  have fiber (x : X) : g x = WedgeSum.base _ ↔ x ∈ A := by
    rcases a.cover x with hx | ⟨i,t,rfl⟩
    · exact iff_of_true (base hx) hx
    · rw [h₁,petal_base,a.ends]
  refine ⟨g,IsQuotientMap.of_surjective_continuous ?_ g.continuous,?_⟩
  · intro z
    rcases petal_onto z with rfl | ⟨i,t,rfl⟩
    · obtain ⟨x⟩ := (inferInstance : Nonempty ↥A)
      exact ⟨x,base x.property⟩
    · exact ⟨_,h₁ i t⟩
  intro x y
  constructor
  · intro h
    by_cases hx : x ∈ A
    · exact Or.inr ⟨hx,(fiber y).mp (h.symm.trans (base hx))⟩
    have hn := mt (fiber x).mp hx
    obtain ⟨i,s,rfl⟩ := (a.cover x).resolve_left hx
    obtain ⟨j,t,rfl⟩ := (a.cover y).resolve_left (fun hy => hn (h.trans (base hy)))
    rw [h₁,h₁] at h
    rw [h₁] at hn
    obtain ⟨rfl,rfl⟩ := petal_sep h hn
    exact Or.inl rfl
  rintro (rfl | ⟨hx,hy⟩)
  · rfl
  · exact (base hx).trans (base hy).symm

open ContinuousMap

/-- The wedge decomposition for a contractible core with finitely many edges attached. -/
def collapse (a : Attachment A e) : X ≃ₕ Bouquet α :=
  (extension a).collapseHomotopyEquiv
    (quotient a).choose_spec.1 (quotient a).choose_spec.2

end TopComb.GridBouquet

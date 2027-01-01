module

public import TauCeti.Topology.Homotopy.Extension.Cube

/-!
# Attaching closed intervals to a compact space

Continuous maps on a core and on a finite family of edges glue when
the values at the ends of the edges agree with those on the core.
-/

@[expose] public section

noncomputable section

open Topology unitInterval TauCeti
open scoped Classical

namespace TopComb.GridBouquet

variable {X α Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- An attachment of edges with disjoint open interiors. -/
structure Attachment (A : Set X) (e : α → C(I,X)) : Prop where
  ends : ∀ i t, e i t ∈ A ↔ t = 0 ∨ t = 1
  sep : ∀ {i j s t}, e i s = e j t → e i s ∉ A → i = j ∧ s = t
  cover : ∀ x : X, x ∈ A ∨ ∃ i t, e i t = x

variable {A : Set X} {e : α → C(I,X)}

/-- The map out of the disjoint union of the pieces. -/
def assemble (F : C(A,Y)) (G : α → C(I,Y)) : C(↥A ⊕ (Σ _ : α, I),Y) :=
  ⟨Sum.elim F (fun z => G z.1 z.2), continuous_sum_dom.mpr
    ⟨F.continuous,continuous_sigma_iff.mpr fun i => (G i).continuous⟩⟩

variable [CompactSpace ↥A] [T2Space X] [Finite α]

theorem glue (a : Attachment A e) (F : C(A,Y)) (G : α → C(I,Y))
    (h : ∀ i t (hx : e i t ∈ A), G i t = F ⟨_,hx⟩) :
    ∃ g : C(X,Y), (∀ x : A, g x = F x) ∧ ∀ i t, g (e i t) = G i t := by
  let π := assemble (A := A) ⟨Subtype.val, continuous_subtype_val⟩ e
  have hq : IsQuotientMap π := by
    apply IsQuotientMap.of_surjective_continuous _ π.continuous
    intro x
    rcases a.cover x with hx | ⟨i,t,rfl⟩
    · exact ⟨.inl ⟨_,hx⟩,rfl⟩
    · exact ⟨.inr ⟨i,t⟩,rfl⟩
  have hf : Function.FactorsThrough (assemble F G) π := by
    rintro (x | ⟨i,s⟩) (y | ⟨j,t⟩) hxy
    · exact congrArg F (Subtype.ext hxy)
    · change x.val = e j t at hxy
      exact (congrArg F (Subtype.ext hxy)).trans (h j t (hxy ▸ x.property)).symm
    · change e i s = y.val at hxy
      exact (h i s (hxy.symm ▸ y.property)).trans (congrArg F (Subtype.ext hxy))
    · change e i s = e j t at hxy
      by_cases hx : e i s ∈ A
      · exact (h i s hx).trans
          ((congrArg F (Subtype.ext hxy)).trans (h j t (hxy ▸ hx)).symm)
      obtain ⟨rfl,rfl⟩ := a.sep hxy hx
      rfl
  have he := hq.lift_comp (assemble F G) hf
  exact ⟨hq.lift (assemble F G) hf,fun x => DFunLike.congr_fun he (.inl x),
    fun i t => DFunLike.congr_fun he (.inr ⟨i,t⟩)⟩

end TopComb.GridBouquet

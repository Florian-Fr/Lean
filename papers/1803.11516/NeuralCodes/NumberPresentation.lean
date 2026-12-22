module

public import NeuralCodes.PresentationFamily
import Mathlib.Data.Fintype.EquivFin

/-!
# Numbering the generators of a finite presentation

One enumeration of the relation indices and one numbering of the generators work
for all inputs. Relabelling preserves the presented group, including when several
relation indices specify the same word.
-/

@[expose] public section

namespace NeuralCodes.Cells

/-- List the relators over a finite interval of generators by a primitive recursive
function of the input. The presented groups are isomorphic under the numbering. -/
theorem numbered {I J X : Type} [Fintype I] [Fintype J] [Primcodable I] [Primcodable J]
    [Primcodable X] {r : X → J → List (I × Bool)} (hr : Primrec₂ r) :
    ∃ f : X → List (List (Fin (Fintype.card I) × Bool)), Primrec f ∧
      ∀ x, Nonempty (PresentedGroup {w | w ∈ (f x).map FreeGroup.mk} ≃*
        PresentedGroup (Set.range (FreeGroup.mk ∘ r x))) := by
  let e := Fintype.equivFin I
  let reindex := fun p : I × Bool => (e p.1, p.2)
  let f := fun x => (Finset.univ : Finset J).toList.map fun j => (r x j).map reindex
  refine ⟨f, ?_, fun x => ?_⟩
  · refine Primrec.list_map (g := fun x j => (r x j).map reindex) (.const _) ?_
    apply Rabin.primrec_of_finite
    intro j
    refine Primrec.list_map (g := fun _ => reindex) (hr.comp .id (.const j)) ?_
    exact Rabin.primrec_of_finite (fun p => .const (reindex p))
  · have he : {w | w ∈ (f x).map FreeGroup.mk} =
        FreeGroup.freeGroupCongr e '' Set.range (FreeGroup.mk ∘ r x) := by
      ext w
      simp [f, reindex, Set.mem_range, Set.mem_image, Function.comp_def]
    rw [he]
    exact ⟨(PresentedGroup.equivPresentedGroup _ e).symm⟩

end NeuralCodes.Cells

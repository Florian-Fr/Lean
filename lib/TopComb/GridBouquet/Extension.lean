module

public import TopComb.GridBouquet.Attach

/-!
# Homotopy extension across finitely many intervals

Each edge has the homotopy extension property relative to its ends.
The gluing lemma applies with the space of paths as target.
-/

@[expose] public section

noncomputable section

open Topology unitInterval TauCeti
open scoped Classical

namespace TopComb.GridBouquet

variable {X α : Type} [TopologicalSpace X] {A : Set X} {e : α → C(I,X)}
variable [CompactSpace ↥A] [T2Space X] [Finite α]

/-- Interchange the time and space arguments of a continuous map. -/
def exchange {U V Y : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace Y]
    (F : C(U × V,Y)) : C(V × U,Y) := ⟨fun z => F z.swap,F.continuous.comp continuous_swap⟩

theorem extension (a : Attachment A e) : HasHomotopyExtensionProperty A := by
  apply hasHomotopyExtensionProperty_iff.mpr
  intro Y _ f H hH
  have each (i : α) : ∃ G : C(I × I,Y), (∀ s, G (0,s) = f (e i s)) ∧
      ∀ t s (hs : e i s ∈ A), G (t,s) = H (t,⟨_,hs⟩) := by
    let b : C(↥({0,1} : Set I),A) :=
      ⟨fun s => ⟨e i s.val,(a.ends i s.val).mpr s.property⟩,by fun_prop⟩
    let g : C(I × ↥({0,1} : Set I),Y) := ⟨fun x => H (x.1,b x.2),by fun_prop⟩
    obtain ⟨G,h₀,h₁⟩ := hasHomotopyExtensionProperty_zero_one.exists_extension
      (f.comp (e i)) g (fun s => hH (b s))
    exact ⟨G,h₀,fun t s hs => h₁ t ⟨s,(a.ends i s).mp hs⟩⟩
  choose G hg₀ hg₁ using each
  obtain ⟨g,h₀,h₁⟩ := glue a (exchange H).curry (fun i => (exchange (G i)).curry)
    (fun i s hs => ContinuousMap.ext fun t => hg₁ i t s hs)
  refine ⟨exchange g.uncurry,?_,fun t x => DFunLike.congr_fun (h₀ x) t⟩
  intro x
  rcases a.cover x with hx | ⟨i,s,rfl⟩
  · exact (DFunLike.congr_fun (h₀ ⟨x,hx⟩) 0).trans (hH _)
  · exact (DFunLike.congr_fun (h₁ i s) 0).trans (hg₀ i s)

end TopComb.GridBouquet

module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

/-!
# Lemma 3.1: separating two graphs by an open set
-/

open Set

namespace GeodesicComplexity

/-- **Lemma 3.1.** Let `X` be compact Hausdorff, `A, B ⊆ X`, `f : A → X` any map and
`g : cl B → X` a continuous map with `f x ≠ g x` for all `x ∈ A ∩ cl B`. Then an open set
`U ⊆ X × X` contains the graph `S_A = {(a, f a)}` and is disjoint from the graph
`S_B = {(b, g b) | b ∈ cl B}`. -/
theorem lemma_3_1 {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {A B : Set X}
    (f : A → X) (g : closure B → X) (hg : Continuous g)
    (h : ∀ x (ha : x ∈ A) (hb : x ∈ closure B), f ⟨x, ha⟩ ≠ g ⟨x, hb⟩) :
    ∃ U : Set (X × X), IsOpen U ∧ range (fun a : A => ((a : X), f a)) ⊆ U ∧
      Disjoint U (range fun b : closure B => ((b : X), g b)) := by
  have : CompactSpace (closure B) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have hK : IsClosed (range fun b : closure B => ((b : X), g b)) :=
    (isCompact_range (continuous_subtype_val.prodMk hg)).isClosed
  refine ⟨_, hK.isOpen_compl, ?_, disjoint_compl_left⟩
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  simp only [Prod.mk.injEq] at hb
  obtain ⟨hab, hfg⟩ := hb
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb'⟩ := b
  simp only at hab hfg
  subst hab
  exact h _ ha hb' hfg.symm

end GeodesicComplexity

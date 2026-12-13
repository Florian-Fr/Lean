module

public import RandomInvolution.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

/-!
# The examples of §1

`Z(C₅)` is the minimal triangulation of the Möbius strip and `Z(K₆ ∖ C₅)` is the minimal
triangulation `ℝP²₆` of the real projective plane. Both are stated as equalities of face families:
`Zfaces G` is the family of nonempty subsets of the facets of the standard 5-vertex Möbius strip
(the five triangles `{i, i + 1, i + 3}` of `ℤ/5`) and of the standard 6-vertex `ℝP²` (the ten
triangles `{i, i + 1, i + 2}` and `{i, i + 2, 5}`, `i ∈ ℤ/5`). Both are checked by `decide`.
-/

namespace RandomInvolution

open Finset SimpleGraph

/-- The simplicial complex with the given facets: the nonempty subsets of a facet. -/
def generated {V : Type} (L : Finset (Finset V)) : Set (Finset V) :=
  {τ | τ.Nonempty ∧ ∃ F ∈ L, τ ⊆ F}

/-- The facets of the 5-vertex Möbius strip: `{i, i + 1, i + 3}` for `i ∈ ℤ/5`. -/
def mobiusFacets : Finset (Finset (Fin 5)) :=
  {{0, 1, 3}, {1, 2, 4}, {2, 3, 0}, {3, 4, 1}, {4, 0, 2}}

/-- The complement of a 5-cycle in the complete graph on six vertices: vertex `5` is adjacent to
every vertex, and `i, j < 5` are adjacent iff `j - i ≡ ±2 (mod 5)`. -/
def k6MinusC5 : SimpleGraph (Fin 6) where
  Adj a b := a ≠ b ∧
    ¬ (a.val < 5 ∧ b.val < 5 ∧ ((a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val))
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 ⟨h'.2.1, h'.1, h'.2.2.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel k6MinusC5.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- `k6MinusC5` is `K₆` with the edges of the 5-cycle `0 – 1 – 2 – 3 – 4 – 0` removed. -/
theorem k6MinusC5_adj_iff (a b : Fin 6) :
    k6MinusC5.Adj a b ↔ a ≠ b ∧ ¬ ∃ i : Fin 5, ({a, b} : Finset (Fin 6)) =
      {Fin.castSucc i, Fin.castSucc (i + 1)} := by
  revert a b; decide

/-- The facets of the 6-vertex real projective plane `ℝP²₆`: `{i, i + 1, i + 2}` and
`{i, i + 2, 5}` for `i ∈ ℤ/5`. -/
def rp2Facets : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {3, 4, 0}, {4, 0, 1},
   {0, 2, 5}, {1, 3, 5}, {2, 4, 5}, {3, 0, 5}, {4, 1, 5}}

/-- **§1, first example**: `Z(C₅)` is the 5-vertex Möbius strip. -/
theorem zfaces_cycleGraph_five : Zfaces (cycleGraph 5) = generated mobiusFacets := by
  ext τ
  simp only [Zfaces, generated, Set.mem_ofPred_eq]
  revert τ
  decide

/-- **§1, second example**: `Z(K₆ ∖ C₅)` is the 6-vertex real projective plane. -/
theorem zfaces_k6MinusC5 : Zfaces k6MinusC5 = generated rp2Facets := by
  ext τ
  simp only [Zfaces, generated, Set.mem_ofPred_eq]
  revert τ
  decide

end RandomInvolution

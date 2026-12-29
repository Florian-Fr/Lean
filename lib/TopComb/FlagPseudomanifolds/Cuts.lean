module

public import TopComb.FlagPseudomanifolds.Counts
public import TopComb.Combinatorics.MatchingsAndLines

/-! # Cuts of the face graph

C. A. Athanasiadis, arXiv:0807.4369.
-/

@[expose] public section
noncomputable section
namespace TopComb.FlagPseudomanifolds

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  {n d : ℕ} {T S : Finset ι}

/-- A surviving node of the graph on faces of size `m`. -/
def Node (K : PreAbstractSimplicialComplex ι) (m : ℕ) (F : Finset (Finset ι))
    (s : Finset ι) := s ∈ K ∧ #s = m ∧ s ∉ F

/-- A coloring constant on the edges of the face graph after deleting `F`. -/
def Local (K : PreAbstractSimplicialComplex ι) (m : ℕ) (F : Finset (Finset ι))
    (c : Finset ι → Prop) := ∀ s t, Node K m F s → Node K m F t →
      s ∪ t ∈ K → #(s ∪ t) ≤ m+1 → (c s ↔ c t)

/-- Every two surviving faces have the same color whenever neighboring
faces do. The number of remaining dimensions above a node is `q`. -/
def NoCut (K : PreAbstractSimplicialComplex ι) (m q : ℕ) :=
  ∀ F : Finset (Finset ι), (∀ s ∈ F, #s = m) → #F < 2*m*q →
    ∀ c, Local K m F c → ∀ s t, Node K m F s → Node K m F t → (c s ↔ c t)

end TopComb.FlagPseudomanifolds

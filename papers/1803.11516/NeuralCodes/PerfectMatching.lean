module

public import NeuralCodes.BoundedCollapse
public import TopComb.Morse.CollapseSequence

/-!
# NP-completeness of perfect Morse matchings in dimension at most three

Theorem 2 of M. Tancer, *Recognition of collapsible complexes is NP-complete*, Discrete Comput.
Geom. 55 (2016), arXiv:1211.6254: it is NP-complete to decide whether a given 3-dimensional
simplicial complex admits a perfect Morse matching. As in the paper it follows from the
NP-completeness of collapsibility (`collapseThree_complete`), since a complex is collapsible if and
only if it has a perfect Morse matching (`TopComb.PosetMatching.collapsible_iff_withBot`).

A Morse matching is an acyclic matching of the poset of all faces, the empty face included. It is
perfect if it has no critical face. Equivalently, an acyclic matching of the nonempty faces has a
vertex as its only critical face (`hasPerfectMorseMatching_iff`).
-/

@[expose] public section

namespace NeuralCodes

open TopComb PreAbstractSimplicialComplex

/-- The simplicial complex `K` has a **perfect Morse matching**: an acyclic matching of its faces,
the empty face included, without critical faces. -/
def HasPerfectMorseMatching {ι : Type*} (K : _root_.PreAbstractSimplicialComplex ι) : Prop :=
  ∃ M : PosetMatching (WithBot (TauCeti.SetLike.Face K)), M.IsAcyclic ∧ M.critical = ∅

/-- A complex has a perfect Morse matching if and only if the poset of its nonempty faces has an
acyclic matching with exactly one critical face, which is a vertex. -/
theorem hasPerfectMorseMatching_iff {ι : Type*} (K : _root_.PreAbstractSimplicialComplex ι) :
    HasPerfectMorseMatching K ↔ ∃ M : PosetMatching (TauCeti.SetLike.Face K),
      M.IsAcyclic ∧ ∃ v, IsMin v ∧ M.critical = {v} :=
  PosetMatching.exists_critical_eq_empty_withBot_iff

/-- A complex on a finite vertex set is collapsible if and only if it has a perfect Morse
matching. -/
theorem paperCollapsible_iff_hasPerfectMorseMatching {ι : Type*} [Finite ι] [DecidableEq ι]
    (K : _root_.PreAbstractSimplicialComplex ι) :
    PaperCollapsible K ↔ HasPerfectMorseMatching K :=
  (proposition_B_2 K).trans (PosetMatching.collapsible_iff_withBot (Set.toFinite _))

/-- The existence of a perfect Morse matching, on face tables of complexes of dimension at most
three. -/
def perfectMorseThree : Tape → Prop → Prop :=
  tableAnswer (fun _ C => HasPerfectMorseMatching C.complex)
    (fun n C => faceTable n C ∧ C.IsSparse 4)

/-- **Theorem 2 of M. Tancer**, *Recognition of collapsible complexes is NP-complete*,
arXiv:1211.6254: it is NP-complete to decide whether a simplicial complex of dimension at most three
has a perfect Morse matching. Complexes are given by the incidence tables of all their faces. The
question is in NP as a language of words, where words that are not such tables are rejected, and
every language in NP has a polynomial time reduction to it whose values are tables. -/
theorem perfectMorseThree_complete :
    InNP (fun w => perfectMorseThree w True) ∧ Cook.TableHard perfectMorseThree := by
  have h : perfectMorseThree = collapseThree := by
    funext w a
    simp only [perfectMorseThree, collapseThree, paperCollapsible_iff_hasPerfectMorseMatching]
  rw [h]
  exact collapseThree_complete

end NeuralCodes

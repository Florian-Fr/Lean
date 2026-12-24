module

public import CombinatorialAlgebraicTopology.Chapter13.Section3
public import TopComb.Evasive.DecisionTree

/-!
# Chapter 13, Section 3: a strategy that recognizes chains

D. N. Kozlov, *Combinatorial Algebraic Topology*, Remark 13.27 (3), p. 240: the algorithmic form of
Theorem 13.26.
-/

@[expose] public section

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb TopComb.Nerve

namespace CombinatorialAlgebraicTopology

variable {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {x : L}

/-- **Remark 13.27 (3)** (p. 240). Let `L`, `x` and `B` be as in Theorem 13.26, and let `P̄` be the
poset `L ∖ B` without `0̂` and `1̂`. There is a strategy that decides, for an unknown subset `A` of
`P̄`, whether `A` is a chain, and that asks for each `A` at most `|P̄| - 1` questions of the form
"is `y` in `A`?".
-/
theorem remark_13_27_3 (hbot : x ≠ ⊥) (htop : x ≠ ⊤) {B : Set L} (hB : complements x ⊆ B)
    (hB' : B ⊆ upperSemicomplements x) :
    ∃ T : DecisionTree {y : L | y ≠ ⊥ ∧ y ≠ ⊤ ∧ y ∉ B} Bool,
      ∀ A : Set {y : L | y ≠ ⊥ ∧ y ≠ ⊤ ∧ y ∉ B}, (T.run A = true ↔ IsChain (· ≤ ·) A) ∧
        T.queries A ≤ Nat.card {y : L | y ≠ ⊥ ∧ y ≠ ⊤ ∧ y ∉ B} - 1 := by
  classical
  have hxB : x ∉ B := fun h => htop (by simpa using (hB' h).2)
  have : Nonempty {y : L | y ≠ ⊥ ∧ y ≠ ⊤ ∧ y ∉ B} := ⟨⟨x, hbot, htop, hxB⟩⟩
  obtain ⟨T, hT, hk⟩ := isNonevasive_iff_decidedWithin.1 (theorem_13_26 hbot htop hB hB')
  refine ⟨T, fun A => ?_⟩
  obtain ⟨S, rfl⟩ := (Set.toFinite A).exists_finset_coe
  refine ⟨(hT S).trans ?_, hk S⟩
  rw [mem_simplexFamily]
  constructor
  · rintro (rfl | hS)
    · simp
    · exact (mem_orderComplex_iff.1 hS).2
  · exact fun hS => S.eq_empty_or_nonempty.imp_right fun hne => mem_orderComplex_iff.2 ⟨hne, hS⟩

end CombinatorialAlgebraicTopology

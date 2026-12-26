module

public import TopComb.Carriers.Crosscut

/-!
# Section 10: the crosscut theorem

A. Björner, *Topological methods*, Theorem 10.8 and Corollary 10.14, pp. 1850–1852.

`IsCrosscut C` is the definition on p. 1850: `C` is an antichain, every nonempty finite chain has an
element of `C` that is comparable with all its elements, and every nonempty finite subset of `C`
that has an upper bound or a lower bound has a join or a meet. The faces of the crosscut complex
`boundedSubsets C` are the nonempty finite subsets of `C` with an upper bound or a lower bound.
Posets and lattices may be infinite. A lattice of finite length is atomic, in the sense that every
element different from `0` lies above an atom; this is the only consequence of finite length that is
used.
-/

public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb.Nerve TopComb.Carriers
open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopologicalMethods

/-- **The definition of a crosscut** (p. 1850). -/
theorem section_10_isCrosscut_iff {P : Type*} [PartialOrder P] {C : Set P} :
    IsCrosscut C ↔ IsAntichain (· ≤ ·) C ∧
      (∀ σ : Finset P, σ.Nonempty → IsChain (· ≤ ·) (σ : Set P) →
        ∃ c ∈ C, ∀ x ∈ σ, x ≤ c ∨ c ≤ x) ∧
      ∀ A : Finset P, A.Nonempty → (A : Set P) ⊆ C → BddAbove (A : Set P) ∨ BddBelow (A : Set P) →
        (∃ x, IsLUB (A : Set P) x) ∨ ∃ x, IsGLB (A : Set P) x :=
  ⟨fun h => ⟨h.isAntichain, fun σ hσ hc => h.exists_comparable σ (mem_orderComplex_iff.2 ⟨hσ, hc⟩),
    h.exists_isLUB_or_isGLB⟩, fun h => ⟨h.1, fun σ hσ => h.2.1 σ (mem_orderComplex_iff.1 hσ).1
      (mem_orderComplex_iff.1 hσ).2, h.2.2⟩⟩

/-- **Atoms as a crosscut of the proper part** (p. 1850): let `L` be a bounded lattice in which
every element different from `0` lies above an atom, for example a lattice of finite length. The
atoms different from `1` form a crosscut of `L̄ = L \ {0, 1}`. -/
theorem section_10_isCrosscut_atoms (L : Type*) [Lattice L] [BoundedOrder L] [IsAtomic L] :
    IsCrosscut {x : {x : L | x ≠ ⊥ ∧ x ≠ ⊤} | IsAtom x.1} :=
  isCrosscut_atoms L

/-- **Atoms as a crosscut of the lattice** (p. 1850): let `L` be a lattice with `0` and with at
least two elements such that every element different from `0` lies above an atom, for example a
lattice of finite length. The atoms form a crosscut of `L`. -/
theorem section_10_isCrosscut_atoms_lattice (L : Type*) [Lattice L] [OrderBot L] [IsAtomic L]
    [Nontrivial L] : IsCrosscut {x : L | IsAtom x} := by
  classical
  refine ⟨fun a ha b hb hab hle => hab (hb.le_iff_eq ha.1 |>.1 hle), fun σ hσ => ?_,
    fun A hA _ _ => .inl ⟨A.sup' hA id, by simpa using Finset.isLUB_sup' hA⟩⟩
  obtain ⟨hne, hc⟩ := mem_orderComplex_iff.1 hσ
  obtain ⟨a, ha, h⟩ : ∃ a, IsAtom a ∧ ∀ x ∈ σ, x ≠ ⊥ → a ≤ x := by
    rcases (σ.erase ⊥).eq_empty_or_nonempty with h | h
    · obtain ⟨a, ha⟩ := IsAtomic.exists_atom L
      exact ⟨a, ha, fun x hx hx0 =>
        absurd (Finset.mem_erase.2 ⟨hx0, hx⟩) (h ▸ Finset.notMem_empty x)⟩
    · obtain ⟨m, hm, hmin⟩ := (hc.mono (by simp)).exists_isLeast
        (σ.erase ⊥).finite_toSet (Finset.coe_nonempty.2 h)
      obtain ⟨a, ha, ham⟩ := (eq_bot_or_exists_atom_le m).resolve_left (Finset.mem_erase.1 hm).1
      exact ⟨a, ha, fun x hx hx0 => ham.trans (hmin (Finset.mem_erase.2 ⟨hx0, hx⟩))⟩
  refine ⟨a, ha, fun x hx => ?_⟩
  by_cases hx0 : x = ⊥
  · exact .inl (hx0 ▸ bot_le)
  · exact .inr (h x hx hx0)

/-- **Theorem 10.8** (crosscut theorem, p. 1851): let `C` be a crosscut of a poset `P`. Then `P` and
the crosscut complex, the complex of the bounded finite subsets of `C`, are homotopy equivalent. -/
theorem theorem_10_8 {P : Type*} [PartialOrder P] {C : Set P} (hC : IsCrosscut C) :
    Nonempty (Poly (boundedSubsets C) ≃ₕ (orderComplex P).Realization) :=
  let ⟨e⟩ := nonempty_homotopyEquiv_boundedSubsets hC
  ⟨e.symm⟩

/-- **The crosscut complex** (p. 1851): its faces are the nonempty finite subsets of `C` that have
an upper bound or a lower bound in `P`. -/
theorem section_10_mem_boundedSubsets {P : Type*} [PartialOrder P] {C : Set P} {σ : Finset C} :
    σ ∈ boundedSubsets C ↔ σ.Nonempty ∧ ∃ x : P, (∀ c ∈ σ, c.1 ≤ x) ∨ ∀ c ∈ σ, x ≤ c.1 :=
  mem_boundedSubsets

/-- **Corollary 10.14** (p. 1852): let `L` be a bounded lattice in which every element different
from `0` lies above an atom, for example a lattice of finite length, and let `J` be the set of the
joins of sets of atoms. Then `L̄ ∩ J` and `L̄` are homotopy equivalent, where `L̄ = L \ {0, 1}`; the
inclusion is a homotopy equivalence. -/
theorem corollary_10_14 {L : Type*} [Lattice L] [BoundedOrder L] [IsAtomic L] [DecidableEq L] :
    ∃ e : (orderComplex {x : {x : L | x ≠ ⊥ ∧ x ≠ ⊤} //
          ∃ B : Set L, (∀ b ∈ B, IsAtom b) ∧ IsLUB B x.1}).Realization ≃ₕ
        (orderComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤}).Realization,
      e.toFun = (orderComplexMap (OrderHom.Subtype.val fun x : {x : L | x ≠ ⊥ ∧ x ≠ ⊤} =>
        ∃ B : Set L, (∀ b ∈ B, IsAtom b) ∧ IsLUB B x.1)).realizationMap :=
  exists_homotopyEquiv_joins_of_atoms

end TopologicalMethods

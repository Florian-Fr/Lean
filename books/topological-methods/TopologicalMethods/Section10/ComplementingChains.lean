module

public import Mathlib.Order.RelSeries
public import TopComb.LatticeComplements.AtomExample
public import TopComb.LatticeComplements.ComplementingChains

/-!
# Section 10: complementing chains

A. Björner, *Topological methods*, the remark after Theorem 10.15, p. 1853, attributed there to
L. Lovász and A. Schrijver.

For a bounded lattice `L` with the least element `0 = ⊥` and the greatest element `1 = ⊤`, the poset
`L̄` is `{y : L | y ≠ ⊥ ∧ y ≠ ⊤}`, and `IsCompl x y` says that `y` is a complement of `x`. `Δ[S]` is
the order complex of a set `S` of elements. The lattice may be infinite.

For the addition on joins of atoms the condition that atoms exist is read as: every element
different from `0` lies above an atom (`IsAtomic L`). This holds for lattices of finite length. The
existence of one atom is not sufficient (`section_10_complementing_chain_one_atom`).
-/

public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb.Nerve
open TauCeti.AbstractSimplicialComplex TopComb.LatticeComplements

namespace TopologicalMethods

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- The order complex of a set of elements of a poset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

/-- **Complementing chains** (p. 1853): let `L` be a bounded lattice such that `L̄` is not
contractible. Every chain `x₀ < x₁ < ⋯ < x_k` in `L̄` has a complementing chain
`y₀ ≥ y₁ ≥ ⋯ ≥ y_k`: the element `y_i` is a complement of `x_i` for `0 ≤ i ≤ k`. -/
theorem section_10_complementing_chain
    (h : ¬ ContractibleSpace (Poly Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤}])) {k : ℕ} {x : Fin (k + 1) → L}
    (hx : StrictMono x) (hxL : ∀ i, x i ∈ {y : L | y ≠ ⊥ ∧ y ≠ ⊤}) :
    ∃ y : Fin (k + 1) → L, Antitone y ∧ ∀ i, IsCompl (x i) (y i) :=
  exists_antitone_isCompl h hx.monotone hxL

/-- **Complementing chains of joins of atoms** (p. 1853): let `L` be a bounded lattice in which
every element different from `0` lies above an atom, for example a lattice of finite length, and
suppose that `L̄` is not contractible. Every chain `x₀ < x₁ < ⋯ < x_k` in `L̄` has a complementing
chain `y₀ ≥ y₁ ≥ ⋯ ≥ y_k` in which every `y_i` is the join of a finite set of atoms. -/
theorem section_10_complementing_chain_atoms [IsAtomic L]
    (h : ¬ ContractibleSpace (Poly Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤}])) {k : ℕ} {x : Fin (k + 1) → L}
    (hx : StrictMono x) (hxL : ∀ i, x i ∈ {y : L | y ≠ ⊥ ∧ y ≠ ⊤}) :
    ∃ y : Fin (k + 1) → L, Antitone y ∧ ∀ i, IsCompl (x i) (y i) ∧
      ∃ B : Set L, B.Finite ∧ (∀ b ∈ B, IsAtom b) ∧ IsLUB B (y i) := by
  obtain ⟨y, hy, hy'⟩ := exists_antitone_isCompl_atoms h hx.monotone hxL
  refine ⟨y, hy, fun i => ⟨(hy' i).1, ?_⟩⟩
  obtain ⟨s, hs, hsy⟩ := (hy' i).2
  exact ⟨s, s.finite_toSet, hs, hsy ▸ Finset.isLUB_sup_id⟩

omit [Lattice L] [BoundedOrder L] in
/-- **Finite length** (p. 1853): in a poset with `0` whose chains have bounded length, every element
different from `0` lies above an atom. -/
theorem section_10_isAtomic_of_finite_length [PartialOrder L] [OrderBot L]
    (h : ∃ n : ℕ, ∀ s : LTSeries L, s.length ≤ n) : IsAtomic L := by
  obtain ⟨n, hn⟩ := h
  suffices h : WellFoundedLT L from inferInstance
  refine wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨f, hf⟩ => ?_⟩
  have hf' : StrictAnti f := strictAnti_nat_of_succ_lt hf
  have := hn (LTSeries.mk (n + 1) (fun i => f (n + 1 - i)) fun i j hij => hf' (by
    have := j.is_le
    have : (i : ℕ) < j := hij
    omega))
  exact Nat.not_succ_le_self n this

/-- **One atom is not sufficient** (addition to p. 1853): there is a bounded lattice `L` with an
atom `a` such that `L̄` is not contractible and no complement of `a` is a join of atoms. The lattice
consists of `0`, `1`, the element `a` and a sequence `c₀ > c₁ > c₂ > ⋯` of elements that are not
comparable to `a`. -/
theorem section_10_complementing_chain_one_atom :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (a : L), IsAtom a ∧
      ¬ ContractibleSpace (Poly Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤}]) ∧
      ∀ y, IsCompl a y → ¬ ∃ B : Set L, (∀ b ∈ B, IsAtom b) ∧ IsLUB B y :=
  exists_isAtom_forall_isCompl_not_isLUB

end TopologicalMethods

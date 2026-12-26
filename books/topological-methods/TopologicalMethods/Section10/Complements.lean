module

public import TopComb.Carriers.Lattices

/-!
# Section 10: the homotopy complementation theorem

A. Björner, *Topological methods*, Theorem 10.15 and the remark after it, pp. 1852–1853.

For a bounded lattice `L` with the least element `0 = ⊥` and the greatest element `1 = ⊤`, the poset
`L̄` is `{y : L | y ≠ ⊥ ∧ y ≠ ⊤}`, and the complements of `z` are the elements `y` with
`IsCompl z y`. `Δ[S]` is the order complex of a set `S` of elements. The lattice may be infinite.
The element `z` is different from `0` and `1`.
-/

public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb.Nerve TopComb.Carriers
open TauCeti.AbstractSimplicialComplex TopComb
open scoped ContinuousMap

universe u

namespace TopologicalMethods

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- The order complex of a set of elements of a poset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

/-- **Theorem 10.15 (i)** (homotopy complementation theorem, p. 1852): let `z` be an element of a
bounded lattice, different from `0` and `1`. The poset `L̄ \ Co(z)` of the elements that are
different from `0` and `1` and are no complements of `z` is contractible. -/
theorem theorem_10_15_i {z : L} (h0 : z ≠ ⊥) (h1 : z ≠ ⊤) :
    ContractibleSpace (Poly Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y}]) := by
  classical
  exact contractibleSpace_diff_isCompl h0 h1

/-- **Theorem 10.15 (i), noncomplemented lattices** (p. 1852): if some element of a bounded lattice
`L` has no complement, then `L̄` is contractible. -/
theorem theorem_10_15_i_noncomplemented (h : ¬ ComplementedLattice L) :
    ContractibleSpace (Poly Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤}]) := by
  classical
  obtain ⟨z, hz⟩ : ∃ z : L, ∀ y, ¬ IsCompl z y := by
    by_contra! h'
    exact h ⟨h'⟩
  exact contractibleSpace_of_forall_not_isCompl (fun h0 => hz ⊤ (by rw [h0]; exact isCompl_bot_top))
    (fun h1 => hz ⊥ (by rw [h1]; exact isCompl_top_bot)) hz

/-- **Theorem 10.15 (ii)** (homotopy complementation theorem, p. 1852): let `z` be an element of a
bounded lattice, different from `0` and `1`, whose complements form an antichain. Then `L̄` is
homotopy equivalent to the wedge, over the complements `y` of `z`, of the suspensions of the joins
of the order complexes of the open intervals `(0, y)` and `(y, 1)`. -/
theorem theorem_10_15_ii [DecidableEq L] {z : L} (h0 : z ≠ ⊥) (h1 : z ≠ ⊤)
    (hanti : IsAntichain (· ≤ ·) {y | IsCompl z y}) :
    Nonempty (Poly Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤}] ≃ₕ Poly (onePointWedge.{u}
      (fun y : {y | IsCompl z y} => suspension ((Δ[Ioo ⊥ y.1]).join Δ[Ioo y.1 ⊤]))
        fun _ => Sum.inr true)) :=
  nonempty_homotopyEquiv_wedge_of_isCompl h0 h1 hanti

/-- **The remark after Theorem 10.15** (p. 1853), for single elements: if `L̄` is not contractible,
then every element of `L` has a complement. -/
theorem section_10_exists_isCompl
    (h : ¬ ContractibleSpace (Poly Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤}])) (x : L) : ∃ y, IsCompl x y := by
  by_contra hx
  exact h (theorem_10_15_i_noncomplemented fun h' => hx (h'.exists_isCompl x))

end TopologicalMethods

module

public import TopComb.CohenMacaulay.Poset

/-!
# Section 11: Cohen–Macaulay posets

A. Björner, *Topological methods*, item 11.9, pp. 1856–1857.

The proper intervals of the poset `P̂ = P ∪ {0̂, 1̂}` are the posets `P`, `P_{<x}` (`Set.Iio x`),
`P_{>x}` (`Set.Ioi x`) and `(x, y)` (`Set.Ioo x y`) for elements `x < y` of `P`.
`IsAcyclicBelowDim R K` says that `K` is `(dim K - 1)`-acyclic over `R`, and `IsConnBelowDim K` says
that the space of `K` is `(dim K - 1)`-connected; there is no condition if `K` is empty.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti TauCeti.AbstractSimplicialComplex TopComb

namespace TopologicalMethods

variable {P : Type*} [PartialOrder P] [DecidableEq P]

/-- **11.9** (p. 1856), the links: the link of a chain `σ` in the order complex of `P` is the order
complex of the set of the elements of `P` that are smaller or larger than each element of `σ`. For
`σ = {x₀ < ⋯ < x_k}` this set is the ordinal sum of the intervals `P_{<x₀}`, `(x₀, x₁)`, …,
`P_{>x_k}`, and the order complex of an ordinal sum is a join. -/
theorem item_11_9_link {σ : Finset P}
    (hσ : σ ∈ augFaces (orderComplex P).toPreAbstractSimplicialComplex) (τ : Finset P) :
    τ ∈ link (orderComplex P).toPreAbstractSimplicialComplex σ ↔
      τ ∈ orderComplex P ∧ ∀ y ∈ τ, ∀ x ∈ σ, y < x ∨ x < y := by
  have hσ' : ∀ a ∈ σ, ∀ b ∈ σ, a ≤ b ∨ b ≤ a := by
    rcases hσ with rfl | hσ
    · simp
    · exact (mem_orderComplex_iff'.1 hσ).2
  rw [mem_link]
  constructor
  · rintro ⟨hτ, hdis, hu⟩
    refine ⟨hτ, fun y hy x hx => ?_⟩
    have hne : y ≠ x := fun h => Finset.disjoint_left.1 hdis hy (h ▸ hx)
    exact ((mem_orderComplex_iff'.1 hu).2 y (Finset.mem_union_left _ hy) x
      (Finset.mem_union_right _ hx)).imp hne.lt_of_le hne.symm.lt_of_le
  · rintro ⟨hτ, h⟩
    obtain ⟨hne, hc⟩ := mem_orderComplex_iff'.1 hτ
    refine ⟨hτ, Finset.disjoint_left.2 fun y hy hx =>
      (h y hy y hx).elim (lt_irrefl y) (lt_irrefl y),
      mem_orderComplex_iff'.2 ⟨hne.mono Finset.subset_union_left, fun a ha b hb => ?_⟩⟩
    rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
    · exact hc a ha b hb
    · exact (h a ha b hb).imp le_of_lt le_of_lt
    · exact ((h b hb a ha).imp le_of_lt le_of_lt).symm
    · exact hσ' a ha b hb

/-- **11.9** (p. 1856): a poset `P` of finite rank is CM if and only if every open interval `(x, y)`
of `P̂` is `(rank (x, y) - 1)`-acyclic. -/
theorem item_11_9_cohenMacaulay {R : Type*} [CommRing R] {n : ℕ}
    (hn : ∀ τ ∈ orderComplex P, τ.card ≤ n) :
    IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex ↔
      IsAcyclicBelowDim R (orderComplex P).toPreAbstractSimplicialComplex ∧
      (∀ x : P, IsAcyclicBelowDim R (orderComplex (Set.Iio x)).toPreAbstractSimplicialComplex) ∧
      (∀ x : P, IsAcyclicBelowDim R (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex) ∧
      ∀ x y : P, x < y →
        IsAcyclicBelowDim R (orderComplex (Set.Ioo x y)).toPreAbstractSimplicialComplex :=
  isCohenMacaulay_orderComplex_iff hn

/-- **11.9** (p. 1856): a finite poset `P` is homotopy-CM if and only if every open interval
`(x, y)` of `P̂` is `(rank (x, y) - 1)`-connected. -/
theorem item_11_9_homotopyCohenMacaulay [Finite P] :
    IsHomotopyCohenMacaulay (orderComplex P).toPreAbstractSimplicialComplex ↔
      IsConnBelowDim (orderComplex P).toPreAbstractSimplicialComplex ∧
      (∀ x : P, IsConnBelowDim (orderComplex (Set.Iio x)).toPreAbstractSimplicialComplex) ∧
      (∀ x : P, IsConnBelowDim (orderComplex (Set.Ioi x)).toPreAbstractSimplicialComplex) ∧
      ∀ x y : P, x < y →
        IsConnBelowDim (orderComplex (Set.Ioo x y)).toPreAbstractSimplicialComplex :=
  isHomotopyCohenMacaulay_orderComplex_iff

end TopologicalMethods

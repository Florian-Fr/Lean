module

public import TopComb.GraphConfiguration.SharpUnordered
public import TopComb.GraphConfiguration.Star
public import TopComb.GraphConfiguration.TwoPoints

/-!
# Configuration spaces of graphs

This module imports the results about the spaces of `n` different points on a finite graph.

A graph is a `TopComb.Multigraph` with finitely many vertices and edges; loops and multiple edges
are allowed. Its realization is the quotient of a disjoint union of intervals, a compact
metrizable space. The space of `n` ordered points is `OrderedConfiguration Γ.Realization n`, and
the space of unordered points is its quotient by the symmetric group.

* **Finite models.** `TopComb.Multigraph.Pattern Γ n` is a finite poset with an action of the
  symmetric group. For all `Γ` and `n` the order complex of this poset is homotopy equivalent to
  the configuration space (`TopComb.Multigraph.nonempty_homotopyEquiv_orderComplex_pattern`), and
  the order complex of the poset of orbits is homotopy equivalent to the space of unordered points
  (`TopComb.Multigraph.nonempty_homotopyEquiv_unordered_orderComplex`).
* **Abrams's theorem.** If the edges `e` are divided into `l e` parts, then
  `TopComb.Multigraph.discretizedConfiguration l n` is the space of the configurations whose
  points have pairwise disjoint closed cells. Its inclusion into the configuration space is a
  homotopy equivalence if `l e ≥ max 2 (n - 1)`, and `l e ≥ n + 1` for the loops
  (`TopComb.Multigraph.exists_homotopyEquiv_discretized_of_le`, for unordered points
  `TopComb.Multigraph.exists_homotopyEquiv_unordered_of_le`). For two points on a graph without
  loops and multiple edges no subdivision is needed
  (`TopComb.Multigraph.exists_homotopyEquiv_discretized_two`).
* **Dimension.** The homology of the space of `n` points vanishes in the degrees above `n`, and
  above the number of the vertices of degree at least two
  (`TopComb.Multigraph.isZero_singularHomology_configuration`). The ring of coefficients is in the
  universe of the realization of the graph.
* **Euler characteristic.** Gal's formula for the generating function of the Euler characteristics
  of the spaces of unordered points is `TopComb.Multigraph.mk_eulerChar_mul_one_sub_pow`. For two
  ordered points the value is
  `χ ^ 2 + |E| - ∑ v, (deg v - 1) ^ 2`, where `χ = |V| - |E|`
  (`TopComb.Multigraph.eulerChar_configuration_two`).
* **Examples.** The space of `n` ordered points on an interval has `n!` contractible components
  (`TopComb.Multigraph.nonempty_homotopyEquiv_intervalGraph`). For a circle and `n ≥ 1` it is
  homotopy equivalent to `(n - 1)!` disjoint circles
  (`TopComb.Multigraph.nonempty_homotopyEquiv_loopGraph`), and for a star with at least three legs
  and `n ≥ 2` to a wedge of circles
  (`TopComb.Multigraph.nonempty_homotopyEquiv_configuration_star_of_le`).

## Example: two points on a graph

The formula `TopComb.Multigraph.eulerChar_configuration_two` is evaluated for the complete graph
with five vertices and for the complete bipartite graph with two times three vertices. The values
`-10` and `-6` are the Euler characteristics of the closed orientable surfaces of genus `6` and
`4`; Abrams shows that the discretized spaces of these two graphs are such surfaces.

* `TopComb.Multigraph.eulerChar_configuration_completeFive`,
  `TopComb.Multigraph.eulerChar_configuration_completeBipartiteThree`: the two examples.

## References

* A. Abrams, *Configuration spaces and braid groups of graphs*, Ph.D. thesis, Berkeley, 2000.
* P. Prue, T. Scrimshaw, *Abrams's stable equivalence for graph braid groups*, arXiv:0909.5511.
* R. Ghrist, *Configuration spaces and braid groups on graphs in robotics*, arXiv:math/9905023.
* Ś. R. Gal, *Euler characteristic of the configuration space of a complex*, arXiv:math/0202143.
-/

@[expose] public section

noncomputable section

open Set TopComb.InverseBundle
open scoped ContinuousMap

namespace TopComb.Multigraph

/-! ### Two examples -/

/-- The complete graph with five vertices. -/
def completeFive : Multigraph (Fin 5) {p : Fin 5 × Fin 5 // p.1 < p.2} :=
  ⟨fun e b => bif b then e.1.2 else e.1.1⟩

/-- The complete bipartite graph with two times three vertices. -/
def completeBipartiteThree : Multigraph (Fin 3 ⊕ Fin 3) (Fin 3 × Fin 3) :=
  ⟨fun e b => bif b then Sum.inr e.2 else Sum.inl e.1⟩

theorem degree_completeFive (v : Fin 5) : completeFive.degree v = 4 := by
  rw [degree, Nat.card_eq_fintype_card]
  revert v
  decide

theorem degree_completeBipartiteThree (v : Fin 3 ⊕ Fin 3) :
    completeBipartiteThree.degree v = 3 := by
  rw [degree, Nat.card_eq_fintype_card]
  revert v
  decide

/-- **Two points on the complete graph with five vertices.** -/
theorem eulerChar_configuration_completeFive :
    TauCeti.eulerChar (OrderedConfiguration completeFive.Realization 2) = -10 := by
  have h : Fintype.card {p : Fin 5 × Fin 5 // p.1 < p.2} = 10 := by decide
  rw [eulerChar_configuration_two, h]
  simp [degree_completeFive]

/-- **Two points on the complete bipartite graph with two times three vertices.** -/
theorem eulerChar_configuration_completeBipartiteThree :
    TauCeti.eulerChar (OrderedConfiguration completeBipartiteThree.Realization 2) = -6 := by
  rw [eulerChar_configuration_two]
  simp [degree_completeBipartiteThree]

theorem isSimple_completeFive : completeFive.IsSimple :=
  ⟨fun e => e.2.ne, by
    change Function.Injective fun e : {p : Fin 5 × Fin 5 // p.1 < p.2} => s(e.1.1, e.1.2)
    decide⟩

/-- No subdivision is needed for two points on the complete graph with five vertices. -/
example : ∃ e : completeFive.discretizedConfiguration (fun _ => 1) 2 ≃ₕ
    OrderedConfiguration completeFive.Realization 2,
      e.toFun = ⟨Subtype.val, continuous_subtype_val⟩ :=
  exists_homotopyEquiv_discretized_two isSimple_completeFive

end TopComb.Multigraph

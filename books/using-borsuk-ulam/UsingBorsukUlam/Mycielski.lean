module

public import TopComb.Nerve.MycielskiSuspension

/-!
# Section 5.9: neighborhood complexes of generalized Mycielski graphs

Theorem 5.9.6 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (p. 133). The generalized Mycielski
graph `M_r(G)` is `TopComb.mycielskiGraph r G` (`TopComb/Nerve/MycielskiSuspension.lean`), on
`Option (V × Fin r)`: `none` is the vertex `z`, and `some (v, i)` is the book's `(v, i + 1)`. The
neighborhood complex `N(G)` is `TopComb.neighborhoodPre G`, as in Theorem 5.9.4, and the suspension
is the simplicial suspension `TopComb.Nerve.suspension`, the join with the two-point complex `S⁰`.
-/

@[expose] public section

namespace UsingBorsukUlam

open TopComb
open scoped ContinuousMap

/-- **Theorem 5.9.6** (Gyárfás, Jensen and Stiebitz), J. Matoušek, *Using the Borsuk–Ulam Theorem*,
p. 133: for every graph `G` with at least one vertex and every `r ≥ 2`, the neighborhood complex of
`M_r(G)` is homotopy equivalent to the suspension of `N(G)`. The suspension is the simplicial
suspension `N(G) * S⁰`. The proof (`TopComb.Mycielski.nonempty_homotopyEquiv_suspension`) covers
`N(M_r(G))` by the closed star of `z`, a cone, and the deletion of `z`, which is strongly
collapsible; their intersection, the link of `z`, is a copy of `N(G)`. -/
theorem theorem_5_9_6 {V : Type*} [Nonempty V] (G : SimpleGraph V) (r : ℕ) (hr : 2 ≤ r) :
    Nonempty (Nerve.Poly (neighborhoodPre (mycielskiGraph r G)) ≃ₕ
      Nerve.Poly (Nerve.suspension (neighborhoodPre G))) :=
  Mycielski.nonempty_homotopyEquiv_suspension G hr

end UsingBorsukUlam

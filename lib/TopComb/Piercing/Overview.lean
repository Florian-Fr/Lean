module

public import TopComb.Piercing.EpsilonNets
public import TopComb.Piercing.PQ

@[expose] public section

/-!
# Piercing: transversals of families of sets, weak ε-nets and the (p, q)-theorem

A set of points *pierces* a family of sets if it meets every member. The modules in this directory
bound the number of points that are needed.

## Statements

* `TopComb.Piercing.exists_isFractionalTransversal_isFractionalMatching`,
  `TopComb.Piercing.fractionalTransversalNumber_eq`: **duality**. For a finite family of nonempty
  sets the fractional transversal number is the fractional matching number, and both are attained.
  It is derived from the minimax theorem
  `TopComb.Piercing.exists_mem_probVectors_vecMul_le_le_mulVec` for matrices.
* `TopComb.Piercing.exists_weakNet`, `TopComb.Piercing.exists_weakNet_finset`,
  `TopComb.Piercing.exists_weakNet_mass`: **weak ε-nets for convex sets** (N. Alon, I. Bárány,
  Z. Füredi, D. J. Kleitman). For a finite family of points in `ℝ^d` there are at most
  `(2 (d + 1))^d / ε^(d + 1)` points that meet all convex sets with at least the fraction `ε` of the
  given points.
* `TopComb.Piercing.exists_piercing_of_hasPQProperty`,
  `TopComb.Piercing.exists_piercing_of_hasPQProperty_of_isCompact`: **the (p, q)-theorem** of N.
  Alon and D. J. Kleitman for finite families of convex sets and for infinite families of compact
  convex sets, with the bound `TopComb.Piercing.pqBound`.
* `TopComb.Piercing.exists_epsNet`, `TopComb.Piercing.exists_epsNet_of_not_shatters`: **ε-nets for
  set systems of bounded VC dimension** (D. Haussler, E. Welzl), with at most `(8 d / ε) log₂ (8 d /
  ε)` points, rounded up, for VC dimension at most `d ≥ 1`.
* `TopComb.Piercing.exists_piercing_of_four_three`: an example.

## The proof of the (p, q)-theorem

By the fractional Helly theorem some point lies in a fixed fraction of the sets, for every choice of
multiplicities. By duality this gives weights of total mass one on finitely many points such that
every set of the family has at least a fixed mass. A weak ε-net for these weights pierces the
family.

## References

* N. Alon, D. J. Kleitman, *Piercing convex sets and the Hadwiger–Debrunner (p, q)-problem*, Adv.
  Math. 96 (1992), 103–112.
* N. Alon, I. Bárány, Z. Füredi, D. J. Kleitman, *Point selection and weak ε-nets for convex hulls*,
  Combin. Probab. Comput. 1 (1992), 189–200.
* D. Haussler, E. Welzl, *ε-nets and simplex range queries*, Discrete Comput. Geom. 2 (1987),
  127–151.
-/

open Finset

namespace TopComb.Piercing

/-- **Example.** Let a family of nonempty compact convex sets in the plane have the property that
among any four members some three have a common point. Then `41674500` points meet all members. The
number does not depend on the family; it is not the least possible one. -/
theorem exists_piercing_of_four_three {ι : Type*} {U : ι → Set (EuclideanSpace ℝ (Fin 2))}
    (hU : ∀ i, Convex ℝ (U i)) (hne : ∀ i, (U i).Nonempty) (hc : ∀ i, IsCompact (U i))
    (h : HasPQProperty 4 3 U) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin 2)), #N ≤ 41674500 ∧ ∀ i, ∃ x ∈ N, x ∈ U i := by
  have h2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have h3 := exists_piercing_of_hasPQProperty_of_isCompact hU hne hc (by rw [h2]) (by norm_num) h
  rwa [h2, show pqBound 2 4 = 41674500 by decide] at h3

end TopComb.Piercing

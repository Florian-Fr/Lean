module

public import TopComb.GraphComplexes.Bipartite
public import TopComb.GraphComplexes.BoundedDegree
public import TopComb.GraphComplexes.ChessboardSharpness
public import TopComb.GraphComplexes.Disconnected
public import TopComb.GraphComplexes.Forests
public import TopComb.GraphComplexes.NotConnected

/-!
# Complexes of graphs

A monotone property of graphs with a finite set `V` of vertices, that is, a set `𝒢` of graphs that
contains with a graph all its subgraphs, is a simplicial complex: its points are the potential edges
(`TopComb.PotentialEdge V`), and its faces are the edge sets of the graphs in `𝒢`
(`TopComb.graphPropertyComplex 𝒢 h`). The symmetric group acts on it
(`TopComb.IsGraphProperty.isInvariant_graphPropertyComplex`).

## General constructions

* Links and deletions of an edge, and the dual property, which consists of the graphs whose
  complement is not in `𝒢`: `TopComb.GraphComplexes.link_graphPropertyComplex`,
  `TopComb.GraphComplexes.deletion_graphPropertyComplex`,
  `TopComb.GraphComplexes.alexanderDual_graphPropertyComplex`.
* Combinatorial Alexander duality, for all simplicial complexes on a finite set and for graph
  properties: `TopComb.nonempty_alexanderDuality`,
  `TopComb.GraphComplexes.nonempty_redCohom_dualProperty_equiv`.
* Acyclic matchings on families of finite sets: `TopComb.HasCriticalSets`,
  `TopComb.GraphComplexes.HasCriticalGraphs`.

## Homotopy types, for `n` vertices

| Graphs | Spheres | Dimension | Theorem |
| --- | --- | --- | --- |
| not connected | `(n - 1)!` | `n - 3` | `nonempty_homotopyEquiv_disconnectedComplex` |
| forests | `matroidSphereNumber` | `n - 2` | `nonempty_homotopyEquiv_forestComplex` |
| not 2-connected | `(n - 2)!` | `2 n - 5` | `nonempty_homotopyEquiv_notConnectedComplex_two` |
| bipartite | `\|bipartiteSignSum n\|` | `n - 2` | `nonempty_homotopyEquiv_bipartiteComplex` |

In these theorems, except the one on forests, and in the section on matchings the sets of vertices
are in `Type`.

## Matchings and chessboard complexes

The complex of the graphs with degrees at most one is the matching complex `M_n`
(`TopComb.GraphComplexes.map_boundedDegreeComplex_one`). Its connectivity is that of the bound of
Björner, Lovász, Vrećica and Živaljević: for `n ≥ 3` it is `k`-connected if and only if
`k ≤ ⌊(n + 1) / 3⌋ - 2` (`TopComb.GraphComplexes.connGE_matchingPre_two_iff`), and chessboard
complexes have the analogous property (`TopComb.GraphComplexes.isConnBelow_poly_rookPre_iff`). For
`n = 3 k + 7` the first nonvanishing homology group is `ℤ/3`
(`TopComb.GraphComplexes.nonempty_singularHomology_matchingPre_equiv`). The matching complex is the
Alexander dual of the complex of the graphs that are not `(n - 2)`-connected, so the integral
cohomology of the latter has torsion
(`TopComb.GraphComplexes.nonempty_redCohom_notConnectedComplex_equiv_zmod`).

The examples below are the cases of four and of seven vertices.
-/

public section

open scoped ContinuousMap

namespace TopComb.GraphComplexes

/-- The complex of the disconnected graphs on four vertices is a wedge of six circles. -/
example : Nonempty (Nerve.Poly (disconnectedComplex (Fin 4)) ≃ₕ TopCat.sphereBouquet 6 1) := by
  have h := nonempty_homotopyEquiv_disconnectedComplex (V := Fin 4) (by simp)
  rw [Nat.card_fin] at h
  exact h

/-- The complex of the graphs on four vertices that are not 2-connected is a wedge of two spheres of
dimension three. -/
example : Nonempty (Nerve.Poly (notConnectedComplex (Fin 4) 2) ≃ₕ TopCat.sphereBouquet 2 3) := by
  have h := nonempty_homotopyEquiv_notConnectedComplex_two (V := Fin 4) (by simp)
  rw [Nat.card_fin] at h
  exact h

/-- The complex of the bipartite graphs on four vertices is a wedge of three spheres of dimension
two. -/
example : Nonempty (Nerve.Poly (bipartiteComplex (Fin 4)) ≃ₕ TopCat.sphereBouquet 3 2) := by
  have h := nonempty_homotopyEquiv_bipartiteComplex (V := Fin 4) (d := 2) (by simp)
  rwa [bipartiteSignSum_four] at h

/-- The first homology group of the matching complex on seven vertices is `ℤ/3`. -/
example : Nonempty (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Nerve.Poly
      (MatchingConnectivity.matchingPre 2 (Finset.univ : Finset (Fin 7))))) ≃ₗ[ℤ] ZMod 3) :=
  nonempty_singularHomology_matchingPre_equiv (k := 0) (by simp)

/-- For seven vertices, the cohomology of the complex of the graphs that are not 5-connected is
`ℤ/3` in degree 17. -/
example [LinearOrder (PotentialEdge (Fin 7))] [LinearOrder (Finset (Fin 7))] :
    Nonempty (SetChain.RedCohom ℤ (augFaces (notConnectedComplex (Fin 7) (5 : ℕ))) 17 ≃ₗ[ℤ]
      ZMod 3) :=
  nonempty_redCohom_notConnectedComplex_equiv_zmod (k := 0) (by simp) (by decide)

end TopComb.GraphComplexes

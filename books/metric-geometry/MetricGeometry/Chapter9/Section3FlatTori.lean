module

public import TopComb.FlatTori.Overview

/-!
# Chapter 9, Section 3: flat tori

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, p. 340: Theorem 9.3.5 and the text
before it.

The spaces are length spaces with finite distances, and `CurvatureLE 0 X` is the condition of
nonpositive curvature. A flat torus of dimension `k` is a quotient `ℝᵏ / L`, where `L` is a lattice,
with the quotient metric. The rank of an abelian group is its rank as a module over `ℤ`; by
`theorem_9_3_5_rank` the abelian subgroups in question are free of finite rank.

The torus in `theorem_9_3_5` is immersed: it is given by a map `φ` from `ℝᵏ / L` to `X` that
preserves the distances in all balls of a certain radius. For a general subgroup `φ` is not
injective: a flat Klein bottle contains no subset isometric to a flat torus of dimension two, but
its fundamental group contains `ℤ²`.
-/

@[expose] public section

open Metric Module TauCeti TopComb.LengthSpaces TopComb.FlatTori
open scoped IsMulCommutative

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] [IsLengthSpace X] [CompactSpace X] [CurvatureLE 0 X] {p : X}

/-- **Theorem 9.3.5** (p. 340), the rank: every abelian subgroup `G` of the fundamental group of a
compact space of nonpositive curvature is isomorphic to `ℤᵏ`, where `k` is the rank of `G`. -/
theorem theorem_9_3_5_rank (G : Subgroup (FundamentalGroup X p)) [IsMulCommutative G] :
    Nonempty (G ≃* Multiplicative (Fin (finrank ℤ (Additive G)) → ℤ)) :=
  nonempty_mulEquiv_of_isMulCommutative_fundamentalGroup (κ := 0) le_rfl G

/-- **Theorem 9.3.5** (p. 340): let `X` be a compact space of nonpositive curvature whose
fundamental group contains an abelian subgroup `G` of rank `k`. Then there are a flat torus `ℝᵏ / L`
and a map `φ` from the torus to `X` that preserves the distances in all balls of a certain radius
`r > 0` and maps the balls of radius at most `r` onto convex sets. The homomorphism of the
fundamental groups given by `φ` is injective, and its image is `G`, up to the change of the base
point along a path `χ` from `p` to `φ 0`. -/
theorem theorem_9_3_5 (G : Subgroup (FundamentalGroup X p)) [IsMulCommutative G] {k : ℕ}
    (hk : finrank ℤ (Additive G) = k) :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin k))) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (φ : C(EuclideanSpace ℝ (Fin k) ⧸ L.toAddSubgroup, X)),
      (∃ r > 0, (∀ t, ∀ a ∈ ball t r, ∀ b ∈ ball t r, dist (φ a) (φ b) = dist a b) ∧
        ∀ t, ∀ s ≤ r, IsGeodConvex (φ '' ball t s)) ∧
      Function.Injective (FundamentalGroup.map φ 0) ∧
      ∃ χ : Path p (φ 0), (FundamentalGroup.map φ 0).range =
        G.map (FundamentalGroup.fundamentalGroupMulEquivOfPath χ).toMonoidHom := by
  subst hk
  exact exists_immersed_flatTorus (κ := 0) le_rfl G

/-- **Before Theorem 9.3.5** (p. 340): if two commuting elements `a` and `b` of the fundamental
group of a compact space of nonpositive curvature do not belong to a common cyclic subgroup, then
they come from a flat torus of dimension two, in the sense of `theorem_9_3_5`. -/
theorem theorem_9_3_5_commute {a b : FundamentalGroup X p} (hab : a * b = b * a)
    (hcyc : ¬ ∃ C : Subgroup (FundamentalGroup X p), IsCyclic C ∧ a ∈ C ∧ b ∈ C) :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (φ : C(EuclideanSpace ℝ (Fin 2) ⧸ L.toAddSubgroup, X)),
      (∃ r > 0, (∀ t, ∀ a ∈ ball t r, ∀ b ∈ ball t r, dist (φ a) (φ b) = dist a b) ∧
        ∀ t, ∀ s ≤ r, IsGeodConvex (φ '' ball t s)) ∧
      Function.Injective (FundamentalGroup.map φ 0) ∧
      ∃ χ : Path p (φ 0), (FundamentalGroup.map φ 0).range =
        (Subgroup.closure {a, b}).map
          (FundamentalGroup.fundamentalGroupMulEquivOfPath χ).toMonoidHom :=
  exists_immersed_flatTorus_of_commute (κ := 0) le_rfl hab hcyc

end MetricGeometry

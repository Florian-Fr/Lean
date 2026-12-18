# Spaces With a Compact Lie Group of Transformations

A. M. Gleason, *Spaces With a Compact Lie Group of Transformations*, Proceedings of the American
Mathematical Society 1(1), 35–43 (1950).

Source: doi:10.1090/S0002-9939-1950-0033830-7 — https://doi.org/10.1090/S0002-9939-1950-0033830-7

Formalized in this collection; the authors of the paper were not involved.

Develops extensions and local cross-sections for compact Lie transformation groups. The
principal-bundle case and equivariant extension theorem in Bredon’s formulation.

Formalization: TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorems 3.3 and 3.6, free-action case | `TopComb.hasEquivariantCharts_of_lieGroup` | proved | The printed 3.3 concerns one point with trivial stabilizer; 3.6 concerns a neighborhood of constant orbit type. The formalized free global action gives local principal-bundle charts over every orbit. |
| Equivariant extension (Bredon Theorem I.2.3) | `TopComb.exists_equivariant_extension_of_compactSpace` | proved | A continuous equivariant map from a closed invariant subset of a normal G-space into a finite-dimensional representation extends equivariantly. This is the associated Tietze–Gleason extension, not a literal restatement of §1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.hasEquivariantCharts_of_lieGroup` | [Lean file](../../lib/TopComb/TransformationGroups/FreeActionBundle.lean) | [Audit](../../lib/Audit/StructureBundle.lean) |
| `TopComb.exists_equivariant_extension_of_compactSpace` | [Lean file](../../lib/TopComb/TransformationGroups/Extension.lean) | [Audit](../../lib/Audit/TransformationGroups.lean) |

## Differences from the paper

The free-action wrapper assumes all stabilizers trivial, whereas Theorem 3.3 is local and 3.6 allows
a nontrivial locally constant orbit type.

In the extension theorem G is a compact topological group acting continuously on a normal space X, A
⊆ X is closed and invariant, and the representation is a continuous homomorphism ρ : G →* GL(n, ℝ)
acting on ℝⁿ = Fin n → ℝ; a map φ : A → ℝⁿ with φ(ga) = ρ(g)φ(a) extends to ψ : X → ℝⁿ with ψ(gx) =
ρ(g)ψ(x).

In the free-action result K is a compact Lie group (a compact group with a smooth Lie group
structure over a model with corners) acting continuously and freely on a completely regular
Hausdorff space. “Principal K-bundle” is read as: the orbit map X → X/K is continuous and every
point of X/K lies in the domain of an equivariant chart K × U ≅ π⁻¹(U)
(TopComb.HasEquivariantCharts); this is Bredon’s remark after Corollary II.1.2 (p. 72), attributed
there to Gleason.


## Not formalized

- The general constant-orbit-type theorem and §4 applications to arbitrary topological groups are
  not mapped here.

## Sources consulted

- https://www.jstor.org/stable/i335843
- https://www.scribd.com/document/853683908/Gleason-Spaces-with-a-compact-Lie-group-of-transformations
  (printed §§1,3, especially 3.3–3.6)
- G. E. Bredon, Introduction to Compact Transformation Groups (Academic Press, 1972), Theorem I.2.3
  and the remark after Corollary II.1.2, p. 72 (statement forms used by the library; book package
  theorem_I_2_3 and remark_II_1_2)

# Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three

Austin Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
preprint (2026).

Source: arXiv:2612.12823 — https://arxiv.org/abs/2612.12823

Formalized in this collection; the authors of the paper were not involved.

Grünbaum conjectured that every triangulation of a closed orientable surface has an edge colouring
with three colours in which every triangle has all three colours; dually, every cubic graph with a
polyhedral embedding in a closed orientable surface has a Tait colouring. The paper gives a cubic
graph on 54 vertices with a polyhedral embedding in genus three and no Tait colouring, built by two
dot products from the Blanuša snark and a snark on 20 vertices, and a star product with the Heawood
graph gives one on 66 vertices in genus four. Repeating the star product gives counterexamples in
every genus g ≥ 3. Theorem 1 for cubic graphs and for triangulations, the counterexamples in every
genus g ≥ 3, the equivalence of the two forms of the conjecture, Lemmas 1 to 4 and the theorem of
Isaacs on dot products.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.GrunbaumColoring.exists_genus_three_and_four` | proved | There are cubic graphs on 54 and on 66 vertices with polyhedral embeddings in the closed orientable surfaces of genus 3 and 4 and without a Tait colouring. |
| Theorem 1, triangulation of genus three | `TopComb.GrunbaumColoring.exists_triangulation_genus_three` | proved | A triangulation of the closed orientable surface of genus 3 with 23 vertices and 54 triangles without a Grünbaum colouring. Its polyhedron is homeomorphic to the polygon with the word a₁b₁a₁⁻¹b₁⁻¹a₂b₂a₂⁻¹b₂⁻¹a₃b₃a₃⁻¹b₃⁻¹. |
| Theorem 1, triangulation of genus four | `TopComb.GrunbaumColoring.exists_triangulation_genus_four` | proved | The same in genus 4, with 27 vertices and 66 triangles. |
| Section 5, every genus | `TopComb.GrunbaumColoring.exists_not_edgeColorable_of_three_le` | proved | For every g ≥ 3 a cubic graph on 54 + 12(g − 3) vertices with a polyhedral embedding in genus g and without a Tait colouring. |
| Title, every genus | `TopComb.GrunbaumColoring.exists_triangulation_of_three_le` | proved | For every g ≥ 3 a triangulation of the closed orientable surface of genus g with 23 + 4(g − 3) vertices and 54 + 12(g − 3) triangles without a Grünbaum colouring. |
| Section 1, the two forms of the conjecture | `TopComb.GrunbaumColoring.forall_exists_isGrunbaumColoring_iff` | proved | For each genus g, every triangulation of the surface of genus g has a Grünbaum colouring if and only if every cubic graph with a polyhedral embedding in genus g has a Tait colouring. |
| Section 1, duality | `TopComb.GrunbaumColoring.exists_isGrunbaumColoring_iff_dualGraph` | proved | A triangulated surface has a Grünbaum colouring if and only if its dual graph has a Tait colouring. |
| Section 1, dual of an embedding | `TopComb.GrunbaumColoring.RotationSystem.nonempty_dualComplex_homeomorph` | proved | The dual complex of a polyhedral embedding of genus g of a cubic graph is homeomorphic to the surface of genus g. |
| Lemma 1 | `TopComb.GrunbaumColoring.exists_rotationSystem_of_degree_four` | proved | Joining two embeddings at vertices of degree four. |
| Lemma 1, every degree | `TopComb.GrunbaumColoring.IsVertexJoin.exists_rotationSystem_next` | proved | The same construction at vertices of any degree. |
| Lemma 2 | `TopComb.GrunbaumColoring.exists_isIteratedDotProduct` | proved | Successive dot products with a polyhedral embedding of the sum of the genera. |
| Lemma 4 (cited) | `TopComb.GrunbaumColoring.IsStarProduct.edgeColorable_iff` | proved | A star product has a Tait colouring if and only if both factors have one. |
| Section 4, the snarks | `TopComb.GrunbaumColoring.not_edgeColorable_blanusaSnark` | proved | The Blanuša snark B has no Tait colouring. |
| Section 4, the snark on 20 vertices | `TopComb.GrunbaumColoring.not_edgeColorable_snarkTwenty` | proved | The snark Sn₇ has no Tait colouring. |
| Section 4, G₃ | `TopComb.GrunbaumColoring.hasPolyhedralEmbedding_genusThreeGraph` | proved | The embedding of G₃ of Figure 8 is polyhedral of genus 3. |
| Section 4, G₃ as dot products | `TopComb.GrunbaumColoring.isDotProduct_genusThreeGraph` | proved | G₃ is obtained from B by two dot products with Sn₇. |
| Section 4, Heawood graph | `TopComb.GrunbaumColoring.hasPolyhedralEmbedding_heawoodGraph` | proved | The Heawood graph has a polyhedral embedding in the torus. |
| Section 4, G₄ | `TopComb.GrunbaumColoring.isStarProduct_genusFourGraph` | proved | G₄ is a star product of G₃ and the Heawood graph. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.GrunbaumColoring.exists_genus_three_and_four` | [Lean file](../../lib/TopComb/GrunbaumColoring/GenusFour.lean) | [Audit](../../lib/Audit/GrunbaumColoring.lean) |
| `TopComb.GrunbaumColoring.exists_triangulation_genus_three` | [Lean file](../../lib/TopComb/GrunbaumColoring/Counterexamples.lean) | [Audit](../../lib/Audit/GrunbaumColoring.lean) |
| `TopComb.GrunbaumColoring.exists_triangulation_genus_four` | [Lean file](../../lib/TopComb/GrunbaumColoring/Counterexamples.lean) | [Audit](../../lib/Audit/GrunbaumColoring.lean) |
| `TopComb.GrunbaumColoring.exists_not_edgeColorable_of_three_le` | [Lean file](../../lib/TopComb/GrunbaumColoring/EveryGenus.lean) | [Audit](../../lib/Audit/GrunbaumColoring.lean) |
| `TopComb.GrunbaumColoring.exists_triangulation_of_three_le` | [Lean file](../../lib/TopComb/GrunbaumColoring/Counterexamples.lean) | [Audit](../../lib/Audit/GrunbaumColoring.lean) |
| `TopComb.GrunbaumColoring.forall_exists_isGrunbaumColoring_iff` | [Lean file](../../lib/TopComb/GrunbaumColoring/SurfaceDuality.lean) | [Audit](../../lib/Audit/GrunbaumColoring.lean) |
| `TopComb.GrunbaumColoring.exists_isGrunbaumColoring_iff_dualGraph` | [Lean file](../../lib/TopComb/GrunbaumColoring/SurfaceDuality.lean) | [Audit](../../lib/Audit/GrunbaumColoring.lean) |
| `TopComb.GrunbaumColoring.RotationSystem.nonempty_dualComplex_homeomorph` | [Lean file](../../lib/TopComb/GrunbaumColoring/GrunbaumColorings.lean) | [Audit](../../lib/Audit/GrunbaumColoring.lean) |
| `TopComb.GrunbaumColoring.exists_rotationSystem_of_degree_four` | [Lean file](../../lib/TopComb/GrunbaumColoring/PolyhedralJoins.lean) | [Audit](../../lib/Audit/GrunbaumColoring.lean) |
| `TopComb.GrunbaumColoring.IsVertexJoin.exists_rotationSystem_next` | [Lean file](../../lib/TopComb/GrunbaumColoring/PolyhedralJoins.lean) | [Audit](../../lib/Audit/GrunbaumColoring.lean) |
| `TopComb.GrunbaumColoring.exists_isIteratedDotProduct` | [Lean file](../../lib/TopComb/GrunbaumColoring/SuccessiveDotProducts.lean) | [Audit](../../lib/Audit/GrunbaumColoring.lean) |
| `TopComb.GrunbaumColoring.IsStarProduct.edgeColorable_iff` | [Lean file](../../lib/TopComb/GrunbaumColoring/VertexJoins.lean) | [Audit](../../lib/Audit/GrunbaumColoring.lean) |
| `TopComb.GrunbaumColoring.not_edgeColorable_blanusaSnark` | [Lean file](../../lib/TopComb/GrunbaumColoring/Snarks.lean) | [Audit](../../lib/Audit/GrunbaumColoring.lean) |
| `TopComb.GrunbaumColoring.not_edgeColorable_snarkTwenty` | [Lean file](../../lib/TopComb/GrunbaumColoring/Snarks.lean) | [Audit](../../lib/Audit/GrunbaumColoring.lean) |
| `TopComb.GrunbaumColoring.hasPolyhedralEmbedding_genusThreeGraph` | [Lean file](../../lib/TopComb/GrunbaumColoring/GenusThree.lean) | [Audit](../../lib/Audit/GrunbaumColoring.lean) |
| `TopComb.GrunbaumColoring.isDotProduct_genusThreeGraph` | [Lean file](../../lib/TopComb/GrunbaumColoring/GenusThree.lean) | [Audit](../../lib/Audit/GrunbaumColoring.lean) |
| `TopComb.GrunbaumColoring.hasPolyhedralEmbedding_heawoodGraph` | [Lean file](../../lib/TopComb/GrunbaumColoring/Snarks.lean) | [Audit](../../lib/Audit/GrunbaumColoring.lean) |
| `TopComb.GrunbaumColoring.isStarProduct_genusFourGraph` | [Lean file](../../lib/TopComb/GrunbaumColoring/GenusFour.lean) | [Audit](../../lib/Audit/GrunbaumColoring.lean) |

## Differences from the paper

An embedding in the closed orientable surface of genus g is a rotation system of a connected graph
with V − E + F = 2 − 2g, the faces being the orbits of the face permutation. That a rotation system
is the same as a cellular embedding is not formalized for general graphs; for polyhedral embeddings
of cubic graphs the dual triangulated surface is proved homeomorphic to the surface of genus g.

The embeddings of G₃ and G₄ are checked directly from Figures 8 and 9 by tables decided in the
kernel, not derived through Lemma 2 from embeddings of Y′ and S′. The absence of Tait colourings
follows the paper, through the theorem of Isaacs and Lemma 4, which are proved here.

The theorem of Isaacs and Lemma 3, both cited in the paper, are proved
(IsDotProduct.not_edgeColorable, IsStarProduct.hasPolyhedralEmbedding). Lemmas 1, 3 and 4 and the
dot product are stated for every graph with the described structure. In Lemma 2 the new edges e_i
and f_i are joined to the neighbours of x_i and y_i, a special case of the printed statement.

The vertex x of G₃ and G₄ is the vertex x + 1 of the figures.


## Not formalized

- The 64- and 76-vertex examples of Section 5.
- The embeddings of Y′ (Figure 5) and S′ in the torus, and so the derivation of G₃ through Lemma 2.
- The computer searches of Section 3 and the minimality of the genus of G₃ and G₄ in Section 6.
- The bounds for the smallest counterexample and the discussion of genus two in Section 5.

## Sources consulted

- arXiv:2612.12823v1 (full text)

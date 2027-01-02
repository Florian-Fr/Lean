import HananiTutteGenusThree.EmbeddingApprox
import HananiTutteGenusThree.HananiTutteMain

/-!
# Theorem 1 and Corollary 2 without cited input

Milestone M7 of the formalization of the cited inputs. With the embedding–rotation principle
proved (`embeddingRotationPrinciple`, module `EmbeddingApprox`):

* `heffterEdmondsYoungs`: the cited proposition `HeffterEdmondsYoungs` holds;
* `K_topologicalGenus_eq_four`: the topological orientable genus of `K` is four;
* `KkTopologicalGenus_eq`: the topological orientable genus of `K_k` is `4k` (`k ≥ 1`);
* `HananiTutteMain_unconditional` and `Corollary2_unconditional`: Theorem 1 and Corollary 2 of
  the manuscript in formal form, with all parts unconditional.

The conditional versions (`HananiTutteGenusThree.K_topologicalGenus_eq_four`,
`HananiTutteGenusThree.Corollary.KkTopologicalGenus_eq`, `HananiTutteMain`, `Corollary2`) are
unchanged; `BattleHararyKodamaYoungs` is no longer needed for any of the package's results.
-/

namespace HananiTutteGenusThree.Embedding

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Upper HananiTutteGenusThree.Corollary
open HananiTutteGenusThree.CorollaryDrawing TopComb.TriangulatedSurfaces

/-- **The rotation principle of Heffter, Edmonds and Youngs** (formerly a cited hypothesis). -/
theorem heffterEdmondsYoungs : HeffterEdmondsYoungs :=
  heffterEdmondsYoungs_of_principle embeddingRotationPrinciple

/-- **The topological orientable genus of `K` is four**, without cited input. -/
theorem K_topologicalGenus_eq_four :
    topologicalGenus (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) = 4 :=
  K_topologicalGenus_eq_four_of_principle embeddingRotationPrinciple

/-- `K` does not embed in the closed orientable surface of genus `g < 4`. -/
theorem K_embeds_genus_ge_four (g : ℕ)
    (h : EmbedsInOrientable (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) g) : 4 ≤ g :=
  Grid.K_embeds_genus_ge_four heffterEdmondsYoungs g h

/-- **The topological orientable genus of `K_k` is `4k`**, without cited input. -/
theorem KkTopologicalGenus_eq (k : ℕ) (hk : 1 ≤ k) :
    KkTopologicalGenus k = ((4 * k : ℕ) : ℕ∞) :=
  KkTopologicalGenus_eq_of_principle embeddingRotationPrinciple k hk

/-- **Theorem 1 (formal form, unconditional).** The explicit graph `K` has combinatorial and
topological orientable genus four, embeds in the closed orientable surface of genus four, and has
a proper independently even drawing on the closed orientable surface of genus three. -/
theorem HananiTutteMain_unconditional :
    KRotationGenus = 4 ∧
    (∃ Dr : KDrawing (WordSpace (SurfaceType.orientable 4).word), Dr.IsEmbedding) ∧
    EmbedsInOrientable (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) 4 ∧
    (∃ Dr : KDrawing (WordSpace (SurfaceType.orientable 3).word),
      Dr.IsProper ∧ Dr.IndependentlyEven) ∧
    topologicalGenus (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) = 4 :=
  ⟨HananiTutteMain.1, HananiTutteMain.2.1, HananiTutteMain.2.2.1, HananiTutteMain.2.2.2.1,
    K_topologicalGenus_eq_four⟩

/-- **Corollary 2 (formal form, unconditional).** For every `k ≥ 1`, the disjoint union `K_k`
has combinatorial and topological orientable genus `4k`, embeds in the surface of genus `4k`,
and has a proper independently even drawing on the surface of genus `3k`, so its `ℤ₂`-genus is at
most `3k`. -/
theorem Corollary2_unconditional (k : ℕ) (hk : 1 ≤ k) :
    KkRotationGenus k = ((4 * k : ℕ) : ℕ∞) ∧
    (∃ Dr : KkDrawing k (WordSpace (SurfaceType.orientable (4 * k)).word), Dr.IsEmbedding) ∧
    EmbedsInOrientable (kkTail : KkDart k → KkVertex k) (kkEdge : KkDart k → KkEdge k)
      (4 * k) ∧
    (∃ Dr : KkDrawing k (WordSpace (SurfaceType.orientable (3 * k)).word),
      Dr.IsProper ∧ Dr.IndependentlyEven) ∧
    KkZ2Genus k ≤ ((3 * k : ℕ) : ℕ∞) ∧
    KkTopologicalGenus k = ((4 * k : ℕ) : ℕ∞) :=
  ⟨KkRotationGenus_eq k, KUnion_embedding k hk, kk_embedsInOrientable k hk,
    KUnion_proper_independentlyEven k hk, KkZ2Genus_le k hk,
    Embedding.KkTopologicalGenus_eq k hk⟩

end HananiTutteGenusThree.Embedding

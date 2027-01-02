import HananiTutteGenusThree.CorollaryTopological
import HananiTutteGenusThree.CorollaryEmbeds
import HananiTutteGenusThree.CorollaryDrawingMain

/-!
# Corollary 2: `K_k` has genus `4k` and `ℤ₂`-genus at most `3k`

For every `k ≥ 1`, the disjoint union `K_k` of `k` copies of `K`
* has combinatorial orientable genus exactly `4k` (`KkRotationGenus_eq`, unconditional);
* embeds in the closed orientable surface of genus `4k`, as a drawing and as a topological
  embedding of its realization (`KUnion_embedding`, `kk_embedsInOrientable`);
* has a proper independently-even drawing on the closed orientable surface of genus `3k`
  (`KUnion_proper_independentlyEven`), so its `ℤ₂`-genus is at most `3k`;
* assuming the cited theorems `HeffterEdmondsYoungs` and `BattleHararyKodamaYoungs`, has
  topological orientable genus exactly `4k`.
-/

namespace HananiTutteGenusThree.Corollary

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Upper HananiTutteGenusThree.CorollaryDrawing
open TopComb.TriangulatedSurfaces

/-- The `ℤ₂`-genus of `K_k`: the least genus of a closed orientable surface carrying a proper
independently-even drawing of `K_k`. -/
noncomputable def KkZ2Genus (k : ℕ) : ℕ∞ :=
  ⨅ (g : ℕ) (_ : ∃ Dr : KkDrawing k (OrientableSurface g), Dr.IsProper ∧ Dr.IndependentlyEven),
    (g : ℕ∞)

/-- **The `ℤ₂`-genus of `K_k` is at most `3k`.** -/
theorem KkZ2Genus_le (k : ℕ) (hk : 1 ≤ k) : KkZ2Genus k ≤ ((3 * k : ℕ) : ℕ∞) :=
  iInf₂_le (3 * k) (KUnion_proper_independentlyEven k hk)

/-- **`K_k` embeds topologically in the closed orientable surface of genus `4k`.** -/
theorem kk_embedsInOrientable (k : ℕ) (hk : 1 ≤ k) :
    EmbedsInOrientable (kkTail : KkDart k → KkVertex k) (kkEdge : KkDart k → KkEdge k)
      (4 * k) := by
  obtain ⟨Dr, hDr⟩ := KUnion_embedding k hk
  exact kk_embedsInOrientable_of_drawing Dr hDr

/-- The topological orientable genus of `K_k` is at most `4k`. -/
theorem KkTopologicalGenus_le (k : ℕ) (hk : 1 ≤ k) :
    KkTopologicalGenus k ≤ ((4 * k : ℕ) : ℕ∞) :=
  iInf₂_le (4 * k) (kk_embedsInOrientable k hk)

/-- Assuming the two cited theorems, the topological orientable genus of `K_k` is `4k`. -/
theorem KkTopologicalGenus_eq (hHEY : HeffterEdmondsYoungs) (hBHKY : BattleHararyKodamaYoungs)
    (k : ℕ) (hk : 1 ≤ k) : KkTopologicalGenus k = ((4 * k : ℕ) : ℕ∞) :=
  le_antisymm (KkTopologicalGenus_le k hk) (four_mul_le_KkTopologicalGenus hHEY hBHKY k)

/-- **Corollary 2 (formal form).** For every `k ≥ 1`, the disjoint union `K_k` of `k` copies of
`K`
* has combinatorial orientable genus exactly `4k`;
* embeds in the closed orientable surface of genus `4k`, as a drawing and as a topological
  embedding of its realization;
* has a proper independently-even drawing on the closed orientable surface of genus `3k`, so its
  `ℤ₂`-genus is at most `3k`;
* assuming the cited theorems `HeffterEdmondsYoungs` and `BattleHararyKodamaYoungs`, has
  topological orientable genus exactly `4k`. -/
theorem Corollary2 (k : ℕ) (hk : 1 ≤ k) :
    KkRotationGenus k = ((4 * k : ℕ) : ℕ∞) ∧
    (∃ Dr : KkDrawing k (WordSpace (SurfaceType.orientable (4 * k)).word), Dr.IsEmbedding) ∧
    EmbedsInOrientable (kkTail : KkDart k → KkVertex k) (kkEdge : KkDart k → KkEdge k)
      (4 * k) ∧
    (∃ Dr : KkDrawing k (WordSpace (SurfaceType.orientable (3 * k)).word),
      Dr.IsProper ∧ Dr.IndependentlyEven) ∧
    KkZ2Genus k ≤ ((3 * k : ℕ) : ℕ∞) ∧
    (HeffterEdmondsYoungs → BattleHararyKodamaYoungs →
      KkTopologicalGenus k = ((4 * k : ℕ) : ℕ∞)) :=
  ⟨KkRotationGenus_eq k, KUnion_embedding k hk, kk_embedsInOrientable k hk,
    KUnion_proper_independentlyEven k hk, KkZ2Genus_le k hk,
    fun hHEY hBHKY => KkTopologicalGenus_eq hHEY hBHKY k hk⟩

end HananiTutteGenusThree.Corollary

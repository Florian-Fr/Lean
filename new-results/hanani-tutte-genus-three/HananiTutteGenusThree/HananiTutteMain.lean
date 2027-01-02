import HananiTutteGenusThree.UpperProper
import HananiTutteGenusThree.UpperGadgetFinite
import HananiTutteGenusThree.LowerGenus
import HananiTutteGenusThree.UpperEmbeds

/-!
# The graph `K`: genus four, and a proper independently-even drawing in genus three

* The combinatorial orientable genus of `K` (least genus of the capped ribbon surface of a
  rotation system of `K`) is exactly four: at least four by the lower bound `LowerGenus`, at
  most four by the explicit rotation system `kRotation`.
* `K` embeds in the closed orientable surface of genus four (closed embedded arcs meeting
  exactly at common ends).
* `K` has a proper independently-even drawing on the closed orientable surface of genus three.
* The topological realization of `K` embeds in the closed orientable surface of genus four.
* Assuming the cited Heffter–Edmonds–Youngs rotation principle, `K` has no topological
  embedding in an orientable surface of genus less than four, so its topological orientable
  genus is exactly four.
-/

namespace HananiTutteGenusThree

open Grid Upper TopComb.TriangulatedSurfaces

/-- The explicit rotation system of `K` has genus at most four. -/
theorem kRotation_hasRotationOfGenusLE_four :
    HasRotationOfGenusLE Dart KVertex KEdge rev tail Prod.fst 4 :=
  ⟨UCyc starData,inferInstance,inferInstance,kRotation.ribbon,kRotation.rev_eq,
    kRotation.vertex_eq,kRotation.edge_eq,by rw [kRotation_genus_four.1]; norm_num⟩

/-- **The combinatorial orientable genus of `K` is four.** -/
theorem KRotationGenus_eq_four : KRotationGenus = 4 := by
  refine le_antisymm ?_ four_le_KRotationGenus
  unfold KRotationGenus rotationGenus
  exact_mod_cast iInf₂_le 4 kRotation_hasRotationOfGenusLE_four

/-- Assuming the cited rotation principle, the topological orientable genus of `K` is four. -/
theorem K_topologicalGenus_eq_four (hHEY : HeffterEdmondsYoungs) :
    topologicalGenus (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) = 4 := by
  refine le_antisymm ?_ (four_le_K_topologicalGenus hHEY)
  unfold topologicalGenus
  exact_mod_cast iInf₂_le 4 K_embedsInOrientable_four

/-- **Main theorem (formal form).** The explicit graph `K`
* has combinatorial orientable genus exactly four;
* embeds in the closed orientable surface of genus four, as a drawing and as a topological
  embedding of its realization;
* has a proper independently-even drawing on the closed orientable surface of genus three;
* assuming the cited rotation principle `HeffterEdmondsYoungs`, has topological orientable
  genus exactly four. -/
theorem HananiTutteMain :
    KRotationGenus = 4 ∧
    (∃ Dr : KDrawing (WordSpace (SurfaceType.orientable 4).word), Dr.IsEmbedding) ∧
    EmbedsInOrientable (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) 4 ∧
    (∃ Dr : KDrawing (WordSpace (SurfaceType.orientable 3).word),
      Dr.IsProper ∧ Dr.IndependentlyEven) ∧
    (HeffterEdmondsYoungs →
      topologicalGenus (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) = 4) :=
  ⟨KRotationGenus_eq_four,K_embedding_genus_four,K_embedsInOrientable_four,
    K_proper_independentlyEven_genus_three,K_topologicalGenus_eq_four⟩

end HananiTutteGenusThree

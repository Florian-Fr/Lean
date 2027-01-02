import HananiTutteGenusThree.UpperExact
import HananiTutteGenusThree.UpperStars
import HananiTutteGenusThree.UpperGenusThree

/-!
# Upper bounds for the graph `K`: main theorems

* `kRotation_genus_four`: the explicit rotation system `kRotation` of `K` (with the actual darts,
  tails and reversal of `K`) has capped ribbon surface of Euler characteristic `-6`; this
  surface is homeomorphic to the orientable genus-four normal form and contains the subdivided
  graph as a closed subspace.
* `K_embedding_genus_four`: `K` is embedded in the closed orientable surface of genus four:
  closed embedded arcs meeting exactly at common endpoints.
* `K_independentlyEven_genus_three`: `K` has a drawing on the closed orientable surface of genus
  three by closed embedded arcs avoiding all other vertices, every two independent edges meeting
  in a finite set of even cardinality. Caveat: `IndependentlyEven` counts common points and does
  not require crossings to be transversal; by itself it is satisfiable for every graph in every
  genus. The faithful statement is `K_proper_independentlyEven_genus_three` (with `IsProper`).
-/

namespace HananiTutteGenusThree.Upper

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Ribbon
open TopComb.Nerve TopComb.TriangulatedSurfaces

/-- The explicit rotation system of `K` has genus exactly four. -/
theorem kRotation_genus_four :
    kRotation.ribbon.surface.eulerChar = -6 ∧
    Nonempty (Poly kRotation.ribbon.surface ≃ₜ WordSpace (SurfaceType.orientable 4).word) ∧
    Topology.IsClosedEmbedding kRotation.ribbon.graphInclusion := by
  have he : kRotation.ribbon.surface.eulerChar = -6 := by
    have := euler_eq starData
    push_cast at this
    exact this
  obtain ⟨g,hg,hφ⟩ := glued_surface_exact starData
  have : g = 4 := by push_cast at hg; omega
  subst this
  exact ⟨he,hφ,(gluedRibbon starData).graphInclusion_closedEmbedding⟩

/-- **`K` embeds in the closed orientable surface of genus four.** -/
theorem K_embedding_genus_four :
    ∃ Dr : KDrawing (WordSpace (SurfaceType.orientable 4).word), Dr.IsEmbedding := by
  obtain ⟨-,⟨φ⟩,-⟩ := kRotation_genus_four
  exact ⟨(gluedDrawing starData starWalks).map φ,
    KDrawing.map_isEmbedding _ φ starDrawing_isEmbedding⟩

/-- The glued gadget surface is the orientable surface of genus three. -/
theorem gadgetSurface_genus_three :
    Nonempty (Poly (gluedRibbon gadgetData).surface ≃ₜ
      WordSpace (SurfaceType.orientable 3).word) := by
  obtain ⟨g,hg,hφ⟩ := glued_surface_exact gadgetData
  have : g = 3 := by push_cast at hg; omega
  subst this
  exact hφ

/-- `K` has a drawing on the closed orientable surface of genus three in which independent edges
meet in a finite set of even cardinality. Caveat: this counts common points only and does not
require transversal crossings, so on its own it has no content; the faithful statement is
`K_proper_independentlyEven_genus_three`, which adds `KDrawing.IsProper`. -/
theorem K_independentlyEven_genus_three :
    ∃ Dr : KDrawing (WordSpace (SurfaceType.orientable 3).word), Dr.IndependentlyEven := by
  obtain ⟨φ⟩ := gadgetSurface_genus_three
  exact ⟨(gluedDrawing gadgetData gadgetWalks).map φ,
    KDrawing.map_independentlyEven _ φ gadgetDrawing_independentlyEven⟩

end HananiTutteGenusThree.Upper

module

public import TopComb.MW.PLB.Statements
public import TopComb.Unknot.ConeSetCollapse

@[expose] public section

/-!
# Images of embedded cones collapse (an input of cone-building)

`TopComb.MW.L4.coneImageCollapsesStmt`: `ConeImageCollapsesStmt` (`MW/PLB/Statements.lean`)
holds. The image of a nonempty compact polyhedral cone, seen injectively from its apex, under a
map piecewise affine and injective on it, collapses onto the image of the apex (polyhedral
collapse, `TopComb.Collapses`).

This is the cone input of cone-building. Set-level collapsibility replaces `PolyCollapsible`
along the chain from cone-building to the cut-down.

The proof is `TopComb.collapses_image_coneSet` (`Unknot/ConeSetCollapse.lean`), from the domain
collapse `TopComb.collapses_coneSet` and the invariance of collapses under injective piecewise-affine
maps, `TopComb.Collapses.image` (`PL/Unknot/CollapseImage.lean`).
-/

namespace TopComb.MW.L4

/-- **`ConeImageCollapsesStmt` holds.** -/
theorem coneImageCollapsesStmt : ConeImageCollapsesStmt :=
  fun _ _ _ _ hL hne hi _ hκ hinj => collapses_image_coneSet hL hne hi hκ hinj

end TopComb.MW.L4

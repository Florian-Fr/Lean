module

public import TopComb.BoundaryZigzag.Boundary
public import Mathlib.CategoryTheory.Limits.Cones

/-!
# Extending boundary cones and cocones

For the boundary cap in arXiv:2111.15058, the lower zigzag determines a cone over
the entire interval by the construction of Proposition 3.2. Dually the upper zigzag
determines a cocone. Only the values at minima, respectively maxima, must be retained.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace TopComb.BoundaryZigzag

variable {C : Type*} [Category* C] {I : Interval} (M : I.carrier ⥤ C)

/-- The restriction along the boundary cap, Definition 3.11 of arXiv:2111.15058. -/
abbrev zigzag : Vertex I ⥤ C := boundary I ⋙ M

section Lower

variable (c : Cone (zigzag M))

/-- Transport the projection at a minimal point to an arbitrary point above it. -/
def fromLow (p : I.carrier) (a : I.lower.Corner) (ha : a.val ≤ p) : c.pt ⟶ M.obj p :=
  c.π.app (.low a) ≫ M.map (homOfLE ha)

theorem fromLow_eq (p : I.carrier) (a b : I.lower.Corner) (ha : a.val ≤ p) (hb : b.val ≤ p) :
    fromLow M c p a ha = fromLow M c p b hb := by
  refine Grid.eq_below p (fromLow M c p) ?_ a b ha hb
  intro d hp
  have hh (a : I.lower.Corner) (h : a.val ≤ d.peak) (hv : Vertex.low a ≤ .join d) :
      fromLow M c p a (h.trans hp) = c.π.app (.join d) ≫ M.map (homOfLE hp) := by
    have hw : c.π.app (.low a) ≫ M.map (homOfLE h) = c.π.app (.join d) :=
      c.w (homOfLE hv)
    erw [← hw, Category.assoc, ← M.map_comp, homOfLE_comp]
    rfl
  exact (hh _ d.left_le (Vertex.Rel.lowLeft d)).trans
    (hh _ d.right_le (Vertex.Rel.lowRight d)).symm

/-- The leg of the extended cone at a grid point. -/
def lowerLeg (p : I.carrier) : c.pt ⟶ M.obj p :=
  fromLow M c p _ (I.lower.exists_corner_le p).choose_spec

theorem lowerLeg_eq (p : I.carrier) (a : I.lower.Corner) (ha : a.val ≤ p) :
    lowerLeg M c p = fromLow M c p a ha :=
  fromLow_eq M c p _ a _ ha

/-- The cone on the interval induced by the lower zigzag, as in Proposition 3.2
of arXiv:2111.15058. -/
def lowerCone : Cone M where
  pt := c.pt
  π :=
    { app := lowerLeg M c
      naturality := by
        intro p q f
        obtain ⟨a, h⟩ := I.lower.exists_corner_le p
        erw [Functor.const_obj_map, Category.id_comp, lowerLeg_eq M c p a h,
          lowerLeg_eq M c q a (h.trans (leOfHom f)), fromLow, fromLow,
          Category.assoc, ← M.map_comp]
        rfl }

theorem lowerCone_low (a : I.lower.Corner) : (lowerCone M c).π.app a.val = c.π.app (.low a) := by
  change lowerLeg M c a.val = _
  erw [lowerLeg_eq M c _ a le_rfl, fromLow]
  change c.π.app (.low a) ≫ M.map (𝟙 a.val) = _
  erw [M.map_id, Category.comp_id]

end Lower

section Upper

variable (c : Cocone (zigzag M))

/-- Transport the inclusion at a maximal point to an arbitrary point below it. -/
def toHigh (p : I.carrier) (a : I.upper.Corner) (ha : p ≤ OrderDual.ofDual a.val) :
    M.obj p ⟶ c.pt :=
  M.map (homOfLE ha) ≫ c.ι.app (.high a)

theorem toHigh_eq (p : I.carrier) (a b : I.upper.Corner)
    (ha : p ≤ OrderDual.ofDual a.val) (hb : p ≤ OrderDual.ofDual b.val) :
    toHigh M c p a ha = toHigh M c p b hb := by
  refine Grid.eq_below (G := I.upper) (OrderDual.toDual p) (toHigh M c p) ?_ a b ha hb
  intro d hp
  have hh (a : I.upper.Corner) (h : OrderDual.ofDual d.peak ≤ OrderDual.ofDual a.val)
      (hv : Vertex.meet d ≤ .high a) :
      toHigh M c p a (le_trans (show p ≤ OrderDual.ofDual d.peak from hp) h) =
        M.map (homOfLE (show p ≤ OrderDual.ofDual d.peak from hp)) ≫ c.ι.app (.meet d) := by
    have hw : M.map (homOfLE h) ≫ c.ι.app (.high a) = c.ι.app (.meet d) :=
      c.w (homOfLE hv)
    erw [← hw, ← Category.assoc, ← M.map_comp, homOfLE_comp]
    rfl
  exact (hh _ d.left_le (Vertex.Rel.highLeft d)).trans
    (hh _ d.right_le (Vertex.Rel.highRight d)).symm

/-- The leg of the extended cocone at a grid point. -/
def upperLeg (p : I.carrier) : M.obj p ⟶ c.pt :=
  toHigh M c p _ (I.upper.exists_corner_le (OrderDual.toDual p)).choose_spec

theorem upperLeg_eq (p : I.carrier) (a : I.upper.Corner) (ha : p ≤ OrderDual.ofDual a.val) :
    upperLeg M c p = toHigh M c p a ha :=
  toHigh_eq M c p _ a _ ha

/-- The cocone on the interval induced by the upper zigzag, as in Proposition 3.2
of arXiv:2111.15058. -/
def upperCocone : Cocone M where
  pt := c.pt
  ι :=
    { app := upperLeg M c
      naturality := by
        intro p q f
        obtain ⟨a, h⟩ := I.upper.exists_corner_le (OrderDual.toDual q)
        erw [Functor.const_obj_map, Category.comp_id, upperLeg_eq M c q a h,
          upperLeg_eq M c p a ((leOfHom f).trans h), toHigh, toHigh,
          ← Category.assoc, ← M.map_comp]
        rfl }

theorem upperCocone_high (a : I.upper.Corner) :
    (upperCocone M c).ι.app (OrderDual.ofDual a.val) = c.ι.app (.high a) := by
  change upperLeg M c (OrderDual.ofDual a.val) = _
  erw [upperLeg_eq M c _ a le_rfl, toHigh]
  change M.map (𝟙 (OrderDual.ofDual a.val)) ≫ c.ι.app (.high a) = _
  erw [M.map_id, Category.id_comp]

end Upper

end TopComb.BoundaryZigzag

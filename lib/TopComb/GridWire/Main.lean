module

public import TopComb.GridWire.Coordinates
public import TopComb.GridWire.Range
public import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph

/-!
# A homeomorphism from the grid to its wireframe

The drawing map is a continuous bijection from a compact space to
a Hausdorff space. Its inverse is given by the product tent formula.
The result includes a row, column and single site.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace TopComb.GridWire

open TopComb.SquareBraids Finset AbstractSimplicialComplex

variable {p q : ℕ}


theorem bijective : Function.Bijective (point (p := p) (q := q)) :=
  ⟨fun _ _ h => injective (congrArg Subtype.val h),surjective⟩

theorem continuous_point : Continuous (point (p := p) (q := q)) :=
  continuous_draw.subtype_mk _

/-- The affine identification of the grid realization with its wireframe. -/
def homeo (p q : ℕ) : (grid p q).Realization ≃ₜ ↥(Wire p q) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective point bijective)
    continuous_point

theorem homeo_apply (x : (grid p q).Realization) :
    (homeo p q x).val = draw x.val := rfl

theorem homeo_vertex (v : Site p q) :
    (homeo p q ((grid p q).vertex v)).val = xy v := by
  rw [homeo_apply,vertex_val,draw_vertex]

theorem homeo_inverse (x : ↥(Wire p q)) (v : Site p q) :
    ((homeo p q).symm x).val v = weight v x.val := by
  rw [← weight_draw,← homeo_apply,Homeomorph.apply_symm_apply]

theorem path_connected (p q : ℕ) : PathConnectedSpace ↥(Wire p q) := by
  have : PathConnectedSpace (grid p q).Realization :=
    (grid p q).pathConnectedSpace_realization_of_edgePath (corner p q) connected
  exact (homeo p q).pathConnectedSpace

/-- The fundamental group at any point of the wireframe. -/
def fundamental (x : ↥(Wire p q)) :
    FundamentalGroup ↥(Wire p q) x ≃* FreeGroup (Fin (p*q)) :=
  let _ := path_connected p q
  let v := (grid p q).vertex (corner p q)
  (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x (homeo p q v)).trans
    ((FundamentalGroup.homeomorphMulEquiv (homeo p q) v).symm.trans (gridGroup p q))

end TopComb.GridWire

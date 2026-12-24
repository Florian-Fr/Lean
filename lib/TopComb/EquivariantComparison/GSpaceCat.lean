module

public import TopComb.Equivariant
public import TopComb.AdditiveInvariant.GSpaces

/-!
# Equivariant maps and the category of `G`-spaces

The morphisms of the category `TopComb.GSpaceCat G` of `G`-spaces are the equivariant maps
(`GSpaceCat.homEquiv`), its relation of `G`-homotopy is equivariant homotopy
(`GSpaceCat.gHomotopic_iff`), and its `G`-homotopy equivalences are the maps of equivariant homotopy
equivalences (`GSpaceCat.isGHomotopyEquiv_iff`).
-/

@[expose] public section

open CategoryTheory

universe u

namespace TopComb.GSpaceCat

variable {G : Type u} [Group G] [TopologicalSpace G] {X Y Z : GSpaceCat G}

variable (X Y) in
/-- The morphisms `X ⟶ Y` in the category of `G`-spaces are the equivariant maps `X → Y`. -/
def homEquiv : (X ⟶ Y) ≃ EquivariantMap G X Y where
  toFun f := ⟨f.toFun, f.map_smul⟩
  invFun f := ⟨f.toContinuousMap, f.map_smul⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection keeps the underlying function. -/
@[simp]
theorem coe_homEquiv (f : X ⟶ Y) : ⇑(homEquiv X Y f) = f.toFun := rfl

/-- The inverse bijection keeps the underlying continuous map. -/
@[simp]
theorem homEquiv_symm_toFun (f : EquivariantMap G X Y) :
    ((homEquiv X Y).symm f).toFun = f.toContinuousMap := rfl

/-- The identity morphism corresponds to the identity map. -/
@[simp]
theorem homEquiv_id : homEquiv X X (𝟙 X) = EquivariantMap.id G X := rfl

/-- Composition of morphisms corresponds to composition of equivariant maps. -/
@[simp]
theorem homEquiv_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    homEquiv X Z (f ≫ g) = (homEquiv Y Z g).comp (homEquiv X Y f) := rfl

/-- Two morphisms of `G`-spaces are `G`-homotopic exactly when they are equivariantly homotopic as
equivariant maps. -/
theorem gHomotopic_iff {f g : X ⟶ Y} :
    GHomotopic f g ↔ EquivariantHomotopic (homEquiv X Y f) (homEquiv X Y g) :=
  ⟨fun ⟨H, hH⟩ => ⟨⟨H, hH⟩⟩, fun ⟨H⟩ => ⟨H.toHomotopy, H.map_smul⟩⟩

/-- A morphism of `G`-spaces is a `G`-homotopy equivalence exactly when it is the map of an
equivariant homotopy equivalence. -/
theorem isGHomotopyEquiv_iff {f : X ⟶ Y} :
    IsGHomotopyEquiv f ↔ ∃ e : EquivariantHomotopyEquiv G X Y, e.toFun = homEquiv X Y f := by
  rw [EquivariantHomotopyEquiv.exists_toFun_eq_iff, (homEquiv Y X).symm.exists_congr_left]
  simp only [IsGHomotopyEquiv, gHomotopic_iff, homEquiv_comp, homEquiv_id, Equiv.symm_symm]

end TopComb.GSpaceCat

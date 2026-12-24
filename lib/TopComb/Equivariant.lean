module

public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import PaperLib.Topology.Homotopy.EquivariantDescent
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType

/-!
# Equivariant maps

The module to import for continuous maps that commute with the action of a group (or monoid) `G`.
It brings together the following notions; they are in the root namespace.

**Maps**
* `EquivariantMap G X Y`: the continuous maps `f : X → Y` with `f (g • x) = g • f x`. Such an `f`
  is applied to points like a function; `f.map_smul g x` is the equivariance, `f.toContinuousMap`
  the underlying element of `C(X, Y)`. There are `EquivariantMap.id`, `EquivariantMap.comp`,
  `EquivariantMap.constOfFixed` and `EquivariantMap.restrictSubgroup`.
* `EquivariantHomeomorph G X Y`: the equivariant homeomorphisms.
* `IsFreeAction G X`: the action is free; the same as Mathlib's `IsCancelSMul G X`
  (`isFreeAction_iff_isCancelSMul`).

**Homotopies**
* `EquivariantHomotopy f₀ f₁`: a homotopy through equivariant maps, a map on `[0, 1] × X`.
* `EquivariantHomotopic f₀ f₁`: there is one; an equivalence relation, compatible with composition.
* `EquivariantHomotopyClasses G X Y`: the set `[X, Y]^G` of equivariant homotopy classes.
* `EquivariantHomotopyEquiv G X Y`: the equivariant homotopy equivalences.

**Orbit spaces and fixed points**
* `MulAction.orbitProj G X`: the projection of `X` onto its orbit space
  `MulAction.orbitRel.Quotient G X`.
* `EquivariantMap.orbitMap`, `EquivariantHomeomorph.orbitHomeomorph`,
  `EquivariantHomotopy.orbitHomotopy`, `EquivariantHomotopyEquiv.orbitHomotopyEquiv`: the induced
  maps, homeomorphisms, homotopies and homotopy equivalences of orbit spaces.
* `EquivariantMap.fixedPointMap f H`, `EquivariantHomeomorph.fixedPointHomeomorph`,
  `EquivariantHomotopy.fixedPointHomotopy`, `EquivariantHomotopyEquiv.fixedPointHomotopyEquiv`: the
  same for the fixed point sets `MulAction.fixedPoints H X` of a subgroup `H`.

**Passing between bundled maps and conditions on functions** (proved here)
* `EquivariantMap.isEquivariant` and `EquivariantMap.exists_coe_eq_iff`: a function underlies an
  equivariant map exactly when it is continuous and equivariant.
* `EquivariantMap.equivSubtype`: equivariant maps as elements of `C(X, Y)` with a property.
* `equivariantHomotopic_iff_exists`: equivariant homotopy in terms of a map on `[0, 1] × X`.
* `EquivariantHomotopyEquiv.exists_toFun_eq_iff`: which equivariant maps belong to an equivariant
  homotopy equivalence.

The modules `TopComb.EquivariantComparison.…` compare these notions with the other forms in use in
the library, each of which is adapted to one subject.
-/

@[expose] public section

open scoped unitInterval

section Maps

variable {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SMul G X] [SMul G Y]

namespace EquivariantMap

/-- The function underlying an equivariant map is equivariant. -/
theorem isEquivariant (f : EquivariantMap G X Y) : MulAction.IsEquivariant G f :=
  f.map_smul

/-- A function is the function underlying an equivariant map exactly when it is continuous and
equivariant. -/
theorem exists_coe_eq_iff {f : X → Y} :
    (∃ φ : EquivariantMap G X Y, ⇑φ = f) ↔ Continuous f ∧ MulAction.IsEquivariant G f := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.toContinuousMap.continuous, φ.isEquivariant⟩
  · rintro ⟨hc, he⟩
    exact ⟨⟨⟨f, hc⟩, he⟩, rfl⟩

variable (G X Y) in
/-- Equivariant maps are the same as continuous maps with the property of being equivariant. -/
def equivSubtype :
    EquivariantMap G X Y ≃ {φ : C(X, Y) // ∀ (g : G) (x : X), φ (g • x) = g • φ x} where
  toFun f := ⟨f.toContinuousMap, f.map_smul⟩
  invFun φ := ⟨φ.1, φ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection keeps the underlying continuous map. -/
@[simp]
theorem coe_equivSubtype (f : EquivariantMap G X Y) :
    (equivSubtype G X Y f : C(X, Y)) = f.toContinuousMap := rfl

/-- The inverse bijection keeps the underlying function. -/
@[simp]
theorem coe_equivSubtype_symm
    (φ : {φ : C(X, Y) // ∀ (g : G) (x : X), φ (g • x) = g • φ x}) :
    ⇑((equivSubtype G X Y).symm φ) = φ.1 := rfl

end EquivariantMap

/-- Two equivariant maps `f₀, f₁ : X → Y` are equivariantly homotopic exactly when there is a
continuous map `F : [0, 1] × X → Y`, equivariant at each time, with `F(0, x) = f₀(x)` and
`F(1, x) = f₁(x)`. -/
theorem equivariantHomotopic_iff_exists {f₀ f₁ : EquivariantMap G X Y} :
    EquivariantHomotopic f₀ f₁ ↔ ∃ F : C(I × X, Y),
      (∀ (g : G) t x, F (t, g • x) = g • F (t, x)) ∧ (∀ x, F (0, x) = f₀ x) ∧
        ∀ x, F (1, x) = f₁ x := by
  constructor
  · rintro ⟨H⟩
    exact ⟨H.toHomotopy.toContinuousMap, fun g t x => H.map_smul t g x, H.apply_zero, H.apply_one⟩
  · rintro ⟨F, hG, h0, h1⟩
    exact ⟨⟨⟨F, h0, h1⟩, fun t g x => hG g t x⟩⟩

end Maps

namespace EquivariantHomotopyEquiv

variable {G X Y : Type*} [Monoid G] [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X]
  [MulAction G Y]

/-- An equivariant map is the map of an equivariant homotopy equivalence exactly when it has an
equivariant inverse up to equivariant homotopy. -/
theorem exists_toFun_eq_iff {f : EquivariantMap G X Y} :
    (∃ e : EquivariantHomotopyEquiv G X Y, e.toFun = f) ↔
      ∃ k : EquivariantMap G Y X, EquivariantHomotopic (k.comp f) (EquivariantMap.id G X) ∧
        EquivariantHomotopic (f.comp k) (EquivariantMap.id G Y) := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.invFun, e.left_inv, e.right_inv⟩
  · rintro ⟨k, h₁, h₂⟩
    exact ⟨⟨f, k, h₁, h₂⟩, rfl⟩

end EquivariantHomotopyEquiv

module

public import TopComb.TransformationGroups.SmashProduct
public import TopComb.TransformationGroups.InductionAdjunction

/-!
# Pointed induction `G₊ ∧_H X`

For a subgroup `H` of a topological group `G` and a pointed `H`-space `(X, x₀)`, the pointed
`G`-space `G₊ ∧_H X` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, I.(4.8)) is the
orbit space of `G₊ ∧ X` under `h (g, x) = (g h⁻¹, h x)`. It is obtained from the induced space
`G ×_H X` (`TwistedProduct H X`) by collapsing the `G`-invariant subset `G ×_H {x₀}` of the classes
`[g, x₀]` to the base point; this is the model used here (`PointedInduced x₀`).

The pointed form of the induction adjunction (I.(4.9)) is `PointedInduced.homotopyEquiv`: for a
pointed `G`-space `(Y, y₀)`, `[G₊ ∧_H X, Y]^G_0 ≅ [X, res Y]^H_0`, `[F] ↦ [x ↦ F [e, x]]`, with
inverse `[f] ↦ [[g, x] ↦ g f(x)]`. For a locally compact group `G` the action of `G` on
`G₊ ∧_H X` is continuous (`PointedInduced.continuousSMul`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

variable {G : Type*} [Group G] {H : Subgroup G} {X : Type*} [MulAction H X]

/-- The `G`-invariant subset `G ×_H {x₀} = {[g, x₀]}` of `G ×_H X`. -/
def basepointOrbit (x₀ : X) : SubMulAction G (TwistedProduct H X) where
  carrier := {z | ∃ g : G, z = TwistedProduct.mk g x₀}
  smul_mem' g z := by
    rintro ⟨g', rfl⟩
    exact ⟨g * g', TwistedProduct.smul_mk g g' x₀⟩

theorem mk_mem_basepointOrbit (x₀ : X) (g : G) :
    TwistedProduct.mk g x₀ ∈ basepointOrbit (H := H) x₀ :=
  ⟨g, rfl⟩

/-- The pointed `G`-space `G₊ ∧_H X`: the induced space `G ×_H X` with `G ×_H {x₀}` collapsed to
the base point (tom Dieck, *Transformation Groups*, I.(4.8)). -/
abbrev PointedInduced (x₀ : X) : Type _ :=
  Collapse (basepointOrbit (H := H) x₀)

namespace PointedInduced

variable {x₀ : X}

/-- The class of `(g, x)` in `G₊ ∧_H X`. -/
abbrev mk (g : G) (x : X) : PointedInduced (H := H) x₀ :=
  Collapse.mk _ (TwistedProduct.mk g x)

/-- The base point of `G₊ ∧_H X`. -/
abbrev base : PointedInduced (H := H) x₀ :=
  Collapse.pt _

theorem mk_basepoint (g : G) : (mk g x₀ : PointedInduced (H := H) x₀) = base :=
  Collapse.mk_of_mem (mk_mem_basepointOrbit x₀ g)

theorem smul_mk (g g' : G) (x : X) :
    g • (mk g' x : PointedInduced (H := H) x₀) = mk (g * g') x :=
  congrArg (Collapse.mk _) (TwistedProduct.smul_mk g g' x)

theorem smul_base (g : G) : g • (base : PointedInduced (H := H) x₀) = base :=
  Collapse.smul_pt g

theorem mk_mul_smul (g : G) (h : H) (x : X) :
    (mk (g * h) x : PointedInduced (H := H) x₀) = mk g (h • x) :=
  congrArg (Collapse.mk _) (TwistedProduct.mk_mul_smul g h x)

theorem mk_one_smul (h : H) (x : X) :
    (mk 1 (h • x) : PointedInduced (H := H) x₀) = (h : G) • mk 1 x := by
  rw [smul_mk, ← mk_mul_smul, one_mul, mul_one]

section Topology

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]

/-- For a locally compact group `G`, `G` acts continuously on `G₊ ∧_H X`. -/
theorem continuousSMul [LocallyCompactSpace G] [ContinuousConstSMul H X] :
    ContinuousSMul G (PointedInduced (H := H) x₀) :=
  inferInstance

theorem continuous_mk_one : Continuous fun x : X => (mk 1 x : PointedInduced (H := H) x₀) :=
  Collapse.continuous_mk.comp TwistedProduct.continuous_mk_one

end Topology

/-! ### The pointed induction adjunction -/

section Adjunction

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}

/-- The pointed `H`-map `X → Y`, `x ↦ F [e, x]`, of a pointed `G`-map
`F : G₊ ∧_H X → Y`. -/
def restrict (F : PointedEquivariantMap G (PointedInduced (H := H) x₀) Y base y₀) :
    PointedEquivariantMap H X Y x₀ y₀ :=
  ⟨TwistedProduct.restrictInduction (F.1.comp Collapse.mkMap),
    (congrArg F.1 (mk_basepoint 1)).trans F.2⟩

omit [ContinuousSMul G Y] in
@[simp]
theorem restrict_apply (F : PointedEquivariantMap G (PointedInduced (H := H) x₀) Y base y₀)
    (x : X) : (restrict F).1 x = F.1 (mk 1 x) :=
  rfl

theorem extend_wd (hy₀ : ∀ g : G, g • y₀ = y₀) (f : PointedEquivariantMap H X Y x₀ y₀) :
    ∀ z ∈ basepointOrbit (H := H) x₀, TwistedProduct.extendInduction f.1 z = y₀ := by
  rintro _ ⟨g, rfl⟩
  rw [TwistedProduct.extendInduction_mk, f.2, hy₀]

/-- The pointed `G`-map `G₊ ∧_H X → Y`, `[g, x] ↦ g f(x)`, of a pointed `H`-map `f : X → Y`. -/
def extend (hy₀ : ∀ g : G, g • y₀ = y₀) (f : PointedEquivariantMap H X Y x₀ y₀) :
    PointedEquivariantMap G (PointedInduced (H := H) x₀) Y base y₀ :=
  ⟨Collapse.descendEquivariant (TwistedProduct.extendInduction f.1) hy₀ (extend_wd hy₀ f), rfl⟩

@[simp]
theorem extend_apply (hy₀ : ∀ g : G, g • y₀ = y₀) (f : PointedEquivariantMap H X Y x₀ y₀)
    (g : G) (x : X) : (extend hy₀ f).1 (mk g x) = g • f.1 x :=
  TwistedProduct.extendInduction_mk f.1 g x

/-- Pointed `G`-maps `G₊ ∧_H X → Y` correspond to pointed `H`-maps `X → Y`. -/
def equiv (hy₀ : ∀ g : G, g • y₀ = y₀) :
    PointedEquivariantMap G (PointedInduced (H := H) x₀) Y base y₀ ≃
      PointedEquivariantMap H X Y x₀ y₀ where
  toFun := restrict
  invFun := extend hy₀
  left_inv F := Subtype.ext <| DFunLike.ext _ _ fun z => by
    induction z using Collapse.induction with
    | hmk z =>
      induction z using TwistedProduct.ind with
      | hp g x =>
        change (extend hy₀ (restrict F)).1 (mk g x) = F.1 (mk g x)
        rw [extend_apply, restrict_apply, ← F.1.map_smul, smul_mk, mul_one]
    | hpt => exact F.2.symm
  right_inv f := Subtype.ext <| DFunLike.ext _ _ fun x => by
    change (extend hy₀ f).1 (mk 1 x) = f.1 x
    rw [extend_apply, one_smul]

omit [ContinuousSMul G Y] in
/-- The restriction of a pointed `G`-homotopy on `G₊ ∧_H X` to `X`. -/
theorem restrict_homotopic {F₀ F₁ : PointedEquivariantMap G (PointedInduced (H := H) x₀) Y base y₀}
    (h : PointedEquivariantHomotopic F₀ F₁) :
    PointedEquivariantHomotopic (restrict F₀) (restrict F₁) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨TwistedProduct.restrictInductionHomotopy
    ((K.compRight Collapse.mkMap : EquivariantHomotopy (F₀.1.comp Collapse.mkMap)
      (F₁.1.comp Collapse.mkMap))), fun t => ?_⟩
  change K (t, mk 1 x₀) = y₀
  rw [mk_basepoint]
  exact hK t

variable [ContinuousConstSMul H X]

/-- The extension of a pointed `H`-homotopy between the restrictions of two pointed `G`-maps on
`G₊ ∧_H X` to a pointed `G`-homotopy between them. -/
theorem homotopic_of_restrict (hy₀ : ∀ g : G, g • y₀ = y₀)
    {F₀ F₁ : PointedEquivariantMap G (PointedInduced (H := H) x₀) Y base y₀}
    (h : PointedEquivariantHomotopic (restrict F₀) (restrict F₁)) :
    PointedEquivariantHomotopic F₀ F₁ := by
  obtain ⟨L, hL⟩ := h
  let K := TwistedProduct.extendInductionHomotopy (F₀ := F₀.1.comp Collapse.mkMap)
    (F₁ := F₁.1.comp Collapse.mkMap) L
  have hK : ∀ t, ∀ z ∈ basepointOrbit (H := H) x₀, K (t, z) = y₀ := by
    rintro t _ ⟨g, rfl⟩
    calc K (t, TwistedProduct.mk g x₀) = g • L (t, x₀) :=
          TwistedProduct.extendInductionHomotopyFun_mk L t g x₀
      _ = y₀ := by rw [hL, hy₀]
  exact ⟨Collapse.descendHomotopy K hy₀ hK F₀.2 F₁.2, fun _ => rfl⟩

/-- The pointed induction adjunction on homotopy classes (tom Dieck, *Transformation Groups*,
Proposition I.(4.9)): `[G₊ ∧_H X, Y]^G_0 ≅ [X, res Y]^H_0`, `[F] ↦ [x ↦ F [e, x]]`. -/
def homotopyEquiv (hy₀ : ∀ g : G, g • y₀ = y₀) :
    PointedEquivariantHomotopyClasses G (PointedInduced (H := H) x₀) Y base y₀ ≃
      PointedEquivariantHomotopyClasses H X Y x₀ y₀ :=
  Quotient.congr (equiv hy₀) fun _ _ =>
    ⟨restrict_homotopic, homotopic_of_restrict hy₀⟩

theorem homotopyEquiv_mk (hy₀ : ∀ g : G, g • y₀ = y₀)
    (F : PointedEquivariantMap G (PointedInduced (H := H) x₀) Y base y₀) :
    homotopyEquiv hy₀ (PointedEquivariantHomotopyClasses.mk F) =
      PointedEquivariantHomotopyClasses.mk (restrict F) :=
  rfl

theorem homotopyEquiv_symm_mk (hy₀ : ∀ g : G, g • y₀ = y₀)
    (f : PointedEquivariantMap H X Y x₀ y₀) :
    (homotopyEquiv hy₀).symm (PointedEquivariantHomotopyClasses.mk f) =
      PointedEquivariantHomotopyClasses.mk (extend hy₀ f) :=
  rfl

end Adjunction

end PointedInduced

end TopComb

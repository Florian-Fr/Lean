module

public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import TopComb.GCW.Quotient
public import Mathlib.Algebra.Module.PUnit

/-!
# Pointed `G`-spaces, collapsing an invariant subspace, smash products

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, Section I.4, p. 34, works with pointed
`G`-spaces: `G`-spaces with a base point fixed by `G`. This file provides

* `PointedEquivariantMap G X Y x₀ y₀`: `G`-maps sending `x₀` to `y₀`, pointed `G`-homotopy
  (`PointedEquivariantHomotopic`: an equivariant homotopy fixing the base point at all times)
  and the set `[X, Y]^G_0` of pointed `G`-homotopy classes,
  `PointedEquivariantHomotopyClasses G X Y x₀ y₀`;
* for the space `X/A` of a `G`-invariant subset `A` of a `G`-space `X` collapsed to a point
  (`TopComb.Collapse A`, with continuous action for locally compact `G`, Exercise I.(4.14).11),
  the descent of equivariant maps and equivariant homotopies sending `A` to a fixed point
  (`Collapse.descendEquivariant`, `Collapse.descendHomotopy`);
* `Smash x₀ y₀`: the smash product `X ∧ Y = X × Y / X ∨ Y` of pointed `G`-spaces (I.(4.8)),
  with the diagonal action;
* `AddBasepoint Z`: the `G`-space `Z₊ = Z ⊔ {+}` with an added fixed base point.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

/-! ### Pointed equivariant maps and homotopies -/

section Pointed

variable (G : Type*) (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [SMul G X]
  [SMul G Y]

/-- Pointed `G`-maps `(X, x₀) → (Y, y₀)`: `G`-maps sending `x₀` to `y₀`. -/
def PointedEquivariantMap (x₀ : X) (y₀ : Y) : Type _ :=
  {f : EquivariantMap G X Y // f x₀ = y₀}

variable {G X Y} {x₀ : X} {y₀ : Y}

/-- Two pointed `G`-maps are pointed `G`-homotopic if there is a `G`-homotopy between them which
sends the base point to the base point at all times. -/
def PointedEquivariantHomotopic (f₀ f₁ : PointedEquivariantMap G X Y x₀ y₀) : Prop :=
  ∃ K : EquivariantHomotopy f₀.1 f₁.1, ∀ t, K (t, x₀) = y₀

theorem PointedEquivariantHomotopic.refl (f : PointedEquivariantMap G X Y x₀ y₀) :
    PointedEquivariantHomotopic f f :=
  ⟨EquivariantHomotopy.refl f.1, fun _ => f.2⟩

theorem PointedEquivariantHomotopic.symm {f₀ f₁ : PointedEquivariantMap G X Y x₀ y₀}
    (h : PointedEquivariantHomotopic f₀ f₁) : PointedEquivariantHomotopic f₁ f₀ :=
  let ⟨K, hK⟩ := h
  ⟨K.symm, fun _ => hK _⟩

theorem PointedEquivariantHomotopic.trans {f₀ f₁ f₂ : PointedEquivariantMap G X Y x₀ y₀}
    (h₁ : PointedEquivariantHomotopic f₀ f₁) (h₂ : PointedEquivariantHomotopic f₁ f₂) :
    PointedEquivariantHomotopic f₀ f₂ := by
  obtain ⟨K₁, hK₁⟩ := h₁
  obtain ⟨K₂, hK₂⟩ := h₂
  refine ⟨K₁.trans K₂, fun t => ?_⟩
  change (K₁.toHomotopy.trans K₂.toHomotopy) (t, x₀) = y₀
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hK₁ _
  · exact hK₂ _

variable (G X Y x₀ y₀) in
/-- The setoid of pointed `G`-homotopy. -/
def PointedEquivariantMap.homotopicSetoid : Setoid (PointedEquivariantMap G X Y x₀ y₀) where
  r := PointedEquivariantHomotopic
  iseqv := ⟨PointedEquivariantHomotopic.refl, PointedEquivariantHomotopic.symm,
    PointedEquivariantHomotopic.trans⟩

variable (G X Y x₀ y₀) in
/-- The set `[X, Y]^G_0` of pointed `G`-homotopy classes of pointed `G`-maps. -/
def PointedEquivariantHomotopyClasses : Type _ :=
  Quotient (PointedEquivariantMap.homotopicSetoid G X Y x₀ y₀)

/-- The pointed `G`-homotopy class of a pointed `G`-map. -/
def PointedEquivariantHomotopyClasses.mk (f : PointedEquivariantMap G X Y x₀ y₀) :
    PointedEquivariantHomotopyClasses G X Y x₀ y₀ :=
  Quotient.mk _ f

theorem PointedEquivariantHomotopyClasses.mk_eq_mk_iff
    {f₀ f₁ : PointedEquivariantMap G X Y x₀ y₀} :
    PointedEquivariantHomotopyClasses.mk f₀ = PointedEquivariantHomotopyClasses.mk f₁ ↔
      PointedEquivariantHomotopic f₀ f₁ :=
  Quotient.eq

end Pointed

/-! ### Descending along the collapse `X → X/A` -/

namespace Collapse

universe u v

variable {G : Type v} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {E : SubMulAction G X} {Y : Type*} [TopologicalSpace Y] [MulAction G Y]

/-- The quotient map `X → X/E` as a `G`-map. -/
def mkMap : EquivariantMap G X (Collapse E) where
  toFun := mk E
  continuous_toFun := continuous_mk
  map_smul' _ _ := rfl

@[simp]
theorem mkMap_apply (x : X) : (mkMap : EquivariantMap G X (Collapse E)) x = mk E x :=
  rfl

omit [TopologicalSpace X] in
@[elab_as_elim]
theorem induction {p : Collapse E → Prop} (hmk : ∀ x, p (mk E x)) (hpt : p (pt E))
    (z : Collapse E) : p z := by
  rcases mk_or_pt z with ⟨x, rfl⟩ | rfl
  exacts [hmk x, hpt]

/-- A `G`-map sending `E` to a `G`-fixed point `y₀` descends to a `G`-map on `X/E` sending the
base point to `y₀`. -/
def descendEquivariant (f : EquivariantMap G X Y) {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)
    (hf : ∀ x ∈ E, f x = y₀) : EquivariantMap G (Collapse E) Y where
  toContinuousMap := AdjunctionSpace.desc f.toContinuousMap (ContinuousMap.const _ y₀)
    fun a => hf a a.2
  map_smul' g z := by
    induction z using induction with
    | hmk x => exact f.map_smul g x
    | hpt => exact (hy₀ g).symm

@[simp]
theorem descendEquivariant_mk (f : EquivariantMap G X Y) {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)
    (hf : ∀ x ∈ E, f x = y₀) (x : X) : descendEquivariant f hy₀ hf (mk E x) = f x :=
  rfl

@[simp]
theorem descendEquivariant_pt (f : EquivariantMap G X Y) {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)
    (hf : ∀ x ∈ E, f x = y₀) : descendEquivariant f hy₀ hf (pt E) = y₀ :=
  rfl

/-- The function `I × X/E → Y` of a homotopy `K` on `X` sending `E` to `y₀` at all times. -/
def descendHomotopyFun {f₀ f₁ : EquivariantMap G X Y} (K : EquivariantHomotopy f₀ f₁) (y₀ : Y)
    (hK : ∀ t, ∀ x ∈ E, K (t, x) = y₀) (p : unitInterval × Collapse E) : Y :=
  AdjunctionSpace.desc (K.toContinuousMap.curry p.1) (ContinuousMap.const _ y₀)
    (fun a => hK p.1 a a.2) p.2

/-- A `G`-homotopy between `F₀ ∘ mk` and `F₁ ∘ mk` which sends `E` to a point `y₀` at all times
descends to a `G`-homotopy between `F₀` and `F₁`, provided `F₀` and `F₁` send the base point to
`y₀`. -/
def descendHomotopy {F₀ F₁ : EquivariantMap G (Collapse E) Y}
    (K : EquivariantHomotopy (F₀.comp mkMap) (F₁.comp mkMap)) {y₀ : Y}
    (hy₀ : ∀ g : G, g • y₀ = y₀) (hK : ∀ t, ∀ x ∈ E, K (t, x) = y₀) (h₀ : F₀ (pt E) = y₀)
    (h₁ : F₁ (pt E) = y₀) : EquivariantHomotopy F₀ F₁ where
  toFun := descendHomotopyFun K y₀ hK
  continuous_toFun := AdjunctionSpace.continuous_prod_iff.2 ⟨K.continuous, continuous_const⟩
  map_zero_left z := by
    induction z using induction with
    | hmk x => exact K.apply_zero x
    | hpt => exact h₀.symm
  map_one_left z := by
    induction z using induction with
    | hmk x => exact K.apply_one x
    | hpt => exact h₁.symm
  prop' t g z := by
    induction z using induction with
    | hmk x => exact K.map_smul t g x
    | hpt => exact (hy₀ g).symm

end Collapse

/-! ### Smash products and added base points -/

section Smash

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- The wedge `X ∨ Y = X × {y₀} ∪ {x₀} × Y ⊆ X × Y` of pointed `G`-spaces, a `G`-invariant
subset for the diagonal action. -/
def wedgeSubMulAction {x₀ : X} {y₀ : Y} (hx₀ : ∀ g : G, g • x₀ = x₀)
    (hy₀ : ∀ g : G, g • y₀ = y₀) : SubMulAction G (X × Y) where
  carrier := {p | p.1 = x₀ ∨ p.2 = y₀}
  smul_mem' g p hp := by
    rcases hp with hp | hp
    · exact Or.inl (by simp [Prod.smul_fst, hp, hx₀])
    · exact Or.inr (by simp [Prod.smul_snd, hp, hy₀])

theorem mem_wedgeSubMulAction {x₀ : X} {y₀ : Y} {hx₀ : ∀ g : G, g • x₀ = x₀}
    {hy₀ : ∀ g : G, g • y₀ = y₀} {p : X × Y} :
    p ∈ wedgeSubMulAction hx₀ hy₀ ↔ p.1 = x₀ ∨ p.2 = y₀ :=
  Iff.rfl

/-- The smash product `X ∧ Y = X × Y / X ∨ Y` of pointed `G`-spaces `(X, x₀)` and `(Y, y₀)`, with
the diagonal action (tom Dieck, *Transformation Groups*, I.(4.8)). -/
abbrev Smash {x₀ : X} {y₀ : Y} (hx₀ : ∀ g : G, g • x₀ = x₀) (hy₀ : ∀ g : G, g • y₀ = y₀) :
    Type _ :=
  Collapse (wedgeSubMulAction hx₀ hy₀)

namespace Smash

variable {x₀ : X} {y₀ : Y} {hx₀ : ∀ g : G, g • x₀ = x₀} {hy₀ : ∀ g : G, g • y₀ = y₀}

/-- The class `x ∧ y` of `(x, y)`. -/
abbrev mk (x : X) (y : Y) : Smash hx₀ hy₀ :=
  Collapse.mk _ (x, y)

/-- The base point `X ∨ Y / X ∨ Y` of `X ∧ Y`. -/
abbrev base : Smash hx₀ hy₀ :=
  Collapse.pt _

theorem mk_left (y : Y) : (mk x₀ y : Smash hx₀ hy₀) = base :=
  Collapse.mk_of_mem (Or.inl rfl)

theorem mk_right (x : X) : (mk x y₀ : Smash hx₀ hy₀) = base :=
  Collapse.mk_of_mem (Or.inr rfl)

theorem smul_mk (g : G) (x : X) (y : Y) :
    g • (mk x y : Smash hx₀ hy₀) = mk (g • x) (g • y) :=
  rfl

theorem smul_base (g : G) : g • (base : Smash hx₀ hy₀) = base :=
  Collapse.smul_pt g

end Smash

/-- The `G`-space `Z₊ = Z ⊔ {+}` with a disjoint `G`-fixed base point `+ = Sum.inr ()`. -/
abbrev AddBasepoint (Z : Type*) : Type _ :=
  Z ⊕ Unit

theorem AddBasepoint.smul_base {Z : Type*} [MulAction G Z] (g : G) :
    g • (Sum.inr () : AddBasepoint Z) = Sum.inr () :=
  rfl

theorem AddBasepoint.continuousSMul {Z : Type*} [TopologicalSpace G] [TopologicalSpace Z]
    [MulAction G Z] [ContinuousSMul G Z] : ContinuousSMul G (AddBasepoint Z) := by
  refine ⟨?_⟩
  have h : (fun p : G × AddBasepoint Z => p.1 • p.2) =
      Sum.elim (fun p : G × Z => Sum.inl (p.1 • p.2)) (fun _ : G × Unit => Sum.inr ()) ∘
        Homeomorph.prodSumDistrib := by
    funext ⟨g, z⟩
    cases z <;> rfl
  rw [h]
  exact (continuous_inl.comp continuous_smul).sumElim continuous_const |>.comp
    (Homeomorph.continuous _)

end Smash

end TopComb

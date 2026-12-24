module

public import TopComb.EquivariantHomotopy.StableTheory.Pinch
public import TopComb.TransformationGroups.FoundationExercises.ConjugationMaps

/-!
# The exponential law for pointed equivariant homotopy classes

T. tom Dieck, *Transformation Groups*, Exercise I.(4.14).7: for pointed `G`-spaces `X`, `Y`, `Z`
with `Y` locally compact there is a natural bijection `[X ∧ Y, Z]⁰_G ≅ [X, C⁰(Y, Z)]⁰_G`, where
`C⁰(Y, Z)` is the space of pointed maps `Y → Z` with the action `(g · f)(y) = g f(g⁻¹ y)`.

* `TopComb.pointedExpEquiv`, `TopComb.pointedExpClasses`: the bijection of the pointed `G`-maps and
  of their homotopy classes, which sends `F` to `x ↦ (y ↦ F(x ∧ y))`.
* `TopComb.pointedExpClasses_natural`: naturality in the three spaces.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

variable {G : Type*} [Group G] {X X' Y Y' Z Z' : Type*} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace Z] [TopologicalSpace Z']
  [MulAction G X] [MulAction G X'] [MulAction G Y] [MulAction G Y'] [MulAction G Z]
  [MulAction G Z'] {x₀ : X} {x₀' : X'} {y₀ : Y} {y₀' : Y'} {z₀ : Z} {z₀' : Z'}

/-! ### Composition and maps of smash products -/

/-- The map `[Y, Z]⁰_G → [X, Z]⁰_G` induced by a pointed `G`-map `X → Y`. -/
def pointedPrecomp (f : PointedEquivariantMap G X Y x₀ y₀) :
    PointedEquivariantHomotopyClasses G Y Z y₀ z₀ → PointedEquivariantHomotopyClasses G X Z x₀ z₀ :=
  Quotient.map (fun F => F.comp f) fun _ _ h => h.comp (.refl f)

@[simp]
theorem pointedPrecomp_mk (f : PointedEquivariantMap G X Y x₀ y₀)
    (F : PointedEquivariantMap G Y Z y₀ z₀) : pointedPrecomp f (.mk F) = .mk (F.comp f) := rfl

variable (hx₀ : ∀ g : G, g • x₀ = x₀) (hx₀' : ∀ g : G, g • x₀' = x₀') (hy₀ : ∀ g : G, g • y₀ = y₀)
  (hy₀' : ∀ g : G, g • y₀' = y₀') (hz₀ : ∀ g : G, g • z₀ = z₀) (hz₀' : ∀ g : G, g • z₀' = z₀')

/-- The interchange `X ∧ Y → Y ∧ X`, `x ∧ y ↦ y ∧ x`. -/
def smashFlip : PointedEquivariantMap G (Smash hx₀ hy₀) (Smash hy₀ hx₀) Smash.base Smash.base :=
  Smash.desc hx₀ hy₀ Smash.smul_base (fun x y => Smash.mk y x)
    (Collapse.continuous_mk.comp continuous_swap) (fun _ _ _ => rfl) (fun y => Smash.mk_right y)
    fun x => Smash.mk_left x

@[simp]
theorem smashFlip_mk (x : X) (y : Y) :
    (smashFlip hx₀ hy₀).1 (Smash.mk x y) = Smash.mk y x := rfl

/-- The map `f ∧ u : X' ∧ Y' → X ∧ Y` of two pointed `G`-maps. -/
def smashPair (f : PointedEquivariantMap G X' X x₀' x₀) (u : PointedEquivariantMap G Y' Y y₀' y₀) :
    PointedEquivariantMap G (Smash hx₀' hy₀') (Smash hx₀ hy₀) Smash.base Smash.base :=
  Smash.desc hx₀' hy₀' Smash.smul_base (fun x y => Smash.mk (f.1 x) (u.1 y))
    (Collapse.continuous_mk.comp
      ((f.1.continuous.comp continuous_fst).prodMk (u.1.continuous.comp continuous_snd)))
    (fun g x y => congrArg₂ (fun a b => (Smash.mk a b : Smash hx₀ hy₀)) (f.1.map_smul g x)
      (u.1.map_smul g y))
    (fun y => (congrArg (fun a => (Smash.mk a (u.1 y) : Smash hx₀ hy₀)) f.2).trans
      (Smash.mk_left _))
    fun x => (congrArg (fun b => (Smash.mk (f.1 x) b : Smash hx₀ hy₀)) u.2).trans (Smash.mk_right _)

@[simp]
theorem smashPair_mk (f : PointedEquivariantMap G X' X x₀' x₀)
    (u : PointedEquivariantMap G Y' Y y₀' y₀) (x : X') (y : Y') :
    (smashPair hx₀ hx₀' hy₀ hy₀' f u).1 (Smash.mk x y) = Smash.mk (f.1 x) (u.1 y) := rfl

/-! ### The exponential law -/

variable [ContinuousConstSMul G Y] [ContinuousConstSMul G Z]

/-- **The exponential law for pointed `G`-maps**: pointed `G`-maps `F : X ∧ Y → Z` correspond to
pointed `G`-maps `X → C⁰(Y, Z)`, `x ↦ (y ↦ F(x ∧ y))`, for locally compact `Y`. -/
def pointedExpEquiv [LocallyCompactSpace Y] :
    PointedEquivariantMap G (Smash hx₀ hy₀) Z Smash.base z₀ ≃
      PointedEquivariantMap G X (PointedMaps hy₀ hz₀) x₀ PointedMaps.const where
  toFun F := smashCurry hy₀ hx₀ hz₀ (F.comp (smashFlip hy₀ hx₀))
  invFun f := (smashUncurry hy₀ hx₀ hz₀ f).comp (smashFlip hx₀ hy₀)
  left_inv _ := Smash.map_ext fun _ _ => rfl
  right_inv _ := rfl

@[simp]
theorem pointedExpEquiv_apply [LocallyCompactSpace Y]
    (F : PointedEquivariantMap G (Smash hx₀ hy₀) Z Smash.base z₀) (x : X) (y : Y) :
    (pointedExpEquiv hx₀ hy₀ hz₀ F).1 x y = F.1 (Smash.mk x y) := rfl

/-- **The exponential law for pointed homotopy classes** (tom Dieck, *Transformation Groups*,
Exercise I.(4.14).7): `[X ∧ Y, Z]⁰_G ≅ [X, C⁰(Y, Z)]⁰_G` for locally compact `Y`. -/
def pointedExpClasses [LocallyCompactSpace Y] :
    PointedEquivariantHomotopyClasses G (Smash hx₀ hy₀) Z Smash.base z₀ ≃
      PointedEquivariantHomotopyClasses G X (PointedMaps hy₀ hz₀) x₀ PointedMaps.const :=
  Quotient.congr (pointedExpEquiv hx₀ hy₀ hz₀) fun F₀ F₁ => by
    refine ⟨fun h => (smashCurry_homotopic_iff hy₀ hx₀ hz₀ _ _).2 (h.comp (.refl _)), fun h => ?_⟩
    have h1 := ((smashCurry_homotopic_iff hy₀ hx₀ hz₀ _ _).1 h).comp (.refl (smashFlip hx₀ hy₀))
    have h2 : ∀ F : PointedEquivariantMap G (Smash hx₀ hy₀) Z Smash.base z₀,
        (F.comp (smashFlip hy₀ hx₀)).comp (smashFlip hx₀ hy₀) = F := fun F =>
      Smash.map_ext fun _ _ => rfl
    rwa [h2, h2] at h1

@[simp]
theorem pointedExpClasses_mk [LocallyCompactSpace Y]
    (F : PointedEquivariantMap G (Smash hx₀ hy₀) Z Smash.base z₀) :
    pointedExpClasses hx₀ hy₀ hz₀ (.mk F) = .mk (pointedExpEquiv hx₀ hy₀ hz₀ F) := rfl

variable [ContinuousConstSMul G Y'] [ContinuousConstSMul G Z']

/-- The pointed `G`-map `C⁰(Y, Z) → C⁰(Y', Z')`, `w ↦ h ∘ w ∘ u`, of pointed `G`-maps
`u : Y' → Y` and `h : Z → Z'`. -/
def PointedMaps.map (u : PointedEquivariantMap G Y' Y y₀' y₀)
    (h : PointedEquivariantMap G Z Z' z₀ z₀') :
    PointedEquivariantMap G (PointedMaps hy₀ hz₀) (PointedMaps hy₀' hz₀') PointedMaps.const
      PointedMaps.const :=
  ⟨{  toFun := fun w => ofMap ((h.1.toContinuousMap.comp w.1).comp u.1.toContinuousMap) (by
        change h.1 (w (u.1 y₀')) = z₀'
        rw [u.2, apply_base, h.2])
      continuous_toFun := (((ContinuousMap.continuous_precomp _).comp
        (ContinuousMap.continuous_postcomp _)).comp continuous_subtype_val).subtype_mk _
      map_smul' := fun g w => ext fun y => by
        change h.1 (g • w (g⁻¹ • u.1 y)) = g • h.1 (w (u.1 (g⁻¹ • y)))
        rw [h.1.map_smul, u.1.map_smul] },
    ext fun _ => h.2⟩

@[simp]
theorem PointedMaps.map_apply (u : PointedEquivariantMap G Y' Y y₀' y₀)
    (h : PointedEquivariantMap G Z Z' z₀ z₀') (w : PointedMaps hy₀ hz₀) (y : Y') :
    (PointedMaps.map hy₀ hy₀' hz₀ hz₀' u h).1 w y = h.1 (w (u.1 y)) := rfl

/-- The exponential law for pointed homotopy classes is natural in the three spaces. -/
theorem pointedExpClasses_natural [LocallyCompactSpace Y] [LocallyCompactSpace Y']
    (f : PointedEquivariantMap G X' X x₀' x₀) (u : PointedEquivariantMap G Y' Y y₀' y₀)
    (h : PointedEquivariantMap G Z Z' z₀ z₀')
    (c : PointedEquivariantHomotopyClasses G (Smash hx₀ hy₀) Z Smash.base z₀) :
    pointedExpClasses hx₀' hy₀' hz₀'
        (pointedPostcomp h (pointedPrecomp (smashPair hx₀ hx₀' hy₀ hy₀' f u) c)) =
      pointedPostcomp (PointedMaps.map hy₀ hy₀' hz₀ hz₀' u h)
        (pointedPrecomp f (pointedExpClasses hx₀ hy₀ hz₀ c)) := by
  induction c using Quotient.inductionOn with | _ F => rfl

end TopComb

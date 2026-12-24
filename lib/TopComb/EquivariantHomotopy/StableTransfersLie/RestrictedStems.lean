module

public import TopComb.EquivariantHomotopy.StableStemLie.Operations
public import TopComb.EquivariantHomotopy.StableTheoryLie.StemModules
public import TopComb.EquivariantHomotopy.AdmissibleStable.Restriction

/-!
# The action of `ω₀ᴳ` and the restriction to a subgroup

Let `φ : H → G` be a homomorphism of groups and let `X` be a pointed space with actions of both
groups such that `h • x = φ(h) • x`. The restriction `ω₀ᴳ(X; X) → ω₀ᴴ(X; X)` sends the image of
`a ∈ ω₀ᴳ` under `ω₀ᴳ → ω₀ᴳ(X; X)` to the image of `φ^*(a) ∈ ω₀ᴴ`.

* `TopComb.StableClassesOver.resHom_stemHom`: this statement, for classes of representations.
* `TopComb.StableClassesOver.burnsideClassHom`: for a compact Lie group `G` the ring homomorphism
  `A(G) → ω₀ᴳ(X; X)`.
* `TopComb.StableClassesOver.resHomContinuous_burnsideClassHom`: it is compatible with restriction.

This is used for the transfers in the stable theories (T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, IV.(10.1), p. 285).
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti

universe v v'

namespace TopComb

open ComplexRep AdmissibleReps StableSystem AdditiveSystem

namespace StableClassesOver

/-! ### Induced homomorphisms of one map -/

section Compose

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {X Y Z : Type*} [TopologicalSpace X]
  [MulAction G X] {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y]
  {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀} [TopologicalSpace Z] [MulAction G Z] {z₀ : Z}
  {hz₀ : ∀ g : G, g • z₀ = z₀}

/-- The homomorphism induced by a map of the second space is the composition with its class. -/
theorem mapHom_id_left (β : PointedEquivariantMap G Y Z y₀ z₀)
    (z : StableClassesOver 𝒜 hx₀ hy₀) :
    (mapHom (.id G x₀) β z : StableClassesOver 𝒜 hx₀ hz₀) = ofMap 𝒜 hy₀ hz₀ β ⊚ₛ z :=
  (mapHom_eq_comp _ _ _).trans (congrArg (ofMap 𝒜 hy₀ hz₀ β ⊚ₛ ·) (comp_one z))

/-- The homomorphism induced by a map of the first space is the composition with its class. -/
theorem mapHom_id_right (α : PointedEquivariantMap G X Y x₀ y₀)
    (z : StableClassesOver 𝒜 hy₀ hz₀) :
    (mapHom α (.id G z₀) z : StableClassesOver 𝒜 hx₀ hz₀) = z ⊚ₛ ofMap 𝒜 hx₀ hy₀ α :=
  (mapHom_eq_comp _ _ _).trans (one_comp _)

end Compose

/-! ### The action of `ω₀ᴳ` and the restriction -/

section General

variable {G : Type v} [Group G] {H : Type v'} [Group H] (φ : H →* G) {𝒜 : AdmissibleReps G}
  {ℬ : AdmissibleReps H} (h : 𝒜 ≤ ℬ.comap φ) {X : Type*} [TopologicalSpace X] [MulAction G X]
  [MulAction H X] {x₀ : X} (hX : ∀ (h : H) (x : X), h • x = φ h • x)
  {hx₀ : ∀ g : G, g • x₀ = x₀} {hx₀' : ∀ h : H, h • x₀ = x₀}

/-- **The action of `ω₀ᴳ` on stable maps and the restriction**: the restriction of the image of
`a ∈ ω₀ᴳ` in `ω₀ᴳ(X; X)` is the image of `φ^*(a) ∈ ω₀ᴴ` in `ω₀ᴴ(X; X)`. -/
theorem resHom_stemHom (a : StableStemOver 𝒜) :
    (resHom φ hX hX h (stemHom 𝒜 hx₀ a) : StableClassesOver ℬ hx₀' hx₀') =
      stemHom ℬ hx₀' (StableStemOver.resRingHom φ h a) := by
  induction a using stemClassOver_induction with | _ V hV f
  let F := SphereSelfMap.pullback (V := V) φ f
  have h1 : StableStemOver.resRingHom φ h (stemClassOver hV f) =
      stemClassOver (V := V.res φ) (mem_comap.1 (h hV)) F := by
    refine StableStemOver.resRingHom_stemClassOver φ h hV (W := V.res φ) (mem_comap.1 (h hV))
      (LinearEquiv.refl ℂ V : V ≃ₗ[ℂ] V.res φ) (fun _ _ ↦ rfl) f F fun v ↦ ?_
    change f.1 (v : OnePoint V) = _
    cases f.1 (v : OnePoint V) <;> rfl
  refine (congrArg (resHom φ hX hX h) (stemHom_stemClassOver hV f)).trans (Eq.trans ?_
    ((congrArg (stemHom ℬ hx₀') h1).trans (stemHom_stemClassOver (V := V.res φ) _ F)).symm)
  refine changeHom_eq_of_forall h _ _ hV (W := V.res φ) (mem_comap.1 (h hV)) (.refl ℂ V)
    (fun _ _ ↦ rfl) _ _ fun v x ↦ ?_
  have key : ∀ w : OnePoint V, (Smash.mk (show OnePoint (V.res φ) from w) x :
      RepSuspension H (V.res φ) hx₀') = (suspTarget (hy₀ := hx₀) (hy₀' := hx₀') (B := V.res φ)
        ((LinearEquiv.refl ℂ V).restrictScalars ℝ) (fun _ _ ↦ rfl) (ofInflated φ x₀ hX)).1
          (Inflated.of φ (Smash.mk w x)) := fun w ↦ by cases w <;> rfl
  exact key (f.1 (v : OnePoint V))

end General

/-! ### The Burnside ring of a compact Lie group -/

section Burnside

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] {X Y X' : Type*}
  [TopologicalSpace X] [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀}

/-- **The ring homomorphism `A(G) → ω₀ᴳ(X; X)`** for a compact Lie group `G` and a pointed
`G`-space `X`: the isomorphism `A(G) ≅ ω₀ᴳ` followed by `[f] ↦ [f ∧ id_X]`. -/
def burnsideClassHom : LieBurnsideRing G →+* StableClassesOver (continuous G) hx₀ hx₀ :=
  (stemHom (continuous G) hx₀).comp (burnsideStemEquivLie G).toRingHom

theorem burnsideClassHom_apply (a : LieBurnsideRing G) :
    burnsideClassHom hx₀ a = stemHom (continuous G) hx₀ (burnsideStemEquivLie G a) := rfl

variable {hx₀} in
/-- The images of the elements of `A(G)` commute with all stable maps. -/
theorem burnsideClassHom_comp (a : LieBurnsideRing G)
    (z : StableClassesOver (continuous G) hx₀ hy₀) :
    burnsideClassHom hy₀ a ⊚ₛ z = z ⊚ₛ burnsideClassHom hx₀ a := stemHom_comp _ z

variable {hx₀} in
/-- **The action of the Burnside ring and the restriction** along a continuous homomorphism
`φ : H → G` of compact Lie groups. -/
theorem resHomContinuous_burnsideClassHom {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [Fact (TopologicalGroup.IsFiniteDimRealLieGroup H)] (φ : H →* G) (hφ : Continuous φ)
    [MulAction H X] (hX : ∀ (h : H) (x : X), h • x = φ h • x) {hx₀' : ∀ h : H, h • x₀ = x₀}
    (a : LieBurnsideRing G) :
    (resHomContinuous φ hX hX hφ (burnsideClassHom hx₀ a) :
      StableClassesOver (continuous H) hx₀' hx₀') =
        burnsideClassHom hx₀' (LieBurnsideRing.res φ hφ a) :=
  (resHom_stemHom φ _ hX _).trans (congrArg (stemHom (continuous H) hx₀')
    (resRingHomContinuous_burnsideStemEquivLie φ hφ a))

end Burnside

end StableClassesOver

end TopComb

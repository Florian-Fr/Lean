module

public import TopComb.EquivariantHomotopy.StableSplitting.Inflation
public import TopComb.EquivariantHomotopy.StableTheory.StableHom

/-!
# Stable classes of maps, and composites of restrictions and inflations

A pointed `G`-map `f : X → Y` represents an element of `ω₀ᴳ(X; Y)`
(`TopComb.StableClasses.classOfMap`). Induced maps, restriction to subgroups and inflation send the
classes of maps to the classes of the corresponding maps.

Let `φ : K → W` be a homomorphism, `L` a subgroup of `K` and `L'` a subgroup of `W` which contains
`φ(L)`. The restriction to `L` of the inflation along `φ` is the inflation along `φ : L → L'` of the
restriction to `L'` (`TopComb.StableClasses.map_res_infl`). For subgroups `H ≤ N` of `G` the
restriction from `G` to `N` and then to `H` is the restriction to `H`
(`TopComb.StableClasses.map_res_res`). These rules are used for the maps of T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, (8.5), p. 157.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb.StableClasses

/-! ### The class of a map -/

section ClassOfMap

variable {G : Type*} [Group G] {X X' Y Y' : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀) [TopologicalSpace X'] [MulAction G X'] {x₀' : X'}
  (hx₀' : ∀ g : G, g • x₀' = x₀') [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  (hy₀ : ∀ g : G, g • y₀ = y₀) [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'}
  (hy₀' : ∀ g : G, g • y₀' = y₀')

/-- **The class** in `ω₀ᴳ(X; Y)` of a pointed `G`-map `f : X → Y`. -/
def classOfMap (f : PointedEquivariantMap G X Y x₀ y₀) : StableClasses hx₀ hy₀ :=
  stableClass (V := TrivialLine G) (.mk (repSmashMap hx₀ hy₀ (TrivialLine G) f))

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  [DistribMulAction G U] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [DistribMulAction G V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [DistribMulAction G W]

/-- The stabilization of `id ∧ f : S^V ∧ X → S^V ∧ Y` is `id ∧ f : S^W ∧ X → S^W ∧ Y`. -/
theorem stab_mk_repSmashMap (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (f : PointedEquivariantMap G X Y x₀ y₀) :
    stab φ hφ (.mk (repSmashMap hx₀ hy₀ V f)) = .mk (repSmashMap hx₀ hy₀ W f) :=
  congrArg PointedEquivariantHomotopyClasses.mk
    (eq_stabMap_of_translate _ _ (φ.restrictScalars ℝ) hφ _ fun u z ↦
      translate_smashMap (φ.restrictScalars ℝ) f u z).symm

/-- The class of `f` is represented by `id ∧ f : S^V ∧ X → S^V ∧ Y` for each complex representation
`V`. -/
theorem stableClass_mk_repSmashMap [SMulCommClass G ℂ V] (f : PointedEquivariantMap G X Y x₀ y₀) :
    stableClass (.mk (repSmashMap hx₀ hy₀ V f)) = classOfMap hx₀ hy₀ f := by
  have h1 := stab_mk_repSmashMap hx₀ hy₀ (LinearEquiv.refl ℂ (TrivialLine G × V))
    (fun _ _ ↦ rfl) f
  have h2 := stab_mk_repSmashMap hx₀ hy₀ (LinearEquiv.prodComm ℂ V (TrivialLine G))
    (fun _ _ ↦ rfl) f
  exact ((stableClass_stab _ _).symm.trans (congrArg stableClass (h1.trans h2.symm))).trans
    (stableClass_stab _ _)

variable {hx₀ hy₀}

/-- Induced maps send the class of `f` to the class of `β f α`. -/
theorem map_classOfMap (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (f : PointedEquivariantMap G X Y x₀ y₀) :
    (StableClasses.map α β (classOfMap hx₀ hy₀ f) : StableClasses hx₀' hy₀') =
      classOfMap hx₀' hy₀' (β.comp (f.comp α)) := by
  rw [classOfMap, map_stableClass_of, repClassesMap_mk, ← repSmashMap_comp, ← repSmashMap_comp]
  rfl

/-- Restriction to a subgroup sends the class of `f` to the class of `f`. -/
theorem res_classOfMap (H : Subgroup G) (f : PointedEquivariantMap G X Y x₀ y₀) :
    res H (classOfMap hx₀ hy₀ f) = classOfMap (resFix H hx₀) (resFix H hy₀) (f.res H) := by
  rw [classOfMap, res_stableClass, resRep_mk, ← stableClass_mk_repSmashMap (V := TrivialLine G)]
  refine congrArg (fun F ↦ stableClass (PointedEquivariantHomotopyClasses.mk F)) ?_
  exact Smash.map_ext fun _ _ ↦ rfl

/-- Inflation sends the class of `f` to the class of `f`. -/
theorem infl_classOfMap {K : Type*} [Group K] (φ : K →* G) (f : PointedEquivariantMap G X Y x₀ y₀) :
    infl φ (classOfMap hx₀ hy₀ f) =
      classOfMap (Inflated.fix (φ := φ) hx₀) (Inflated.fix (φ := φ) hy₀) (f.infl φ) := by
  rw [classOfMap, infl_stableClass, inflRep_mk,
    ← stableClass_mk_repSmashMap (V := Inflated φ (TrivialLine G))]
  refine congrArg (fun F ↦ stableClass (PointedEquivariantHomotopyClasses.mk F)) ?_
  exact Smash.map_ext fun _ _ ↦ rfl

end ClassOfMap

/-! ### Restrictions of inflations -/

section Square

variable {K W : Type*} [Group K] [Group W] {φ : K →* W} {L : Subgroup K} {L' : Subgroup W}

/-- The homomorphism `L → L'` given by `φ : K → W`, if `φ(L) ⊆ L'`. -/
def restrictHom (h : ∀ k ∈ L, φ k ∈ L') : L →* L' where
  toFun k := ⟨φ k, h k k.2⟩
  map_one' := Subtype.ext φ.map_one
  map_mul' k k' := Subtype.ext (φ.map_mul k k')

variable {X Y X₁ Y₁ : Type*} [TopologicalSpace X] [MulAction W X] {x₀ : X}
  {hx₀ : ∀ w : W, w • x₀ = x₀} [TopologicalSpace Y] [MulAction W Y] {y₀ : Y}
  {hy₀ : ∀ w : W, w • y₀ = y₀} [TopologicalSpace X₁] [MulAction L X₁] {x₁ : X₁}
  {hx₁ : ∀ k : L, k • x₁ = x₁} [TopologicalSpace Y₁] [MulAction L Y₁] {y₁ : Y₁}
  {hy₁ : ∀ k : L, k • y₁ = y₁}

/-- **The restriction of an inflation is the inflation of a restriction.** The identity maps between
the two descriptions of the `L`-spaces `X` and `Y` are contained in the maps `α, α'` and
`β, β'`. -/
theorem map_res_infl (h : ∀ k ∈ L, φ k ∈ L')
    (α : PointedEquivariantMap L X₁ (Inflated φ X) x₁ (Inflated.of φ x₀))
    (β : PointedEquivariantMap L (Inflated φ Y) Y₁ (Inflated.of φ y₀) y₁)
    (α' : PointedEquivariantMap L X₁ (Inflated (restrictHom h) X) x₁
      (Inflated.of (restrictHom h) x₀))
    (β' : PointedEquivariantMap L (Inflated (restrictHom h) Y) Y₁
      (Inflated.of (restrictHom h) y₀) y₁)
    (hα : ∀ x, (α'.1 x : X) = α.1 x) (hβ : ∀ y : Y, β'.1 (Inflated.of _ y) = β.1 (Inflated.of _ y))
    (z : StableClasses hx₀ hy₀) :
    (StableClasses.map α β (res L (infl φ z)) : StableClasses hx₁ hy₁) =
      StableClasses.map α' β' (infl (restrictHom h) (res L' z)) := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  have h1 : α' = α := Subtype.ext (EquivariantMap.ext hα)
  have h2 : β' = β := Subtype.ext (EquivariantMap.ext hβ)
  subst h1 h2
  rw [infl_stableClass, res_stableClass, res_stableClass, infl_stableClass]
  refine congrArg (StableClasses.map _ _) (congrArg stableClass ?_)
  induction c using Quotient.inductionOn with
  | h f => rfl

end Square

section Tower

variable {G : Type*} [Group G] {N H : Subgroup G} {L : Subgroup N}

/-- The homomorphism `L → H` given by the inclusion, for a subgroup `L` of `N ≤ G` which is
contained in `H`. -/
def inclusionHom (h : ∀ k ∈ L, (k : G) ∈ H) : L →* H where
  toFun k := ⟨(k : N), h k k.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable {X Y X₁ Y₁ : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ w : G, w • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ w : G, w • y₀ = y₀} [TopologicalSpace X₁] [MulAction L X₁] {x₁ : X₁}
  {hx₁ : ∀ k : L, k • x₁ = x₁} [TopologicalSpace Y₁] [MulAction L Y₁] {y₁ : Y₁}
  {hy₁ : ∀ k : L, k • y₁ = y₁}

/-- **Restriction in steps**: for `L ≤ N ≤ G` and `L ≤ H ≤ G` the restriction to `N` and then to `L`
is the restriction to `H` and then to `L`. The identity maps between the two descriptions of the
`L`-spaces `X` and `Y` are contained in the maps `α, α'` and `β, β'`. -/
theorem map_res_res (h : ∀ k ∈ L, (k : G) ∈ H) (α : PointedEquivariantMap L X₁ X x₁ x₀)
    (β : PointedEquivariantMap L Y Y₁ y₀ y₁)
    (α' : PointedEquivariantMap L X₁ (Inflated (inclusionHom h) X) x₁
      (Inflated.of (inclusionHom h) x₀))
    (β' : PointedEquivariantMap L (Inflated (inclusionHom h) Y) Y₁
      (Inflated.of (inclusionHom h) y₀) y₁)
    (hα : ∀ x, (α'.1 x : X) = α.1 x) (hβ : ∀ y : Y, β'.1 (Inflated.of _ y) = β.1 y)
    (z : StableClasses hx₀ hy₀) :
    (StableClasses.map α β (res L (res N z)) : StableClasses hx₁ hy₁) =
      StableClasses.map α' β' (infl (inclusionHom h) (res H z)) := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  have h1 : α' = α := Subtype.ext (EquivariantMap.ext hα)
  have h2 : β' = β := Subtype.ext (EquivariantMap.ext hβ)
  subst h1 h2
  rw [res_stableClass, res_stableClass, res_stableClass, infl_stableClass]
  refine congrArg (StableClasses.map _ _) (congrArg stableClass ?_)
  induction c using Quotient.inductionOn with
  | h f => rfl

end Tower

end TopComb.StableClasses

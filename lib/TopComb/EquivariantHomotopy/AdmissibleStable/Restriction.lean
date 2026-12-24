module

public import TopComb.EquivariantHomotopy.AdmissibleStable.GradedGroups
public import TopComb.EquivariantHomotopy.AdmissibleStable.GroupChange

/-!
# Restriction of stable equivariant maps along a homomorphism

Let `φ : H → G` be a homomorphism of groups and let `X` and `Y` be spaces with actions of both
groups such that `h • x = φ(h) • x`. A stable `G`-map is a stable `H`-map:

* `TopComb.StableClassesOver.resHom φ h : ω₀ᴳ(X; Y) → ω₀ᴴ(X; Y)` for classes of representations with
  `φ^*V ∈ ℬ` for `V ∈ 𝒜`. It is natural, transitive, and compatible with the composition of stable
  maps.
* `TopComb.StableClassesOver.resHomContinuous φ hφ` is the homomorphism of the groups over the
  continuous representations for a continuous homomorphism `φ`, for example the inclusion of a
  closed subgroup of a compact Lie group (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
  p. 146).
* `TopComb.GradedStableClassesOver.changeHom` is the homomorphism of the graded groups. It is
  natural and commutes with the suspension isomorphisms.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti

universe v v' v''

namespace TopComb

open ComplexRep AdmissibleReps StableSystem AdditiveSystem

variable {G : Type v} [Group G] {H : Type v'} [Group H] (φ : H →* G)

/-! ### Spaces with two actions -/

section TwoActions

variable {X Y Z : Type*} [TopologicalSpace X] [MulAction G X] [MulAction H X] {x₀ : X}
  [TopologicalSpace Y] [MulAction G Y] [MulAction H Y] {y₀ : Y}
  [TopologicalSpace Z] [MulAction G Z] [MulAction H Z] {z₀ : Z}
  (hX : ∀ (h : H) (x : X), h • x = φ h • x) (hY : ∀ (h : H) (y : Y), h • y = φ h • y)
  (hZ : ∀ (h : H) (z : Z), h • z = φ h • z)

variable (x₀) in
/-- The identity map `X → φ^*X` for a space with actions of both groups. -/
def toInflated : PointedEquivariantMap H X (Inflated φ X) x₀ (Inflated.of φ x₀) :=
  ⟨⟨ContinuousMap.id X, hX⟩, rfl⟩

variable (x₀) in
/-- The identity map `φ^*X → X` for a space with actions of both groups. -/
def ofInflated : PointedEquivariantMap H (Inflated φ X) X (Inflated.of φ x₀) x₀ :=
  ⟨⟨ContinuousMap.id X, fun h (x : X) ↦ (hX h x).symm⟩, rfl⟩

/-- A pointed `G`-map between spaces with actions of both groups, as a pointed `H`-map. -/
def PointedEquivariantMap.resAlong (f : PointedEquivariantMap G X Y x₀ y₀) :
    PointedEquivariantMap H X Y x₀ y₀ :=
  (ofInflated φ y₀ hY).comp ((f.infl φ).comp (toInflated φ x₀ hX))

theorem PointedEquivariantMap.resAlong_apply (f : PointedEquivariantMap G X Y x₀ y₀) (x : X) :
    (f.resAlong φ hX hY).1 x = f.1 x := rfl

namespace StableClassesOver

variable {𝒜 𝒜' : AdmissibleReps G} {ℬ ℬ' : AdmissibleReps H} (h : 𝒜 ≤ ℬ.comap φ)
  {hx₀ : ∀ g : G, g • x₀ = x₀} {hy₀ : ∀ g : G, g • y₀ = y₀} {hz₀ : ∀ g : G, g • z₀ = z₀}
  {hx₀' : ∀ h : H, h • x₀ = x₀} {hy₀' : ∀ h : H, h • y₀ = y₀} {hz₀' : ∀ h : H, h • z₀ = z₀}

/-- **The restriction homomorphism `ω₀ᴳ(X; Y) → ω₀ᴴ(X; Y)`** along a homomorphism `φ : H → G`
with `φ^*V ∈ ℬ` for `V ∈ 𝒜`, for spaces with actions of both groups such that
`h • x = φ(h) • x`. -/
def resHom : StableClassesOver 𝒜 hx₀ hy₀ →+ StableClassesOver ℬ hx₀' hy₀' :=
  changeHom φ h (toInflated φ x₀ hX) (ofInflated φ y₀ hY)

/-- **Restriction is natural in both variables.** -/
theorem resHom_mapHom {X₁ Y₁ : Type*} [TopologicalSpace X₁] [MulAction G X₁] [MulAction H X₁]
    {x₁ : X₁} [TopologicalSpace Y₁] [MulAction G Y₁] [MulAction H Y₁] {y₁ : Y₁}
    {hx₁ : ∀ g : G, g • x₁ = x₁} {hy₁ : ∀ g : G, g • y₁ = y₁}
    {hx₁' : ∀ h : H, h • x₁ = x₁} {hy₁' : ∀ h : H, h • y₁ = y₁}
    (hX₁ : ∀ (h : H) (x : X₁), h • x = φ h • x) (hY₁ : ∀ (h : H) (y : Y₁), h • y = φ h • y)
    (α : PointedEquivariantMap G X₁ X x₁ x₀) (β : PointedEquivariantMap G Y Y₁ y₀ y₁)
    (z : StableClassesOver 𝒜 hx₀ hy₀) :
    (resHom φ hX₁ hY₁ h (mapHom α β z : StableClassesOver 𝒜 hx₁ hy₁) :
      StableClassesOver ℬ hx₁' hy₁') =
        mapHom (α.resAlong φ hX₁ hX) (β.resAlong φ hY hY₁)
          (resHom φ hX hY h z : StableClassesOver ℬ hx₀' hy₀') := by
  rw [resHom, resHom, changeHom_mapHom, mapHom_changeHom]
  rfl

/-- Restriction maps the class of a map to the class of the map. -/
theorem resHom_ofMap (f : PointedEquivariantMap G X Y x₀ y₀) :
    (resHom φ hX hY h (ofMap 𝒜 hx₀ hy₀ f) : StableClassesOver ℬ hx₀' hy₀') =
      ofMap ℬ _ _ (f.resAlong φ hX hY) := by
  rw [resHom, changeHom_apply, inflHom_ofMap, mapHom_eq_comp, ← ofMap_comp, ← ofMap_comp]
  rfl

/-- **Restriction is compatible with the composition of stable maps.** -/
theorem resHom_comp (z : StableClassesOver 𝒜 hy₀ hz₀) (w : StableClassesOver 𝒜 hx₀ hy₀) :
    (resHom φ hX hZ h (z ⊚ₛ w) : StableClassesOver ℬ hx₀' hz₀') =
      (resHom φ hY hZ h z : StableClassesOver ℬ hy₀' hz₀') ⊚ₛ resHom φ hX hY h w := by
  have hid : ofMap ℬ hy₀' (Inflated.fix (φ := φ) hy₀) (toInflated φ y₀ hY) ⊚ₛ
      ofMap ℬ (Inflated.fix (φ := φ) hy₀) hy₀' (ofInflated φ y₀ hY) =
        one ℬ (Inflated.fix (φ := φ) hy₀) := (ofMap_comp _ _).symm
  simp only [resHom, changeHom_apply, inflHom_comp, mapHom_eq_comp]
  rw [comp_assoc, comp_assoc, comp_assoc, ← comp_assoc _ (ofMap ℬ _ _ (ofInflated φ y₀ hY)), hid,
    one_comp]

/-- Restriction along the identity is the identity. -/
theorem resHom_id (h : 𝒜 ≤ 𝒜.comap (MonoidHom.id G)) (z : StableClassesOver 𝒜 hx₀ hy₀) :
    resHom (MonoidHom.id G) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) h z = z :=
  changeHom_id h _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) z

/-- **Restriction is transitive**: for homomorphisms `ψ : K → H` and `φ : H → G` the restriction
from `G` to `H` followed by the restriction from `H` to `K` is the restriction along `φ ∘ ψ`. -/
theorem resHom_resHom {K : Type v''} [Group K] [MulAction K X] [MulAction K Y] (ψ : K →* H)
    {𝒞 : AdmissibleReps K} (h' : ℬ ≤ 𝒞.comap ψ) (h'' : 𝒜 ≤ 𝒞.comap (φ.comp ψ))
    {hx₀'' : ∀ k : K, k • x₀ = x₀} {hy₀'' : ∀ k : K, k • y₀ = y₀}
    (hX' : ∀ (k : K) (x : X), k • x = ψ k • x) (hY' : ∀ (k : K) (y : Y), k • y = ψ k • y)
    (z : StableClassesOver 𝒜 hx₀ hy₀) :
    (resHom ψ hX' hY' h' (resHom φ hX hY h z : StableClassesOver ℬ hx₀' hy₀') :
      StableClassesOver 𝒞 hx₀'' hy₀'') =
        resHom (φ.comp ψ) (fun k x ↦ (hX' k x).trans (hX (ψ k) x))
          (fun k y ↦ (hY' k y).trans (hY (ψ k) y)) h'' z :=
  changeHom_changeHom h _ _ h' h'' _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) z

/-- Restriction to a subgroup is the restriction `TopComb.StableClasses.res` of the stable maps over
all representations. -/
theorem toStableClasses_resHom (L : Subgroup G) {ℬ : AdmissibleReps L}
    (h : 𝒜 ≤ ℬ.comap L.subtype) (z : StableClassesOver 𝒜 hx₀ hy₀) :
    toStableClasses ℬ (resFix L hx₀) (resFix L hy₀)
        (resHom L.subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) h z) =
      StableClasses.res L (toStableClasses 𝒜 hx₀ hy₀ z) := by
  induction z using stableClassOver_induction with | _ V hV c
  refine (congrArg (toStableClasses ℬ (resFix L hx₀) (resFix L hy₀)) ((congrArg (mapHom _ _)
    (inflHom_stableClassOver L.subtype h hV c)).trans (mapHom_stableClassOver _ _ _ _))).trans ?_
  rw [toStableClasses_stableClassOver, toStableClasses_stableClassOver,
    StableClasses.res_stableClass]
  refine congrArg (stableClass (V := V.res L.subtype)) ?_
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk (Smash.map_ext fun v x ↦ ?_)
    have key : ∀ w : RepSuspension G V hy₀,
        (repSmashMap (Inflated.fix (φ := L.subtype) hy₀) (resFix L hy₀) (Inflated L.subtype V)
          (ofInflated L.subtype y₀ fun _ _ ↦ rfl)).1
            ((toInfl L.subtype hy₀ V).1 (Inflated.of L.subtype w)) = (toRes L hy₀ V).1 w :=
      fun w ↦ by
        induction w using Smash.mk_induction with
        | h v y => rfl
    exact key _

/-! ### Continuous homomorphisms -/

section Continuous

variable [TopologicalSpace G] [TopologicalSpace H] (hφ : Continuous φ)

/-- **Restriction along a continuous homomorphism** `φ : H → G` of topological groups, for the
groups over the continuous representations. -/
def resHomContinuous :
    StableClassesOver (continuous G) hx₀ hy₀ →+ StableClassesOver (continuous H) hx₀' hy₀' :=
  resHom φ hX hY (continuous_le_comap φ hφ)

/-- **Restriction to a subgroup** of a topological group, for the groups over the continuous
representations. -/
def resHomSubgroup (L : Subgroup G) : StableClassesOver (continuous G) hx₀ hy₀ →+
    StableClassesOver (continuous L) (resFix L hx₀) (resFix L hy₀) :=
  resHomContinuous L.subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) continuous_subtype_val

end Continuous

end StableClassesOver

end TwoActions

/-! ### Iterated suspensions -/

section Iterated

variable {φ} {X Y X' Y' : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} [TopologicalSpace Y]
  [MulAction G Y] {y₀ : Y} [TopologicalSpace X'] [MulAction H X'] {x₀' : X'}
  [TopologicalSpace Y'] [MulAction H Y'] {y₀' : Y'}
  {hx₀ : ∀ g : G, g • x₀ = x₀} {hy₀ : ∀ g : G, g • y₀ = y₀}
  {hx₀' : ∀ h : H, h • x₀' = x₀'} {hy₀' : ∀ h : H, h • y₀' = y₀'}
  {A A' A'' : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [DistribMulAction G A] [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A']
  [DistribMulAction G A'] [NormedAddCommGroup A''] [NormedSpace ℝ A''] [FiniteDimensional ℝ A'']
  [DistribMulAction G A'']
  {B B' B'' : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [DistribMulAction H B] [NormedAddCommGroup B'] [NormedSpace ℝ B'] [FiniteDimensional ℝ B']
  [DistribMulAction H B'] [NormedAddCommGroup B''] [NormedSpace ℝ B''] [FiniteDimensional ℝ B'']
  [DistribMulAction H B'']
  {k : A ≃ₗ[ℝ] B} {hk : ∀ (h : H) (a : A), k (φ h • a) = h • k a}
  {k' : A' ≃ₗ[ℝ] B'} {hk' : ∀ (h : H) (a : A'), k' (φ h • a) = h • k' a}
  {k'' : A'' ≃ₗ[ℝ] B''} {hk'' : ∀ (h : H) (a : A''), k'' (φ h • a) = h • k'' a}
  {s : (A × A') ≃ₗ[ℝ] A''} {hs : ∀ (g : G) p, s (g • p) = g • s p}
  {t : (B × B') ≃ₗ[ℝ] B''} {ht : ∀ (h : H) p, t (h • p) = h • t p}
  (hst : ∀ a a', k'' (s (a, a')) = t (k a, k' a'))

include hst

omit [FiniteDimensional ℝ A''] in
/-- The maps `S^B ∧ S^{B'} ∧ X' → S^A ∧ S^{A'} ∧ X` and `S^{B ⊕ B'} ∧ X' → S^{A ⊕ A'} ∧ X`
correspond to each other. -/
theorem sphereSumInv_suspSource
    (α : PointedEquivariantMap H X' (Inflated φ X) x₀' (Inflated.of φ x₀)) :
    (suspSource (hx₀ := suspBase A' hx₀) (hx₀' := suspBase B' hx₀') k hk
        (suspSource (hx₀ := hx₀) (hx₀' := hx₀') k' hk' α)).comp (sphereSumInv hx₀' t ht) =
      ((sphereSumInv hx₀ s hs).infl φ).comp (suspSource k'' hk'' α) := by
  refine Subtype.ext (EquivariantMap.ext fun w ↦ ?_)
  obtain ⟨z, rfl⟩ := (sphereSumHomeomorph hx₀' t).surjective w
  refine (congrArg (suspSource (hx₀ := suspBase A' hx₀) (hx₀' := suspBase B' hx₀') k hk
    (suspSource (hx₀ := hx₀) (hx₀' := hx₀') k' hk' α)).1
      ((sphereSumHomeomorph hx₀' t).symm_apply_apply z)).trans ?_
  refine Eq.symm ((Homeomorph.symm_apply_eq (sphereSumHomeomorph hx₀ s)).2 ?_)
  induction z using smash₂_induction with
  | h u v x =>
    refine (congrArg (suspSource (hx₀ := hx₀) (hx₀' := hx₀') k'' hk'' α).1
      (sphereSumHomeomorph_mk hx₀' t u v x)).trans (Eq.trans ?_
        (sphereSumHomeomorph_mk hx₀ s (sphereEquivMap k.symm u) (sphereEquivMap k'.symm v)
          (show X from α.1 x)).symm)
    refine congrArg (fun a : OnePoint A'' ↦ (Smash.mk a (show X from α.1 x) :
      RepSuspension G A'' hx₀)) ?_
    induction u with
    | infty => rfl
    | coe u =>
      induction v with
      | infty => rfl
      | coe v =>
        refine congrArg OnePoint.some ((LinearEquiv.symm_apply_eq k'').2 ?_)
        exact ((hst (k.symm u) (k'.symm v)).trans (by
          rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])).symm

omit [FiniteDimensional ℝ B''] in
/-- The maps `S^A ∧ S^{A'} ∧ Y → S^B ∧ S^{B'} ∧ Y'` and `S^{A ⊕ A'} ∧ Y → S^{B ⊕ B'} ∧ Y'`
correspond to each other. -/
theorem suspTarget_sphereSumInv
    (β : PointedEquivariantMap H (Inflated φ Y) Y' (Inflated.of φ y₀) y₀') :
    (suspTarget (hy₀ := suspBase A' hy₀) (hy₀' := suspBase B' hy₀') k hk
        (suspTarget (hy₀ := hy₀) (hy₀' := hy₀') k' hk' β)).comp ((sphereSumInv hy₀ s hs).infl φ) =
      (sphereSumInv hy₀' t ht).comp (suspTarget k'' hk'' β) := by
  refine Subtype.ext (EquivariantMap.ext fun (w : RepSuspension G A'' hy₀) ↦ ?_)
  obtain ⟨z, rfl⟩ := (sphereSumHomeomorph hy₀ s).surjective w
  refine (congrArg (fun z ↦ (suspTarget (hy₀ := suspBase A' hy₀) (hy₀' := suspBase B' hy₀') k hk
    (suspTarget (hy₀ := hy₀) (hy₀' := hy₀') k' hk' β)).1 (Inflated.of φ z))
      ((sphereSumHomeomorph hy₀ s).symm_apply_apply z)).trans ?_
  refine Eq.symm ((Homeomorph.symm_apply_eq (sphereSumHomeomorph hy₀' t)).2 ?_)
  induction z using smash₂_induction with
  | h u v y =>
    refine (congrArg (fun z ↦ (suspTarget (hy₀ := hy₀) (hy₀' := hy₀') k'' hk'' β).1
      (Inflated.of φ z)) (sphereSumHomeomorph_mk hy₀ s u v y)).trans (Eq.trans ?_
        (sphereSumHomeomorph_mk hy₀' t (sphereEquivMap k u) (sphereEquivMap k' v)
          (β.1 (Inflated.of φ y))).symm)
    refine congrArg (fun b : OnePoint B'' ↦ (Smash.mk b (β.1 (Inflated.of φ y)) :
      RepSuspension H B'' hy₀')) ?_
    induction u with
    | infty => rfl
    | coe u =>
      induction v with
      | infty => rfl
      | coe v => exact congrArg OnePoint.some (hst u v)

omit [FiniteDimensional ℝ A''] in
theorem suspSource_sphereSumMap
    (α : PointedEquivariantMap H X' (Inflated φ X) x₀' (Inflated.of φ x₀)) :
    (suspSource k'' hk'' α).comp (sphereSumMap hx₀' t ht) =
      ((sphereSumMap hx₀ s hs).infl φ).comp
        (suspSource (hx₀ := suspBase A' hx₀) (hx₀' := suspBase B' hx₀') k hk
          (suspSource (hx₀ := hx₀) (hx₀' := hx₀') k' hk' α)) := by
  refine Subtype.ext (EquivariantMap.ext fun w ↦ ?_)
  have key := congrArg (fun f ↦ f.1 (sphereSumHomeomorph hx₀' t w))
    (sphereSumInv_suspSource (hx₀ := hx₀) (hx₀' := hx₀') (hk := hk) (hk' := hk') (hk'' := hk'')
      (hs := hs) (ht := ht) hst α)
  exact (Homeomorph.symm_apply_eq (sphereSumHomeomorph hx₀ s)).1 (key.symm.trans
    (congrArg (suspSource (hx₀ := suspBase A' hx₀) (hx₀' := suspBase B' hx₀') k hk
      (suspSource (hx₀ := hx₀) (hx₀' := hx₀') k' hk' α)).1
        ((sphereSumHomeomorph hx₀' t).symm_apply_apply w)))

omit [FiniteDimensional ℝ B''] in
theorem sphereSumMap_suspTarget
    (β : PointedEquivariantMap H (Inflated φ Y) Y' (Inflated.of φ y₀) y₀') :
    (sphereSumMap hy₀' t ht).comp
        (suspTarget (hy₀ := suspBase A' hy₀) (hy₀' := suspBase B' hy₀') k hk
          (suspTarget (hy₀ := hy₀) (hy₀' := hy₀') k' hk' β)) =
      (suspTarget k'' hk'' β).comp ((sphereSumMap hy₀ s hs).infl φ) := by
  refine Subtype.ext (EquivariantMap.ext fun (w : RepSuspension₂ G A A' hy₀) ↦ ?_)
  have key := congrArg (fun f ↦ f.1 (Inflated.of φ (sphereSumHomeomorph hy₀ s w)))
    (suspTarget_sphereSumInv (hy₀ := hy₀) (hy₀' := hy₀') (hk := hk) (hk' := hk') (hk'' := hk'')
      (hs := hs) (ht := ht) hst β)
  exact ((Homeomorph.symm_apply_eq (sphereSumHomeomorph hy₀' t)).1 (key.symm.trans
    (congrArg (fun z ↦ (suspTarget (hy₀ := suspBase A' hy₀) (hy₀' := suspBase B' hy₀') k hk
      (suspTarget (hy₀ := hy₀) (hy₀' := hy₀') k' hk' β)).1 (Inflated.of φ z))
        ((sphereSumHomeomorph hy₀ s).symm_apply_apply w)))).symm

end Iterated

/-! ### The graded groups -/

namespace GradedStableClassesOver

variable (G H) in
/-- The identification `φ^*ℝⁿ = ℝⁿ` of trivial representations. -/
def trivialRepEquiv (n : ℕ) : TrivialRep G n ≃ₗ[ℝ] TrivialRep H n := LinearEquiv.refl ℝ (Fin n → ℝ)

variable {X Y X' Y' : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} [TopologicalSpace Y]
  [MulAction G Y] {y₀ : Y} [TopologicalSpace X'] [MulAction H X'] {x₀' : X'}
  [TopologicalSpace Y'] [MulAction H Y'] {y₀' : Y'}
  {hx₀ : ∀ g : G, g • x₀ = x₀} {hy₀ : ∀ g : G, g • y₀ = y₀}
  {hx₀' : ∀ h : H, h • x₀' = x₀'} {hy₀' : ∀ h : H, h • y₀' = y₀'}
  {𝒜 : AdmissibleReps G} {ℬ : AdmissibleReps H} (h : 𝒜 ≤ ℬ.comap φ)

variable {φ} in
/-- The map `S^n ∧ X' → φ^*(S^n ∧ X)` of a pointed `H`-map `X' → φ^*X`. -/
abbrev sphereSource (n : ℕ)
    (α : PointedEquivariantMap H X' (Inflated φ X) x₀' (Inflated.of φ x₀)) :
    PointedEquivariantMap H (RepSuspension H (TrivialRep H n) hx₀')
      (Inflated φ (RepSuspension G (TrivialRep G n) hx₀)) Smash.base (Inflated.of φ Smash.base) :=
  suspSource (trivialRepEquiv G H n) (fun _ _ ↦ rfl) α

variable {φ} in
/-- The map `φ^*(S^n ∧ Y) → S^n ∧ Y'` of a pointed `H`-map `φ^*Y → Y'`. -/
abbrev sphereTarget (n : ℕ)
    (β : PointedEquivariantMap H (Inflated φ Y) Y' (Inflated.of φ y₀) y₀') :
    PointedEquivariantMap H (Inflated φ (RepSuspension G (TrivialRep G n) hy₀))
      (RepSuspension H (TrivialRep H n) hy₀') (Inflated.of φ Smash.base) Smash.base :=
  suspTarget (trivialRepEquiv G H n) (fun _ _ ↦ rfl) β

/-- **The homomorphism `ω_nᴳ(X; Y) → ω_nᴴ(X'; Y')`** of a homomorphism `φ : H → G` and pointed
`H`-maps `α : X' → φ^*X` and `β : φ^*Y → Y'`. -/
def changeHom (α : PointedEquivariantMap H X' (Inflated φ X) x₀' (Inflated.of φ x₀))
    (β : PointedEquivariantMap H (Inflated φ Y) Y' (Inflated.of φ y₀) y₀') :
    ∀ n : ℤ, GradedStableClassesOver 𝒜 hx₀ hy₀ n →+ GradedStableClassesOver ℬ hx₀' hy₀' n
  | .ofNat 0 => StableClassesOver.changeHom φ h α β
  | .ofNat (n + 1) => StableClassesOver.changeHom φ h (sphereSource (n + 1) α) β
  | .negSucc n => StableClassesOver.changeHom φ h α (sphereTarget (n + 1) β)

variable (α : PointedEquivariantMap H X' (Inflated φ X) x₀' (Inflated.of φ x₀))
  (β : PointedEquivariantMap H (Inflated φ Y) Y' (Inflated.of φ y₀) y₀')

/-- **Change of the group commutes with the suspension isomorphisms**
`ω_nᴳ(X; Y) ≅ ω_{n+1}ᴳ(X; S¹ ∧ Y)`. -/
theorem suspendRight_changeHom (n : ℤ) (z : GradedStableClassesOver 𝒜 hx₀ hy₀ n) :
    suspendRight ℬ hx₀' hy₀' n (changeHom φ h α β n z) =
      changeHom φ h α (sphereTarget 1 β) (n + 1) (suspendRight 𝒜 hx₀ hy₀ n z) :=
  match n with
  | .ofNat 0 => StableClassesOver.suspendHom_changeHom h α β (trivialRepEquiv G H 1) _ z
  | .ofNat (n + 1) => by
    refine (congrArg (StableClassesOver.mapHom _ _) (StableClassesOver.suspendHom_changeHom h
      (sphereSource (n + 1) α) β (trivialRepEquiv G H 1) (fun _ _ ↦ rfl) z)).trans ?_
    refine (StableClassesOver.mapHom_changeHom h _ _ _ _ _).trans
      (Eq.trans ?_ (StableClassesOver.changeHom_mapHom h _ _ _ _ _).symm)
    rw [sphereSumInv_suspSource (k'' := trivialRepEquiv G H (n + 1 + 1)) (hk'' := fun _ _ ↦ rfl)
      (s := trivialSum' G (n + 1)) (hs := fun _ _ ↦ rfl) fun _ _ ↦ rfl]
    rfl
  | .negSucc 0 => rfl
  | .negSucc (n + 1) => by
    refine (StableClassesOver.mapHom_changeHom h _ _ _ _ _).trans
      (Eq.trans ?_ (StableClassesOver.changeHom_mapHom h _ _ _ _ _).symm)
    rw [← suspTarget_sphereSumInv (k := trivialRepEquiv G H (n + 1)) (hk := fun _ _ ↦ rfl)
      (k' := trivialRepEquiv G H 1) (hk' := fun _ _ ↦ rfl)
      (s := trivialSum G (n + 1) 1) (hs := fun _ _ ↦ rfl) fun _ _ ↦ rfl]
    rfl

/-- **Change of the group commutes with the suspension isomorphisms**
`ω_{n+1}ᴳ(X; Y) ≅ ω_nᴳ(S¹ ∧ X; Y)`. -/
theorem suspendLeft_changeHom (n : ℤ) (z : GradedStableClassesOver 𝒜 hx₀ hy₀ (n + 1)) :
    suspendLeft ℬ hx₀' hy₀' n (changeHom φ h α β (n + 1) z) =
      changeHom φ h (sphereSource 1 α) β n (suspendLeft 𝒜 hx₀ hy₀ n z) :=
  match n with
  | .ofNat 0 => rfl
  | .ofNat (n + 1) => by
    refine (StableClassesOver.mapHom_changeHom h _ _ _ _ _).trans
      (Eq.trans ?_ (StableClassesOver.changeHom_mapHom h _ _ _ _ _).symm)
    refine congrArg₂ (fun α β ↦ StableClassesOver.changeHom φ h α β z) ?_ rfl
    exact suspSource_sphereSumMap (k := trivialRepEquiv G H (n + 1)) (hk := fun _ _ ↦ rfl)
      (k' := trivialRepEquiv G H 1) (hk' := fun _ _ ↦ rfl) (fun _ _ ↦ rfl) α
  | .negSucc 0 => StableClassesOver.suspendHom_changeHom h α β (trivialRepEquiv G H 1) _ z
  | .negSucc (n + 1) => by
    refine (congrArg (StableClassesOver.mapHom _ _) (StableClassesOver.suspendHom_changeHom h
      α (sphereTarget (n + 1) β) (trivialRepEquiv G H 1) (fun _ _ ↦ rfl) z)).trans ?_
    refine (StableClassesOver.mapHom_changeHom h _ _ _ _ _).trans
      (Eq.trans ?_ (StableClassesOver.changeHom_mapHom h _ _ _ _ _).symm)
    refine congrArg₂ (fun α β ↦ StableClassesOver.changeHom φ h α β _) rfl ?_
    exact sphereSumMap_suspTarget (k := trivialRepEquiv G H 1) (hk := fun _ _ ↦ rfl)
      (k' := trivialRepEquiv G H (n + 1)) (hk' := fun _ _ ↦ rfl) (fun _ _ ↦ rfl) β

/-- Naturality of the homomorphisms of the graded groups for pointed `H`-maps. -/
theorem mapHom_changeHom {X₁' Y₁' : Type*} [TopologicalSpace X₁'] [MulAction H X₁'] {x₁' : X₁'}
    [TopologicalSpace Y₁'] [MulAction H Y₁'] {y₁' : Y₁'} {hx₁' : ∀ h : H, h • x₁' = x₁'}
    {hy₁' : ∀ h : H, h • y₁' = y₁'} (γ : PointedEquivariantMap H X₁' X' x₁' x₀')
    (δ : PointedEquivariantMap H Y' Y₁' y₀' y₁') (n : ℤ)
    (z : GradedStableClassesOver 𝒜 hx₀ hy₀ n) :
    (mapHom γ δ n (changeHom φ h α β n z : GradedStableClassesOver ℬ hx₀' hy₀' n) :
      GradedStableClassesOver ℬ hx₁' hy₁' n) = changeHom φ h (α.comp γ) (δ.comp β) n z :=
  match n with
  | .ofNat 0 => StableClassesOver.mapHom_changeHom h α β γ δ z
  | .ofNat (n + 1) => (StableClassesOver.mapHom_changeHom h _ _ _ _ z).trans (congrArg
      (fun α ↦ StableClassesOver.changeHom φ h α _ z) (Smash.map_ext fun _ _ ↦ rfl))
  | .negSucc n => by
    refine (StableClassesOver.mapHom_changeHom h _ _ _ _ z).trans (congrArg
      (fun β ↦ StableClassesOver.changeHom φ h _ β z) (Subtype.ext (EquivariantMap.ext
        fun (w : RepSuspension G (TrivialRep G (n + 1)) hy₀) ↦ ?_)))
    induction w using Smash.mk_induction with
    | h v y => rfl

/-- Naturality of the homomorphisms of the graded groups for pointed `G`-maps. -/
theorem changeHom_mapHom {X₁ Y₁ : Type*} [TopologicalSpace X₁] [MulAction G X₁] {x₁ : X₁}
    [TopologicalSpace Y₁] [MulAction G Y₁] {y₁ : Y₁} {hx₁ : ∀ g : G, g • x₁ = x₁}
    {hy₁ : ∀ g : G, g • y₁ = y₁} (γ : PointedEquivariantMap G X X₁ x₀ x₁)
    (δ : PointedEquivariantMap G Y₁ Y y₁ y₀) (n : ℤ)
    (z : GradedStableClassesOver 𝒜 hx₁ hy₁ n) :
    (changeHom φ h α β n (mapHom γ δ n z : GradedStableClassesOver 𝒜 hx₀ hy₀ n) :
      GradedStableClassesOver ℬ hx₀' hy₀' n) =
        changeHom φ h ((γ.infl φ).comp α) (β.comp (δ.infl φ)) n z :=
  match n with
  | .ofNat 0 => StableClassesOver.changeHom_mapHom h α β γ δ z
  | .ofNat (n + 1) => (StableClassesOver.changeHom_mapHom h _ _ _ _ z).trans (congrArg
      (fun α ↦ StableClassesOver.changeHom φ h α _ z) (Smash.map_ext fun _ _ ↦ rfl))
  | .negSucc n => by
    refine (StableClassesOver.changeHom_mapHom h _ _ _ _ z).trans (congrArg
      (fun β ↦ StableClassesOver.changeHom φ h _ β z) (Subtype.ext (EquivariantMap.ext
        fun (w : RepSuspension G (TrivialRep G (n + 1)) hy₁) ↦ ?_)))
    induction w using Smash.mk_induction with
    | h v y => rfl

end GradedStableClassesOver

end TopComb

module

public import TopComb.EquivariantHomotopy.WirthmullerLie.SuspendedMaps
public import TopComb.EquivariantHomotopy.WirthmullerLie.RestrictedCofinality

/-!
# The projection homomorphism `ω₀ᴳ(X; G₊ ∧_H Y) → ω₀ᴴ(X; S^L ∧ Y)`

Let `H` be a closed subgroup of a compact group `G` with a local section `s : L → G` of `G → G/H` on
an `H`-representation `L` (`TopComb.LocalSection`); for a compact Lie group `L` is the tangent
representation of `G/H`. Let `X` be a pointed `G`-space and `Y` a pointed `H`-space.

* `TopComb.StableClassesOver.projectHom` is the homomorphism
  `ω₀ᴳ(X; G₊ ∧_H Y) → ω₀ᴴ(X; G₊ ∧_H Y) → ω₀ᴴ(X; S^L ∧ Y)` given by restriction to `H` and by the
  projection `p : G₊ ∧_H Y → S^L ∧ Y`, `[s(l) h, y] ↦ l / (1 - ‖l‖) ∧ h y`.
* `TopComb.StableClassesOver.tubeClass T f` is the element of `ω₀ᴳ(X; G₊ ∧_H Y)` which T. tom Dieck,
  *Transformation Groups*, de Gruyter, 1987, (6.13), p. 148, assigns to a pointed `H`-map
  `f : S^U ∧ X → S^U ∧ (S^L ∧ Y)` by means of a tubular neighbourhood `T` of an orbit `G/H` in a
  representation `V` of `G`: it is represented over `V ⊕ U` by the map
  `S^V ∧ S^U ∧ X → S^V ∧ (G₊ ∧_H (S^U ∧ Y)) ≅ S^V ∧ S^U ∧ (G₊ ∧_H Y)`.
* `TopComb.StableClassesOver.projectHom_tubeClass`: the homomorphism `projectHom` maps `tubeClass T
  f` to the composite of `f` with the reflection `-1` of `S^L`.
* `TopComb.StableClassesOver.bijective_projectHom`: `projectHom` is bijective if there is a
  representation of `G` with a tube around an orbit `G/H` (`TopComb.OrbitTube`).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

universe v

namespace TopComb

namespace StableClassesOver

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] {H : Subgroup G} [CompactSpace H] {L : Type*} [NormedAddCommGroup L]
  [DistribMulAction H L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [SMulCommClass H ℝ L]
  {Y : Type*} [TopologicalSpace Y] [MulAction H Y] [ContinuousSMul H Y] {y₀ : Y}
  {hy₀ : ∀ h : H, h • y₀ = y₀} {X : Type*} [TopologicalSpace X] [MulAction G X]
  {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀} (s : LocalSection H L)
  {𝒜 : AdmissibleReps G} {ℬ : AdmissibleReps H} (h : 𝒜 ≤ ℬ.comap H.subtype)

/-! ### The projection homomorphism -/

/-- **The homomorphism** `ω₀ᴳ(X; G₊ ∧_H Y) → ω₀ᴴ(X; S^L ∧ Y)`: restriction to `H` followed by the
map induced by the projection `p : G₊ ∧_H Y → S^L ∧ Y`. -/
def projectHom : StableClassesOver 𝒜 hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) →+
    StableClassesOver ℬ (resFix H hx₀) (suspBase L hy₀) :=
  AddMonoidHom.comp (N := StableClassesOver ℬ (resFix H hx₀) (resFix H PointedInduced.smul_base))
    (mapHom (.id H x₀) (s.project hy₀)) (resHom H.subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) h)

variable (hx₀) in
/-- The homomorphism `projectHom` on representatives. -/
def projectRep (V : Type*) [NormedAddCommGroup V] [DistribMulAction G V]
    (c : RepClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) V) :
    RepClasses (resFix H hx₀) (suspBase L hy₀) V :=
  repClassesMap V (.id H x₀) (s.project hy₀) (resRep H c)

theorem projectHom_stableClassOver {V : ComplexRep G} (hV : V ∈ 𝒜)
    (c : RepClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) V) :
    (projectHom s h (stableClassOver hV c) :
      StableClassesOver ℬ (resFix H hx₀) (suspBase L hy₀)) =
        stableClassOver (V := V.res H.subtype) (AdmissibleReps.mem_comap.1 (h hV))
          (projectRep hx₀ s V c) :=
  (congrArg (mapHom _ _) (resHom_stableClassOver h hV c)).trans (mapHom_stableClassOver _ _ _ _)

theorem projectRep_stab {U V W : ComplexRep G} (e : (U.prod V).Iso W)
    (c : RepClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) V) :
    (projectRep hx₀ s W (stab e.toEquiv e.map_smul c) :
      RepClasses (resFix H hx₀) (suspBase L hy₀) (W.res H.subtype)) =
        stab (e.resSum H.subtype).toEquiv (e.resSum H.subtype).map_smul (projectRep hx₀ s V c) :=
  (congrArg (repClassesMap _ _ _) (resRep_stab H _ c)).trans
    (stabClasses_repClassesMap _ _ _ _ _).symm

/-- The class of a map on `S^V ∧ (S^U ∧ X)` after restriction and projection. -/
theorem projectRep_assocClasses {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [DistribMulAction G U]
    (F : PointedEquivariantMap G (RepSuspension G V (suspBase U hx₀))
      (RepSuspension G V (suspBase U (PointedInduced.smul_base (H := H) (x₀ := y₀)))) Smash.base
        Smash.base) :
    (projectRep hx₀ s (V × U) (assocClasses (.mk F)) :
      RepClasses (resFix H hx₀) (suspBase L hy₀) (V × U)) =
      assocClasses (G := H) (.mk (((repSmashMap (resFix H (suspBase U PointedInduced.smul_base))
        (suspBase U (suspBase L hy₀)) V ((repSmashMap (resFix H PointedInduced.smul_base)
          (suspBase L hy₀) U (s.project hy₀)).comp (toRes H PointedInduced.smul_base U))).comp
            (resMap H F)).comp (repSmashMap (suspBase U (resFix H hx₀))
              (resFix H (suspBase U hx₀)) V (ofRes H hx₀ U)))) := by
  have h1 : ∀ z : RepSuspension G V (suspBase U (PointedInduced.smul_base (H := H) (x₀ := y₀))),
      (repSmashMap (resFix H PointedInduced.smul_base) (suspBase L hy₀) (V × U) (s.project hy₀)).1
        ((toRes H PointedInduced.smul_base (V × U)).1 ((assocMap PointedInduced.smul_base).1 z)) =
      (assocMap (suspBase L hy₀)).1 ((repSmashMap (resFix H (suspBase U PointedInduced.smul_base))
        (suspBase U (suspBase L hy₀)) V ((repSmashMap (resFix H PointedInduced.smul_base)
          (suspBase L hy₀) U (s.project hy₀)).comp (toRes H PointedInduced.smul_base U))).1
            ((toRes H (suspBase U PointedInduced.smul_base) V).1 z)) := fun z ↦ by
    induction z using smash₂_induction with
    | h v u y =>
      refine (congrArg (fun z ↦ (repSmashMap (resFix H PointedInduced.smul_base) (suspBase L hy₀)
        (V × U) (s.project hy₀)).1 ((toRes H PointedInduced.smul_base (V × U)).1 z))
          (sphereSumHomeomorph_mk PointedInduced.smul_base (LinearEquiv.refl ℝ (V × U)) v u
            y)).trans ?_
      exact (sphereSumHomeomorph_mk (suspBase L hy₀) (LinearEquiv.refl ℝ (V × U)) v u
        ((s.project hy₀).1 y)).symm
  have h2 : ∀ z : RepSuspension H V (suspBase U (resFix H hx₀)),
      (assocInv hx₀).1 ((ofRes H hx₀ (V × U)).1 ((assocMap (resFix H hx₀)).1 z)) =
        (ofRes H (suspBase U hx₀) V).1 ((repSmashMap (suspBase U (resFix H hx₀))
          (resFix H (suspBase U hx₀)) V (ofRes H hx₀ U)).1 z) := fun z ↦ by
    induction z using smash₂_induction with
    | h v u x =>
      refine (congrArg (fun z ↦ (assocInv hx₀).1 ((ofRes H hx₀ (V × U)).1 z))
        (sphereSumHomeomorph_mk (resFix H hx₀) (LinearEquiv.refl ℝ (V × U)) v u x)).trans ?_
      exact (Homeomorph.symm_apply_eq (sphereSumHomeomorph hx₀ (LinearEquiv.refl ℝ (V × U)))).2
        (sphereSumHomeomorph_mk hx₀ (LinearEquiv.refl ℝ (V × U)) v u x).symm
  refine congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext (EquivariantMap.ext
    fun w ↦ ?_))
  obtain ⟨z, rfl⟩ : ∃ z, (assocMap (resFix H hx₀)).1 z = w := ⟨_, assocMap_assocInv _ w⟩
  have h3 : (repSmashMap (resFix H hx₀) (resFix H hx₀) (V × U) (.id H x₀)).1
      ((assocMap (resFix H hx₀)).1 z) = (assocMap (resFix H hx₀)).1 z := by
    rw [repSmashMap_id]
    rfl
  refine (congrArg (fun z ↦ (repSmashMap (resFix H PointedInduced.smul_base) (suspBase L hy₀)
    (V × U) (s.project hy₀)).1 ((toRes H PointedInduced.smul_base (V × U)).1
      ((assocMap PointedInduced.smul_base).1 (F.1 ((assocInv hx₀).1 ((ofRes H hx₀ (V × U)).1
        z)))))) h3).trans ?_
  refine (h1 _).trans (congrArg (assocMap (suspBase L hy₀)).1 ?_)
  refine (congrArg (fun z ↦ (repSmashMap (resFix H (suspBase U PointedInduced.smul_base))
    (suspBase U (suspBase L hy₀)) V ((repSmashMap (resFix H PointedInduced.smul_base)
      (suspBase L hy₀) U (s.project hy₀)).comp (toRes H PointedInduced.smul_base U))).1
        ((toRes H (suspBase U PointedInduced.smul_base) V).1 (F.1 z))) (h2 z)).trans ?_
  exact congrArg (((repSmashMap (resFix H (suspBase U PointedInduced.smul_base))
        (suspBase U (suspBase L hy₀)) V ((repSmashMap (resFix H PointedInduced.smul_base)
          (suspBase L hy₀) U (s.project hy₀)).comp (toRes H PointedInduced.smul_base U))).comp
            (resMap H F)).comp (repSmashMap (suspBase U (resFix H hx₀))
              (resFix H (suspBase U hx₀)) V (ofRes H hx₀ U))).1
    (assocInv_assocMap (resFix H hx₀) z).symm

/-! ### The Wirthmüller map -/

section Bijective

variable [CompactSpace G] [ContinuousSMul G X] {V : ComplexRep G} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction H W] [SMulCommClass H ℝ W]
  (T : OrbitTube s V W)

/-- The element of `ω₀ᴳ(X; G₊ ∧_H Y)` which is represented over `V ⊕ U` by the map
`S^V ∧ (S^U ∧ X) → S^V ∧ (S^U ∧ (G₊ ∧_H Y))` of an `H`-map `S^U ∧ X → S^U ∧ (S^L ∧ Y)`
(T. tom Dieck, *Transformation Groups*, (6.13)). -/
def tubeClass (h𝒜 : 𝒜 ≤ AdmissibleReps.continuous G) (hV : V ∈ 𝒜) {U : ComplexRep G} (hU : U ∈ 𝒜)
    (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
      (RepSuspension H U (suspBase L hy₀)) Smash.base Smash.base) :
    StableClassesOver 𝒜 hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) :=
  have : ContinuousSMul G V := AdmissibleReps.mem_continuous_iff.1 (h𝒜 hV)
  have : ContinuousSMul G U := AdmissibleReps.mem_continuous_iff.1 (h𝒜 hU)
  stableClassOver (V := V.prod U) (AdmissibleReps.prod_mem hV hU)
    (assocClasses (.mk (T.suspendedMap hy₀ hx₀ f)))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [CompactSpace H]
  [SMulCommClass H ℝ L] [ContinuousSMul H Y] in
theorem repClassesMap_neg_stab {V U : ComplexRep H} {X' : Type*} [TopologicalSpace X']
    [MulAction H X'] {x₀' : X'} {hx₀' : ∀ h : H, h • x₀' = x₀'}
    (f : PointedEquivariantMap H (RepSuspension H U hx₀') (RepSuspension H U (suspBase L hy₀))
      Smash.base Smash.base) :
    (assocClasses (.mk (repSmashMap (suspBase U hx₀') (suspBase U (suspBase L hy₀)) V
      ((repSmashMap (suspBase L hy₀) (suspBase L hy₀) U (negSmash hy₀ L)).comp f))) :
        RepClasses hx₀' (suspBase L hy₀) (V × U)) =
      stab (ComplexRep.Iso.refl (V.prod U)).toEquiv (ComplexRep.Iso.refl (V.prod U)).map_smul
        (repClassesMap U (.id H x₀') (negSmash hy₀ L) (.mk f)) := by
  refine congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext (EquivariantMap.ext
    fun w ↦ ?_))
  obtain ⟨z, rfl⟩ : ∃ z, (assocMap hx₀').1 z = w := ⟨_, assocMap_assocInv _ w⟩
  refine congrArg (assocMap (suspBase L hy₀)).1 ?_
  induction z using Smash.mk_induction with
  | h v z =>
    refine (congrArg (repSmashMap (suspBase U hx₀') (suspBase U (suspBase L hy₀)) V
      ((repSmashMap (suspBase L hy₀) (suspBase L hy₀) U (negSmash hy₀ L)).comp f)).1
        (assocInv_assocMap hx₀' _)).trans (Eq.trans ?_ (congrArg (smashMap onePoint_smul_infty
          Smash.smul_base Smash.smul_base ((repSmashMap (suspBase L hy₀) (suspBase L hy₀) U
            (negSmash hy₀ L)).comp (f.comp (repSmashMap hx₀' hx₀' U (.id H x₀'))))).1
              (assocInv_assocMap hx₀' _)).symm)
    rw [repSmashMap_id]
    rfl

variable [SMulCommClass G ℝ V]

/-- **The composite of the Wirthmüller map with the projection** `ω₀ᴳ(X; G₊ ∧_H Y) → ω₀ᴴ(X; S^L ∧
Y)` is the homomorphism induced by the reflection of `S^L`. -/
theorem projectHom_tubeClass (h𝒜 : 𝒜 ≤ AdmissibleReps.continuous G) (hV : V ∈ 𝒜)
    {U : ComplexRep G} (hU : U ∈ 𝒜)
    (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
      (RepSuspension H U (suspBase L hy₀)) Smash.base Smash.base) :
    (projectHom s h (tubeClass s T h𝒜 hV hU f :
      StableClassesOver 𝒜 hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀))) :
        StableClassesOver ℬ (resFix H hx₀) (suspBase L hy₀)) =
      (mapHom (.id H x₀) (negSmash hy₀ L) (stableClassOver (V := U.res H.subtype)
        (AdmissibleReps.mem_comap.1 (h hU)) (.mk f) : StableClassesOver ℬ (resFix H hx₀)
          (suspBase L hy₀)) : StableClassesOver ℬ (resFix H hx₀) (suspBase L hy₀)) := by
  have : ContinuousSMul G V := AdmissibleReps.mem_continuous_iff.1 (h𝒜 hV)
  have : ContinuousSMul G U := AdmissibleReps.mem_continuous_iff.1 (h𝒜 hU)
  have hVU := AdmissibleReps.prod_mem hV hU
  let ι : ((V.res H.subtype).prod (U.res H.subtype)).Iso
    ((V.res H.subtype).prod (U.res H.subtype)) := .refl _
  refine (projectHom_stableClassOver s h hVU _).trans ?_
  refine Eq.trans ?_ (mapHom_stableClassOver _ _ _ _).symm
  refine Eq.trans (congrArg _ ?_) (stableClassOver_stab (W := (V.res H.subtype).prod
    (U.res H.subtype)) (AdmissibleReps.mem_comap.1 (h hVU)) ι _)
  refine (projectRep_assocClasses s _).trans (Eq.trans (congrArg assocClasses ?_)
    (repClassesMap_neg_stab (V := V.res H.subtype) (U := U.res H.subtype) f))
  refine Quotient.sound (((T.project_suspendedMap_homotopic hy₀ hx₀ f).comp (.refl _)).trans ?_)
  rw [show (repSmashMap (resFix H (suspBase U hx₀)) (suspBase U (suspBase L hy₀)) V
      ((repSmashMap (suspBase L hy₀) (suspBase L hy₀) U (negSmash hy₀ L)).comp
        (f.comp (toRes H hx₀ U)))).comp (repSmashMap (suspBase U (resFix H hx₀))
          (resFix H (suspBase U hx₀)) V (ofRes H hx₀ U)) =
      repSmashMap (suspBase U (resFix H hx₀)) (suspBase U (suspBase L hy₀)) V
        ((repSmashMap (suspBase L hy₀) (suspBase L hy₀) U (negSmash hy₀ L)).comp f) from
    Smash.map_ext fun v z ↦ congrArg (fun z ↦ Smash.mk v ((repSmashMap (suspBase L hy₀)
      (suspBase L hy₀) U (negSmash hy₀ L)).1 (f.1 z))) (toRes_ofRes H hx₀ z)]
  exact .refl _

include T in
/-- **The projection homomorphism** `ω₀ᴳ(X; G₊ ∧_H Y) → ω₀ᴴ(X; S^L ∧ Y)` **is bijective**, if the
class `𝒜` contains a representation with a tube around an orbit `G/H`. -/
theorem bijective_projectHom (h𝒜 : 𝒜 ≤ AdmissibleReps.continuous G) (hV : V ∈ 𝒜)
    (hcof : AdmissibleReps.IsCofinalAlong H.subtype 𝒜 ℬ) :
    Function.Bijective (projectHom s h : StableClassesOver 𝒜 hx₀
      (PointedInduced.smul_base (H := H) (x₀ := y₀)) → StableClassesOver ℬ (resFix H hx₀)
        (suspBase L hy₀)) := by
  constructor
  · intro z w hzw
    obtain ⟨U₀, hU₀, c, d, rfl, rfl⟩ : ∃ (U : ComplexRep G) (hU : U ∈ 𝒜) (c d : RepClasses hx₀
        (PointedInduced.smul_base (H := H) (x₀ := y₀)) U),
          stableClassOver hU c = z ∧ stableClassOver hU d = w := by
      obtain ⟨U, hU, c, d, h1, h2⟩ := exists_stableClassOver_eq₂ z w
      exact ⟨_, _, c, d, h1, h2⟩
    rw [projectHom_stableClassOver, projectHom_stableClassOver] at hzw
    obtain ⟨W', hW', h1⟩ := exists_stab_eq hcof (fun V c ↦ projectRep hx₀ s V c)
      (fun e c ↦ projectRep_stab s e c) hzw
    let ι : (W'.prod U₀).Iso (W'.prod U₀) := .refl _
    have hU := AdmissibleReps.prod_mem hW' hU₀
    rw [← stableClassOver_stab hU ι c, ← stableClassOver_stab hU ι d]
    -- The representatives agree over `U` after restriction and projection.
    revert h1
    generalize stab ι.toEquiv ι.map_smul c = c'
    generalize stab ι.toEquiv ι.map_smul d = d'
    generalize W'.prod U₀ = U at hU c' d'
    intro h1
    induction c' using Quotient.inductionOn with | h f
    induction d' using Quotient.inductionOn with | h f'
    have : ContinuousSMul G V := AdmissibleReps.mem_continuous_iff.1 (h𝒜 hV)
    have : ContinuousSMul G U := AdmissibleReps.mem_continuous_iff.1 (h𝒜 hU)
    have h2 : PointedEquivariantHomotopic
        ((repSmashMap (resFix H PointedInduced.smul_base) (suspBase L hy₀) U (s.project hy₀)).comp
          (resMap H f))
        ((repSmashMap (resFix H PointedInduced.smul_base) (suspBase L hy₀) U (s.project hy₀)).comp
          (resMap H f')) := by
      have h3 := Quotient.exact h1
      have h4 : ∀ f : PointedEquivariantMap G (RepSuspension G U hx₀)
          (RepSuspension G U (PointedInduced.smul_base (H := H) (x₀ := y₀))) Smash.base Smash.base,
          (repSmashMap (resFix H PointedInduced.smul_base) (suspBase L hy₀) U (s.project hy₀)).comp
            ((resMap H f).comp (repSmashMap (resFix H hx₀) (resFix H hx₀) U (.id H x₀))) =
          (repSmashMap (resFix H PointedInduced.smul_base) (suspBase L hy₀) U (s.project hy₀)).comp
            (resMap H f) := fun f ↦ by
        rw [repSmashMap_id]
        rfl
      rw [← h4, ← h4]
      exact h3
    have h3 := ((T.suspendedMap_project_homotopic hy₀ hx₀ f).symm.trans
      (T.suspendedMap_homotopic hy₀ hx₀ h2)).trans (T.suspendedMap_project_homotopic hy₀ hx₀ f')
    have h4 := (PointedEquivariantHomotopic.refl (T.suspendedTwist hy₀ U)).comp h3
    have h5 : ∀ f : PointedEquivariantMap G (RepSuspension G U hx₀)
        (RepSuspension G U (PointedInduced.smul_base (H := H) (x₀ := y₀))) Smash.base Smash.base,
        (T.suspendedTwist hy₀ U).comp ((T.suspendedTwist hy₀ U).comp (repSmashMap (suspBase U hx₀)
          (suspBase U PointedInduced.smul_base) V f)) = repSmashMap (suspBase U hx₀)
            (suspBase U PointedInduced.smul_base) V f := fun f ↦
      Subtype.ext (EquivariantMap.ext fun z ↦ T.suspendedTwist_suspendedTwist hy₀ _)
    rw [h5, h5] at h4
    let κ : (V.prod U).Iso (V.prod U) := .refl _
    have h6 : stab κ.toEquiv κ.map_smul (.mk f) = stab κ.toEquiv κ.map_smul (.mk f') :=
      congrArg assocClasses (Quotient.sound h4 :
        (.mk (repSmashMap (suspBase U hx₀) (suspBase U PointedInduced.smul_base) V f) :
          RepClasses (suspBase U hx₀) (suspBase U PointedInduced.smul_base) V) =
            .mk (repSmashMap (suspBase U hx₀) (suspBase U PointedInduced.smul_base) V f'))
    have hVU := AdmissibleReps.prod_mem hV hU
    exact (stableClassOver_stab hVU κ _).symm.trans ((congrArg _ h6).trans
      (stableClassOver_stab hVU κ _))
  · intro z
    obtain ⟨U, hU, c, hc⟩ := exists_res_eq hcof h (mapHom (.id H x₀) (negSmash hy₀ L) z)
    induction c using Quotient.inductionOn with
    | h f =>
      refine ⟨tubeClass s T h𝒜 hV hU f, (projectHom_tubeClass s h T h𝒜 hV hU f).trans ?_⟩
      refine (congrArg _ hc).trans ((mapHom_mapHom _ _ _ _ z).trans ?_)
      rw [show (negSmash hy₀ L).comp (negSmash hy₀ L) = .id H _ from
        Subtype.ext (EquivariantMap.ext (negSmash_negSmash hy₀)),
        show (PointedEquivariantMap.id H x₀).comp (.id H x₀) = .id H x₀ from rfl]
      exact DFunLike.congr_fun mapHom_id z

end Bijective

end StableClassesOver

end TopComb

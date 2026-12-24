module

public import TopComb.EquivariantHomotopy.PairTheories.HalfSmashExchange
public import TopComb.EquivariantHomotopy.PairTheories.SuspensionTransport

/-!
# The splitting maps and the suspension isomorphisms

Let `H` be a subgroup of a finite group `G`, `W = NH/H`, and `EW` a `W`-space. For a pointed
Hausdorff `G`-space `X` the pointed `W`-map

`S¹ ∧ (EW⁺ ∧ X^H) → EW⁺ ∧ (S¹ ∧ X)^H`, `s ∧ (w ∧ x) ↦ w ∧ (s ∧ x)`,

transforms the suspension isomorphism of the groups `ω_*ᵂ` into that of the groups `ω_*ᴳ`: the
splitting maps `ζ_H : ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴳ(X)` commute with the suspension isomorphisms
(`TopComb.gradedSuspendRight_weylSplitting`). This is one part of the statement of
T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 153, that `ζ_H` is a transformation of
unstable homology theories.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint

namespace TopComb

universe u v

/-! ### The comparison map -/

section Map

variable {G : Type u} [Group G] (H : Subgroup G) (EW : Type u) [TopologicalSpace EW]
  [MulAction (NormalizerQuotient H) EW] {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀) [ContinuousConstSMul G X] [T2Space X]

/-- The space `S^m ∧ X^H` as a model of the fixed points of `H` in `S^m ∧ X`. -/
def sphereFixedModel (m : ℕ) : FixedModel (weylProj H)
    (Smash.base : RepSuspension (NormalizerQuotient H) (TrivialRep (NormalizerQuotient H) m)
      (fixedBase_fix H hx₀)) (Smash.base : RepSuspension G (TrivialRep G m) hx₀) :=
  (FixedModel.sphere (weylProj H) m).smashRes (fixedPointsModel H hx₀) onePoint_smul_infty
    onePoint_smul_infty (fixedBase_fix H hx₀) hx₀

/-- **The pointed** `W`-**map** `S^m ∧ (EW⁺ ∧ X^H) → EW⁺ ∧ (S^m ∧ X)^H`,
`s ∧ (w ∧ x) ↦ w ∧ (s ∧ x)`. -/
def weylSphere (m : ℕ) : PointedEquivariantMap (NormalizerQuotient H)
    (RepSuspension (NormalizerQuotient H) (TrivialRep (NormalizerQuotient H) m)
      (HalfSmash.fix EW (fixedBase_fix H hx₀)))
    (HalfSmash EW (fixedBase_fix H (trivialBase m hx₀))) Smash.base Smash.base :=
  (smashMap (AddBasepoint.smul_base (Z := EW)) (trivialBase m (fixedBase_fix H hx₀))
    (fixedBase_fix H (trivialBase m hx₀)) ((sphereFixedModel H hx₀ m).toFixed
      (trivialBase m hx₀))).comp (HalfSmash.sphere EW (fixedBase_fix H hx₀) m)

theorem isHomeomorph_weylSphere (m : ℕ) (h : LocallyCompactSpace EW ∨ CompactSpace X) :
    IsHomeomorph (weylSphere H EW hx₀ m).1 :=
  (HalfSmash.isHomeomorph_smashMap EW _ _ _ (FixedModel.isHomeomorph_toFixed _ _)).comp
    (HalfSmash.isHomeomorph_sphere EW _ m (h.imp_right fun h ↦
      ⟨@IsClosedEmbedding.compactSpace _ _ _ _ h _ (isClosedEmbedding_fixedPoints H X),
        inferInstance⟩))

/-- The maps `EW⁺ ∧ X^H → X` for `X` and `S^m ∧ X`. -/
theorem freeWeylMap_weylSphere (m : ℕ) :
    (freeWeylMap H EW (trivialBase m hx₀)).comp ((weylSphere H EW hx₀ m).infl (weylProj H)) =
      sphereInflated (HalfSmash.fix EW (fixedBase_fix H hx₀)) hx₀ m (freeWeylMap H EW hx₀) :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    obtain ⟨z, rfl⟩ : ∃ z', Inflated.of (weylProj H) z' = z := ⟨z, rfl⟩
    induction z using Smash.mk_induction with
    | h s u =>
      induction u using Smash.mk_induction with
      | h e x =>
        rcases e with e | ⟨⟩
        · rfl
        · exact (Smash.mk_right _).symm)

end Map

/-! ### Iterated suspensions -/

section Iterated

variable {G : Type*} [Group G] {H : Subgroup G} {T T' : Type*} [TopologicalSpace T] [MulAction G T]
  [TopologicalSpace T'] [MulAction (NormalizerQuotient H) T'] {t₀ : T} {t₀' : T'}
  (ht₀ : ∀ g : G, g • t₀ = t₀) (ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀')

/-- The maps `S^m ∧ (S¹ ∧ c)` and `S^{m+1} ∧ c`, for a pointed `N`-map `c : T' → T`. -/
theorem sphereSumInv_sphereInflated (m : ℕ) (c : PointedEquivariantMap (Subgroup.normalizer (H :
      Set G)) (Inflated (weylProj H) T') T (Inflated.of (weylProj H) t₀') t₀) :
    ((sphereSumInv ht₀ (trivialSum G m 1) fun _ _ ↦ rfl).res _).comp
        (sphereInflated ht₀' ht₀ (m + 1) c) =
      (sphereInflated (trivialBase 1 ht₀') (trivialBase 1 ht₀) m
        (sphereInflated ht₀' ht₀ 1 c)).comp
          ((sphereSumInv ht₀' (trivialSum (NormalizerQuotient H) m 1) fun _ _ ↦ rfl).infl _) :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    obtain ⟨z, rfl⟩ : ∃ z', Inflated.of (weylProj H) z' = z := ⟨z, rfl⟩
    obtain ⟨z, rfl⟩ := (sphereSumHomeomorph ht₀'
      (trivialSum (NormalizerQuotient H) m 1)).surjective z
    induction z using smash₂_induction with
    | h u v q =>
      let F := sphereInflated (trivialBase 1 ht₀') (trivialBase 1 ht₀) m
        (sphereInflated ht₀' ht₀ 1 c)
      let w : RepSuspension₂ (NormalizerQuotient H) (TrivialRep (NormalizerQuotient H) m)
        (TrivialRep (NormalizerQuotient H) 1) ht₀' := Smash.mk u (Smash.mk v q)
      have h1 := congrArg (fun y ↦ F.1 (Inflated.of (weylProj H) y))
        ((sphereSumHomeomorph ht₀' (trivialSum (NormalizerQuotient H) m 1)).symm_apply_apply w)
      refine Eq.trans ?_ h1.symm
      refine (congrArg (fun y ↦ (sphereSumHomeomorph ht₀ (trivialSum G m 1)).symm
        ((sphereInflated ht₀' ht₀ (m + 1) c).1 (Inflated.of (weylProj H) y)))
          (sphereSumHomeomorph_mk ht₀' (trivialSum (NormalizerQuotient H) m 1) u v q)).trans ?_
      refine (Homeomorph.symm_apply_eq _).2 (Eq.symm ?_)
      exact sphereSumHomeomorph_mk ht₀ (trivialSum G m 1) (show OnePoint (TrivialRep G m) from u)
        (show OnePoint (TrivialRep G 1) from v) (c.1 (Inflated.of (weylProj H) q)))

/-- The retractions of the spheres `S¹ ∧ (S^m ∧ T)` and `S^{m+1} ∧ T`. -/
theorem sphere_proj_sphereSumInv (s : SourceModel H t₀' t₀) (m : ℕ) :
    ((s.sphere m ht₀' ht₀).sphere 1 (trivialBase m ht₀') (trivialBase m ht₀)).proj.comp
        ((sphereSumInv ht₀ (trivialSum' G m) fun _ _ ↦ rfl).res _) =
      ((sphereSumInv ht₀' (trivialSum' (NormalizerQuotient H) m) fun _ _ ↦ rfl).infl _).comp
        (s.sphere (m + 1) ht₀' ht₀).proj :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    obtain ⟨z, rfl⟩ := (sphereSumHomeomorph ht₀ (trivialSum' G m)).surjective z
    induction z using smash₂_induction with
    | h u v q =>
      let F := ((s.sphere m ht₀' ht₀).sphere 1 (trivialBase m ht₀') (trivialBase m ht₀)).proj
      let w : RepSuspension₂ G (TrivialRep G 1) (TrivialRep G m) ht₀ := Smash.mk u (Smash.mk v q)
      refine (congrArg F.1 ((sphereSumHomeomorph ht₀ (trivialSum' G m)).symm_apply_apply w)).trans
        (Eq.symm ?_)
      refine (congrArg (fun y ↦ ((sphereSumInv ht₀' (trivialSum' (NormalizerQuotient H) m)
        fun _ _ ↦ rfl).infl (weylProj H)).1 ((s.sphere (m + 1) ht₀' ht₀).proj.1 y))
          (sphereSumHomeomorph_mk ht₀ (trivialSum' G m) u v q)).trans ?_
      refine (Homeomorph.symm_apply_eq _).2 (Eq.symm ?_)
      exact sphereSumHomeomorph_mk ht₀' (trivialSum' (NormalizerQuotient H) m)
        (show OnePoint (TrivialRep (NormalizerQuotient H) 1) from u)
        (show OnePoint (TrivialRep (NormalizerQuotient H) m) from v) (show T' from s.proj.1 q))

end Iterated

/-! ### The compatibility with the suspension isomorphisms -/

section Suspension

variable {G : Type u} [Group G] (H : Subgroup G) (EW : Type u) [TopologicalSpace EW]
  [MulAction (NormalizerQuotient H) EW] {X : Type v} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀) [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [ContinuousSMul (NormalizerQuotient H) EW] [ContinuousConstSMul G X] [T2Space X]

/-- **The splitting maps `ζ_H` commute with the suspension isomorphisms** (T. tom Dieck,
*Transformation Groups*, p. 153). -/
theorem gradedSuspendRight_weylSplitting (n : ℤ)
    (z : GradedStableClasses (ZeroSphere.fix.{u} (NormalizerQuotient H))
      (HalfSmash.fix EW (fixedBase_fix H hx₀)) n) :
    have := continuousSMul_of_discreteTopology G X
    have := continuousConstSMul_weyl H X
    have := HalfSmash.continuousConstSMul (fixedBase_fix H hx₀) EW
    have := continuousSMul_repSuspension (TrivialRep G 1) hx₀
    gradedSuspendRight (ZeroSphere.fix.{u} G) hx₀ n (weylSplitting H EW hx₀ n z) =
      weylSplitting H EW (trivialBase 1 hx₀) (n + 1) (gradedMapHom (.id _ _)
        (weylSphere H EW hx₀ 1) (n + 1) (gradedSuspendRight (ZeroSphere.fix.{u}
          (NormalizerQuotient H)) (HalfSmash.fix EW (fixedBase_fix H hx₀)) n z)) := by
  intro _ _ _ _
  have := continuousConstSMul_weyl H (RepSuspension G (TrivialRep G 1) hx₀)
  have := HalfSmash.continuousConstSMul (fixedBase_fix H (trivialBase 1 hx₀)) EW
  have := continuousSMul_repSuspension (TrivialRep (NormalizerQuotient H) 1)
    (HalfSmash.fix EW (fixedBase_fix H hx₀))
  match n with
  | .ofNat 0 =>
    have h2 := congrArg (fun α ↦ weylSplitting H EW (trivialBase 1 hx₀) (.ofNat 1)
      (StableClasses.map (hx₀' := trivialBase 1 (ZeroSphere.fix (NormalizerQuotient H)))
        (hy₀' := HalfSmash.fix EW (fixedBase_fix H (trivialBase 1 hx₀))) α (weylSphere H EW hx₀ 1)
          (gradedSuspendRight (ZeroSphere.fix.{u} (NormalizerQuotient H))
            (HalfSmash.fix EW (fixedBase_fix H hx₀)) (.ofNat 0) z)))
      (repSmashMap_id (V := TrivialRep (NormalizerQuotient H) 1)
        (hx₀ := ZeroSphere.fix.{u} (NormalizerQuotient H)))
    refine Eq.trans ?_ h2.symm
    refine (StableClasses.splitting_suspend 1 (SourceModel.zeroSphere.{u} H).proj
      (freeWeylMap H EW hx₀) ((SourceModel.zeroSphere.{u} H).sphere 1 (ZeroSphere.fix _)
        (ZeroSphere.fix G)).proj (fun _ _ ↦ rfl) z).trans ?_
    exact (congrArg (fun c ↦ StableClasses.splitting _ c _)
      (freeWeylMap_weylSphere H EW hx₀ 1).symm).trans (StableClasses.splitting_map _ _ _ _).symm
  | .ofNat (n + 1) =>
    let α := sphereSumInv (ZeroSphere.fix.{u} (NormalizerQuotient H))
      (trivialSum' (NormalizerQuotient H) (n + 1)) fun _ _ ↦ rfl
    let y := StableClasses.suspend (TrivialRep (NormalizerQuotient H) 1) z
    have h2 := congrArg (fun α' ↦ weylSplitting H EW (trivialBase 1 hx₀) (.ofNat (n + 1 + 1))
      (StableClasses.map (hx₀' := trivialBase (n + 1 + 1) (ZeroSphere.fix (NormalizerQuotient H)))
        (hy₀' := HalfSmash.fix EW (fixedBase_fix H (trivialBase 1 hx₀))) α' (weylSphere H EW hx₀ 1)
          (gradedSuspendRight (ZeroSphere.fix.{u} (NormalizerQuotient H))
            (HalfSmash.fix EW (fixedBase_fix H hx₀)) (.ofNat (n + 1)) z)))
      (repSmashMap_id (V := TrivialRep (NormalizerQuotient H) (n + 1 + 1))
        (hx₀ := ZeroSphere.fix.{u} (NormalizerQuotient H)))
    refine Eq.trans ?_ h2.symm
    let s := (SourceModel.zeroSphere.{u} H).sphere (n + 1) (ZeroSphere.fix _) (ZeroSphere.fix G)
    refine (congrArg (StableClasses.congrLeft (trivialSum' G (n + 1)) fun _ _ ↦ rfl)
      (StableClasses.splitting_suspend 1 s.proj (freeWeylMap H EW hx₀)
        (s.sphere 1 (trivialBase (n + 1) (ZeroSphere.fix _)) (trivialBase (n + 1)
          (ZeroSphere.fix G))).proj (fun _ _ ↦ rfl) z)).trans ?_
    refine (StableClasses.map_left_splitting (hs₀ := trivialBase (n + 1 + 1) (ZeroSphere.fix G))
      (hs₀' := trivialBase (n + 1 + 1) (ZeroSphere.fix _)) _ _ α
      (sphere_proj_sphereSumInv (ZeroSphere.fix G)
      (ZeroSphere.fix _) (SourceModel.zeroSphere.{u} H) (n + 1)) y).trans ?_
    exact (congrArg (fun c ↦ StableClasses.splitting _ c _)
      (freeWeylMap_weylSphere H EW hx₀ 1).symm).trans (StableClasses.splitting_map _ _ _ _).symm
  | .negSucc 0 =>
    exact (congrArg (fun c ↦ StableClasses.splitting _ c z)
      (freeWeylMap_weylSphere H EW hx₀ 1).symm).trans (StableClasses.splitting_map _ _ _ z).symm
  | .negSucc (n + 1) =>
    have := continuousSMul_repSuspension (TrivialRep G (n + 1 + 1)) hx₀
    have := continuousSMul_repSuspension (TrivialRep G (n + 1)) (trivialBase 1 hx₀)
    have := continuousSMul_repSuspension (TrivialRep (NormalizerQuotient H) (n + 1 + 1))
      (HalfSmash.fix EW (fixedBase_fix H hx₀))
    have := continuousSMul_repSuspension (TrivialRep (NormalizerQuotient H) (n + 1))
      (trivialBase 1 (HalfSmash.fix EW (fixedBase_fix H hx₀)))
    have := continuousSMul_repSuspension (TrivialRep (NormalizerQuotient H) (n + 1))
      (HalfSmash.fix EW (fixedBase_fix H (trivialBase 1 hx₀)))
    let p := (SourceModel.zeroSphere.{u} H).proj
    let c := sphereInflated (HalfSmash.fix EW (fixedBase_fix H (trivialBase 1 hx₀)))
      (trivialBase 1 hx₀) (n + 1) (freeWeylMap H EW (trivialBase 1 hx₀))
    let γ := repSmashMap (trivialBase 1 (HalfSmash.fix EW (fixedBase_fix H hx₀)))
      (HalfSmash.fix EW (fixedBase_fix H (trivialBase 1 hx₀)))
        (TrivialRep (NormalizerQuotient H) (n + 1)) (weylSphere H EW hx₀ 1)
    let δ := sphereSumInv (HalfSmash.fix EW (fixedBase_fix H hx₀))
      (trivialSum (NormalizerQuotient H) (n + 1) 1) fun _ _ ↦ rfl
    have h1 : c.comp (γ.infl (weylProj H)) = sphereInflated (trivialBase 1 (HalfSmash.fix EW
        (fixedBase_fix H hx₀))) (trivialBase 1 hx₀) (n + 1) (sphereInflated (HalfSmash.fix EW
          (fixedBase_fix H hx₀)) hx₀ 1 (freeWeylMap H EW hx₀)) := by
      rw [← freeWeylMap_weylSphere H EW hx₀ 1]
      refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
      obtain ⟨z, rfl⟩ : ∃ z', Inflated.of (weylProj H) z' = z := ⟨z, rfl⟩
      induction z using Smash.mk_induction with
      | h s q => rfl
    refine (StableClasses.map_splitting p _ (sphereSumInv hx₀ (trivialSum G (n + 1) 1)
      fun _ _ ↦ rfl) z).trans ?_
    refine Eq.trans ?_ (StableClasses.splitting_map p c γ (StableClasses.map (.id _ _) δ z :
      StableClasses _ (trivialBase (n + 1) (trivialBase 1 (HalfSmash.fix EW
        (fixedBase_fix H hx₀)))))).symm
    refine Eq.trans ?_ (StableClasses.splitting_map p _ δ z).symm
    refine congrArg (fun c ↦ StableClasses.splitting p c z) ?_
    exact (sphereSumInv_sphereInflated hx₀ _ (n + 1) (freeWeylMap H EW hx₀)).trans
      (congrArg (fun c ↦ PointedEquivariantMap.comp c (δ.infl (weylProj H))) h1.symm)

end Suspension

end TopComb

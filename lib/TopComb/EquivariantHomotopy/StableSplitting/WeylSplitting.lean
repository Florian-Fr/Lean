module

public import TopComb.EquivariantHomotopy.StableSplitting.FamilyInduction

/-!
# The maps of the splitting theorem

Let `H` be a subgroup of the finite group `G`, `N = NH`, `W = NH/H`, let `EW` be a `W`-space and `X`
a pointed Hausdorff `G`-space. The map

`ζ_H : ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴳ(X)`, `n ∈ ℤ`,

(`TopComb.weylSplitting`) is the composite of the inflation from `W` to `N`, the transformation `w`
of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, (6.13), and the map induced by the
`N`-map `EW⁺ ∧ X^H → X`, `w ∧ x ↦ x` (`TopComb.freeWeylMap`). This is the map used in (7.6), p. 154.
The maps `ζ_H` are natural in `X` (`TopComb.map_weylSplitting`).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint

namespace TopComb

universe u v w

/-! ### Auxiliary maps -/

section Maps

variable {G : Type*} [Group G] {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀) [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  (hy₀ : ∀ g : G, g • y₀ = y₀)

/-- The projection `E⁺ ∧ X → X`, `e ∧ x ↦ x`. -/
def HalfSmash.proj (E : Type*) [TopologicalSpace E] [MulAction G E] :
    PointedEquivariantMap G (HalfSmash E hx₀) X Smash.base x₀ :=
  Smash.desc AddBasepoint.smul_base hx₀ hx₀ (fun e x ↦ e.elim (fun _ ↦ x) fun _ ↦ x₀)
    ((Homeomorph.sumProdDistrib (X := E) (Y := Unit) (Z := X)).symm.isQuotientMap.continuous_iff.2
      (continuous_sum_dom.2 ⟨continuous_snd, continuous_const⟩))
    (fun g e x ↦ by rcases e with e | ⟨⟩; exacts [rfl, (hx₀ g).symm]) (fun _ ↦ rfl)
    fun e ↦ by rcases e with e | ⟨⟩ <;> rfl

theorem HalfSmash.proj_mk (E : Type*) [TopologicalSpace E] [MulAction G E] (e : E) (x : X) :
    (HalfSmash.proj hx₀ E).1 (Smash.mk (Sum.inl e) x) = x := rfl

/-- The pointed `G`-map `X → pt⁺ ∧ X`. -/
def HalfSmash.ofPoint : PointedEquivariantMap G X (HalfSmash PUnit.{u + 1} hx₀) x₀ Smash.base :=
  ⟨⟨⟨fun x ↦ Smash.mk (Sum.inl PUnit.unit) x, Collapse.continuous_mk.comp
    (continuous_const.prodMk continuous_id)⟩, fun _ _ ↦ rfl⟩, Smash.mk_right _⟩

theorem HalfSmash.ofPoint_proj : (HalfSmash.ofPoint.{u} hx₀).comp (HalfSmash.proj hx₀ PUnit.{u + 1})
    = .id G Smash.base :=
  Smash.map_ext fun e x ↦ by
    rcases e with ⟨⟩ | ⟨⟩
    · rfl
    · exact (Smash.mk_right _).trans (Smash.mk_left x).symm

theorem HalfSmash.proj_ofPoint : (HalfSmash.proj hx₀ PUnit.{u + 1}).comp (HalfSmash.ofPoint.{u} hx₀)
    = .id G x₀ := rfl

/-- The pointed `G`-map `Y → S⁰ ∧ Y`, for the sphere `S⁰` of the representation `ℝ⁰`. -/
def insertZeroSphere : PointedEquivariantMap G Y (RepSuspension G (TrivialRep G 0) hy₀) y₀
    Smash.base :=
  ⟨⟨⟨fun y ↦ Smash.mk ((0 : TrivialRep G 0) : OnePoint (TrivialRep G 0)) y,
    Collapse.continuous_mk.comp (continuous_const.prodMk continuous_id)⟩, fun _ _ ↦ rfl⟩,
      Smash.mk_right _⟩

/-- The pointed `G`-map `S⁰ ∧ Y → Y`, inverse to `insertZeroSphere`. -/
def deleteZeroSphere : PointedEquivariantMap G (RepSuspension G (TrivialRep G 0) hy₀) Y Smash.base
    y₀ :=
  Smash.desc onePoint_smul_infty hy₀ hy₀ (fun s y ↦ s.elim y₀ fun _ ↦ y)
    (by
      have : Subsingleton (TrivialRep G 0) := inferInstanceAs (Subsingleton (Fin 0 → ℝ))
      have : Finite (OnePoint (TrivialRep G 0)) :=
        inferInstanceAs (Finite (Option (TrivialRep G 0)))
      refine continuous_prod_of_discrete_left.2 fun s ↦ ?_
      cases s
      exacts [continuous_const, continuous_id])
    (fun g s y ↦ by cases s; exacts [(hy₀ g).symm, rfl]) (fun _ ↦ rfl)
    fun s ↦ by cases s <;> rfl

theorem insertZeroSphere_deleteZeroSphere :
    (insertZeroSphere hy₀).comp (deleteZeroSphere hy₀) = .id G Smash.base :=
  Smash.map_ext fun s y ↦ by
    have : Subsingleton (TrivialRep G 0) := inferInstanceAs (Subsingleton (Fin 0 → ℝ))
    cases s with
    | infty => exact (Smash.mk_right _).trans (Smash.mk_left y).symm
    | coe v =>
      exact congrArg (fun v : TrivialRep G 0 ↦
        (Smash.mk (v : OnePoint (TrivialRep G 0)) y : RepSuspension G (TrivialRep G 0) hy₀))
        (Subsingleton.elim 0 v)

theorem deleteZeroSphere_insertZeroSphere :
    (deleteZeroSphere hy₀).comp (insertZeroSphere hy₀) = .id G y₀ := rfl

theorem HalfSmash.continuousConstSMul (E : Type*) [TopologicalSpace E] [MulAction G E]
    [ContinuousConstSMul G E] [ContinuousConstSMul G X] : ContinuousConstSMul G (HalfSmash E hx₀) :=
  ⟨fun g ↦ by
    have h : Continuous fun e : AddBasepoint E ↦ g • e :=
      continuous_sum_dom.2 ⟨continuous_inl.comp (continuous_const_smul g),
        (continuous_const : Continuous fun _ : Unit ↦ (Sum.inr () : AddBasepoint E))⟩
    exact (smashFun (hs₀ := AddBasepoint.smul_base) (hs₀' := AddBasepoint.smul_base) hx₀ hx₀ ⟨_, h⟩
      ⟨_, continuous_const_smul g⟩ rfl (hx₀ g)).continuous.congr fun z ↦ by
        induction z using Smash.mk_induction with
        | h e x => rfl⟩

end Maps

section Inflated

variable {G W : Type*} [Group G] [Group W] {N : Subgroup G} {φ : N →* W} {Q Y : Type*}
  [TopologicalSpace Q] [MulAction W Q] {q₀ : Q} (hq₀ : ∀ w : W, w • q₀ = q₀) [TopologicalSpace Y]
  [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)

/-- The map `Sᵇ ∧ c : Sᵇ ∧ Q → Sᵇ ∧ Y` of a pointed `N`-map `c : Q → Y`. -/
def sphereInflated (b : ℕ) (c : PointedEquivariantMap N (Inflated φ Q) Y (Inflated.of φ q₀) y₀) :
    PointedEquivariantMap N (Inflated φ (RepSuspension W (TrivialRep W b) hq₀))
      (RepSuspension G (TrivialRep G b) hy₀) (Inflated.of φ Smash.base) Smash.base :=
  ⟨⟨(smashFun (hs₀ := onePoint_smul_infty) (hs₀' := onePoint_smul_infty) hq₀ hy₀
      (ContinuousMap.id (OnePoint (Fin b → ℝ)) : C(OnePoint (TrivialRep W b),
        OnePoint (TrivialRep G b))) (c.1.toContinuousMap : C(Q, Y)) rfl c.2 :
          C(RepSuspension W (TrivialRep W b) hq₀, RepSuspension G (TrivialRep G b) hy₀)),
    fun k z ↦ by
      obtain ⟨z, rfl⟩ : ∃ z', Inflated.of φ z' = z := ⟨z, rfl⟩
      induction z using Smash.mk_induction with
      | h s q =>
        have h1 : φ k • s = s := by cases s <;> rfl
        have h2 (s : OnePoint (TrivialRep G b)) : (k : G) • s = s := by cases s <;> rfl
        exact congrArg₂ (fun (s : OnePoint (TrivialRep G b)) (y : Y) ↦
          (Smash.mk s y : RepSuspension G (TrivialRep G b) hy₀)) (h1.trans (h2 s).symm)
            (c.1.map_smul k (Inflated.of φ q))⟩, rfl⟩

theorem sphereInflated_mk (b : ℕ)
    (c : PointedEquivariantMap N (Inflated φ Q) Y (Inflated.of φ q₀) y₀)
    (s : OnePoint (TrivialRep W b)) (q : Q) :
    (sphereInflated hq₀ hy₀ b c).1 (Inflated.of φ (Smash.mk s q)) =
      Smash.mk (show OnePoint (TrivialRep G b) from s) (c.1 (Inflated.of φ q)) := rfl

end Inflated

/-! ### The splitting maps -/

section Weyl

variable {G : Type u} [Group G] (H : Subgroup G) (EW : Type u) [TopologicalSpace EW]
  [MulAction (NormalizerQuotient H) EW] {X : Type v} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀)

local notation "𝒩" => Subgroup.normalizer (H : Set G)

/-- **The pointed `N`-map** `EW⁺ ∧ X^H → X`, `w ∧ x ↦ x`. -/
def freeWeylMap : PointedEquivariantMap 𝒩 (Inflated (weylProj H)
    (HalfSmash EW (fixedBase_fix H hx₀))) X (Inflated.of (weylProj H) Smash.base) x₀ :=
  ⟨⟨((⟨Subtype.val, continuous_subtype_val⟩ : C(MulAction.fixedPoints H X, X)).comp
      (HalfSmash.proj (fixedBase_fix H hx₀) EW).1.toContinuousMap :
        C(HalfSmash EW (fixedBase_fix H hx₀), X)), fun k z ↦
    congrArg Subtype.val ((HalfSmash.proj (fixedBase_fix H hx₀) EW).1.map_smul (weylProj H k) z)⟩,
      congrArg Subtype.val (HalfSmash.proj (fixedBase_fix H hx₀) EW).2⟩

theorem freeWeylMap_mk (w : EW) (x : MulAction.fixedPoints H X) :
    (freeWeylMap H EW hx₀).1 (Inflated.of (weylProj H) (Smash.mk (Sum.inl w) x)) = x := rfl

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [ContinuousSMul (NormalizerQuotient H) EW] [ContinuousConstSMul G X]

/-- **The splitting map** `ζ_H : ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴳ(X)`, `W = NH/H` (T. tom Dieck,
*Transformation Groups*, (7.6)): inflation, the transformation `w` of (6.13), and the map induced by
the `N`-map `EW⁺ ∧ X^H → X`. -/
def weylSplitting : ∀ n : ℤ, GradedStableClasses (ZeroSphere.fix.{u} (NormalizerQuotient H))
    (HalfSmash.fix EW (fixedBase_fix H hx₀)) n →+
      GradedStableClasses (ZeroSphere.fix.{u} G) hx₀ n :=
  have := continuousSMul_of_discreteTopology G X
  have := continuousConstSMul_weyl H X
  have := HalfSmash.continuousConstSMul (fixedBase_fix H hx₀) EW
  fun
  | .ofNat 0 => StableClasses.splitting (SourceModel.zeroSphere.{u} H).proj (freeWeylMap H EW hx₀)
  | .ofNat (n + 1) => StableClasses.splitting ((SourceModel.zeroSphere.{u} H).sphere (n + 1)
      (ZeroSphere.fix _) (ZeroSphere.fix G)).proj (freeWeylMap H EW hx₀)
  | .negSucc n =>
    have := continuousSMul_repSuspension (TrivialRep G (n + 1)) hx₀
    have := continuousSMul_repSuspension (TrivialRep (NormalizerQuotient H) (n + 1))
      (HalfSmash.fix EW (fixedBase_fix H hx₀))
    StableClasses.splitting (SourceModel.zeroSphere.{u} H).proj
      (sphereInflated (HalfSmash.fix EW (fixedBase_fix H hx₀)) hx₀ (n + 1) (freeWeylMap H EW hx₀))

variable {X' : Type v} [TopologicalSpace X'] [MulAction G X'] [ContinuousConstSMul G X'] {x₀' : X'}
  {hx₀} (hx₀' : ∀ g : G, g • x₀' = x₀')

/-- The pointed `W`-map `EW⁺ ∧ X^H → EW⁺ ∧ X'^H` of a pointed `G`-map `X → X'`. -/
def freeWeylFunctor (γ : PointedEquivariantMap G X X' x₀ x₀') :
    PointedEquivariantMap (NormalizerQuotient H) (HalfSmash EW (fixedBase_fix H hx₀))
      (HalfSmash EW (fixedBase_fix H hx₀')) Smash.base Smash.base :=
  smashMap AddBasepoint.smul_base (fixedBase_fix H hx₀) (fixedBase_fix H hx₀')
    ⟨weylFixedMap H γ.1, Subtype.ext γ.2⟩

/-- **Naturality of the splitting maps** in the pointed `G`-space `X`. -/
theorem map_weylSplitting (γ : PointedEquivariantMap G X X' x₀ x₀') (n : ℤ)
    (z : GradedStableClasses (ZeroSphere.fix.{u} (NormalizerQuotient H))
      (HalfSmash.fix EW (fixedBase_fix H hx₀)) n) :
    (gradedMapHom (.id G _) γ n (weylSplitting H EW hx₀ n z) :
      GradedStableClasses (ZeroSphere.fix.{u} G) hx₀' n) =
      weylSplitting H EW hx₀' n (gradedMapHom (.id _ _) (freeWeylFunctor H EW hx₀' γ) n z) := by
  have := continuousSMul_of_discreteTopology G X
  have := continuousSMul_of_discreteTopology G X'
  have := continuousConstSMul_weyl H X
  have := continuousConstSMul_weyl H X'
  have := HalfSmash.continuousConstSMul (fixedBase_fix H hx₀) EW
  have := HalfSmash.continuousConstSMul (fixedBase_fix H hx₀') EW
  have hc : (γ.res 𝒩).comp (freeWeylMap H EW hx₀) =
      (freeWeylMap H EW hx₀').comp ((freeWeylFunctor H EW hx₀' γ).infl (weylProj H)) :=
    Subtype.ext (EquivariantMap.ext fun z ↦ by
      obtain ⟨z, rfl⟩ : ∃ z', Inflated.of (weylProj H) z' = z := ⟨z, rfl⟩
      induction z using Smash.mk_induction with
      | h e x =>
        rcases e with e | ⟨⟩
        · rfl
        · exact γ.2)
  match n with
  | .ofNat 0 =>
    exact (StableClasses.map_splitting _ _ γ z).trans ((congrArg (fun c ↦
      StableClasses.splitting _ c z) hc).trans (StableClasses.splitting_map _ _ _ z).symm)
  | .ofNat (n + 1) =>
    have h1 := congrArg (fun α ↦ StableClasses.map (hx₀' := trivialBase (n + 1) (ZeroSphere.fix G))
      (hy₀' := hx₀') α γ (weylSplitting H EW hx₀ (.ofNat (n + 1)) z))
      (repSmashMap_id (V := TrivialRep G (n + 1)) (hx₀ := ZeroSphere.fix.{u} G))
    have h2 := congrArg (fun α ↦ weylSplitting H EW hx₀' (.ofNat (n + 1)) (StableClasses.map
      (hx₀' := trivialBase (n + 1) (ZeroSphere.fix (NormalizerQuotient H)))
        (hy₀' := HalfSmash.fix EW (fixedBase_fix H hx₀')) α (freeWeylFunctor H EW hx₀' γ) z))
      (repSmashMap_id (V := TrivialRep (NormalizerQuotient H) (n + 1))
        (hx₀ := ZeroSphere.fix.{u} (NormalizerQuotient H)))
    refine h1.trans (Eq.trans ?_ h2.symm)
    exact (StableClasses.map_splitting _ _ γ z).trans ((congrArg (fun c ↦
      StableClasses.splitting _ c z) hc).trans (StableClasses.splitting_map _ _ _ z).symm)
  | .negSucc n =>
    have := continuousSMul_repSuspension (TrivialRep G (n + 1)) hx₀
    have := continuousSMul_repSuspension (TrivialRep G (n + 1)) hx₀'
    have := continuousSMul_repSuspension (TrivialRep (NormalizerQuotient H) (n + 1))
      (HalfSmash.fix EW (fixedBase_fix H hx₀))
    have := continuousSMul_repSuspension (TrivialRep (NormalizerQuotient H) (n + 1))
      (HalfSmash.fix EW (fixedBase_fix H hx₀'))
    have hc' : ((repSmashMap hx₀ hx₀' (TrivialRep G (n + 1)) γ).res 𝒩).comp
        (sphereInflated (HalfSmash.fix EW (fixedBase_fix H hx₀)) hx₀ (n + 1)
          (freeWeylMap H EW hx₀)) =
        (sphereInflated (HalfSmash.fix EW (fixedBase_fix H hx₀')) hx₀' (n + 1)
          (freeWeylMap H EW hx₀')).comp ((repSmashMap _ _ (TrivialRep (NormalizerQuotient H)
            (n + 1)) (freeWeylFunctor H EW hx₀' γ)).infl (weylProj H)) :=
      Subtype.ext (EquivariantMap.ext fun z ↦ by
        obtain ⟨z, rfl⟩ : ∃ z', Inflated.of (weylProj H) z' = z := ⟨z, rfl⟩
        induction z using Smash.mk_induction with
        | h s q =>
          have h1 := congrArg (fun f : PointedEquivariantMap 𝒩 _ X' _ x₀' ↦
            f.1 (Inflated.of (weylProj H) q)) hc
          exact congrArg (fun y ↦ (Smash.mk (show OnePoint (TrivialRep G (n + 1)) from s) y :
            RepSuspension G (TrivialRep G (n + 1)) hx₀')) h1)
    exact (StableClasses.map_splitting _ _ _ z).trans ((congrArg (fun c ↦
      StableClasses.splitting _ c z) hc').trans (StableClasses.splitting_map _ _ _ z).symm)

end Weyl

end TopComb

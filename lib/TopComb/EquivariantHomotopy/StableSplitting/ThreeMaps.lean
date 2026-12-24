module

public import TopComb.EquivariantHomotopy.StableSplitting.GradedChangeOfGroups
public import TopComb.EquivariantHomotopy.StableSplitting.WeylSplitting

/-!
# The splitting map as a composite of three maps

Let `H` be a subgroup of the finite group `G`, `N = NH`, `W = NH/H`, let `EW` be a `W`-space and `X`
a pointed `G`-space. On p. 153 of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, the map
`ζ_H` is the composite

`ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴺ(EW⁺ ∧ X) → ω_nᴳ((G ×_N EW)⁺ ∧ X) → ω_nᴳ(X)`

of the map given by the inclusion `X^H ⊆ X`, `W`-spaces being considered as `N`-spaces
(`TopComb.weylInclusion`), the isomorphism (6.14) (`TopComb.weylTransfer`) and the map induced by
the projection `(G ×_N EW)⁺ ∧ X → X`. The theorem `TopComb.weylSplitting_eq_comp` identifies
`TopComb.weylSplitting` with this composite. The isomorphism (6.14) has values in
`ω_nᴳ(G₊ ∧_N (EW⁺ ∧ X))`; the homeomorphism of `G₊ ∧_N (E⁺ ∧ X)` and `(G ×_N E)⁺ ∧ X` is
`TopComb.inducedHalfSmash`, with inverse `TopComb.halfSmashInduced`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint

namespace TopComb

universe u v

/-! ### The space `G₊ ∧_K (E⁺ ∧ X)` -/

section Induced

variable {G : Type*} [Group G] (K : Subgroup G) (E : Type*) [TopologicalSpace E] [MulAction K E]
  {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
  [TopologicalSpace G] [DiscreteTopology G]

/-- The pointed `K`-map `E⁺ ∧ X → (G ×_K E)⁺ ∧ X`, `e ∧ x ↦ [1, e] ∧ x`. -/
def halfSmashUnit : PointedEquivariantMap K (HalfSmash E (resFix K hx₀))
    (HalfSmash (TwistedProduct K E) hx₀) Smash.base Smash.base :=
  ⟨⟨smashFun (resFix K hx₀) hx₀ ⟨Sum.map (fun e ↦ TwistedProduct.mk (1 : G) e) id,
      TwistedProduct.continuous_mk_one.sumMap continuous_id⟩ (.id X) rfl rfl, fun k z ↦ by
    induction z using Smash.mk_induction with
    | h e x =>
      rcases e with e | ⟨⟩
      · exact congrArg (fun e : TwistedProduct K E ↦
          (Smash.mk (Sum.inl e) ((k : G) • x) : HalfSmash (TwistedProduct K E) hx₀))
            (TwistedProduct.mk_one_smul k e)
      · rfl⟩, rfl⟩

theorem halfSmashUnit_mk (e : E) (x : X) : (halfSmashUnit K E hx₀).1 (Smash.mk (Sum.inl e) x) =
    Smash.mk (Sum.inl (TwistedProduct.mk (1 : G) e)) x := rfl

variable [ContinuousConstSMul G X] [ContinuousConstSMul K E]

/-- The map `G₊ ∧_K (E⁺ ∧ X) → (G ×_K E)⁺ ∧ X`, `[g, e ∧ x] ↦ [g, e] ∧ gx`. -/
def inducedHalfSmash : PointedEquivariantMap G
    (PointedInduced (H := K) (Smash.base : HalfSmash E (resFix K hx₀)))
      (HalfSmash (TwistedProduct K E) hx₀) PointedInduced.base Smash.base :=
  have := HalfSmash.continuousConstSMul hx₀ (TwistedProduct K E)
  have := continuousSMul_of_discreteTopology G (HalfSmash (TwistedProduct K E) hx₀)
  PointedInduced.extend (HalfSmash.fix _ hx₀) (halfSmashUnit K E hx₀)

theorem inducedHalfSmash_mk' (g : G) (z : HalfSmash E (resFix K hx₀)) :
    (inducedHalfSmash K E hx₀).1 (PointedInduced.mk g z) = g • (halfSmashUnit K E hx₀).1 z :=
  have := HalfSmash.continuousConstSMul hx₀ (TwistedProduct K E)
  have := continuousSMul_of_discreteTopology G (HalfSmash (TwistedProduct K E) hx₀)
  PointedInduced.extend_apply (HalfSmash.fix _ hx₀) (halfSmashUnit K E hx₀) g z

theorem inducedHalfSmash_mk (g : G) (e : E) (x : X) :
    (inducedHalfSmash K E hx₀).1 (PointedInduced.mk g (Smash.mk (Sum.inl e) x)) =
      Smash.mk (Sum.inl (TwistedProduct.mk g e)) (g • x) := by
  refine (inducedHalfSmash_mk' K E hx₀ g _).trans ?_
  exact congrArg (fun e : TwistedProduct K E ↦
    (Smash.mk (Sum.inl e) (g • x) : HalfSmash (TwistedProduct K E) hx₀))
      ((TwistedProduct.smul_mk g 1 e).trans (by rw [mul_one]))

omit [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace G] [DiscreteTopology G]
  [ContinuousConstSMul G X] [ContinuousConstSMul K E] in
theorem halfSmashInducedAux_wd (x : X) (g : G) (k : K) (e : E) :
    (PointedInduced.mk (g * k) (Smash.mk (Sum.inl e) ((g * k)⁻¹ • x)) :
      PointedInduced (H := K) (Smash.base : HalfSmash E (resFix K hx₀))) =
        PointedInduced.mk g (Smash.mk (Sum.inl (k • e)) (g⁻¹ • x)) := by
  rw [PointedInduced.mk_mul_smul]
  refine congrArg (PointedInduced.mk g) (congrArg (Smash.mk (Sum.inl (k • e))) ?_)
  change (k : G) • (g * (k : G))⁻¹ • x = g⁻¹ • x
  rw [mul_inv_rev, mul_smul, smul_inv_smul]

/-- The map `(z, x) ↦ [g, e ∧ g⁻¹x]`, `z = [g, e]`. -/
def halfSmashInducedAux (z : AddBasepoint (TwistedProduct K E)) (x : X) :
    PointedInduced (H := K) (Smash.base : HalfSmash E (resFix K hx₀)) :=
  z.elim (TwistedProduct.lift (fun g e ↦ PointedInduced.mk g (Smash.mk (Sum.inl e) (g⁻¹ • x)))
    (halfSmashInducedAux_wd K E hx₀ x)) fun _ ↦ PointedInduced.base

omit [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace G] [DiscreteTopology G]
  [ContinuousConstSMul G X] [ContinuousConstSMul K E] in
theorem halfSmashInducedAux_mk (g : G) (e : E) (x : X) :
    halfSmashInducedAux K E hx₀ (Sum.inl (TwistedProduct.mk g e)) x =
      PointedInduced.mk g (Smash.mk (Sum.inl e) (g⁻¹ • x)) :=
  TwistedProduct.lift_mk (H := K) (A := E)
    (fun g e ↦ (PointedInduced.mk g (Smash.mk (Sum.inl e) (g⁻¹ • x)) :
      PointedInduced (H := K) (Smash.base : HalfSmash E (resFix K hx₀))))
        (halfSmashInducedAux_wd K E hx₀ x) g e

/-- The map `(G ×_K E)⁺ ∧ X → G₊ ∧_K (E⁺ ∧ X)`, `[g, e] ∧ x ↦ [g, e ∧ g⁻¹x]`. -/
def halfSmashInduced : PointedEquivariantMap G (HalfSmash (TwistedProduct K E) hx₀)
    (PointedInduced (H := K) (Smash.base : HalfSmash E (resFix K hx₀))) Smash.base
      PointedInduced.base :=
  Smash.desc AddBasepoint.smul_base hx₀ PointedInduced.smul_base (halfSmashInducedAux K E hx₀)
    (by
      refine (Homeomorph.sumProdDistrib (X := TwistedProduct K E) (Y := Unit)
        (Z := X)).symm.isQuotientMap.continuous_iff.2 (continuous_sum_dom.2 ⟨?_, continuous_const⟩)
      have h : Continuous fun p : G × (X × E) ↦ (PointedInduced.mk p.1 (Smash.mk (Sum.inl p.2.2)
          (p.1⁻¹ • p.2.1)) : PointedInduced (H := K) (Smash.base : HalfSmash E (resFix K hx₀))) :=
        continuous_prod_of_discrete_left.2 fun g ↦ (continuous_induced_mk g).comp
          (Collapse.continuous_mk.comp ((continuous_inl.comp continuous_snd).prodMk
            ((continuous_const_smul g⁻¹).comp continuous_fst)))
      have h' : Continuous fun p : X × TwistedProduct K E ↦
          halfSmashInducedAux K E hx₀ (Sum.inl p.2) p.1 :=
        TwistedProduct.continuous_prod_iff.2 ((h.comp ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).congr fun p ↦
            (halfSmashInducedAux_mk K E hx₀ p.2.1 p.2.2 p.1).symm)
      exact h'.comp continuous_swap)
    (fun g z x ↦ by
      rcases z with z | ⟨⟩
      · induction z using TwistedProduct.ind with
        | hp g' e =>
          refine (congrArg (fun z : TwistedProduct K E ↦ halfSmashInducedAux K E hx₀ (Sum.inl z)
            (g • x)) (TwistedProduct.smul_mk g g' e)).trans ?_
          rw [halfSmashInducedAux_mk, halfSmashInducedAux_mk, PointedInduced.smul_mk, mul_inv_rev,
            mul_smul, inv_smul_smul]
      · exact (PointedInduced.smul_base g).symm)
    (fun _ ↦ rfl) fun z ↦ by
      rcases z with z | ⟨⟩
      · induction z using TwistedProduct.ind with
        | hp g e =>
          rw [halfSmashInducedAux_mk, hx₀, Smash.mk_right]
          exact PointedInduced.mk_basepoint g
      · rfl

theorem halfSmashInduced_mk (g : G) (e : E) (x : X) :
    (halfSmashInduced K E hx₀).1 (Smash.mk (Sum.inl (TwistedProduct.mk g e)) x) =
      PointedInduced.mk g (Smash.mk (Sum.inl e) (g⁻¹ • x)) :=
  halfSmashInducedAux_mk K E hx₀ g e x

theorem halfSmashInduced_comp_inducedHalfSmash :
    (halfSmashInduced K E hx₀).comp (inducedHalfSmash K E hx₀) = .id G PointedInduced.base :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    induction z using Collapse.induction with
    | hmk z =>
      induction z using TwistedProduct.ind with
      | hp g z =>
        induction z using Smash.mk_induction with
        | h e x =>
          rcases e with e | ⟨⟩
          · refine (congrArg (halfSmashInduced K E hx₀).1 (inducedHalfSmash_mk K E hx₀ g e x)).trans
              ((halfSmashInduced_mk K E hx₀ g e (g • x)).trans ?_)
            rw [inv_smul_smul]
            rfl
          · have h1 : PointedInduced.mk g (Smash.mk (Sum.inr ()) x : HalfSmash E (resFix K hx₀)) =
                (PointedInduced.base : PointedInduced (H := K)
                  (Smash.base : HalfSmash E (resFix K hx₀))) :=
              (congrArg (PointedInduced.mk g) (Smash.mk_left x)).trans
                (PointedInduced.mk_basepoint g)
            refine (congrArg (fun z ↦ (halfSmashInduced K E hx₀).1
              ((inducedHalfSmash K E hx₀).1 z)) h1).trans (Eq.trans ?_ h1.symm)
            exact (congrArg (halfSmashInduced K E hx₀).1 (inducedHalfSmash K E hx₀).2).trans
              (halfSmashInduced K E hx₀).2
    | hpt =>
      exact (congrArg (halfSmashInduced K E hx₀).1 (inducedHalfSmash K E hx₀).2).trans
        (halfSmashInduced K E hx₀).2)

theorem inducedHalfSmash_comp_halfSmashInduced :
    (inducedHalfSmash K E hx₀).comp (halfSmashInduced K E hx₀) = .id G Smash.base :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    induction z using Smash.mk_induction with
    | h z x =>
      rcases z with z | ⟨⟩
      · induction z using TwistedProduct.ind with
        | hp g e =>
          refine (congrArg (inducedHalfSmash K E hx₀).1 (halfSmashInduced_mk K E hx₀ g e x)).trans
            ((inducedHalfSmash_mk K E hx₀ g e (g⁻¹ • x)).trans ?_)
          rw [smul_inv_smul]
          rfl
      · refine (congrArg (fun z ↦ (inducedHalfSmash K E hx₀).1 ((halfSmashInduced K E hx₀).1 z))
          (Smash.mk_left x)).trans (Eq.trans ?_ (Smash.mk_left x).symm)
        exact (congrArg (inducedHalfSmash K E hx₀).1 (halfSmashInduced K E hx₀).2).trans
          (inducedHalfSmash K E hx₀).2)

end Induced

/-! ### The Wirthmüller isomorphism and extended maps -/

section Factor

variable {G : Type*} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {H : Subgroup G}

local notation "𝒩" => Subgroup.normalizer (H : Set G)

variable {T T' Q Q₁ Y : Type*} [TopologicalSpace T] [MulAction G T] [ContinuousConstSMul G T]
  {t₀ : T} {ht₀ : ∀ g : G, g • t₀ = t₀} [TopologicalSpace T'] [MulAction (NormalizerQuotient H) T']
  {t₀' : T'} {ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀'}
  [TopologicalSpace Q] [MulAction (NormalizerQuotient H) Q]
  [ContinuousConstSMul (NormalizerQuotient H) Q] {q₀ : Q}
  {hq₀ : ∀ w : NormalizerQuotient H, w • q₀ = q₀} [TopologicalSpace Q₁]
  [MulAction (Subgroup.normalizer (H : Set G)) Q₁]
  [ContinuousConstSMul (Subgroup.normalizer (H : Set G)) Q₁] {q₁ : Q₁}
  {hq₁ : ∀ k : Subgroup.normalizer (H : Set G), k • q₁ = q₁}
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀}

/-- The composite of an `N`-map `β`, considered on inflated classes, the map `w` of T. tom Dieck,
*Transformation Groups*, (6.13), and a `G`-map `F : G₊ ∧_N Q₁ → Y` is the splitting map of the
`N`-map `q ↦ F [1, β q]`. -/
theorem StableClasses.map_wirthmuller_infl (p : PointedEquivariantMap 𝒩 T
      (Inflated (weylProj H) T') t₀ (Inflated.of (weylProj H) t₀'))
    (β : PointedEquivariantMap 𝒩 (Inflated (weylProj H) Q) Q₁ (Inflated.of (weylProj H) q₀) q₁)
    (F : PointedEquivariantMap G (PointedInduced (H := 𝒩) q₁) Y PointedInduced.base y₀)
    (z : StableClasses ht₀' hq₀) :
    (StableClasses.map (.id G t₀) F (wirthmuller 𝒩 (hx₀ := ht₀) (StableClasses.map p β
      (infl (weylProj H) z) : StableClasses (resFix 𝒩 ht₀) hq₁)) : StableClasses ht₀ hy₀) =
        splitting p ((PointedInduced.restrict F).comp β) z := by
  have h1 : (StableClasses.map p β (infl (weylProj H) z) : StableClasses (resFix 𝒩 ht₀) hq₁) =
      StableClasses.map ((PointedEquivariantMap.id G t₀).res 𝒩) β
        (StableClasses.map p (.id 𝒩 _) (infl (weylProj H) z) :
          StableClasses (resFix 𝒩 ht₀) (Inflated.fix (φ := weylProj H) hq₀)) := by
    rw [map_map]
    rfl
  rw [splitting_apply, h1, wirthmuller_map, map_map]
  refine congrArg (StableClasses.map _ · _) (Subtype.ext (EquivariantMap.ext fun x ↦ ?_))
  induction x using Collapse.induction with
  | hmk x =>
    induction x using TwistedProduct.ind with
    | hp g q =>
      refine (congrArg F.1 (inducedMap_mk _ g q)).trans (Eq.trans ?_
        (PointedInduced.extend_apply hy₀ ((PointedInduced.restrict F).comp β) g q).symm)
      refine (congrArg F.1 ?_).trans (F.1.map_smul g (PointedInduced.mk 1 (β.1 q)))
      exact ((PointedInduced.smul_mk g 1 (β.1 q)).trans
        (congrArg (PointedInduced.mk · (β.1 q)) (mul_one g))).symm
  | hpt => exact F.2

end Factor

/-! ### The three maps -/

section Weyl

variable {G : Type u} [Group G] (H : Subgroup G) (EW : Type u) [TopologicalSpace EW]
  [MulAction (NormalizerQuotient H) EW] {X : Type v} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀)

local notation "𝒩" => Subgroup.normalizer (H : Set G)

/-- The identity of `S⁰`, as a map of `N`-spaces. -/
def zeroSphereInfl : PointedEquivariantMap 𝒩 ZeroSphere.{u} (Inflated (weylProj H) ZeroSphere.{u})
    (Sum.inr ()) (Inflated.of (weylProj H) (Sum.inr ())) :=
  ⟨⟨ContinuousMap.id _, fun k t ↦ (ZeroSphere.smul_eq k t).trans
    (ZeroSphere.smul_eq (weylProj H k) t).symm⟩, rfl⟩

/-- The `N`-map `EW⁺ ∧ X^H → EW⁺ ∧ X` given by the inclusion `X^H ⊆ X`. -/
def halfSmashInclusion : PointedEquivariantMap 𝒩
    (Inflated (weylProj H) (HalfSmash EW (fixedBase_fix H hx₀)))
      (HalfSmash (Inflated (weylProj H) EW) (resFix 𝒩 hx₀)) (Inflated.of (weylProj H) Smash.base)
        Smash.base :=
  ⟨⟨(smashFun (hs₀ := AddBasepoint.smul_base) (hs₀' := AddBasepoint.smul_base)
      (fixedBase_fix H hx₀) (resFix 𝒩 hx₀) (ContinuousMap.id (AddBasepoint EW) :
        C(AddBasepoint EW, AddBasepoint (Inflated (weylProj H) EW)))
          (⟨Subtype.val, continuous_subtype_val⟩ : C(MulAction.fixedPoints H X, X)) rfl rfl :
        C(HalfSmash EW (fixedBase_fix H hx₀),
          HalfSmash (Inflated (weylProj H) EW) (resFix 𝒩 hx₀))), fun k z ↦ by
    obtain ⟨z, rfl⟩ : ∃ z', Inflated.of (weylProj H) z' = z := ⟨z, rfl⟩
    induction z using Smash.mk_induction with
    | h e x => rcases e with e | ⟨⟩ <;> rfl⟩, rfl⟩

theorem halfSmashInclusion_mk (w : EW) (x : MulAction.fixedPoints H X) :
    (halfSmashInclusion H EW hx₀).1 (Inflated.of (weylProj H) (Smash.mk (Sum.inl w) x)) =
      Smash.mk (Sum.inl (Inflated.of (weylProj H) w)) x.1 := rfl

variable [Finite G]

/-- **The first map** `ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴺ(EW⁺ ∧ X)`: `W`-spaces are considered as `N`-spaces,
and `X^H ⊆ X` is the inclusion. -/
def weylInclusion (n : ℤ) : GradedStableClasses (ZeroSphere.fix.{u} (NormalizerQuotient H))
    (HalfSmash.fix EW (fixedBase_fix H hx₀)) n →+ GradedStableClasses
      (resFix 𝒩 (ZeroSphere.fix.{u} G))
        (HalfSmash.fix (Inflated (weylProj H) EW) (resFix 𝒩 hx₀)) n :=
  (gradedMapHom (hx₀ := Inflated.fix (φ := weylProj H) (ZeroSphere.fix.{u} (NormalizerQuotient H)))
    (hx₀' := resFix 𝒩 (ZeroSphere.fix.{u} G)) (zeroSphereInfl H) (halfSmashInclusion H EW hx₀)
      n).comp (gradedInflHom (weylProj H) _ _ n)

variable [TopologicalSpace G] [DiscreteTopology G]
  [ContinuousSMul (NormalizerQuotient H) EW] [ContinuousConstSMul G X]

/-- The isomorphism of `ω_nᴳ(G₊ ∧_N (EW⁺ ∧ X))` and `ω_nᴳ((G ×_N EW)⁺ ∧ X)`. -/
def halfSmashEquiv (n : ℤ) : GradedStableClasses (ZeroSphere.fix.{u} G)
    (PointedInduced.smul_base (H := 𝒩)
      (x₀ := (Smash.base : HalfSmash (Inflated (weylProj H) EW) (resFix 𝒩 hx₀)))) n ≃+
        GradedStableClasses (ZeroSphere.fix.{u} G)
          (HalfSmash.fix (TwistedProduct 𝒩 (Inflated (weylProj H) EW)) hx₀) n where
  toFun := gradedMapHom (.id G _) (inducedHalfSmash 𝒩 (Inflated (weylProj H) EW) hx₀) n
  invFun := gradedMapHom (.id G _) (halfSmashInduced 𝒩 (Inflated (weylProj H) EW) hx₀) n
  left_inv z := by
    refine (DFunLike.congr_fun (gradedMapHom_comp (.id G _) _ (.id G _) _ n) z).trans ?_
    rw [halfSmashInduced_comp_inducedHalfSmash]
    exact DFunLike.congr_fun (gradedMapHom_id n) z
  right_inv z := by
    refine (DFunLike.congr_fun (gradedMapHom_comp (.id G _) _ (.id G _) _ n) z).trans ?_
    rw [inducedHalfSmash_comp_halfSmashInduced]
    exact DFunLike.congr_fun (gradedMapHom_id n) z
  map_add' := map_add _

/-- **The second map** `ω_nᴺ(EW⁺ ∧ X) ≅ ω_nᴳ((G ×_N EW)⁺ ∧ X)`, the isomorphism of T. tom Dieck,
*Transformation Groups*, (6.14). -/
def weylTransfer (n : ℤ) : GradedStableClasses (resFix 𝒩 (ZeroSphere.fix.{u} G))
    (HalfSmash.fix (Inflated (weylProj H) EW) (resFix 𝒩 hx₀)) n ≃+
      GradedStableClasses (ZeroSphere.fix.{u} G)
        (HalfSmash.fix (TwistedProduct 𝒩 (Inflated (weylProj H) EW)) hx₀) n :=
  have := HalfSmash.continuousConstSMul (resFix 𝒩 hx₀) (Inflated (weylProj H) EW)
  (gradedWirthmullerEquiv 𝒩 (ZeroSphere.fix.{u} G)
    (HalfSmash.fix (Inflated (weylProj H) EW) (resFix 𝒩 hx₀)) n).trans (halfSmashEquiv H EW hx₀ n)

/-- **The third map** `ω_nᴳ((G ×_N EW)⁺ ∧ X) → ω_nᴳ(X)`, given by the projection. -/
def weylProjection (n : ℤ) : GradedStableClasses (ZeroSphere.fix.{u} G)
    (HalfSmash.fix (TwistedProduct 𝒩 (Inflated (weylProj H) EW)) hx₀) n →+
      GradedStableClasses (ZeroSphere.fix.{u} G) hx₀ n :=
  gradedMapHom (.id G _) (HalfSmash.proj hx₀ _) n

omit [Finite G] in
/-- The map `EW⁺ ∧ X^H → X` through the space `G₊ ∧_N (EW⁺ ∧ X)`. -/
theorem proj_inducedHalfSmash (z : HalfSmash EW (fixedBase_fix H hx₀)) :
    (HalfSmash.proj hx₀ _).1 ((inducedHalfSmash 𝒩 (Inflated (weylProj H) EW) hx₀).1
      (PointedInduced.mk 1 ((halfSmashInclusion H EW hx₀).1 (Inflated.of (weylProj H) z)))) =
        (freeWeylMap H EW hx₀).1 (Inflated.of (weylProj H) z) := by
  refine (congrArg (HalfSmash.proj hx₀ _).1 ((inducedHalfSmash_mk' _ _ hx₀ 1 _).trans
    (one_smul G _))).trans ?_
  induction z using Smash.mk_induction with
  | h e x => rcases e with e | ⟨⟩ <;> rfl

/-- **The splitting map is the composite of the three maps** of T. tom Dieck, *Transformation
Groups*, p. 153:
`ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴺ(EW⁺ ∧ X) → ω_nᴳ((G ×_N EW)⁺ ∧ X) → ω_nᴳ(X)`. -/
theorem weylSplitting_eq_comp (n : ℤ)
    (z : GradedStableClasses (ZeroSphere.fix.{u} (NormalizerQuotient H))
      (HalfSmash.fix EW (fixedBase_fix H hx₀)) n) :
    weylSplitting H EW hx₀ n z =
      weylProjection H EW hx₀ n (weylTransfer H EW hx₀ n (weylInclusion H EW hx₀ n z)) := by
  have := continuousSMul_of_discreteTopology G X
  have := continuousConstSMul_weyl H X
  have := HalfSmash.continuousConstSMul (fixedBase_fix H hx₀) EW
  have := HalfSmash.continuousConstSMul (resFix 𝒩 hx₀) (Inflated (weylProj H) EW)
  let F : PointedEquivariantMap G (PointedInduced (H := 𝒩) (Smash.base :
      HalfSmash (Inflated (weylProj H) EW) (resFix 𝒩 hx₀))) X PointedInduced.base x₀ :=
    (HalfSmash.proj hx₀ _).comp (inducedHalfSmash 𝒩 (Inflated (weylProj H) EW) hx₀)
  have hF : (PointedInduced.restrict F).comp (halfSmashInclusion H EW hx₀) =
      freeWeylMap H EW hx₀ :=
    Subtype.ext (EquivariantMap.ext fun z ↦ proj_inducedHalfSmash H EW hx₀ z)
  symm
  match n with
  | .ofNat 0 =>
    refine (StableClasses.map_map _ _ _ _ _).trans ?_
    refine (congrArg (StableClasses.map (.id G _) F)
      (StableClasses.wirthmullerEquiv_apply _)).trans ?_
    refine (StableClasses.map_wirthmuller_infl (zeroSphereInfl H) (halfSmashInclusion H EW hx₀) F
      z).trans ?_
    exact congrArg (fun c ↦ StableClasses.splitting _ c z) hF
  | .ofNat (n + 1) =>
    have h1 : (repSmashMap (ZeroSphere.fix.{u} G) (ZeroSphere.fix.{u} G) (TrivialRep G (n + 1))
        (.id G _)).comp (repSmashMap (ZeroSphere.fix.{u} G) (ZeroSphere.fix.{u} G)
          (TrivialRep G (n + 1)) (.id G _)) = .id G Smash.base := by
      rw [repSmashMap_id]
      rfl
    have h2 : (trivialToInfl (weylProj H) (ZeroSphere.fix.{u} (NormalizerQuotient H)) (n + 1)).comp
        ((repSmashMap (resFix 𝒩 (ZeroSphere.fix.{u} G)) (Inflated.fix (φ := weylProj H)
          (ZeroSphere.fix.{u} (NormalizerQuotient H))) (TrivialRep 𝒩 (n + 1))
            (zeroSphereInfl H)).comp (trivialToRes 𝒩 (ZeroSphere.fix.{u} G) (n + 1))) =
        ((SourceModel.zeroSphere.{u} H).sphere (n + 1) (ZeroSphere.fix _)
          (ZeroSphere.fix G)).proj :=
      Subtype.ext (EquivariantMap.ext fun z ↦ by
        induction z using Smash.mk_induction with | h s x => rfl)
    refine (StableClasses.map_map _ _ _ _ _).trans ?_
    refine (congrArg₂ (fun α w ↦ StableClasses.map (hx₀' := trivialBase (n + 1)
      (ZeroSphere.fix.{u} G)) (hy₀' := hx₀) α F w) h1
        (StableClasses.wirthmullerEquiv_apply _)).trans ?_
    have h3 : (StableClasses.map (trivialToRes 𝒩 (ZeroSphere.fix.{u} G) (n + 1)) (.id 𝒩 _)
        (StableClasses.map (repSmashMap (resFix 𝒩 (ZeroSphere.fix.{u} G))
          (Inflated.fix (φ := weylProj H) (ZeroSphere.fix.{u} (NormalizerQuotient H)))
            (TrivialRep 𝒩 (n + 1)) (zeroSphereInfl H)) (halfSmashInclusion H EW hx₀)
          (StableClasses.map (trivialToInfl (weylProj H)
            (ZeroSphere.fix.{u} (NormalizerQuotient H)) (n + 1)) (.id 𝒩 _)
              (StableClasses.infl (weylProj H) z) : StableClasses
                (suspBase (TrivialRep 𝒩 (n + 1)) (Inflated.fix (φ := weylProj H)
                  (ZeroSphere.fix.{u} (NormalizerQuotient H))))
                    (Inflated.fix (φ := weylProj H) (HalfSmash.fix EW (fixedBase_fix H hx₀)))) :
          StableClasses (suspBase (TrivialRep 𝒩 (n + 1)) (resFix 𝒩 (ZeroSphere.fix.{u} G)))
            (HalfSmash.fix (Inflated (weylProj H) EW) (resFix 𝒩 hx₀))) :
        StableClasses (resFix 𝒩 (trivialBase (n + 1) (ZeroSphere.fix.{u} G)))
          (HalfSmash.fix (Inflated (weylProj H) EW) (resFix 𝒩 hx₀))) =
        StableClasses.map ((SourceModel.zeroSphere.{u} H).sphere (n + 1) (ZeroSphere.fix _)
          (ZeroSphere.fix G)).proj (halfSmashInclusion H EW hx₀)
            (StableClasses.infl (weylProj H) z) := by
      rw [StableClasses.map_map, StableClasses.map_map, ← h2]
      rfl
    refine (congrArg (fun w ↦ StableClasses.map (hx₀' := trivialBase (n + 1)
      (ZeroSphere.fix.{u} G)) (hy₀' := hx₀) (.id G _) F
        (StableClasses.wirthmuller 𝒩 (hx₀ := trivialBase (n + 1) (ZeroSphere.fix.{u} G)) w))
          h3).trans ?_
    refine (StableClasses.map_wirthmuller_infl _ (halfSmashInclusion H EW hx₀) F z).trans ?_
    exact congrArg (fun c ↦ StableClasses.splitting _ c z) hF
  | .negSucc n =>
    have := continuousSMul_repSuspension (TrivialRep G (n + 1)) hx₀
    have := continuousSMul_repSuspension (TrivialRep (NormalizerQuotient H) (n + 1))
      (HalfSmash.fix EW (fixedBase_fix H hx₀))
    have := continuousConstSMul_repSuspension
      (HalfSmash.fix (Inflated (weylProj H) EW) (resFix 𝒩 hx₀)) (TrivialRep G (n + 1))
    let F' := ((repSmashMap (HalfSmash.fix _ hx₀) hx₀ (TrivialRep G (n + 1)) (HalfSmash.proj hx₀
      (TwistedProduct 𝒩 (Inflated (weylProj H) EW)))).comp (repSmashMap PointedInduced.smul_base
        (HalfSmash.fix _ hx₀) (TrivialRep G (n + 1)) (inducedHalfSmash 𝒩 (Inflated (weylProj H) EW)
          hx₀))).comp (inducedSmash (HalfSmash.fix (Inflated (weylProj H) EW) (resFix 𝒩 hx₀))
            (TrivialRep G (n + 1)))
    let β := (trivialSphereRes 𝒩 (HalfSmash.fix (Inflated (weylProj H) EW) (resFix 𝒩 hx₀))
      (n + 1)).comp ((repSmashMap (Inflated.fix (φ := weylProj H)
        (HalfSmash.fix EW (fixedBase_fix H hx₀))) (HalfSmash.fix (Inflated (weylProj H) EW)
          (resFix 𝒩 hx₀)) (TrivialRep 𝒩 (n + 1)) (halfSmashInclusion H EW hx₀)).comp
            (trivialOfInfl (weylProj H) (HalfSmash.fix EW (fixedBase_fix H hx₀)) (n + 1)))
    have hF' : (PointedInduced.restrict F').comp β =
        sphereInflated (HalfSmash.fix EW (fixedBase_fix H hx₀)) hx₀ (n + 1)
          (freeWeylMap H EW hx₀) :=
      Subtype.ext (EquivariantMap.ext fun z ↦ by
        obtain ⟨z, rfl⟩ : ∃ z', Inflated.of (weylProj H) z' = z := ⟨z, rfl⟩
        induction z using Smash.mk_induction with
        | h s q =>
          refine (congrArg (repSmashMap (HalfSmash.fix _ hx₀) hx₀ (TrivialRep G (n + 1))
            (HalfSmash.proj hx₀ _)).1 (congrArg (repSmashMap PointedInduced.smul_base
              (HalfSmash.fix _ hx₀) (TrivialRep G (n + 1)) (inducedHalfSmash 𝒩
                (Inflated (weylProj H) EW) hx₀)).1 ((inducedSmash_mk (HalfSmash.fix
                  (Inflated (weylProj H) EW) (resFix 𝒩 hx₀)) (TrivialRep G (n + 1)) 1
                    (β.1 (Inflated.of (weylProj H) (Smash.mk s q)))).trans
                      (one_smul G _)))).trans ?_
          exact congrArg (fun x ↦ (Smash.mk (show OnePoint (TrivialRep G (n + 1)) from s) x :
            RepSuspension G (TrivialRep G (n + 1)) hx₀)) (proj_inducedHalfSmash H EW hx₀ q))
    have h3 : (StableClasses.map (.id 𝒩 _) (trivialSphereRes 𝒩
        (HalfSmash.fix (Inflated (weylProj H) EW) (resFix 𝒩 hx₀)) (n + 1))
        (StableClasses.map (zeroSphereInfl H) (repSmashMap (Inflated.fix (φ := weylProj H)
          (HalfSmash.fix EW (fixedBase_fix H hx₀))) (HalfSmash.fix (Inflated (weylProj H) EW)
            (resFix 𝒩 hx₀)) (TrivialRep 𝒩 (n + 1)) (halfSmashInclusion H EW hx₀))
          (StableClasses.map (.id 𝒩 _) (trivialOfInfl (weylProj H)
            (HalfSmash.fix EW (fixedBase_fix H hx₀)) (n + 1)) (StableClasses.infl (weylProj H) z) :
              StableClasses (Inflated.fix (φ := weylProj H)
                (ZeroSphere.fix.{u} (NormalizerQuotient H))) (suspBase (TrivialRep 𝒩 (n + 1))
                  (Inflated.fix (φ := weylProj H) (HalfSmash.fix EW (fixedBase_fix H hx₀))))) :
          StableClasses (resFix 𝒩 (ZeroSphere.fix.{u} G)) (suspBase (TrivialRep 𝒩 (n + 1))
            (HalfSmash.fix (Inflated (weylProj H) EW) (resFix 𝒩 hx₀)))) :
        StableClasses (resFix 𝒩 (ZeroSphere.fix.{u} G)) (suspBase (TrivialRep G (n + 1))
          (HalfSmash.fix (Inflated (weylProj H) EW) (resFix 𝒩 hx₀)))) =
        StableClasses.map (zeroSphereInfl H) β (StableClasses.infl (weylProj H) z) := by
      rw [StableClasses.map_map, StableClasses.map_map]
      rfl
    refine (StableClasses.map_map _ _ _ _ _).trans ?_
    refine (StableClasses.map_map _ _ _ _ _).trans ?_
    refine (congrArg (StableClasses.map (hy₀' := trivialBase (n + 1) hx₀) (.id G _) F')
      ((StableClasses.wirthmullerEquiv_apply _).trans (congrArg (StableClasses.wirthmuller 𝒩
        (hx₀ := ZeroSphere.fix.{u} G)) h3))).trans ?_
    refine (StableClasses.map_wirthmuller_infl (zeroSphereInfl H) β F' z).trans ?_
    exact congrArg (fun c ↦ StableClasses.splitting _ c z) hF'

end Weyl

end TopComb

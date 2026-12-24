module

public import TopComb.EquivariantHomotopy.StableSplittingLie.SplittingMap
public import TopComb.EquivariantHomotopy.StableStemSplitting.StemSplitting
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.TransferIndependence
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.TransitiveTransfer

/-!
# The splitting maps on the classes of orbits

Let `G` be a compact Lie group, `H` a closed subgroup with finite quotient `W = NH/H`, and let `Y`
be a pointed `G`-space with a point `y` which is fixed by `H`. The `N`-map `c : W⁺ → Y`, `nH ↦ ny`,
gives a homomorphism `ω₀ᵂ(S⁰; W⁺) → ω₀ᴳ(S⁰; Y)` (`TopComb.StableClassesOver.splittingLie`).

* `TopComb.StableClassesOver.orbitPointClass`: the transfer `ω₀ᴴ(S⁰; Y) → ω₀ᴳ(S⁰; Y)` of the orbit
  `G/H`, applied to the class of the `H`-map `S⁰ → Y` with the value `y`. It is the image of the
  transfer element of `ω₀ᴳ(S⁰; (G/H)⁺)` under the map `gH ↦ g y`.
* `TopComb.StableClassesOver.unitOrbitClass`: the image of the class of the identity under
  `ω₀(S⁰; S⁰) → ω₀ᵂ(S⁰; W⁺)`.
* `TopComb.StableClassesOver.splittingLie_unitOrbitClass`: the homomorphism above maps the second
  element to the first one.

This is the step from the element `1_H` to the orbit `G/H` in the proof of (8.5) of T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, II.8, pp. 157–158. It follows from the composition of
the transfers of `G/N` and `N/H` (`TopComb.StableClassesOver.mapHom_extend_wirthmullerCompactLie`),
because `H` is open in `N`.
-/

@[expose] public section

noncomputable section

open Set Topology

open scoped ContDiff Manifold

universe u v

namespace TopComb

attribute [local instance] continuousSMul_inflated_weylProj

/-! ### Maps out of `S⁰` -/

/-- The pointed `K`-map `S⁰ → Y` with the value `y`, for a point `y` which is fixed by `K`. -/
def ZeroSphere.toPoint {K : Type*} [Group K] {Y : Type*} [TopologicalSpace Y] [MulAction K Y]
    {y₀ : Y} (hy₀ : ∀ k : K, k • y₀ = y₀) (y : Y) (hy : ∀ k : K, k • y = y) :
    PointedEquivariantMap K ZeroSphere.{u} Y (Sum.inr ()) y₀ :=
  ⟨⟨⟨Sum.elim (fun _ ↦ y) fun _ ↦ y₀, continuous_const.sumElim continuous_const⟩, fun k t ↦ by
    rcases t with t | t
    · exact (hy k).symm
    · exact (hy₀ k).symm⟩, rfl⟩

/-! ### Maps out of `W⁺` -/

section WeylMaps

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
  [DiscreteTopology (NormalizerQuotient H)]

set_option hygiene false in
local notation "𝒩" => Subgroup.normalizer (H : Set G)

variable (H) in
/-- If `W = NH/H` is discrete, then `H` is open in `NH`. -/
theorem isOpen_subgroupOf_normalizer : IsOpen (H.subgroupOf 𝒩 : Set 𝒩) := by
  have h1 : (H.subgroupOf 𝒩 : Set 𝒩) = weylProj H ⁻¹' {1} := Set.ext fun n ↦
    (weylProj_eq_one_iff (n := n)).symm
  rw [h1]
  exact (isOpen_discrete _).preimage (isOpenQuotientMap_weylProj H).continuous

omit [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology (NormalizerQuotient H)] in
/-- The point `[1, 1]` of `G₊ ∧_H S⁰` is fixed by `H`. -/
theorem weylToInduced_aux (h : 𝒩) (hh : h ∈ H.subgroupOf 𝒩) :
    h • (PointedInduced.mk 1 (Sum.inl PUnit.unit) :
      PointedInduced (H := H) (Sum.inr () : ZeroSphere.{u})) =
        PointedInduced.mk 1 (Sum.inl PUnit.unit) := by
  refine (PointedInduced.smul_mk (h : G) 1 _).trans ?_
  exact (isOrbitPoint_quotient H).mk_eq_mk_of_smul_eq
    (by rw [mul_one, one_smul]; exact (isOrbitPoint_quotient H).smul_eq _ hh)

variable (H) in
/-- The pointed `N`-map `W⁺ → G₊ ∧_H S⁰`, `nH ↦ [n, 1]`. -/
def weylToInduced : PointedEquivariantMap 𝒩 (Inflated (weylProj H)
    (AddBasepoint (NormalizerQuotient H))) (PointedInduced (H := H) (Sum.inr () : ZeroSphere.{u}))
      (Inflated.of _ (Sum.inr ())) PointedInduced.base :=
  ((isOrbitPoint_weyl H).lift (resFix 𝒩 PointedInduced.smul_base)
    (PointedInduced.mk 1 (Sum.inl PUnit.unit)) weylToInduced_aux).comp
      (AddBasepoint.ofInfl (weylProj H) (NormalizerQuotient H))

omit [IsTopologicalGroup G] in
/-- The value of `W⁺ → G₊ ∧_H S⁰` at the coset of `n ∈ NH` is `[n, 1]`. -/
theorem weylToInduced_proj (n : 𝒩) : (weylToInduced.{u} H).1 (Inflated.of _ (Sum.inl
    (weylProj H n))) = PointedInduced.mk (n : G) (Sum.inl PUnit.unit) := by
  have h1 : (Inflated.of (weylProj H) (weylProj H n) : Inflated (weylProj H)
      (NormalizerQuotient H)) = n • Inflated.of (weylProj H) (1 : NormalizerQuotient H) :=
    (mul_one (weylProj H n)).symm
  refine (congrArg (fun t ↦ ((isOrbitPoint_weyl H).lift (resFix 𝒩 PointedInduced.smul_base)
    (PointedInduced.mk 1 (Sum.inl PUnit.unit : ZeroSphere.{u})) weylToInduced_aux).1
      (Sum.inl t)) h1).trans ?_
  refine ((isOrbitPoint_weyl H).lift_smul _ _ weylToInduced_aux n).trans ?_
  exact (PointedInduced.smul_mk (n : G) 1 _).trans (by rw [mul_one])

variable (H) in
/-- The pointed `H`-map `W⁺ → S⁰` which sends `1` to `1` and the other elements to the base
point. -/
def weylToZeroSphere : PointedEquivariantMap H (Inflated (Subgroup.inclusion
    (Subgroup.le_normalizer (H := H))) (Inflated (weylProj H) (AddBasepoint
      (NormalizerQuotient H)))) ZeroSphere.{u} (Inflated.of _ (Inflated.of _ (Sum.inr ())))
        (Sum.inr ()) :=
  ⟨⟨⟨fun t ↦ (orbitPointProjection.{u}
    (isOrbitPoint_one (G := NormalizerQuotient H)).smul_eq).1.toContinuousMap t,
      ContinuousMap.continuous _⟩, fun h (t : AddBasepoint (NormalizerQuotient H)) ↦ by
        have h1 : weylProj H (Subgroup.inclusion Subgroup.le_normalizer h) = 1 :=
          weylProj_eq_one_iff.2 h.2
        have h2 : weylProj H (Subgroup.inclusion Subgroup.le_normalizer h) • t = t := by
          rw [h1, one_smul]
        refine (congrArg (orbitPointProjection.{u}
          (isOrbitPoint_one (G := NormalizerQuotient H)).smul_eq).1 h2).trans ?_
        exact (ZeroSphere.smul_eq h _).symm⟩, rfl⟩

omit [IsTopologicalGroup G] in
/-- The values of the map `W⁺ → S⁰` are those of the projection onto the point `1` of `W`. -/
theorem weylToZeroSphere_apply (t : AddBasepoint (NormalizerQuotient H)) :
    (weylToZeroSphere.{u} H).1 (Inflated.of _ (Inflated.of _ t)) =
      (orbitPointProjection.{u} (isOrbitPoint_one (G := NormalizerQuotient H)).smul_eq).1 t := rfl

omit [IsTopologicalGroup G] in
/-- The relation of the maps `W⁺ → G₊ ∧_H S⁰` and `W⁺ → S⁰`. -/
theorem weylToInduced_eq_or (t : AddBasepoint (NormalizerQuotient H)) :
    (weylToInduced.{u} H).1 (Inflated.of _ t) =
        PointedInduced.mk 1 ((weylToZeroSphere.{u} H).1 (Inflated.of _ (Inflated.of _ t))) ∨
      ((weylToZeroSphere.{u} H).1 (Inflated.of _ (Inflated.of _ t)) = Sum.inr () ∧
        ∃ k : 𝒩, (k : G) ∉ H ∧ ∃ y, (weylToInduced.{u} H).1 (Inflated.of _ t) =
          PointedInduced.mk (k : G) y) := by
  rw [weylToZeroSphere_apply]
  rcases t with w | ⟨⟩
  · obtain ⟨n, rfl⟩ := weylProj_surjective H w
    by_cases hn : (n : G) ∈ H
    · have h1 : weylProj H n = 1 := weylProj_eq_one_iff.2 hn
      refine Or.inl ?_
      have h2 := weylToInduced_proj.{u} (H := H) 1
      rw [map_one] at h2
      rw [h1, orbitPointProjection_self]
      exact h2
    · exact Or.inr ⟨orbitPointProjection_of_ne _ fun h1 ↦ hn (weylProj_eq_one_iff.1 h1),
        n, hn, _, weylToInduced_proj n⟩
  · exact Or.inl ((weylToInduced.{u} H).2.trans (PointedInduced.mk_basepoint 1).symm)

end WeylMaps

namespace StableClassesOver

/-- The map induced by `α : X' → X` and `β : Y → Y'` sends the stable class of `f : X → Y` to the
stable class of `β f α`. -/
theorem mapHom_classOver {K : Type*} [Group K] {𝒜 : AdmissibleReps K} {X X' Y Y' : Type*}
    [TopologicalSpace X] [MulAction K X] {x₀ : X} [TopologicalSpace X'] [MulAction K X'] {x₀' : X'}
    [TopologicalSpace Y] [MulAction K Y] {y₀ : Y} [TopologicalSpace Y'] [MulAction K Y'] {y₀' : Y'}
    {hx₀ : ∀ k : K, k • x₀ = x₀} {hx₀' : ∀ k : K, k • x₀' = x₀'} {hy₀ : ∀ k : K, k • y₀ = y₀}
    {hy₀' : ∀ k : K, k • y₀' = y₀'} (α : PointedEquivariantMap K X' X x₀' x₀)
    (β : PointedEquivariantMap K Y Y' y₀ y₀') (f : PointedEquivariantMap K X Y x₀ y₀) :
    (mapHom α β (ofMap 𝒜 hx₀ hy₀ f) : StableClassesOver 𝒜 hx₀' hy₀') =
      ofMap 𝒜 hx₀' hy₀' (β.comp (f.comp α)) := by
  rw [mapHom_eq_comp, ofMap_comp (hy₀ := hy₀), ofMap_comp (hy₀ := hx₀)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {H : Subgroup G}

/-! ### The class of a point -/

section Point

variable [CompactSpace H] {hH : IsClosed (H : Set G)} {L : Type*} [NormedAddCommGroup L]
  [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction H L] [SMulCommClass H ℝ L]
  {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H} (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
  (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l)
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
  (hy₀ : ∀ g : G, g • y₀ = y₀) (y : Y) (hy : ∀ h : H, h • y = y)

/-- **The class of a point** `y ∈ Y^H` in `ω₀ᴳ(S⁰; Y)`: the transfer of the orbit `G/H`, applied to
the class of the `H`-map `S⁰ → Y` with the value `y`. In the notation of T. tom Dieck,
*Transformation Groups*, Exercise 7 of (8.13), p. 160, this is the element `x(f) = f_* tr_H(1)` of
the map `f : G/H → Y`, `gH ↦ g y`. -/
def orbitPointClass : StableClassesOver (AdmissibleReps.continuous G) (ZeroSphere.fix.{u} G) hy₀ :=
  orbitTransferLie hL hθ (ofMap (AdmissibleReps.continuous H) (resFix H (ZeroSphere.fix.{u} G))
    (resFix H hy₀) (ZeroSphere.toPoint (resFix H hy₀) y hy))

/-- **Naturality**: a pointed `G`-map `γ : Y → Y'` maps the class of `y` to the class of `γ(y)`. -/
theorem mapHom_orbitPointClass {Y' : Type*} [TopologicalSpace Y'] [MulAction G Y']
    [ContinuousSMul G Y'] {y₀' : Y'} (hy₀' : ∀ g : G, g • y₀' = y₀')
    (γ : PointedEquivariantMap G Y Y' y₀ y₀') (hy' : ∀ h : H, h • γ.1 y = γ.1 y) :
    mapHom (.id G _) γ (orbitPointClass.{u} hL hθ hy₀ y hy) =
      orbitPointClass.{u} hL hθ hy₀' (γ.1 y) hy' := by
  refine (orbitTransferLie_mapHom hL hθ (.id G _) γ _).symm.trans
    (congrArg (orbitTransferLie hL hθ) ?_)
  refine (mapHom_classOver _ _ _).trans (congrArg (ofMap _ _ _) ?_)
  refine Subtype.ext (EquivariantMap.ext fun t ↦ ?_)
  rcases t with t | t
  · rfl
  · exact γ.2

end Point

/-! ### The class of the orbit `W` of a finite group `W` -/

section Unit

variable (W : Type*) [Group W] [TopologicalSpace W] [DiscreteTopology W] [Finite W]

/-- The image of the class of the identity under `ω₀(S⁰; S⁰) → ω₀ᵂ(S⁰; W⁺)`, for a finite group `W`
(T. tom Dieck, *Transformation Groups*, p. 157). -/
def unitOrbitClass : StableClassesOver (AdmissibleReps.continuous W) (ZeroSphere.fix.{u} W)
    (AddBasepoint.smul_base (G := W) (Z := W)) :=
  discreteEquiv.symm (StableClasses.orbitUnit isOrbitPoint_one)

variable {W}

/-- **The restriction of the class of the orbit** `W` along a homomorphism `φ : K → W` with
`φ(k) = 1` for all `k`, followed by the map `W⁺ → S⁰` which sends `1` to `1` and the other elements
to the base point, is the class of the identity. -/
theorem changeHom_unitOrbitClass {K : Type*} [Group K] [TopologicalSpace K] {φ : K →* W}
    (hφ : ∀ k, φ k = 1) (h : AdmissibleReps.continuous W ≤ (AdmissibleReps.continuous K).comap φ)
    (α : PointedEquivariantMap K ZeroSphere.{u} (Inflated φ ZeroSphere.{u}) (Sum.inr ())
      (Inflated.of φ (Sum.inr ())))
    (hα : ∀ t, α.1 t = Inflated.of φ t)
    (β : PointedEquivariantMap K (Inflated φ (AddBasepoint W)) ZeroSphere.{u}
      (Inflated.of φ (Sum.inr ())) (Sum.inr ()))
    (hβ : ∀ t : AddBasepoint W, β.1 (Inflated.of φ t) =
      (orbitPointProjection.{u} (isOrbitPoint_one (G := W)).smul_eq).1 t) :
    (changeHom φ h α β (unitOrbitClass.{u} W) : StableClassesOver (AdmissibleReps.continuous K)
      (ZeroSphere.fix.{u} K) (ZeroSphere.fix.{u} K)) = one _ _ := by
  have h0 : φ = (⊥ : Subgroup W).subtype.comp 1 := MonoidHom.ext hφ
  subst h0
  have h1 : AdmissibleReps.continuous W ≤
      (AdmissibleReps.continuous (⊥ : Subgroup W)).comap (⊥ : Subgroup W).subtype :=
    AdmissibleReps.continuous_le_comap _ continuous_subtype_val
  have h2 : AdmissibleReps.continuous (⊥ : Subgroup W) ≤
      (AdmissibleReps.continuous K).comap (1 : K →* (⊥ : Subgroup W)) :=
    AdmissibleReps.continuous_le_comap _ continuous_const
  let r := orbitPointProjection.{u} (isOrbitPoint_one (G := W)).smul_eq
  let w : StableClassesOver (AdmissibleReps.continuous (⊥ : Subgroup W))
      (resFix ⊥ (ZeroSphere.fix.{u} W)) (resFix ⊥ (ZeroSphere.fix.{u} W)) :=
    mapHom (.id _ _) r (resHom (⊥ : Subgroup W).subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) h1
      (unitOrbitClass.{u} W) : StableClassesOver (AdmissibleReps.continuous (⊥ : Subgroup W))
        (resFix ⊥ (ZeroSphere.fix.{u} W)) (resFix ⊥ AddBasepoint.smul_base))
  have h3 : w = one _ _ := by
    refine discreteEquiv.injective ((discreteEquiv_mapHom _ _ _).trans ?_)
    refine Eq.trans (congrArg _ (toStableClasses_resHom ⊥ h1 (unitOrbitClass.{u} W))) ?_
    refine Eq.trans ?_ (toStableClasses_ofMap (.id _ _)).symm
    refine Eq.trans ?_ (StableClasses.orbitProjectionHom_orbitUnit isOrbitPoint_one)
    refine Eq.trans ?_ (StableClasses.orbitProjectionHom_apply _ _).symm
    exact congrArg (fun z ↦ StableClasses.map (.id _ _) r (StableClasses.res ⊥ z))
      (discreteEquiv.apply_symm_apply (StableClasses.orbitUnit.{u} (isOrbitPoint_one (G := W))))
  have h4 : (changeHom (1 : K →* (⊥ : Subgroup W)) h2 (ZeroSphere.toInfl.{u} _)
      (ZeroSphere.ofInfl.{u} _) w : StableClassesOver (AdmissibleReps.continuous K)
        (ZeroSphere.fix.{u} K) (ZeroSphere.fix.{u} K)) = one _ _ := by
    rw [h3]
    refine (changeHom_apply _ _ _ _).trans ?_
    refine (congrArg (mapHom _ _) (inflHom_ofMap (1 : K →* (⊥ : Subgroup W)) h2 (.id _ _))).trans ?_
    refine (mapHom_classOver _ _ _).trans (congrArg (ofMap _ _ _) ?_)
    exact Subtype.ext (EquivariantMap.ext fun _ ↦ rfl)
  refine Eq.trans ?_ h4
  refine Eq.trans ?_ (congrArg _ (mapHom_changeHom _ _ _ _ _ _).symm)
  refine (changeHom_changeHom _ _ _ _ _ _ _ _ _ (fun t ↦ ?_) (fun t ↦ ?_) _).symm
  · exact hα t
  · exact hβ t

end Unit

/-! ### The splitting map on the class of the orbit `W` -/

section Splitting

set_option hygiene false in
local notation "𝒩" => Subgroup.normalizer (H : Set G)

variable [CompactSpace H] [CompactSpace 𝒩] {hN : IsClosed (𝒩 : Set G)} {hH : IsClosed (H : Set G)}
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [DistribMulAction 𝒩 L] [SMulCommClass 𝒩 ℝ L] {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I 𝒩}
  (hL : ∀ (n : 𝒩) (l : L), ‖n • l‖ = ‖l‖)
  (hθ : letI := cosetIsotropyAction I hN; ∀ (n : 𝒩) l, θ (n • l) = n • θ l)
  {L' : Type*} [NormedAddCommGroup L'] [NormedSpace ℝ L'] [FiniteDimensional ℝ L']
  [DistribMulAction H L'] [SMulCommClass H ℝ L'] {θ' : L' ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H}
  (hL' : ∀ (h : H) (l : L'), ‖h • l‖ = ‖l‖)
  (hθ' : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ' (h • l) = h • θ' l)
  [DiscreteTopology (NormalizerQuotient H)] [Finite (NormalizerQuotient H)]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀} {y : Y} (hy : ∀ h : H, h • y = y)

/-- The image of the class of the orbit `W` in `ω₀ᴺ(S⁰; W⁺)`. -/
def inflatedUnitOrbitClass
    (p : PointedEquivariantMap 𝒩 ZeroSphere.{u} (Inflated (weylProj H) ZeroSphere.{u}) (Sum.inr ())
      (Inflated.of (weylProj H) (Sum.inr ()))) :
    StableClassesOver (AdmissibleReps.continuous 𝒩) (resFix 𝒩 (ZeroSphere.fix.{u} G))
      (Inflated.fix (φ := weylProj H) (AddBasepoint.smul_base (Z := NormalizerQuotient H))) :=
  changeHom (weylProj H) (AdmissibleReps.continuous_le_comap_weylProj H) p (.id _ _)
    (unitOrbitClass.{u} (NormalizerQuotient H))

omit [T2Space G] [CompactSpace G] [CompactSpace H] [CompactSpace 𝒩] in
/-- The restriction of the image of the class of the orbit `W` in `ω₀ᴺ(S⁰; W⁺)` to `H`, followed by
the map `W⁺ → S⁰`, is the class of the identity. -/
theorem changeHom_inflatedUnitOrbitClass
    (p : PointedEquivariantMap 𝒩 ZeroSphere.{u} (Inflated (weylProj H) ZeroSphere.{u}) (Sum.inr ())
      (Inflated.of (weylProj H) (Sum.inr ())))
    (hp : ∀ t, p.1 t = Inflated.of (weylProj H) t) :
    (changeHom (Subgroup.inclusion Subgroup.le_normalizer)
      (continuous_le_comap_inclusion Subgroup.le_normalizer) (toInflated _ (Sum.inr ())
        fun _ _ ↦ rfl) (weylToZeroSphere H) (inflatedUnitOrbitClass.{u} p) :
          StableClassesOver (AdmissibleReps.continuous H)
            (resFix H (ZeroSphere.fix.{u} G)) (ZeroSphere.fix.{u} H)) = one _ _ := by
  let φ := (weylProj H).comp (Subgroup.inclusion (Subgroup.le_normalizer (H := H)))
  have hφ : ∀ h, φ h = 1 := fun h ↦ weylProj_eq_one_iff.2 h.2
  have h : AdmissibleReps.continuous (NormalizerQuotient H) ≤
      (AdmissibleReps.continuous H).comap φ :=
    AdmissibleReps.continuous_le_comap _ ((isOpenQuotientMap_weylProj H).continuous.comp
      (continuous_subtype_val.subtype_mk _))
  let β : PointedEquivariantMap H (Inflated φ (AddBasepoint (NormalizerQuotient H))) ZeroSphere.{u}
      (Inflated.of φ (Sum.inr ())) (Sum.inr ()) :=
    ⟨⟨⟨fun t ↦ (weylToZeroSphere.{u} H).1 t, (weylToZeroSphere.{u} H).1.continuous⟩, fun k t ↦
      (weylToZeroSphere.{u} H).1.map_smul k t⟩, (weylToZeroSphere.{u} H).2⟩
  refine Eq.trans ?_ (changeHom_unitOrbitClass hφ h (ZeroSphere.toInfl.{u} φ) (fun _ ↦ rfl) β
    fun _ ↦ rfl)
  exact changeHom_changeHom _ _ _ _ _ _ _ _ _ (fun t ↦ (hp t).symm) (fun t ↦ rfl) _

omit [CompactSpace H] [CompactSpace 𝒩] [Finite (NormalizerQuotient H)] in
/-- The `N`-map `c : W⁺ → Y` and the point `y = c(1)`. -/
theorem extend_comp_extend_weylToInduced (c : PointedEquivariantMap 𝒩 (Inflated (weylProj H)
      (AddBasepoint (NormalizerQuotient H))) Y (Inflated.of (weylProj H) (Sum.inr ())) y₀)
    (hc : c.1 (Inflated.of (weylProj H) (Sum.inl 1)) = y) :
    (PointedInduced.extend hy₀ (ZeroSphere.toPoint.{u} (resFix H hy₀) y hy)).comp
      (PointedInduced.extend PointedInduced.smul_base (weylToInduced.{u} H)) =
        PointedInduced.extend hy₀ c := by
  refine Subtype.ext (EquivariantMap.ext fun x ↦ ?_)
  obtain ⟨⟨g, t⟩, rfl⟩ := PointedInduced.exists_mk_eq x
  refine (congrArg (PointedInduced.extend hy₀ _).1 (PointedInduced.extend_apply _ _ g t)).trans
    (Eq.trans ?_ (PointedInduced.extend_apply hy₀ c g t).symm)
  refine ((PointedInduced.extend hy₀ _).1.map_smul g _).trans (congrArg (g • ·) ?_)
  obtain ⟨t, rfl⟩ : ∃ t' : AddBasepoint (NormalizerQuotient H), t = Inflated.of _ t' := ⟨t, rfl⟩
  rcases t with w | ⟨⟩
  · obtain ⟨n, rfl⟩ := weylProj_surjective H w
    refine (congrArg (PointedInduced.extend hy₀ _).1 (weylToInduced_proj n)).trans ?_
    refine (PointedInduced.extend_apply hy₀ _ (n : G) _).trans ?_
    subst hc
    refine (c.1.map_smul n _).symm.trans (congrArg (fun w ↦ c.1 (Inflated.of _ (Sum.inl w))) ?_)
    exact mul_one (weylProj H n)
  · refine (congrArg (PointedInduced.extend hy₀ _).1 (weylToInduced.{u} H).2).trans ?_
    exact (PointedInduced.extend hy₀ _).2.trans c.2.symm

include hL hθ in
variable (hH) in
/-- **The composition of the transfers of** `G/N` **and** `N/H` on the class of the orbit `W = N/H`:
the transfer of `G/N` maps the class of `W` to the class of the orbit `G/H` in
`ω₀ᴳ(S⁰; G₊ ∧_H S⁰)`. -/
theorem exists_mapHom_extend_weylToInduced
    (p : PointedEquivariantMap 𝒩 ZeroSphere.{u} (Inflated (weylProj H) ZeroSphere.{u}) (Sum.inr ())
      (Inflated.of (weylProj H) (Sum.inr ())))
    (hp : ∀ t, p.1 t = Inflated.of (weylProj H) t) :
    ∃ (_ : DistribMulAction H L) (_ : SMulCommClass H ℝ L)
      (θ₁ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H) (hL₁ : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
      (hθ₁ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ₁ (h • l) = h • θ₁ l),
      (mapHom (.id G _) (PointedInduced.extend PointedInduced.smul_base (weylToInduced.{u} H))
        (wirthmullerCompactLie (hx₀ := ZeroSphere.fix.{u} G) hL hθ (mapHom (.id _ _)
          (originMap L (Inflated.fix (φ := weylProj H) AddBasepoint.smul_base))
            (inflatedUnitOrbitClass.{u} p))) : StableClassesOver (AdmissibleReps.continuous G)
              (ZeroSphere.fix.{u} G) (PointedInduced.smul_base (H := H))) =
        wirthmullerCompactLie hL₁ hθ₁ (mapHom (.id _ _) (originMap L (ZeroSphere.fix.{u} H))
          (one (AdmissibleReps.continuous H) (resFix H (ZeroSphere.fix.{u} G)))) := by
  let _ : DistribMulAction H L := DistribMulAction.compHom L
    (Subgroup.inclusion (Subgroup.le_normalizer (H := H)))
  have : SMulCommClass H ℝ L := ⟨fun h r l ↦ smul_comm (Subgroup.inclusion
    (Subgroup.le_normalizer (H := H)) h) r l⟩
  obtain ⟨θ₁, hL₁, hθ₁, key⟩ := mapHom_extend_wirthmullerCompactLie (hH := hH) (hK := hN)
    Subgroup.le_normalizer (isOpen_subgroupOf_normalizer H) (fun _ _ ↦ rfl) hL hθ
  refine ⟨inferInstance, inferInstance, θ₁, hL₁, hθ₁, ?_⟩
  refine (key (hx₀ := ZeroSphere.fix.{u} G) (hy₀ := ZeroSphere.fix.{u} H) (weylToZeroSphere H)
    (weylToInduced H) (fun t ↦ weylToInduced_eq_or t) (inflatedUnitOrbitClass.{u} p)).trans ?_
  rw [changeHom_inflatedUnitOrbitClass p hp]

omit [T2Space G] [CompactSpace G] [CompactSpace H] [CompactSpace 𝒩] [NormedSpace ℝ L]
  [FiniteDimensional ℝ L] [SMulCommClass 𝒩 ℝ L] in
variable (L) in
/-- The image of the class of the orbit `W` in `ω₀ᴺ(S⁰; S^L ∧ W⁺)`. -/
theorem inflOrigin_unitOrbitClass
    (p : PointedEquivariantMap 𝒩 ZeroSphere.{u} (Inflated (weylProj H) ZeroSphere.{u}) (Sum.inr ())
      (Inflated.of (weylProj H) (Sum.inr ()))) :
    inflOrigin (ht₀ := ZeroSphere.fix.{u} G) L p (unitOrbitClass.{u} (NormalizerQuotient H)) =
      mapHom (.id _ _) (originMap L (Inflated.fix (φ := weylProj H) AddBasepoint.smul_base))
        (inflatedUnitOrbitClass.{u} p) := by
  let z := inflHom (weylProj H) (AdmissibleReps.continuous_le_comap_weylProj H)
    (unitOrbitClass.{u} (NormalizerQuotient H))
  change mapHom p (originMap L (Inflated.fix (φ := weylProj H) AddBasepoint.smul_base)) z =
    mapHom (.id _ _) (originMap L (Inflated.fix (φ := weylProj H) AddBasepoint.smul_base))
      (mapHom p (.id _ _) z)
  rw [mapHom_mapHom]
  rfl

omit [CompactSpace H] in
include hy in
/-- The homomorphism of the `N`-map `c : W⁺ → Y` with `c(1) = y` in terms of the map
`W⁺ → G₊ ∧_H S⁰`. -/
theorem splittingLie_unitOrbitClass_eq
    (p : PointedEquivariantMap 𝒩 ZeroSphere.{u} (Inflated (weylProj H) ZeroSphere.{u}) (Sum.inr ())
      (Inflated.of (weylProj H) (Sum.inr ())))
    (c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) (AddBasepoint (NormalizerQuotient H))) Y
      (Inflated.of (weylProj H) (Sum.inr ())) y₀)
    (hc : c.1 (Inflated.of (weylProj H) (Sum.inl 1)) = y) :
    (splittingLie hL hθ p c (unitOrbitClass.{u} (NormalizerQuotient H)) :
      StableClassesOver (AdmissibleReps.continuous G) (ZeroSphere.fix.{u} G) hy₀) =
        mapHom (.id G _) (PointedInduced.extend hy₀ (ZeroSphere.toPoint.{u} (resFix H hy₀) y hy))
          (mapHom (.id G _) (PointedInduced.extend PointedInduced.smul_base (weylToInduced.{u} H))
            (wirthmullerCompactLie (hx₀ := ZeroSphere.fix.{u} G) hL hθ (mapHom (.id _ _)
              (originMap L (Inflated.fix (φ := weylProj H) AddBasepoint.smul_base))
                (inflatedUnitOrbitClass.{u} p))) : StableClassesOver (AdmissibleReps.continuous G)
                  (ZeroSphere.fix.{u} G) (PointedInduced.smul_base (H := H))) := by
  rw [splittingLie_apply, inflOrigin_unitOrbitClass, ← extend_comp_extend_weylToInduced hy c hc]
  generalize (wirthmullerCompactLie (hx₀ := ZeroSphere.fix.{u} G) hL hθ (mapHom (.id _ _)
    (originMap L (Inflated.fix (φ := weylProj H) AddBasepoint.smul_base))
      (inflatedUnitOrbitClass.{u} p))) = w
  rw [mapHom_mapHom]
  rfl

/-- **The splitting map on the class of the orbit** `W = NH/H`, for a closed subgroup `H` of a
compact Lie group `G` with finite `W`: if the pointed `N`-map `c : W⁺ → Y` sends `1` to `y`, then
the homomorphism `ω₀ᵂ(S⁰; W⁺) → ω₀ᴳ(S⁰; Y)` of `c` sends the class of the orbit `W` to the class of
the point `y ∈ Y^H` (T. tom Dieck, *Transformation Groups*, proof of (8.5), pp. 157–158). -/
theorem splittingLie_unitOrbitClass
    (p : PointedEquivariantMap 𝒩 ZeroSphere.{u} (Inflated (weylProj H) ZeroSphere.{u}) (Sum.inr ())
      (Inflated.of (weylProj H) (Sum.inr ())))
    (hp : ∀ t, p.1 t = Inflated.of (weylProj H) t)
    (c : PointedEquivariantMap 𝒩 (Inflated (weylProj H) (AddBasepoint (NormalizerQuotient H))) Y
      (Inflated.of (weylProj H) (Sum.inr ())) y₀)
    (hc : c.1 (Inflated.of (weylProj H) (Sum.inl 1)) = y) :
    (splittingLie hL hθ p c (unitOrbitClass.{u} (NormalizerQuotient H)) :
      StableClassesOver (AdmissibleReps.continuous G) (ZeroSphere.fix.{u} G) hy₀) =
        orbitPointClass.{u} hL' hθ' hy₀ y hy := by
  obtain ⟨_, _, θ₁, hL₁, hθ₁, h⟩ := exists_mapHom_extend_weylToInduced hH hL hθ p hp
  refine (splittingLie_unitOrbitClass_eq hL hθ hy p c hc).trans ((congrArg (mapHom _ _) h).trans ?_)
  refine (mapHom_extend_wirthmullerCompactLie_originMap hL₁ hθ₁ hy₀ _ _).trans ?_
  refine (congrArg (orbitTransferLie hL₁ hθ₁) (mapHom_classOver _ _ _)).trans ?_
  exact DFunLike.congr_fun (orbitTransferLie_eq hL₁ hθ₁ hL' hθ') _

end Splitting

end StableClassesOver

end TopComb

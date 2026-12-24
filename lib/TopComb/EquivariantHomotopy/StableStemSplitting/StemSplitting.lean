module

public import TopComb.EquivariantHomotopy.StableStemSplitting.OrbitChange
public import TopComb.EquivariantHomotopy.StableSplitting.Splitting
public import TopComb.EquivariantHomotopy.StableSplitting.ThreeMaps

/-!
# The splitting of the stable self-maps of `S⁰`

Let `H` be a subgroup of the finite group `G`, `N = NH` and `W = NH/H`. For a `W`-space `E` the
splitting map of the space `X = S⁰` in degree `0`,

`ζ_H : ω₀ᵂ(S⁰; E⁺) → ω₀ᴳ(S⁰; S⁰)`

(`TopComb.zeroSphereSplitting`), is the map `TopComb.weylSplitting` for `X = S⁰` together with the
identification `E⁺ = E⁺ ∧ (S⁰)^H`. By the splitting theorem the sum of these maps over a complete
set of representatives of the conjugacy classes of subgroups is an isomorphism, if `E = EW` is a
classifying space (`TopComb.bijective_sum_zeroSphereSplitting`), see T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, (8.1), p. 156.

For a point `e ∈ E` the element `1_H ∈ ω₀ᵂ(S⁰; E⁺)` of loc. cit., p. 157, is the image of the class
of the identity under `ω₀(S⁰; S⁰) → ω₀ᵂ(S⁰; W⁺) → ω₀ᵂ(S⁰; E⁺)` (`TopComb.freeUnit`). Its image
under `ζ_H` is the image of the class of the orbit `G/H` under the projection `(G/H)⁺ → S⁰`
(`TopComb.zeroSphereSplitting_freeUnit`).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

universe u w

attribute [local instance] continuousConstSMul_of_discreteSpace

/-! ### The element `1` of `ω₀ᵂ(S⁰; E⁺)` -/

section FreeUnit

variable {W : Type*} [Group W] [Finite W] [TopologicalSpace W] [DiscreteTopology W]
  {E E' : Type*} [TopologicalSpace E] [MulAction W E] [TopologicalSpace E'] [MulAction W E']

omit [Finite W] in
/-- The pointed `W`-map `W⁺ → E⁺`, `w ↦ we`, of a point `e` of the `W`-space `E`. -/
def freeOrbitMap (e : E) : PointedEquivariantMap W (AddBasepoint W) (AddBasepoint E) (Sum.inr ())
    (Sum.inr ()) :=
  isOrbitPoint_one.lift AddBasepoint.smul_base (Sum.inl e) fun h hh ↦ by
    rw [Subgroup.mem_bot.1 hh, one_smul]

omit [Finite W] in
/-- The map `W⁺ → E⁺` sends `w` to `we`. -/
theorem freeOrbitMap_inl (e : E) (w : W) :
    (freeOrbitMap e).1 (Sum.inl w) = Sum.inl (w • e) := by
  have h1 := isOrbitPoint_one.lift_smul (S := W) AddBasepoint.smul_base (Sum.inl e : AddBasepoint E)
    (fun h hh ↦ by rw [Subgroup.mem_bot.1 hh, one_smul]) w
  rwa [smul_eq_mul, mul_one] at h1

/-- **The element** `1 ∈ ω₀ᵂ(S⁰; E⁺)` of a point `e` of the `W`-space `E`: the image of the class of
the identity under the composite `ω₀(S⁰; S⁰) → ω₀ᵂ(S⁰; W⁺) → ω₀ᵂ(S⁰; E⁺)` of the extension
homomorphism (6.13) of T. tom Dieck, *Transformation Groups*, for the trivial subgroup and the map
induced by `W → E`, `w ↦ we` (loc. cit., proof of (8.5), p. 157). -/
def freeUnit (e : E) :
    StableClasses (ZeroSphere.fix.{u} W) (AddBasepoint.smul_base (G := W) (Z := E)) :=
  StableClasses.map (.id W _) (freeOrbitMap e) (StableClasses.orbitUnit isOrbitPoint_one)

/-- The pointed map `E⁺ → E'⁺` of a map `E → E'`. -/
def AddBasepoint.map (φ : EquivariantMap W E E') :
    PointedEquivariantMap W (AddBasepoint E) (AddBasepoint E') (Sum.inr ()) (Sum.inr ()) :=
  ⟨⟨⟨Sum.map φ id, φ.continuous.sumMap continuous_id⟩, fun g t ↦ by
    rcases t with t | t
    · exact congrArg Sum.inl (φ.map_smul g t)
    · rfl⟩, rfl⟩

/-- A `W`-map `E → E'` sends the element of `e` to the element of the image of `e`. -/
theorem map_freeUnit (φ : EquivariantMap W E E') (e : E) :
    StableClasses.map (.id W _) (AddBasepoint.map φ) (freeUnit.{u} e) = freeUnit.{u} (φ e) := by
  rw [freeUnit, StableClasses.map_map]
  refine congrArg (StableClasses.map _ · _) (isOrbitPoint_one.ext_map ?_)
  change (AddBasepoint.map φ).1 ((freeOrbitMap e).1 (Sum.inl 1)) =
    (freeOrbitMap (φ e)).1 (Sum.inl 1)
  rw [freeOrbitMap_inl, freeOrbitMap_inl, one_smul, one_smul]
  rfl

end FreeUnit

/-! ### The splitting map for `S⁰` -/

section Splitting

variable {G : Type u} [Group G] (H : Subgroup G) (E : Type u) [TopologicalSpace E]
  [MulAction (NormalizerQuotient H) E]

local notation "𝒩" => Subgroup.normalizer (H : Set G)

/-- The point `1` of `(S⁰)^H`. -/
def zeroSphereFixedPoint : MulAction.fixedPoints H ZeroSphere.{u} :=
  ⟨Sum.inl PUnit.unit, fun _ ↦ rfl⟩

/-- The pointed `W`-map `E⁺ → E⁺ ∧ (S⁰)^H`, `e ↦ e ∧ 1`. -/
def halfSmashZeroSphere : PointedEquivariantMap (NormalizerQuotient H) (AddBasepoint E)
    (HalfSmash E (fixedBase_fix H (ZeroSphere.fix.{u} G))) (Sum.inr ()) Smash.base :=
  ⟨⟨⟨fun t ↦ Smash.mk t (zeroSphereFixedPoint H),
      Collapse.continuous_mk.comp (continuous_id.prodMk continuous_const)⟩, fun w t ↦ by
    refine (congrArg (Smash.mk (w • t)) ?_).trans (Smash.smul_mk w t _).symm
    induction w using QuotientGroup.induction_on with
    | H n => rfl⟩, Smash.mk_left _⟩

/-- The pointed `W`-map `E⁺ ∧ (S⁰)^H → E⁺`, inverse to `halfSmashZeroSphere`. -/
def zeroSphereHalfSmash : PointedEquivariantMap (NormalizerQuotient H)
    (HalfSmash E (fixedBase_fix H (ZeroSphere.fix.{u} G))) (AddBasepoint E) Smash.base
      (Sum.inr ()) :=
  Smash.desc _ _ AddBasepoint.smul_base
    (fun t x ↦ Sum.elim (fun _ ↦ t) (fun _ ↦ Sum.inr ()) x.1)
    (continuous_prod_of_discrete_right.2 fun x ↦ by
      obtain ⟨x | x, hx⟩ := x
      · exact continuous_id
      · exact continuous_const)
    (fun w t x ↦ by
      induction w using QuotientGroup.induction_on with
      | H n =>
        obtain ⟨x | x, hx⟩ := x
        · rfl
        · rfl) (fun x ↦ by obtain ⟨x | x, hx⟩ := x <;> rfl) fun _ ↦ rfl

/-- The composite `E⁺ → E⁺ ∧ (S⁰)^H → E⁺` is the identity. -/
theorem zeroSphereHalfSmash_comp :
    (zeroSphereHalfSmash H E).comp (halfSmashZeroSphere H E) = .id _ (Sum.inr ()) := rfl

/-- The composite `E⁺ ∧ (S⁰)^H → E⁺ → E⁺ ∧ (S⁰)^H` is the identity. -/
theorem halfSmashZeroSphere_comp :
    (halfSmashZeroSphere H E).comp (zeroSphereHalfSmash H E) = .id _ Smash.base :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    induction z using Smash.mk_induction with
    | h t x =>
      obtain ⟨x | x, hx⟩ := x
      · rfl
      · exact (Smash.mk_left _).trans (Smash.mk_right t).symm)

/-- The isomorphism `ω₀ᵂ(S⁰; E⁺) ≅ ω₀ᵂ(S⁰; E⁺ ∧ (S⁰)^H)`. -/
def halfSmashZeroSphereEquiv :
    StableClasses (ZeroSphere.fix.{u} (NormalizerQuotient H))
      (AddBasepoint.smul_base (G := NormalizerQuotient H) (Z := E)) ≃+
        StableClasses (ZeroSphere.fix.{u} (NormalizerQuotient H))
          (HalfSmash.fix E (fixedBase_fix H (ZeroSphere.fix.{u} G))) where
  toFun := StableClasses.map (.id _ _) (halfSmashZeroSphere H E)
  invFun := StableClasses.map (.id _ _) (zeroSphereHalfSmash H E)
  left_inv z := by
    rw [StableClasses.map_map, zeroSphereHalfSmash_comp]
    exact StableClasses.map_id z
  right_inv z := by
    rw [StableClasses.map_map, halfSmashZeroSphere_comp]
    exact StableClasses.map_id z
  map_add' := StableClasses.map_add _ _

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [ContinuousSMul (NormalizerQuotient H) E]

/-- **The splitting map** `ζ_H : ω₀ᵂ(S⁰; E⁺) → ω₀ᴳ(S⁰; S⁰)`, `W = NH/H`: the map
`TopComb.weylSplitting` for `X = S⁰` and `n = 0`, together with `E⁺ = E⁺ ∧ (S⁰)^H` (T. tom Dieck,
*Transformation Groups*, (8.1), p. 156). -/
def zeroSphereSplitting : StableClasses (ZeroSphere.fix.{u} (NormalizerQuotient H))
    (AddBasepoint.smul_base (G := NormalizerQuotient H) (Z := E)) →+
      StableClasses (ZeroSphere.fix.{u} G) (ZeroSphere.fix.{u} G) :=
  (weylSplitting H E (ZeroSphere.fix.{u} G) (.ofNat 0) : StableClasses _ _ →+ _).comp
    (halfSmashZeroSphereEquiv H E).toAddMonoidHom

/-- The value of `TopComb.zeroSphereSplitting`. -/
theorem zeroSphereSplitting_apply (z : StableClasses (ZeroSphere.fix.{u} (NormalizerQuotient H))
    (AddBasepoint.smul_base (G := NormalizerQuotient H) (Z := E))) :
    zeroSphereSplitting H E z = weylSplitting H E (ZeroSphere.fix.{u} G) (.ofNat 0)
      (halfSmashZeroSphereEquiv H E z) := rfl

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
/-- The group `W = NH/H` is an orbit of `N`, and the isotropy group of `1` is `H`. -/
theorem isOrbitPoint_weyl : IsOrbitPoint (H.subgroupOf 𝒩)
    (Inflated.of (weylProj H) (1 : NormalizerQuotient H)) := by
  have h1 := (isOrbitPoint_one (G := NormalizerQuotient H)).infl (weylProj_surjective H)
  have h2 : (⊥ : Subgroup (NormalizerQuotient H)).comap (weylProj H) = H.subgroupOf 𝒩 :=
    QuotientGroup.ker_mk' _
  rwa [h2] at h1

/-- The class of the orbit `N/H`, as an inflated class. -/
theorem orbitUnit_isOrbitPoint_weyl : StableClasses.orbitUnit.{u} (isOrbitPoint_weyl H) =
    (StableClasses.map (ZeroSphere.toInfl.{u} (weylProj H))
      (AddBasepoint.ofInfl (weylProj H) (NormalizerQuotient H)) (StableClasses.infl (weylProj H)
        (StableClasses.orbitUnit isOrbitPoint_one)) :
          StableClasses (ZeroSphere.fix.{u} 𝒩) AddBasepoint.smul_base) := by
  rw [StableClasses.map_infl_orbitUnit isOrbitPoint_one (weylProj_surjective H)]
  exact StableClasses.orbitUnit_congr (QuotientGroup.ker_mk' _).symm _ _

section Orbit

variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
  (hy₀ : ∀ g : G, g • y₀ = y₀) (y : Y) (hy : ∀ h ∈ H, h • y = y)

/-- The pointed `N`-map `W⁺ → Y`, `w = nH ↦ ny`, of a point `y ∈ Y^H`. -/
def weylOrbitMap : PointedEquivariantMap 𝒩 (AddBasepoint (Inflated (weylProj H)
    (NormalizerQuotient H))) Y (Sum.inr ()) y₀ :=
  (isOrbitPoint_weyl H).lift (resFix 𝒩 hy₀) y fun h hh ↦ hy h hh

/-- The pointed `G`-map `(G/H)⁺ → G₊ ∧_N (N/H)⁺`, `gH ↦ [g, 1]`. -/
def orbitToInduced : PointedEquivariantMap G (AddBasepoint (G ⧸ H))
    (PointedInduced (H := 𝒩) (Sum.inr () : AddBasepoint (Inflated (weylProj H)
      (NormalizerQuotient H)))) (Sum.inr ()) PointedInduced.base :=
  (isOrbitPoint_quotient H).lift PointedInduced.smul_base
    (PointedInduced.mk 1 (Sum.inl (Inflated.of (weylProj H) (1 : NormalizerQuotient H))))
      fun h hh ↦ by
    refine (PointedInduced.mk_one_smul (x₀ := (Sum.inr () : AddBasepoint (Inflated (weylProj H)
      (NormalizerQuotient H)))) (⟨h, Subgroup.le_normalizer hh⟩ : 𝒩) _).symm.trans ?_
    exact congrArg (PointedInduced.mk 1) (congrArg Sum.inl ((isOrbitPoint_weyl H).smul_eq _ hh))

/-- The map `(G/H)⁺ → G₊ ∧_N (N/H)⁺` sends `eH` to `[1, 1]`. -/
theorem orbitToInduced_one : (orbitToInduced H).1 (Sum.inl ((1 : G) : G ⧸ H)) =
    PointedInduced.mk 1 (Sum.inl (Inflated.of (weylProj H) (1 : NormalizerQuotient H))) :=
  (isOrbitPoint_quotient H).lift_self PointedInduced.smul_base _ _

/-- The map `(G/H)⁺ → G₊ ∧_N (N/H)⁺ → Y`, `gH ↦ gy`. -/
theorem extend_comp_orbitToInduced :
    (PointedInduced.extend hy₀ (weylOrbitMap H hy₀ y hy)).comp (orbitToInduced H) =
      (isOrbitPoint_quotient H).lift hy₀ y hy := by
  refine (isOrbitPoint_quotient H).ext_map (Eq.trans ?_
    ((isOrbitPoint_quotient H).lift_self hy₀ y hy).symm)
  refine (congrArg (PointedInduced.extend hy₀ (weylOrbitMap H hy₀ y hy)).1
    (orbitToInduced_one H)).trans ?_
  refine (PointedInduced.extend_apply hy₀ _ 1 _).trans ((one_smul G _).trans ?_)
  exact (isOrbitPoint_weyl H).lift_self _ _ _

/-- **The splitting map on the class of `W`**: for a pointed `G`-space `Y`, a point `y ∈ Y^H` and
the `N`-map `c : W⁺ → Y`, `nH ↦ ny`, the composite

`ω₀ᵂ(S⁰; W⁺) → ω₀ᴺ(S⁰; W⁺) → ω₀ᴳ(S⁰; G₊ ∧_N W⁺) → ω₀ᴳ(S⁰; Y)`

of inflation, the map `w` of (6.13) and the map induced by `c` sends the class of the orbit `W` to
the image of the class of the orbit `G/H` under `gH ↦ gy`. -/
theorem splitting_orbitUnit :
    (StableClasses.splitting (ZeroSphere.toInfl.{u} (weylProj H)) ((weylOrbitMap H hy₀ y hy).comp
      (AddBasepoint.ofInfl (weylProj H) (NormalizerQuotient H)))
        (StableClasses.orbitUnit.{u} isOrbitPoint_one) :
          StableClasses (ZeroSphere.fix.{u} G) hy₀) =
      StableClasses.map (.id G _) ((isOrbitPoint_quotient H).lift hy₀ y hy)
        (StableClasses.orbitUnit (isOrbitPoint_quotient H)) := by
  have h3 := StableClasses.map_wirthmuller_infl (ht₀ := ZeroSphere.fix.{u} G)
    (hq₁ := AddBasepoint.smul_base (G := 𝒩) (Z := Inflated (weylProj H) (NormalizerQuotient H)))
    (hy₀ := hy₀) (ZeroSphere.toInfl.{u} (weylProj H))
      (AddBasepoint.ofInfl (weylProj H) (NormalizerQuotient H))
        (PointedInduced.extend hy₀ (weylOrbitMap H hy₀ y hy))
          (StableClasses.orbitUnit.{u} isOrbitPoint_one)
  have h5 := StableClasses.map_map (hx₀ := ZeroSphere.fix.{u} G) (hx₀' := ZeroSphere.fix.{u} G)
    (hx₀'' := ZeroSphere.fix.{u} G) (hy₀'' := hy₀)
    (hy₀' := PointedInduced.smul_base) (.id G _) (orbitToInduced H) (.id G _)
      (PointedInduced.extend hy₀ (weylOrbitMap H hy₀ y hy))
        (StableClasses.orbitUnit (isOrbitPoint_quotient H))
  rw [extend_comp_orbitToInduced] at h5
  refine Eq.trans ?_ h5
  rw [← StableClasses.wirthmuller_orbitUnit Subgroup.le_normalizer (isOrbitPoint_quotient H)
    (isOrbitPoint_weyl H) (orbitToInduced H) (orbitToInduced_one H), orbitUnit_isOrbitPoint_weyl]
  refine Eq.trans ?_ h3.symm
  refine congrArg (fun c ↦ StableClasses.splitting _ (PointedEquivariantMap.comp c _) _)
    (Subtype.ext (EquivariantMap.ext fun t ↦ ?_))
  exact ((PointedInduced.extend_apply hy₀ _ 1 t).trans (one_smul G _)).symm

end Orbit

/-- The pointed `N`-map `E⁺ → S⁰` which sends `E` to `1`, on the space `E⁺` with the action of `N`
through `W = NH/H`. -/
def freeWeylProjection : PointedEquivariantMap 𝒩 (Inflated (weylProj H) (AddBasepoint E))
    ZeroSphere.{u} (Inflated.of (weylProj H) (Sum.inr ())) (Sum.inr ()) :=
  (freeWeylMap H E (ZeroSphere.fix.{u} G)).comp ((halfSmashZeroSphere H E).infl (weylProj H))

/-- The splitting map for `S⁰` in terms of the `N`-map `E⁺ → S⁰`. -/
theorem zeroSphereSplitting_eq (z : StableClasses (ZeroSphere.fix.{u} (NormalizerQuotient H))
    (AddBasepoint.smul_base (G := NormalizerQuotient H) (Z := E))) :
    zeroSphereSplitting H E z =
      StableClasses.splitting (SourceModel.zeroSphere.{u} H).proj (freeWeylProjection H E) z := by
  have := continuousSMul_of_discreteTopology G ZeroSphere.{u}
  have := continuousConstSMul_weyl H ZeroSphere.{u}
  have := HalfSmash.continuousConstSMul (fixedBase_fix H (ZeroSphere.fix.{u} G)) E
  exact StableClasses.splitting_map (SourceModel.zeroSphere.{u} H).proj
    (freeWeylMap H E (ZeroSphere.fix.{u} G)) (halfSmashZeroSphere H E) z

omit [ContinuousSMul (NormalizerQuotient H) E] in
variable {E} in
/-- The composite `W⁺ → E⁺ → S⁰` is the map which sends `W` to `1`. -/
theorem freeWeylProjection_comp (e : E) :
    (freeWeylProjection H E).comp ((freeOrbitMap e).infl (weylProj H)) =
      (weylOrbitMap H (ZeroSphere.fix.{u} G) (Sum.inl PUnit.unit) fun _ _ ↦ rfl).comp
        (AddBasepoint.ofInfl (weylProj H) (NormalizerQuotient H)) := by
  refine Subtype.ext (EquivariantMap.ext fun t ↦ ?_)
  obtain ⟨t, rfl⟩ : ∃ t', Inflated.of (weylProj H) t' = t := ⟨t, rfl⟩
  rcases t with w | ⟨⟨⟩⟩
  · obtain ⟨n, rfl⟩ := weylProj_surjective H w
    have h1 : (freeOrbitMap e).1 (Sum.inl (weylProj H n)) = Sum.inl (weylProj H n • e) :=
      freeOrbitMap_inl e _
    have h2 := (isOrbitPoint_weyl H).lift_smul (resFix 𝒩 (ZeroSphere.fix.{u} G))
      (Sum.inl PUnit.unit) (fun _ _ ↦ rfl) n
    have h3 : n • Inflated.of (weylProj H) (1 : NormalizerQuotient H) =
      Inflated.of (weylProj H) (weylProj H n) := mul_one (weylProj H n)
    rw [h3] at h2
    refine Eq.trans ?_ h2.symm
    exact congrArg (fun t ↦ (freeWeylProjection H E).1 (Inflated.of (weylProj H) t)) h1
  · exact ((freeWeylProjection H E).comp ((freeOrbitMap e).infl (weylProj H))).2.trans
      ((weylOrbitMap H (ZeroSphere.fix.{u} G) (Sum.inl PUnit.unit) fun _ _ ↦ rfl).comp
        (AddBasepoint.ofInfl (weylProj H) (NormalizerQuotient H))).2.symm

variable {E} in
/-- **The image of the element** `1_H` **under** `ζ_H`: it is the image of the class of the orbit
`G/H` under `ω₀ᴳ(S⁰; (G/H)⁺) → ω₀ᴳ(S⁰; S⁰)` (T. tom Dieck, *Transformation Groups*, (8.5),
p. 157). -/
theorem zeroSphereSplitting_freeUnit (e : E) :
    zeroSphereSplitting H E (freeUnit.{u} e) =
      StableClasses.map (.id G _) ((isOrbitPoint_quotient H).lift (ZeroSphere.fix.{u} G)
        (Sum.inl PUnit.unit) fun _ _ ↦ rfl)
          (StableClasses.orbitUnit (isOrbitPoint_quotient H)) := by
  have := continuousSMul_of_discreteTopology G ZeroSphere.{u}
  have h1 := splitting_orbitUnit H (ZeroSphere.fix.{u} G) (Sum.inl PUnit.unit) fun _ _ ↦ rfl
  rw [← freeWeylProjection_comp H e] at h1
  refine (zeroSphereSplitting_eq H E _).trans (Eq.trans ?_ h1)
  exact StableClasses.splitting_map (SourceModel.zeroSphere.{u} H).proj (freeWeylProjection H E)
    (freeOrbitMap e) (StableClasses.orbitUnit.{u} isOrbitPoint_one)

end Splitting

section Sum

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {J : Type w} {H : J → Subgroup G} (E : J → Type u) [∀ j, TopologicalSpace (E j)]
  [∀ j, MulAction (NormalizerQuotient (H j)) (E j)]
  [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (E j)]

/-- **The splitting of** `ω₀ᴳ(S⁰; S⁰)` (T. tom Dieck, *Transformation Groups*, (8.1), p. 156): if
`H j`, `j ∈ J`, is a complete set of representatives of the conjugacy classes of subgroups of the
finite group `G`, `W_j = NH_j/H_j`, and `E j` is a classifying space for the family `{1}` of `W_j`,
then each element of `ω₀ᴳ(S⁰; S⁰)` is `∑ ζ_{H_j}(a_j)` for exactly one family of elements
`a_j ∈ ω₀^{W_j}(S⁰; (E j)⁺)`. -/
theorem bijective_sum_zeroSphereSplitting [Fintype J] (hH : IsConjugacyRepresentatives H)
    (hE : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (E j)) :
    Function.Bijective fun a : ∀ j, StableClasses
      (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
        (AddBasepoint.smul_base (G := NormalizerQuotient (H j)) (Z := E j)) ↦
          ∑ j, zeroSphereSplitting (H j) (E j) (a j) :=
  (bijective_sum_weylSplitting (ZeroSphere.fix.{u} G) hH hE (.ofNat 0)).comp
    (Function.Bijective.piMap fun j ↦ (halfSmashZeroSphereEquiv (H j) (E j)).bijective)

end Sum

end TopComb

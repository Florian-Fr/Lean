module

public import TopComb.EquivariantHomotopy.StableStemSplittingLie.IndexTransfers
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.PointClasses

/-!
# Index classes in `ω₀ᴳ(X⁺)`

Let `G` be a compact Lie group and `X` a `G`-space.

* `TopComb.LiePlusClasses.lieTransfer`: the transfer `ω₀ᴴ(X⁺) → ω₀ᴳ(X⁺)` of a closed subgroup `H`.
* `TopComb.LiePlusClasses.IsIndexClass`: an element of `ω₀ᴳ(X⁺)` is an index class of the `G`-map
  `φ : Y → X` from a compact `G`-space if it is represented by an index map of `φ`.
* `TopComb.LiePlusClasses.IsIndexClass.componentDegree_eq`: its degrees are
  `d_{H,C} = χ({y ∈ Y^H | φ(y) ∈ C})`.
* `TopComb.LiePlusClasses.isIndexClass_pointClass`: the element `x(f)` of `f : G/H → X`, `gH ↦ g x`,
  is an index class of `f`, and for closed subgroups `J ⊂ H ⊂ G` the transfer of the element `x(f)`
  of `f : H/J → X` is an index class of `G ×_H H/J → X`
  (`TopComb.LiePlusClasses.isIndexClass_lieTransfer_pointClass`).

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, pp. 157 and 244.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti Module Function Manifold
open scoped ContDiff Manifold

universe v

namespace TopComb

attribute [local instance] realSMulCommClass_of_complex

/-! ### The map with the value `x` -/

section Point

variable {G : Type} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]
  {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  [DistribMulAction G U]

/-- The inclusion of a fixed point `x` of `X`. -/
def constantPointMap (x : X) (hx : ∀ g : G, g • x = x) : EquivariantMap G PUnit.{1} X :=
  ⟨⟨fun _ ↦ x, continuous_const⟩, fun g _ ↦ (hx g).symm⟩

omit [FiniteDimensional ℂ U] in
/-- The map `S^U ∧ S⁰ → S^U ∧ X⁺`, `u ↦ u ∧ x`, is an index map of the inclusion of the fixed point
`x`. -/
theorem isIndexMap_toPoint (x : X) (hx : ∀ g : G, g • x = x) :
    IsIndexMap (repSmashMap (ZeroSphere.fix.{0} G) (AddBasepoint.smul_base (G := G) (Z := X)) U
      (ZeroSphere.toPoint AddBasepoint.smul_base (Sum.inl x) fun g ↦ congrArg Sum.inl (hx g)))
        (constantPointMap x hx) := by
  let j : EquivariantMap G PUnit.{1} U :=
    ⟨⟨fun _ ↦ 0, continuous_const⟩, fun g _ ↦ (smul_zero g).symm⟩
  have hj : range j = {0} := range_const
  let d : IndexNeighbourhood (PointedEquivariantMap.id G (OnePoint.infty : OnePoint U)) (range j) :=
    { domain := univ
      retr := fun _ ↦ 0
      map := id
      isCompact := by rw [hj]; exact isCompact_singleton
      isOpen_domain := isOpen_univ
      subset_domain := subset_univ _
      smul_mem_domain := fun _ _ _ ↦ mem_univ _
      continuousOn_retr := continuousOn_const
      retr_mem := fun _ _ ↦ ⟨PUnit.unit, rfl⟩
      retr_eq := by rintro _ ⟨_, rfl⟩; rfl
      retr_smul := fun g _ _ ↦ (smul_zero g).symm
      apply_eq := fun _ _ ↦ rfl
      mem_of_apply_eq_zero := fun v h ↦ ⟨PUnit.unit, (OnePoint.coe_injective h).symm⟩
      segment_ne := fun u _ hu t h ↦ hu ⟨PUnit.unit, by
        rw [id, sub_zero, ← add_smul, sub_add_cancel, one_smul] at h
        exact h.symm⟩ }
  refine ⟨_, j, fun _ _ _ ↦ Subsingleton.elim _ _, d, fun v ↦ .inr ⟨v, x, rfl, rfl⟩,
    fun u _ _ _ ↦ rfl⟩

omit [FiniteDimensional ℂ U] in
/-- An index map of `φ : Y → X` is an index map of `φ e` for each equivariant homeomorphism
`e : Y' ≅ Y`. -/
theorem IsIndexMap.comp_homeomorph {Y Y' : Type} [TopologicalSpace Y] [MulAction G Y]
    [TopologicalSpace Y'] [MulAction G Y'] {F : PointedEquivariantMap G
      (RepSuspension G U (ZeroSphere.fix.{0} G))
      (RepSuspension G U (AddBasepoint.smul_base (G := G) (Z := X))) Smash.base Smash.base}
    {φ : EquivariantMap G Y X} (hF : IsIndexMap F φ) (e : EquivariantMap G Y' Y)
    (he : Function.Bijective e) : IsIndexMap F (φ.comp e) := by
  obtain ⟨f, j, hj, d, h1, h2⟩ := hF
  have hr : range j = range (j.comp e) := by
    refine Eq.trans ?_ (range_comp j e).symm
    rw [he.2.range_eq, image_univ]
  obtain ⟨d', hd, hdr, hdm⟩ := d.exists_of_eq hr
  refine ⟨f, j.comp e, hj.comp he.1, d', h1, fun u hu y hy ↦ ?_⟩
  rw [hdm]
  exact h2 u (hd ▸ hu) (e y) (hy.trans (congrFun hdr u))

end Point

namespace LiePlusClasses

variable {G : Type} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X] [MulAction G X]

/-! ### Index classes -/

/-- **An index class** of the `G`-map `φ : Y → X`: an element of `ω₀ᴳ(X⁺)` which is represented by
an index map `S^U ∧ S⁰ → S^U ∧ X⁺` of `φ`, for a continuous representation `U` with `U^G ≠ 0`. -/
def IsIndexClass {Y : Type} [TopologicalSpace Y] [MulAction G Y] (z : LiePlusClasses G X)
    (φ : EquivariantMap G Y X) : Prop :=
  ∃ (U : ComplexRep G) (hU : U ∈ AdmissibleReps.continuous G) (F : PointedEquivariantMap G
    (RepSuspension G U (ZeroSphere.fix.{0} G))
    (RepSuspension G U (AddBasepoint.smul_base (G := G) (Z := X))) Smash.base Smash.base),
    (∃ u : U, u ≠ 0 ∧ ∀ g : G, g • u = u) ∧ z = stableClassOver hU (.mk F) ∧ IsIndexMap F φ

/-- **The degree** `d_{H,C} : ω₀ᴳ(X⁺) → ℤ` at an open and closed subset `C` of `X^H`, for the groups
over the continuous representations. -/
def lieDegree [T2Space X] [ContinuousConstSMul G X] {H : Subgroup G} {C : Set (FixedCopy H X)}
    (hC : IsClopen C) : LiePlusClasses G X →+ ℤ :=
  (componentDegree hC).comp (StableClassesOver.toStableClasses (AdmissibleReps.continuous G)
    (ZeroSphere.fix.{0} G) (AddBasepoint.smul_base (G := G) (Z := X)))

/-- **The degrees of an index class** of `φ : Y → X` are the Euler characteristics
`d_{H,C} = χ({y ∈ Y^H | φ(y) ∈ C})`. -/
theorem IsIndexClass.lieDegree_eq [T2Space X] [ContinuousConstSMul G X] {Y : Type}
    [TopologicalSpace Y] [MulAction G Y] [CompactSpace Y] {z : LiePlusClasses G X}
    {φ : EquivariantMap G Y X} (hz : IsIndexClass z φ) {H : Subgroup G} {C : Set (FixedCopy H X)}
    (hC : IsClopen C) :
    lieDegree hC z = Cech.eulerChar {y : FixedCopy H Y | fixedCopyMap H φ y ∈ C} ∅ := by
  obtain ⟨U, hU, F, ⟨u, hu, hu'⟩, rfl, hF⟩ := hz
  have h2 : 2 ≤ finrank ℝ (repFixed U H) := by
    let l : ℂ →ₗ[ℝ] repFixed U H := (LinearMap.restrictScalars ℝ
      (LinearMap.toSpanSingleton ℂ U u)).codRestrict _ fun c h _ ↦ by
        change h • c • u = c • u
        rw [smul_comm, hu']
    have hl : Function.Injective l := fun a b h ↦ smul_left_injective ℂ hu (congrArg Subtype.val h)
    rw [← Complex.finrank_real_complex]
    exact LinearMap.finrank_le_finrank_of_injective hl
  exact (congrArg (componentDegree hC)
    (StableClassesOver.toStableClasses_stableClassOver hU _)).trans (hF.componentDegree_eq h2 hC)

/-- An index class of `φ : Y → X` is an index class of `φ e` for each equivariant homeomorphism
`e : Y' ≅ Y`. -/
theorem IsIndexClass.comp_homeomorph {Y Y' : Type} [TopologicalSpace Y] [MulAction G Y]
    [TopologicalSpace Y'] [MulAction G Y'] {z : LiePlusClasses G X} {φ : EquivariantMap G Y X}
    (hz : IsIndexClass z φ) (e : EquivariantMap G Y' Y) (he : Function.Bijective e) :
    IsIndexClass z (φ.comp e) := by
  obtain ⟨U, hU, F, hu, h, hF⟩ := hz
  exact ⟨U, hU, F, hu, h, hF.comp_homeomorph e he⟩

/-! ### The transfer -/

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ContinuousSMul G X]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The transfer** `ω₀ᴴ(X⁺) → ω₀ᴳ(X⁺)` of a closed subgroup `H` of a compact Lie group `G`, for a
`G`-space `X`. -/
def lieTransfer (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    LiePlusClasses H X →+ LiePlusClasses G X :=
  let K := SubgroupSpace.mk H hH
  let D := OrbitTangentData.some K
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hH.isCompact
  StableClassesOver.orbitTransferLie (H := K.toSubgroup) (hH := K.isClosed_toSubgroup)
    (hx₀ := ZeroSphere.fix.{0} G) (hy₀ := AddBasepoint.smul_base (G := G) (Z := X)) D.norm_smul
    D.map_smul

/-- The element `x(f)` is the transfer of the class of the `H`-map `S⁰ → X⁺` with the value `x`. -/
theorem lieTransfer_ofMap {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) :
    lieTransfer H hH (StableClassesOver.ofMap (AdmissibleReps.continuous H) (ZeroSphere.fix.{0} H)
      (AddBasepoint.smul_base (G := H) (Z := X)) (ZeroSphere.toPoint AddBasepoint.smul_base
        (Sum.inl x) fun h ↦ congrArg Sum.inl (hx h h.2))) = pointClass H hH x hx := rfl

/-- **The transfer on representatives**: let `V` be a continuous representation of `G` which
contains a point with the isotropy group `H`. If an element of `ω₀ᴴ(X⁺)` is represented on the
continuous representation `U` of `G` by `F`, then its transfer is represented on `V ⊕ U` by a map
which is an index map of `G ×_H Y → X`, `[g, y] ↦ g φ(y)`, for each `H`-map `φ : Y → X` such that
`F` is an index map of `φ`. -/
theorem exists_lieTransfer_eq {H : Subgroup G} (hH : IsClosed (H : Set G)) {V : ComplexRep G}
    (hV : V ∈ AdmissibleReps.continuous G) {v : V} (hv : ∀ g : G, g • v = v ↔ g ∈ H)
    {U : ComplexRep G} (hU : U ∈ AdmissibleReps.continuous G)
    (F : PointedEquivariantMap H (RepSuspension H (U.res H.subtype) (ZeroSphere.fix.{0} H))
      (RepSuspension H (U.res H.subtype) (AddBasepoint.smul_base (G := H) (Z := X)))
        Smash.base Smash.base) :
    ∃ F' : PointedEquivariantMap G (RepSuspension G (V.prod U) (ZeroSphere.fix.{0} G))
      (RepSuspension G (V.prod U) (AddBasepoint.smul_base (G := G) (Z := X)))
        Smash.base Smash.base,
      lieTransfer H hH (stableClassOver (V := U.res H.subtype)
        (AdmissibleReps.mem_comap.1 (StableClassesOver.continuous_le_comap_subtype H hU)) (.mk F)) =
          stableClassOver (AdmissibleReps.prod_mem hV hU) (.mk F') ∧
      ∀ {Y : Type} [TopologicalSpace Y] [MulAction H Y] (φ : EquivariantMap H Y X),
        IsIndexMap F φ → IsIndexMap F' (TwistedProduct.extendInduction φ) := by
  obtain ⟨K, rfl⟩ : ∃ K : SubgroupSpace G, K.toSubgroup = H := ⟨.mk H hH, rfl⟩
  let D := OrbitTangentData.some K
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hH.isCompact
  obtain ⟨ι, hι⟩ := exists_isTangentLift (H := K.toSubgroup) (hH := hH) D.θ D.map_smul
  have := V.smulCommClass_real
  have := U.smulCommClass_real
  have : ContinuousSMul G V := AdmissibleReps.mem_continuous_iff.1 hV
  have : ContinuousSMul G U := AdmissibleReps.mem_continuous_iff.1 hU
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  obtain ⟨W, _, _, _, _, _, hW, j, hj, hjH, hjc⟩ :=
    exists_normal_representation (V := V) hι.map_smul hv
  obtain ⟨r₀, hr₀, h⟩ := exists_orbitTube_lieExp (H := K.toSubgroup) D.norm_smul hι.map_smul
    hι.isCompl.1 hι.isCompl.2 hv hW j hj hjH hjc
  obtain ⟨s, hs, T, hT, hTs⟩ := h _ hr₀ le_rfl
  exact ⟨T.sumOrbitMap F, StableClassesOver.orbitTransferLie_stableClassOver (H := K.toSubgroup)
    (hH := hH) D.norm_smul D.map_smul ⟨ι, hι, _, hr₀, hs⟩ hV T hU F,
    fun φ hφ ↦ T.isIndexMap_orbitMap hφ⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ContinuousSMul G X] hG in
/-- The class of the `G`-map `S⁰ → X⁺` with the value `x` on a continuous representation. -/
theorem ofMap_toPoint_eq {x : X} (hx : ∀ g : G, g • x = x) {U : ComplexRep G}
    (hU : U ∈ AdmissibleReps.continuous G) :
    (StableClassesOver.ofMap (AdmissibleReps.continuous G) (ZeroSphere.fix.{0} G)
      (AddBasepoint.smul_base (G := G) (Z := X)) (ZeroSphere.toPoint AddBasepoint.smul_base
        (Sum.inl x) fun g ↦ congrArg Sum.inl (hx g)) : LiePlusClasses G X) =
      stableClassOver hU (.mk (repSmashMap (ZeroSphere.fix.{0} G)
        (AddBasepoint.smul_base (G := G) (Z := X)) U (ZeroSphere.toPoint AddBasepoint.smul_base
          (Sum.inl x) fun g ↦ congrArg Sum.inl (hx g)))) :=
  (StableClassesOver.stableClassOver_mk_repSmashMap hU _).symm

/-- The element `x(f)` of `f : G/H → X`, `gH ↦ g x`, is an index class of `G ×_H Point → X`; more
precisely, it is represented on `V ⊕ U` for each continuous representation `V` which contains a
point with the isotropy group `H` and for each continuous representation `U`. -/
theorem exists_pointClass_eq {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : ∀ h : H, h • x = x) {V : ComplexRep G}
    (hV : V ∈ AdmissibleReps.continuous G) {v : V} (hv : ∀ g : G, g • v = v ↔ g ∈ H)
    {U : ComplexRep G} (hU : U ∈ AdmissibleReps.continuous G) :
    ∃ F : PointedEquivariantMap G (RepSuspension G (V.prod U) (ZeroSphere.fix.{0} G))
      (RepSuspension G (V.prod U) (AddBasepoint.smul_base (G := G) (Z := X)))
        Smash.base Smash.base,
      pointClass H hH x (fun h hh ↦ hx ⟨h, hh⟩) =
          stableClassOver (AdmissibleReps.prod_mem hV hU) (.mk F) ∧
        IsIndexMap F (TwistedProduct.extendInduction (constantPointMap x hx)) := by
  obtain ⟨F, h1, h2⟩ := exists_lieTransfer_eq (X := X) hH hV hv hU (repSmashMap
    (ZeroSphere.fix.{0} H) (AddBasepoint.smul_base (G := H) (Z := X)) (U.res H.subtype)
    (ZeroSphere.toPoint AddBasepoint.smul_base (Sum.inl x) fun h ↦ congrArg Sum.inl (hx h)))
  refine ⟨F, Eq.trans ?_ h1, h2 _ (isIndexMap_toPoint x hx)⟩
  refine (lieTransfer_ofMap hH fun h hh ↦ hx ⟨h, hh⟩).symm.trans (congrArg (lieTransfer H hH) ?_)
  exact ofMap_toPoint_eq hx _

/-- **The element** `x(f)` of `f : G/H → X`, `gH ↦ g x`, is an index class of `G ×_H Point → X`. -/
theorem isIndexClass_pointClass {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : ∀ h : H, h • x = x) : IsIndexClass (pointClass H hH x fun h hh ↦ hx ⟨h, hh⟩)
      (TwistedProduct.extendInduction (G := G) (constantPointMap x hx)) := by
  obtain ⟨_, d, cs, hd⟩ := hG.out
  have hd' : LieGroup (𝓡 d) ∞ G := hd
  obtain ⟨V, hV, v, hv⟩ := exists_complexRep_isotropy (𝓡 d) hH
  obtain ⟨F, h1, h2⟩ := exists_pointClass_eq hH hx hV hv (U := .line G) AdmissibleReps.line_mem
  exact ⟨_, _, F, ⟨((0 : V), (1 : ℂ)), fun h ↦ one_ne_zero (α := ℂ) (congrArg Prod.snd h),
    fun g ↦ Prod.ext (smul_zero g) rfl⟩, h1, h2⟩

/-- **The transfer of the element** `x(f)` of `f : H/J → X`, for closed subgroups `J ⊂ H ⊂ G`, is an
index class of `G ×_H (H ×_J Point) → X`. -/
theorem isIndexClass_lieTransfer_pointClass {H : Subgroup G} (hH : IsClosed (H : Set G))
    [CompactSpace H] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup H)]
    {J : Subgroup H} (hJ : IsClosed (J : Set H)) {x : X} (hx : ∀ h : J, h • x = x) :
    IsIndexClass (lieTransfer H hH (pointClass J hJ x fun h hh ↦ hx ⟨h, hh⟩))
      (TwistedProduct.extendInduction (G := G)
        (TwistedProduct.extendInduction (G := H) (constantPointMap x hx))) := by
  obtain ⟨_, d, cs, hd⟩ := hG.out
  have hd' : LieGroup (𝓡 d) ∞ G := hd
  obtain ⟨V, hV, v, hv⟩ := exists_complexRep_isotropy (𝓡 d) hH
  have hJ' : IsClosed ((J.map H.subtype : Subgroup G) : Set G) := by
    rw [Subgroup.coe_map]
    exact hH.isClosedEmbedding_subtypeVal.isClosedMap _ hJ
  obtain ⟨V', hV', v', hv'⟩ := exists_complexRep_isotropy (𝓡 d) hJ'
  have hv'' : ∀ h : H, h • (v' : V'.res H.subtype) = v' ↔ h ∈ J := fun h ↦
    (hv' h).trans ⟨fun ⟨k, hk, e⟩ ↦ (Subtype.ext e : k = h) ▸ hk, fun hh ↦ ⟨h, hh, rfl⟩⟩
  have hc := StableClassesOver.continuous_le_comap_subtype H
  obtain ⟨F, h1, h2⟩ := exists_pointClass_eq hJ hx (V := V'.res H.subtype)
    (AdmissibleReps.mem_comap.1 (hc hV')) hv'' (U := (ComplexRep.line G).res H.subtype)
      (AdmissibleReps.mem_comap.1 (hc AdmissibleReps.line_mem))
  obtain ⟨F', h3, h4⟩ := exists_lieTransfer_eq (X := X) hH hV hv (U := V'.prod (.line G))
    (AdmissibleReps.prod_mem hV' AdmissibleReps.line_mem) F
  exact ⟨_, _, F', ⟨((0 : V), (0 : V'), (1 : ℂ)), fun h ↦ one_ne_zero (α := ℂ)
    (congrArg (fun p : V × V' × ℂ ↦ p.2.2) h),
      fun g ↦ Prod.ext (smul_zero g) (Prod.ext (smul_zero g) rfl)⟩,
        (congrArg (lieTransfer H hH) h1).trans h3, h4 _ h2⟩

/-- The bijection `G/H → G ×_H Point`, `gH ↦ [g, *]`. -/
def cosetToTwisted (H : Subgroup G) : EquivariantMap G (G ⧸ H) (TwistedProduct H PUnit.{1}) :=
  OrbitComponent.pointMap H (x := TwistedProduct.mk 1 PUnit.unit) fun h hh ↦ by
    rw [TwistedProduct.smul_mk, mul_one]
    exact (TwistedProduct.mk_eq_mk_iff.2 ⟨⟨h, hh⟩, (one_mul h).symm, rfl⟩).symm

omit [CompactSpace G] [T2Space G] [ContinuousSMul G X] hG in
theorem cosetToTwisted_mk (H : Subgroup G) (g : G) :
    cosetToTwisted H (g : G ⧸ H) = TwistedProduct.mk g PUnit.unit := by
  change g • (TwistedProduct.mk 1 PUnit.unit : TwistedProduct H PUnit.{1}) = _
  rw [TwistedProduct.smul_mk, mul_one]

omit [CompactSpace G] [T2Space G] [ContinuousSMul G X] hG in
theorem bijective_cosetToTwisted (H : Subgroup G) : Function.Bijective (cosetToTwisted H) := by
  refine ⟨fun a b h ↦ ?_, fun z ↦ ?_⟩
  · induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    rw [cosetToTwisted_mk, cosetToTwisted_mk] at h
    obtain ⟨k, hk, -⟩ := TwistedProduct.mk_eq_mk_iff.1 h
    exact QuotientGroup.eq.2 (by rw [hk, inv_mul_cancel_left]; exact k.2)
  · obtain ⟨g, a, rfl⟩ := TwistedProduct.mk_surjective z
    exact ⟨(g : G ⧸ H), cosetToTwisted_mk H g⟩

/-- **The element** `x(f)` of the `G`-map `f : G/H → X`, `gH ↦ g x`, is an index class of `f`. -/
theorem isIndexClass_pointMap {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) :
    IsIndexClass (pointClass H hH x hx) (OrbitComponent.pointMap H hx) := by
  have hx' : ∀ h : H, h • x = x := fun h ↦ hx h h.2
  have h1 := (isIndexClass_pointClass hH hx').comp_homeomorph (cosetToTwisted H)
    (bijective_cosetToTwisted H)
  convert h1 using 1
  refine EquivariantMap.ext fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | H g => ?_
  change g • x = TwistedProduct.extendInduction (G := G) (constantPointMap x hx')
    (cosetToTwisted H (g : G ⧸ H))
  rw [cosetToTwisted_mk, TwistedProduct.extendInduction_mk]
  rfl

/-- **The transfer of the element** `x(f)` of `f : H/J → X`, for closed subgroups `J ⊂ H ⊂ G`, is an
index class of `G/J → X`, `gJ ↦ g x`. -/
theorem isIndexClass_lieTransfer_pointMap {H : Subgroup G} (hH : IsClosed (H : Set G))
    [CompactSpace H] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup H)]
    {J : Subgroup H} (hJ : IsClosed (J : Set H)) {x : X} (hx : x ∈ fixedSet J X)
    (hx' : x ∈ fixedSet (J.map H.subtype) X) :
    IsIndexClass (lieTransfer H hH (pointClass J hJ x hx))
      (OrbitComponent.pointMap (J.map H.subtype) hx') := by
  have hx₁ : ∀ h : J, h • x = x := fun h ↦ hx h h.2
  let y : TwistedProduct H (TwistedProduct J PUnit.{1}) :=
    TwistedProduct.mk (1 : G) (TwistedProduct.mk (1 : H) PUnit.unit)
  have hy : y ∈ fixedSet (J.map H.subtype) (TwistedProduct H (TwistedProduct J PUnit.{1})) := by
    rintro _ ⟨h, hh, rfl⟩
    change h.1 • (TwistedProduct.mk (1 : G) (TwistedProduct.mk (1 : H) PUnit.unit) :
      TwistedProduct H (TwistedProduct J PUnit.{1})) = _
    rw [TwistedProduct.smul_mk, mul_one]
    refine (TwistedProduct.mk_eq_mk_iff.2 ⟨h, (one_mul _).symm, ?_⟩).symm
    rw [TwistedProduct.smul_mk, mul_one]
    exact TwistedProduct.mk_eq_mk_iff.2 ⟨⟨h, hh⟩, (one_mul _).symm, rfl⟩
  let e := OrbitComponent.pointMap (J.map H.subtype) hy
  have he (g : G) : e (g : G ⧸ J.map H.subtype) =
      TwistedProduct.mk g (TwistedProduct.mk (1 : H) PUnit.unit) := by
    change g • y = _
    rw [TwistedProduct.smul_mk, mul_one]
  have he' : Function.Bijective e := by
    refine ⟨fun a b h ↦ ?_, fun z ↦ ?_⟩
    · induction a using QuotientGroup.induction_on with | H a => ?_
      induction b using QuotientGroup.induction_on with | H b => ?_
      rw [he, he] at h
      obtain ⟨k, hk, h'⟩ := TwistedProduct.mk_eq_mk_iff.1 h
      rw [TwistedProduct.smul_mk, mul_one] at h'
      obtain ⟨j, hj, -⟩ := TwistedProduct.mk_eq_mk_iff.1 h'
      refine QuotientGroup.eq.2 ⟨k, ?_, by rw [hk, inv_mul_cancel_left]; rfl⟩
      rw [hj, one_mul]
      exact j.2
    · obtain ⟨g, a, rfl⟩ := TwistedProduct.mk_surjective z
      obtain ⟨h, a, rfl⟩ := TwistedProduct.mk_surjective a
      refine ⟨((g * h : G) : G ⧸ J.map H.subtype), (he _).trans ?_⟩
      exact TwistedProduct.mk_eq_mk_iff.2 ⟨h⁻¹, by simp, by
        rw [TwistedProduct.smul_mk, inv_mul_cancel]⟩
  have h1 := (isIndexClass_lieTransfer_pointClass hH hJ hx₁).comp_homeomorph e he'
  convert h1 using 1
  refine EquivariantMap.ext fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | H g => ?_
  refine Eq.trans ?_ (congrArg (TwistedProduct.extendInduction (G := G)
    (TwistedProduct.extendInduction (G := H) (constantPointMap x hx₁))) (he g)).symm
  rw [TwistedProduct.extendInduction_mk, TwistedProduct.extendInduction_mk, one_smul]
  rfl

end LiePlusClasses

end TopComb

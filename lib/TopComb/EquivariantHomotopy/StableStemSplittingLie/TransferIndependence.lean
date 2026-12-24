module

public import TopComb.EquivariantHomotopy.WirthmullerLie.OrbitTransfer
public import TauCeti.Geometry.Lie.Exponential.Classification

/-!
# The transfer of an orbit does not depend on the choices

Let `H` be a closed subgroup of a compact Lie group `G`. The transfer
`ω₀ᴴ(X; Y) → ω₀ᴳ(X; Y)` of the orbit `G/H` (`TopComb.StableClassesOver.orbitTransferLie`) is defined
by means of a smooth structure of `G` and of a normed `H`-module `L` which is isomorphic to the
tangent representation of `G/H`. It does not depend on these choices:

* `TopComb.range_orbitDifferential_eq`: the tangent space of an orbit `G v` in a representation of
  `G` is the set of the velocities of the curves `t ↦ φ(t) v` for the continuous one-parameter
  subgroups `φ` of `G`; hence it does not depend on the smooth structure.
* `TopComb.StableClassesOver.orbitTransferLie_eq`: the transfers for two choices are equal.
* `TopComb.StableClassesOver.wirthmullerCompactLie_originMap_eq`: the same holds for the transfer
  `ω₀ᴴ(X; Y) → ω₀ᴳ(X; G₊ ∧_H Y)` with values in the induced space.
* `TopComb.StableClassesOver.mapHom_extend_wirthmullerCompactLie_originMap`: the relation of the two
  transfers.

The transfer is constructed in T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, (6.13),
p. 148, and II.8, p. 157.
-/

@[expose] public section

noncomputable section

open Set Topology Function Manifold Module TauCeti TauCeti.Lie

open scoped ContDiff Manifold

universe v

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### The tangent space of an orbit -/

section Tangent

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] (I : ModelWithCorners ℝ E M)
  (I' : ModelWithCorners ℝ E' M') [I.Boundaryless] [I'.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G]
  [ChartedSpace M' G] [LieGroup I' ∞ G] [T2Space G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]

omit [I.Boundaryless] [I'.Boundaryless] in
/-- The tangent space of an orbit for one smooth structure of `G` is contained in the tangent space
for another one. -/
theorem range_orbitDifferential_le (v : V) :
    LinearMap.range (orbitDifferential (G := G) I v) ≤
      LinearMap.range (orbitDifferential (G := G) I' v) := by
  rintro _ ⟨X, rfl⟩
  obtain ⟨Y, hY⟩ := oneParameterSubgroup_surjective (I := I') (G := G)
    (oneParameterSubgroup (I := I) X)
  refine ⟨Y, ?_⟩
  have h1 := hasDerivAt_orbitDifferential I v X
  have h2 := hasDerivAt_orbitDifferential I' v Y
  have h3 : ∀ t : ℝ, lieExp (I := I') (t • Y) = lieExp (I := I) (t • X) := fun t ↦ by
    rw [← oneParameterSubgroup_apply, ← oneParameterSubgroup_apply, hY]
  simp only [h3] at h2
  exact h2.unique h1

omit [I.Boundaryless] [I'.Boundaryless] in
/-- **The tangent space of an orbit** `G v` in a representation `V` of `G` is the same for all
smooth structures of the Lie group `G`. -/
theorem range_orbitDifferential_eq (v : V) :
    LinearMap.range (orbitDifferential (G := G) I v) =
      LinearMap.range (orbitDifferential (G := G) I' v) :=
  le_antisymm (range_orbitDifferential_le I I' v) (range_orbitDifferential_le I' I v)

omit [I.Boundaryless] in
/-- The tangent space of the orbit is the image of a complement of the Lie algebra of the isotropy
group. -/
theorem range_orbitDifferential_comp {H : Subgroup G} {v : V} (hv : ∀ g : G, g • v = v ↔ g ∈ H)
    {L : Type*} [AddCommGroup L] [Module ℝ L] {ι : L →ₗ[ℝ] LeftInvariantDerivation I G}
    (hι : IsCompl (LinearMap.range ι) (lieSubalgebraOfSubgroup (I := I) H).toSubmodule) :
    LinearMap.range (orbitDifferential I v ∘ₗ ι) =
      LinearMap.range (orbitDifferential (G := G) I v) := by
  refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
  rintro _ ⟨X, rfl⟩
  obtain ⟨_, ⟨l, rfl⟩, Z, hZ, rfl⟩ := Submodule.mem_sup.1
    (hι.sup_eq_top.symm ▸ Submodule.mem_top : X ∈ _)
  refine ⟨l, ?_⟩
  rw [map_add, (orbitDifferential_eq_zero_iff I hv Z).2 hZ, add_zero]
  rfl

end Tangent

/-! ### The maps of two tubular neighbourhoods -/

section Tubes

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {H : Subgroup G} [CompactSpace H] {L L' : Type*}
  [NormedAddCommGroup L] [DistribMulAction H L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [SMulCommClass H ℝ L]
  [NormedAddCommGroup L'] [DistribMulAction H L'] [NormedSpace ℝ L'] [FiniteDimensional ℝ L']
  [SMulCommClass H ℝ L'] {s : LocalSection H L} {s' : LocalSection H L'}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction H W] [SMulCommClass H ℝ W]
  {X Y : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] [DistribMulAction G U] [SMulCommClass G ℝ U] [ContinuousSMul G U]

omit [T2Space G] [SMulCommClass H ℝ L] [SMulCommClass H ℝ L'] [FiniteDimensional ℝ V]
  [SMulCommClass G ℝ V] [SMulCommClass G ℝ U] in
/-- The maps of the transfer for two tubular neighbourhoods agree if the neighbourhoods have the
same point `v` and the same points `v + w`, `w ∈ W`. -/
theorem OrbitTube.orbitMap_congr (T : OrbitTube s V W) (T' : OrbitTube s' V W)
    (hp : T'.point = T.point) (hT : ∀ w, T'.sum (0, w) = T.sum (0, w))
    (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
      (RepSuspension H U (resFix H hy₀)) Smash.base Smash.base) :
    T'.orbitMap hx₀ hy₀ f = T.orbitMap hx₀ hy₀ f := by
  have hs : ∀ w, T'.slice w = T.slice w := fun w ↦ by rw [slice, slice, hp, hT]
  refine Smash.map_ext fun a z ↦ ?_
  rcases T.tube_cases (B := X) a with ⟨g, w, hw, rfl⟩ | ⟨h, -⟩
  · refine Eq.trans ?_ (T.orbitMap_mk hx₀ hy₀ f g hw.le z).symm
    rw [← hs]
    refine (T'.orbitMap_mk hx₀ hy₀ f g hw.le z).trans ?_
    refine congrArg (fun b ↦ Smash.mk (g • b) (g • (ofRes H hy₀ U).1 (f.1
      ((toRes H hx₀ U).1 (g⁻¹ • z))))) ?_
    cases ballExpand w with
    | infty => rfl
    | coe w => exact congrArg _ (hT w)
  · refine (T'.orbitMap_of_forall_ne hx₀ hy₀ f (fun g w hw ↦ ?_) z).trans
      (T.orbitMap_of_forall_ne hx₀ hy₀ f h z).symm
    rw [hs]
    exact h g w hw

end Tubes

/-! ### Independence -/

namespace StableClassesOver

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {I : ModelWithCorners ℝ E M}
  {I' : ModelWithCorners ℝ E' M'} [I.Boundaryless] [I'.Boundaryless]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [ChartedSpace M' G] [LieGroup I' ∞ G] [T2Space G] [CompactSpace G]
  {H : Subgroup G} [CompactSpace H] {hH hH' : IsClosed (H : Set G)} {L L' : Type*}
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction H L]
  [SMulCommClass H ℝ L] {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H}
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [FiniteDimensional ℝ L'] [DistribMulAction H L']
  [SMulCommClass H ℝ L'] {θ' : L' ≃ₗ[ℝ] Subgroup.QuotientModelSpace I' H}
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀}
  (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
  (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l)
  (hL' : ∀ (h : H) (l : L'), ‖h • l‖ = ‖l‖)
  (hθ' : letI := cosetIsotropyAction I' hH'; ∀ (h : H) l, θ' (h • l) = h • θ' l)

/-- **Independence of the transfer of the choices**: the transfer `ω₀ᴴ(X; Y) → ω₀ᴳ(X; Y)` of the
orbit `G/H` is the same for all smooth structures of the compact Lie group `G`, all normed
`H`-modules `L` and all isomorphisms of `L` with the tangent representation of `G/H`. -/
theorem orbitTransferLie_eq {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀} :
    (orbitTransferLie hL hθ : StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀)
      (resFix H hy₀) →+ StableClassesOver (AdmissibleReps.continuous G) hx₀ hy₀) =
        orbitTransferLie hL' hθ' := by
  obtain ⟨ι, hι⟩ := exists_isTangentLift θ hθ
  obtain ⟨ι', hι'⟩ := exists_isTangentLift θ' hθ'
  obtain ⟨V, hV, v, hv⟩ := exists_complexRep_isotropy I hH
  have := V.smulCommClass_real
  have : ContinuousSMul G V := AdmissibleReps.mem_continuous_iff.1 hV
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  obtain ⟨W, _, _, _, _, _, hW, j, hj, hjH, hjc⟩ :=
    exists_normal_representation (V := V) hι.map_smul hv
  have h1 : LinearMap.range (orbitDifferential I' v ∘ₗ ι') =
      LinearMap.range (orbitDifferential I v ∘ₗ ι) := by
    rw [range_orbitDifferential_comp I hv hι.isCompl.2,
      range_orbitDifferential_comp I' hv hι'.isCompl.2, range_orbitDifferential_eq I I']
  obtain ⟨r₀, hr₀, h⟩ := exists_orbitTube_lieExp hL hι.map_smul hι.isCompl.1 hι.isCompl.2 hv hW j hj
    hjH hjc
  obtain ⟨r₀', hr₀', h'⟩ := exists_orbitTube_lieExp hL' hι'.map_smul hι'.isCompl.1 hι'.isCompl.2 hv
    hW j hj hjH (by rw [h1]; exact hjc)
  have hr : 0 < min r₀ r₀' := lt_min hr₀ hr₀'
  obtain ⟨s, hs, T, hT, hTs⟩ := h _ hr (min_le_left _ _)
  obtain ⟨s', hs', T', hT', hTs'⟩ := h' _ hr (min_le_right _ _)
  have hst : IsTangentSection I hH θ s := ⟨ι, hι, _, hr, hs⟩
  have hst' : IsTangentSection I' hH' θ' s' := ⟨ι', hι', _, hr, hs'⟩
  refine AddMonoidHom.ext fun z ↦ ?_
  obtain ⟨U, hU, c, rfl⟩ := exists_res_eq (AdmissibleReps.isCofinalAlong_continuous hH)
    (continuous_le_comap_subtype H) z
  have : ContinuousSMul G U := AdmissibleReps.mem_continuous_iff.1 hU
  have : FiniteDimensional ℝ U := FiniteDimensional.complexToReal U
  induction c using Quotient.inductionOn with
  | h f =>
  refine (orbitTransferLie_stableClassOver hL hθ hst hV T hU f).trans (Eq.trans ?_
    (orbitTransferLie_stableClassOver hL' hθ' hst' hV T' hU f).symm)
  have h2 : ∀ f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
      (RepSuspension H U (resFix H hy₀)) Smash.base Smash.base,
      T'.orbitMap hx₀ hy₀ f = T.orbitMap hx₀ hy₀ f := by
    refine T.orbitMap_congr T' (hT'.trans hT.symm) fun w ↦ ?_
    rw [hTs, hTs', map_zero, map_zero, map_zero, map_zero]
  exact congrArg (fun F ↦ stableClassOver (AdmissibleReps.prod_mem hV hU)
    (assocClasses (.mk F))) (h2 f).symm

/-- The transfer with values in `ω₀ᴳ(X; G₊ ∧_H Q)` for a pointed `H`-space `Q`, followed by the map
`[g, q] ↦ g f(q)` of a pointed `H`-map `f : Q → Y` to a `G`-space `Y`, is the transfer
`ω₀ᴴ(X; Y) → ω₀ᴳ(X; Y)` of the image under `f`. -/
theorem mapHom_extend_wirthmullerCompactLie_originMap {Q Y : Type*} [TopologicalSpace Q]
    [MulAction H Q] [ContinuousSMul H Q] {q₀ : Q} {hq₀ : ∀ h : H, h • q₀ = q₀} [TopologicalSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)
    (f : PointedEquivariantMap H Q Y q₀ y₀)
    (z : StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) hq₀) :
    (mapHom (.id G x₀) (PointedInduced.extend hy₀ f) (wirthmullerCompactLie hL hθ
      (mapHom (.id H x₀) (originMap L hq₀) z) : StableClassesOver (AdmissibleReps.continuous G) hx₀
        (PointedInduced.smul_base (H := H) (x₀ := q₀))) :
          StableClassesOver (AdmissibleReps.continuous G) hx₀ hy₀) =
      orbitTransferLie hL hθ (mapHom (.id H x₀) f z :
        StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (resFix H hy₀)) := by
  have h1 := wirthmullerCompactLie_mapHom (hx₀ := hx₀) (hx₀' := hx₀) (hy₀ := hq₀)
    (hy₀' := resFix H hy₀) hL hθ (.id G x₀) f (mapHom (.id H x₀) (originMap L hq₀) z)
  have h2 : (PointedInduced.act H hy₀).comp (InducedSpace.inducedMap (G := G) f) =
      PointedInduced.extend hy₀ f := by
    refine Subtype.ext (EquivariantMap.ext fun x ↦ ?_)
    obtain ⟨⟨g, y⟩, rfl⟩ := PointedInduced.exists_mk_eq x
    refine (congrArg (PointedInduced.act H hy₀).1 (InducedSpace.inducedMap_mk f g y)).trans ?_
    exact (PointedInduced.act_mk hy₀ g _).trans (PointedInduced.extend_apply hy₀ f g y).symm
  have h3 : (mapHom (.id H x₀) (originMap L (resFix H hy₀))
      (mapHom (.id H x₀) f z : StableClassesOver (AdmissibleReps.continuous H)
        (resFix H hx₀) (resFix H hy₀)) :
          StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀)
            (suspBase L (resFix H hy₀))) =
      mapHom ((PointedEquivariantMap.id G x₀).res H) (repSmashMap hq₀ (resFix H hy₀) L f)
          (mapHom (.id H x₀) (originMap L hq₀) z : StableClassesOver
            (AdmissibleReps.continuous H) (resFix H hx₀) (suspBase L hq₀)) := by
    rw [mapHom_mapHom, mapHom_mapHom, originMap_comp L hq₀ (resFix H hy₀) f]
    rfl
  refine Eq.symm ((orbitTransferLie_apply hL hθ _).trans ?_)
  rw [h3]
  refine (congrArg (mapHom (.id G x₀) (PointedInduced.act H hy₀)) h1).trans ?_
  generalize (wirthmullerCompactLie hL hθ (mapHom (.id H x₀) (originMap L hq₀) z) :
    StableClassesOver (AdmissibleReps.continuous G) hx₀ PointedInduced.smul_base) = w
  refine (mapHom_mapHom _ _ _ _ w).trans ?_
  rw [h2]
  rfl

/-- The transfer with values in `ω₀ᴳ(X; G₊ ∧_H Y)` for a pointed `H`-space `Y` in terms of the
transfer for the pointed `G`-space `G₊ ∧_H Y` and of the map `Y → G₊ ∧_H Y`, `y ↦ [e, y]`. -/
theorem wirthmullerCompactLie_originMap {Y : Type*} [TopologicalSpace Y] [MulAction H Y]
    [ContinuousSMul H Y] {y₀ : Y} {hy₀ : ∀ h : H, h • y₀ = y₀}
    (z : StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) hy₀) :
    (wirthmullerCompactLie hL hθ (mapHom (.id H x₀) (originMap L hy₀) z) :
      StableClassesOver (AdmissibleReps.continuous G) hx₀ PointedInduced.smul_base) =
      orbitTransferLie hL hθ (mapHom (.id H x₀) (InducedSpace.unit y₀) z :
        StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀)
          (resFix H PointedInduced.smul_base)) := by
  refine Eq.trans ?_ (mapHom_extend_wirthmullerCompactLie_originMap hL hθ
    PointedInduced.smul_base (InducedSpace.unit y₀) z)
  have h : PointedInduced.extend PointedInduced.smul_base
      (InducedSpace.unit (G := G) (H := H) y₀) = .id G PointedInduced.base := by
    refine Subtype.ext (EquivariantMap.ext fun x ↦ ?_)
    obtain ⟨⟨g, y⟩, rfl⟩ := PointedInduced.exists_mk_eq x
    refine (PointedInduced.extend_apply PointedInduced.smul_base _ g y).trans ?_
    exact (PointedInduced.smul_mk g 1 y).trans (by rw [mul_one]; rfl)
  rw [h]
  exact (DFunLike.congr_fun mapHom_id _).symm

/-- **Independence of the transfer** with values in `ω₀ᴳ(X; G₊ ∧_H Y)` of the choices. -/
theorem wirthmullerCompactLie_originMap_eq {Y : Type*} [TopologicalSpace Y] [MulAction H Y]
    [ContinuousSMul H Y] {y₀ : Y} {hy₀ : ∀ h : H, h • y₀ = y₀}
    (z : StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) hy₀) :
    (wirthmullerCompactLie hL hθ (mapHom (.id H x₀) (originMap L hy₀) z) :
      StableClassesOver (AdmissibleReps.continuous G) hx₀ PointedInduced.smul_base) =
      wirthmullerCompactLie hL' hθ' (mapHom (.id H x₀) (originMap L' hy₀) z) := by
  rw [wirthmullerCompactLie_originMap, wirthmullerCompactLie_originMap,
    orbitTransferLie_eq hL hθ hL' hθ']

end StableClassesOver

end TopComb

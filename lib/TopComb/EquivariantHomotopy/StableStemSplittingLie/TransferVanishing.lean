module

public import TopComb.EquivariantHomotopy.StableStemSplittingLie.TransferConjugation

/-!
# Vanishing of the transfer of orbits with infinite Weyl group

Let `H` be a closed subgroup of a compact Lie group `G` such that `NH/H` is infinite.

* `TopComb.exists_fixed_tangent_ne_zero`: the tangent representation `L` of `G/H` has a fixed vector
  different from `0`, namely the image of a vector which is tangent to `NH` and not to `H`.
* `TopComb.StableClassesOver.orbitTransferLie_eq_zero`: the transfer `ω₀ᴴ(X; Y) → ω₀ᴳ(X; Y)` of
  the orbit `G/H` is zero. The inclusion `Y → S^L ∧ Y` of the origin is homotopic to the constant
  map along the ray of the fixed vector.
* `TopComb.StableClassesOver.orbitPointClass_eq_zero`: the classes of the points of `Y^H` in
  `ω₀ᴳ(S⁰; Y)` are zero.

Therefore the elements `x(f)`, `f : G/H → X`, of Exercise 7 of II.(8.13), p. 160, of T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, are zero for infinite `NH/H`; compare II.(8.2), p. 156.
-/

@[expose] public section

noncomputable section

open Set Topology Function Manifold Module TauCeti TauCeti.Lie

open scoped ContDiff Manifold

universe u v

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G]

omit [I.Boundaryless] in
/-- If closed subgroups `H ≤ K` have the same Lie algebra, then `H` is open in `K`. -/
theorem isOpen_subgroupOf_of_lieSubalgebra_le {H K : Subgroup G} (hK : IsClosed (K : Set G))
    (hH : IsClosed (H : Set G))
    (h : lieSubalgebraOfSubgroup (I := I) K ≤ lieSubalgebraOfSubgroup (I := I) H) :
    IsOpen (H.subgroupOf K : Set K) := by
  obtain ⟨U, hU, h1⟩ :=
    exists_mem_nhds_one_iff_exists_mem_lieSubalgebraOfSubgroup_and_lieExp_eq_of_isClosed (I := I) hK
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h2 : ContinuousAt (Subtype.val : K → G) 1 := continuous_subtype_val.continuousAt
  refine Filter.mem_of_superset (h2.preimage_mem_nhds hU) fun k hk ↦ ?_
  obtain ⟨X, hX, hx⟩ := (h1 k hk).1 k.2
  refine Subgroup.mem_subgroupOf.2 ?_
  rw [← hx]
  exact lieExp_mem_of_mem_lieSubalgebraOfSubgroup hH (h hX)

/-- **Fixed tangent vectors**: if `NH/H` is infinite, for a closed subgroup `H` of a compact Lie
group `G`, then the tangent representation of `G/H` has a fixed vector different from `0`. -/
theorem exists_fixed_tangent_ne_zero [CompactSpace G] {H : Subgroup G}
    {hH : IsClosed (H : Set G)} [Infinite (NormalizerQuotient H)] {L : Type*} [NormedAddCommGroup L]
    [NormedSpace ℝ L] [DistribMulAction H L] {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H}
    (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l) :
    ∃ l : L, l ≠ 0 ∧ ∀ h : H, h • l = l := by
  have hN := Subgroup.isClosed_normalizer hH
  obtain ⟨X, hXN, hXH⟩ : ∃ X ∈ lieSubalgebraOfSubgroup (I := I) (Subgroup.normalizer (H : Set G)),
      X ∉ lieSubalgebraOfSubgroup (I := I) H := by
    by_contra! h
    have h1 := isOpen_subgroupOf_of_lieSubalgebra_le I hN hH h
    have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
      isCompact_iff_compactSpace.1 hN.isCompact
    have h2 := Subgroup.quotient_finite_of_isOpen _ h1
    exact not_finite_iff_infinite.2 (inferInstance : Infinite (NormalizerQuotient H)) h2
  let _ := cosetIsotropyAction I hH
  refine ⟨θ.symm (cosetDifferential I hH X), fun h ↦ hXH ?_, fun h ↦ θ.injective ?_⟩
  · refine (cosetDifferential_eq_zero_iff I hH X).1 ?_
    exact θ.symm.injective (h.trans (map_zero θ.symm).symm)
  · obtain ⟨V, hV, v, hv⟩ := exists_complexRep_isotropy I hH
    have := V.smulCommClass_real
    have : ContinuousSMul G V := AdmissibleReps.mem_continuous_iff.1 hV
    have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
    rw [hθ, θ.apply_symm_apply, ← cosetDifferential_Ad, ← sub_eq_zero, ← map_sub,
      cosetDifferential_eq_zero_iff, ← orbitDifferential_eq_zero_iff I hv, map_sub, sub_eq_zero,
      orbitDifferential_Ad I ((hv _).2 h.2)]
    have h1 := (actionHom G V (h : G)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_orbitDifferential I v X)
    refine h1.unique ((hasDerivAt_orbitDifferential I v X).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_))
    have h3 : lieExp (I := I) (t • X) ∈ Subgroup.normalizer (H : Set G) :=
      lieExp_mem_of_mem_lieSubalgebraOfSubgroup hN (Submodule.smul_mem _ t hXN)
    change (h : G) • lieExp (I := I) (t • X) • v = lieExp (I := I) (t • X) • v
    rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul, hv]
    exact (Subgroup.mem_normalizer_iff''.1 h3 h).1 h.2

end Tangent

section Origin

variable {H : Type*} [Group H] {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [FiniteDimensional ℝ L] [DistribMulAction H L] [SMulCommClass H ℝ L]
  {Y : Type*} [TopologicalSpace Y] [MulAction H Y] {y₀ : Y} (hy₀ : ∀ h : H, h • y₀ = y₀)

omit [FiniteDimensional ℝ L] in
/-- If the representation `L` has a fixed vector `l ≠ 0`, then the inclusion of the origin
`Y → S^L ∧ Y` is homotopic to the constant map, by the homotopy along the ray of `l`. -/
theorem originMap_homotopic_const {l : L} (hl : l ≠ 0) (hf : ∀ h : H, h • l = l) :
    PointedEquivariantHomotopic (originMap L hy₀)
      (.const y₀ (suspBase L hy₀)) := by
  have hc : Continuous fun t : unitInterval ↦ fracPoint (1 - (t : ℝ)) ((t : ℝ) • l) := by
    refine continuous_fracPoint (by fun_prop) (by fun_prop) fun t ht ↦ smul_ne_zero ?_ hl
    exact (one_pos.trans_le (sub_nonpos.1 ht)).ne'
  refine ⟨⟨⟨⟨fun p ↦ Smash.mk (fracPoint (1 - (p.1 : ℝ)) ((p.1 : ℝ) • l)) p.2, ?_⟩, ?_, ?_⟩, ?_⟩,
    fun t ↦ Smash.mk_right _⟩
  · exact Collapse.continuous_mk.comp ((hc.comp continuous_fst).prodMk continuous_snd)
  · intro y
    refine congrArg (fun a ↦ (Smash.mk a y : RepSuspension H L hy₀)) ?_
    change fracPoint (1 - (0 : ℝ)) ((0 : ℝ) • l) = _
    rw [sub_zero, zero_smul, fracPoint_one]
  · intro y
    refine (congrArg (fun a ↦ (Smash.mk a y : RepSuspension H L hy₀)) ?_).trans (Smash.mk_left y)
    exact fracPoint_of_nonpos (sub_self (1 : ℝ)).le _
  · intro t h y
    refine congrArg (fun a ↦ (Smash.mk a (h • y) : RepSuspension H L hy₀)) ?_
    change fracPoint (1 - (t : ℝ)) ((t : ℝ) • l) = h • fracPoint (1 - (t : ℝ)) ((t : ℝ) • l)
    rw [← fracPoint_smul, smul_comm h (t : ℝ) l, hf]

end Origin

/-! ### The transfer -/

namespace StableClassesOver

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {H : Subgroup G} [CompactSpace H]
  [Infinite (NormalizerQuotient H)] {hH : IsClosed (H : Set G)} {L : Type*} [NormedAddCommGroup L]
  [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction H L] [SMulCommClass H ℝ L]
  {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H} (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
  (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l)

omit [CompactSpace H] [FiniteDimensional ℝ L] in
include hθ in
/-- If `NH/H` is infinite, the inclusion `Y → S^L ∧ Y` of the origin in the one-point
compactification of the tangent representation of `G/H` induces zero on stable classes. -/
theorem mapHom_originMap_eq_zero {X : Type*} [TopologicalSpace X] [MulAction H X]
    {x₀ : X} {hx₀ : ∀ h : H, h • x₀ = x₀} {Y : Type*} [TopologicalSpace Y] [MulAction H Y]
    {y₀ : Y} {hy₀ : ∀ h : H, h • y₀ = y₀}
    (z : StableClassesOver (AdmissibleReps.continuous H) hx₀ hy₀) :
    (mapHom (.id H x₀) (originMap L hy₀) z :
      StableClassesOver (AdmissibleReps.continuous H) hx₀ (suspBase L hy₀)) = 0 := by
  obtain ⟨l, hl, hf⟩ := exists_fixed_tangent_ne_zero I hθ
  rw [mapHom_congr (.refl _) (originMap_homotopic_const hy₀ hl hf), mapHom_const_right]
  exact AddMonoidHom.zero_apply z

variable {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀}

/-- **The transfer of an orbit with infinite Weyl group is zero**: if `NH/H` is infinite, then the
transfer `ω₀ᴴ(X; Y) → ω₀ᴳ(X; Y)` of the orbit `G/H` is zero. -/
theorem orbitTransferLie_eq_zero
    (z : StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (resFix H hy₀)) :
    (orbitTransferLie hL hθ z : StableClassesOver (AdmissibleReps.continuous G) hx₀ hy₀) = 0 := by
  rw [orbitTransferLie_apply, mapHom_originMap_eq_zero hθ, map_zero, map_zero]

/-- **The classes of points with infinite Weyl group are zero**: if `NH/H` is infinite and
`y ∈ Y^H`, then the class of `y` in `ω₀ᴳ(S⁰; Y)`, which is the element `x(f)` of the map
`f : G/H → Y`, `gH ↦ g y`, is zero. -/
theorem orbitPointClass_eq_zero (y : Y) (hy : ∀ h : H, h • y = y) :
    orbitPointClass.{u} hL hθ hy₀ y hy = 0 :=
  orbitTransferLie_eq_zero hL hθ _

end StableClassesOver

end TopComb

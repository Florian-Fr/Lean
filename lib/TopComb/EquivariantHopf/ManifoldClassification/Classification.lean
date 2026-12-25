module

public import TopComb.EquivariantHopf.ExtensionClasses.RelativeDegrees
public import TopComb.EquivariantHopf.ManifoldClassification.SphereTargets
public import TopComb.TransformationGroups.LinearOrbitSpace
public import Mathlib.Topology.Separation.Connected

/-!
# Equivariant maps of manifolds to unit spheres: classification by degrees

Let a finite group `G` act locally linearly on a compact space `M` with a `G`-CW structure `K`, let
`S` be the unit sphere of an orthogonal representation `V`, and let `A` be a closed invariant subset
of `M`. For the isotropy groups `H` of the points outside `A` let `M^H` be connected, let
`dim M^H ≤ dim S^H`, and let `dim S^H ≥ 1`. For the groups `H` with `dim M^H = dim S^H` the sets
`M^H` are closed oriented manifolds.

For such an `H` the condition (5.25) of Kushkuley and Balanov says that the homomorphism
`𝔥ⁿ_{W(H)}(M^H, M^{>H}; πₙ(S^H)) → Hⁿ(M^H; ℤ)`, `n = dim M^H`, is injective
(`TopComb.OrbitDegree.TopDegreeCondition`).

* `TopComb.OrbitDegree.topDegreeCondition_iff`: the condition holds for `H` if and only if two
  `W(H)`-maps `M^H → S^H` which agree on `M^{>H}` and have the same degree are `W(H)`-homotopic
  relative to `M^{>H}`.
* `TopComb.OrbitDegree.equivariantHomotopicRel_iff_deg_eq`: if the condition holds for all isotropy
  groups `H` of points outside `A` with `dim M^H = dim S^H`, two `G`-maps `M → S` which agree on `A`
  are `G`-homotopic if and only if they have the same degrees on the sets `M^H` for these `H`. The
  homotopy can be chosen to be constant on the points of `M` whose orbit types do not occur outside
  `A`.

A. Kushkuley, Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, Theorem 5.5(d)
(1996).
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace unitInterval

namespace TopComb.OrbitDegree

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {M V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [MulAction G (sphere (0 : V) 1)]
  [ContinuousSMul G (sphere (0 : V) 1)] {H : Subgroup G}

variable (ρ) in
/-- **The condition (5.25)** for a subgroup `H` and maps from `M` to the unit sphere `S` of `V`: if
`dim S^H = n ≥ 1` and `M^H` has at most the dimension `n`, the homomorphism
`𝔥ⁿ_{W(H)}(M^H, M^{>H}; πₙ(S^H)) → Hⁿ(M^H; ℤ)` is injective. -/
def TopDegreeCondition (K : RelGCWComplex.{0, 0} G (univ : Set M) ∅) (H : Subgroup G) : Prop :=
  ∀ (q : ℕ) (_ : finrank ℝ (fixedVec ρ H) = q + 2)
    (hdim : fixedPoints H M ⊆ fixedAbove H M ∪ K.skeletonLT (q + 2))
    (o : CohomologyOrientation (fixedPoints H (sphere (0 : V) 1)) (q + 1)),
      OrbitInjective K (isClosed_discrete _) inferInstance hdim o

omit [Finite G] [DiscreteTopology G] [ContinuousSMul G (sphere (0 : V) 1)] [ContinuousSMul G M]
  [TopologicalSpace G] [MulAction G (sphere (0 : V) 1)] in
theorem FixedRow.coveringDim_eq [MetrizableSpace M] (r : FixedRow ρ M H) :
    coveringDim (fixedPoints H M) = (r.m + 1 : ℕ) := by
  have := r.connectedSpace
  have : MetrizableSpace (fixedSubMulAction H M) :=
    (IsEmbedding.subtypeVal (p := (· ∈ fixedSubMulAction H M))).metrizableSpace
  rw [(fixedPointsEquivFixedSubMulAction M H).coveringDim_congr,
    coveringDim_eq_of_forall_isLocallyEuclideanAt (isLocallyEuclideanAt_of_chartedSpace (E := r.E)),
    r.finrank_eq]

omit [Finite G] [DiscreteTopology G] in
theorem fixedPoints_subset_of_coveringDim_eq (K : RelGCWComplex.{0, 0} G (univ : Set M) ∅) {q : ℕ}
    (h : coveringDim (fixedPoints H M) = (q + 1 : ℕ)) :
    fixedPoints H M ⊆ fixedAbove H M ∪ K.skeletonLT (q + 2) := by
  refine (K.fixedPoints_subset_of_hasCoveringDimLE (coveringDim_le_iff.1 h.le)).trans ?_
  rw [empty_union]
  exact subset_union_right

section Condition

variable [FiniteDimensional ℝ V] (hρ : ∀ (g : G) (x : sphere (0 : V) 1),
  ((g • x : sphere (0 : V) 1) : V) = ρ g x) (K : RelGCWComplex.{0, 0} G (univ : Set M) ∅)

include hρ

/-- The injectivity in the condition (5.25) in terms of maps. -/
theorem orbitInjective_iff_homotopicRel {q : ℕ} (hq : finrank ℝ (fixedVec ρ H) = q + 2)
    (hdim : fixedPoints H M ⊆ fixedAbove H M ∪ K.skeletonLT (q + 2))
    (o : CohomologyOrientation (fixedPoints H (sphere (0 : V) 1)) (q + 1))
    (φ : GMap G M (sphere (0 : V) 1)) :
    OrbitInjective K (isClosed_discrete _) inferInstance hdim o ↔
      ∀ f g : C(fixedPoints H M, fixedPoints H (sphere (0 : V) 1)),
        (∀ (w : NormalizerQuotient H) x, f (w • x) = w • f x) →
        (∀ (w : NormalizerQuotient H) x, g (w • x) = w • g x) →
        EqOn f g ((↑) ⁻¹' fixedAbove H M) →
        integralPullback f (q + 1) o.generator = integralPullback g (q + 1) o.generator →
          EquivariantHomotopicRel (NormalizerQuotient H) f g ((↑) ⁻¹' fixedAbove H M) :=
  have := nonempty_fixedPoints_sphere hρ (hq.ge.trans' (Nat.succ_pos _))
  (closedOrbitComplex K (isClosed_discrete _)).absoluteForgetClass_injective_iff_homotopicRel
    (univ_subset_closedOrbitComplex K _ hdim) (cyclicTarget_fixedPoints_sphere hρ hq) o
    (CellExtensionAssumptions.stabilizer_closedOrbitComplex H)
    ⟨φ.fixed H, fixedPointsMap_smul φ.1 φ.2 H⟩

variable [CompactSpace M] [MetrizableSpace M]

omit [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G M] [Finite G]
  [ContinuousSMul G (sphere (0 : V) 1)] [MetrizableSpace M] K in
/-- Degrees and classes, for a generator in the degree `dim V^H - 1`. -/
theorem FixedRow.mapDeg_eq_iff_of_finrank [ContinuousConstSMul G M] (r : FixedRow ρ M H) {q : ℕ}
    (hq : finrank ℝ (fixedVec ρ H) = q + 2)
    (o : CohomologyOrientation (fixedPoints H (sphere (0 : V) 1)) (q + 1))
    (f g : C(fixedPoints H M, fixedPoints H (sphere (0 : V) 1))) :
    r.mapDeg hρ f = r.mapDeg hρ g ↔
      integralPullback f (q + 1) o.generator = integralPullback g (q + 1) o.generator := by
  obtain rfl : q = r.m := by
    have : finrank ℝ (fixedVec ρ H) = r.m + 2 := r.fact.out
    omega
  exact r.mapDeg_eq_iff hρ o f g

/-- **The condition (5.25) and degrees.** Suppose that there is a `G`-map from `M` to the unit
sphere `S` of `V`. For a subgroup `H` for which `M^H` is a closed connected oriented manifold of the
dimension of `S^H`, the condition (5.25) holds if and only if two `W(H)`-maps `M^H → S^H` which
agree on `M^{>H}` and have the same degree are `W(H)`-homotopic relative to `M^{>H}`. -/
theorem topDegreeCondition_iff (r : FixedRow ρ M H) (φ : GMap G M (sphere (0 : V) 1)) :
    TopDegreeCondition ρ K H ↔
      ∀ f g : C(fixedPoints H M, fixedPoints H (sphere (0 : V) 1)),
        (∀ (w : NormalizerQuotient H) x, f (w • x) = w • f x) →
        (∀ (w : NormalizerQuotient H) x, g (w • x) = w • g x) →
        EqOn f g ((↑) ⁻¹' fixedAbove H M) → r.mapDeg hρ f = r.mapDeg hρ g →
          EquivariantHomotopicRel (NormalizerQuotient H) f g ((↑) ⁻¹' fixedAbove H M) := by
  have hq : finrank ℝ (fixedVec ρ H) = r.m + 2 := r.fact.out
  constructor
  · intro h f g hf hg he hd
    obtain ⟨o⟩ := (cyclicTarget_fixedPoints_sphere hρ hq).nonempty_cohomologyOrientation
    exact (orbitInjective_iff_homotopicRel hρ K hq _ o φ).mp
      (h r.m hq (fixedPoints_subset_of_coveringDim_eq K r.coveringDim_eq) o) f g hf hg he
        ((r.mapDeg_eq_iff hρ o f g).mp hd)
  · intro h q hq' hdim o
    obtain rfl : q = r.m := by omega
    refine (orbitInjective_iff_homotopicRel hρ K hq hdim o φ).mpr fun f g hf hg he hd => ?_
    exact h f g hf hg he ((r.mapDeg_eq_iff hρ o f g).mpr hd)

end Condition

section Point

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G M] in
/-- A connected fixed set of dimension `0` is a point. -/
theorem subsingleton_fixedPoints_of_coveringDim [CompactSpace M] (hM : IsLocallyLinear G M)
    (hH : IsPreconnected (fixedSubMulAction H M : Set M))
    (hd : coveringDim (fixedPoints H M) ≤ 0) : Subsingleton (fixedPoints H M) := by
  have : MetrizableSpace M := hM.metrizableSpace
  have : PreconnectedSpace (fixedSubMulAction H M) := isPreconnected_iff_preconnectedSpace.mp hH
  have h (x : fixedSubMulAction H M) : IsOpen ({x} : Set (fixedSubMulAction H M)) := by
    obtain ⟨T, _, _, _, τ, -⟩ := hM (x : M)
    let χ := τ.restrict fun k hk => x.2 k hk
    have h₁ := coveringDim_fixed_eq hM hH χ
    rw [← (fixedPointsEquivFixedSubMulAction M H).coveringDim_congr] at h₁
    have h₂ : finrank ℝ χ.fix = 0 := by
      rw [h₁] at hd
      exact Nat.le_zero.mp (by exact_mod_cast hd)
    have h₃ := χ.isLocallyEuclideanAt
    rw [h₂] at h₃
    exact TopComb.IsLocallyEuclideanAt.isOpen_singleton h₃
  have : DiscreteTopology (fixedSubMulAction H M) := discreteTopology_iff_isOpen_singleton.mpr h
  have : Subsingleton (fixedSubMulAction H M) := PreconnectedSpace.trivial_of_discrete
  exact (fixedPointsEquivFixedSubMulAction M H).toEquiv.subsingleton

end Point

section Classification

variable [CompactSpace M] [FiniteDimensional ℝ V] (hρ : ∀ (g : G) (x : sphere (0 : V) 1),
  ((g • x : sphere (0 : V) 1) : V) = ρ g x) (K : RelGCWComplex.{0, 0} G (univ : Set M) ∅)

include hρ

omit K [CompactSpace M] [Finite G] [TopologicalSpace G] [DiscreteTopology G] [T2Space M]
  [ContinuousSMul G M] [ContinuousSMul G (sphere (0 : V) 1)] [FiniteDimensional ℝ V] in
/-- If `dim M^H < dim S^H` and `H` contributes to the equivariant Hopf theorem, then `S^H` is a
circle. -/
theorem finrank_eq_two_of_mem_relativeWeylSupport {E : Set M}
    (h2 : 2 ≤ finrank ℝ (fixedVec ρ H))
    (hd : coveringDim (fixedPoints H M) ≠ (finrank ℝ (fixedVec ρ H) - 1 : ℕ))
    (hH : H ∈ relativeWeylSupport E (sphere (0 : V) 1) (fun H ↦ hopfIndex M ρ H + 1)) :
    finrank ℝ (fixedVec ρ H) = 2 := by
  by_contra h
  obtain ⟨y, hy⟩ := hH.2.1
  refine not_subsingleton_iff_nontrivial.mpr hy
    (subsingleton_homotopyGroup_fixedPoints_sphere hρ (k := hopfIndex M ρ H + 1) ?_ y)
  rw [hopfIndex, ite_eq_right hd]
  omega

omit K [CompactSpace M] [ContinuousSMul G (sphere (0 : V) 1)] [FiniteDimensional ℝ V] in
/-- If `M^H` is a point with isotropy group `H` and `S^H` is a circle, all maps `M^H → S^H` are
homotopic. -/
theorem homotopicRel_of_subsingleton {A : Set M} (h2 : finrank ℝ (fixedVec ρ H) = 2)
    (hH : H ∈ isotropyTypesOff G A) [Subsingleton (fixedPoints H M)]
    (f g : C(fixedPoints H M, fixedPoints H (sphere (0 : V) 1))) :
    EquivariantHomotopicRel (NormalizerQuotient H) f g ((↑) ⁻¹' fixedAbove H M) := by
  obtain ⟨x, -, hx⟩ := hH
  have hxH : x ∈ fixedPoints H M := fun h => hx.ge h.2
  have hx₀ : (⟨x, hxH⟩ : fixedPoints H M) ∉ ((↑) ⁻¹' fixedAbove H M : Set (fixedPoints H M)) :=
    fun h => h.2 hx
  have hW (w : NormalizerQuotient H) : w = 1 := by
    have h := CellExtensionAssumptions.stabilizer_closedOrbitComplex H _ hx₀
    have h' : w ∈ stabilizer (NormalizerQuotient H) (⟨x, hxH⟩ : fixedPoints H M) :=
      Subsingleton.elim _ _
    rwa [h, Subgroup.mem_bot] at h'
  have : PathConnectedSpace (fixedPoints H (sphere (0 : V) 1)) := by
    have h : PathConnectedSpace (sphere (0 : fixedVec ρ H) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
        have : FiniteDimensional ℝ (fixedVec ρ H) := .of_finrank_pos (by omega)
        rw [← finrank_eq_rank, h2]
        exact_mod_cast one_lt_two) 0 zero_le_one)
    exact (fixedPointsSphereEquiv hρ H).symm.surjective.pathConnectedSpace
      (fixedPointsSphereEquiv hρ H).symm.continuous
  let γ := PathConnectedSpace.somePath (f ⟨x, hxH⟩) (g ⟨x, hxH⟩)
  refine ⟨⟨⟨fun p => γ p.1, by fun_prop⟩, fun y => ?_, fun y => ?_⟩, fun w t u => ?_, fun t b hb =>
    absurd hb (Subsingleton.elim b ⟨x, hxH⟩ ▸ hx₀)⟩
  · rw [Subsingleton.elim y ⟨x, hxH⟩]
    exact γ.source
  · rw [Subsingleton.elim y ⟨x, hxH⟩]
    exact γ.target
  · rw [hW w, one_smul, one_smul]

/-- The condition for the relative equivariant Hopf theorem for the pair `(M, A')`, where `A'` is
the set of the points whose orbit types do not occur outside `A`. -/
theorem relativeOrbitDegreeInjective_otherTypes (hM : IsLocallyLinear G M) {A : Set M}
    (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A) (hE : K.IsSubcomplex (otherTypes G A) ∅)
    (hconn : ∀ H ∈ isotropyTypesOff G A, IsPreconnected (fixedSubMulAction H M : Set M))
    (h2 : ∀ H ∈ isotropyTypesOff G A, 2 ≤ finrank ℝ (fixedVec ρ H))
    (hd : ∀ H ∈ isotropyTypesOff G A,
      coveringDim (fixedPoints H M) ≤ (finrank ℝ (fixedVec ρ H) - 1 : ℕ))
    (h25 : ∀ H ∈ isotropyTypesOff G A,
      coveringDim (fixedPoints H M) = (finrank ℝ (fixedVec ρ H) - 1 : ℕ) →
        TopDegreeCondition ρ K H)
    (P : RelativeExtensionAssumptions hE.rel (sphere (0 : V) 1) (hopfIndex M ρ))
    (O : RelativeOrientations (otherTypes G A) (sphere (0 : V) 1) (hopfIndex M ρ))
    (φ : GMap G M (sphere (0 : V) 1))
    (H : relativeWeylSupport (otherTypes G A) (sphere (0 : V) 1) (fun H ↦ hopfIndex M ρ H + 1)) :
    RelativeOrbitDegreeInjective hE.rel (isClosed_of_mem_isotropyTypesOff H.2.1) H.2.2.2
      (P.dim_le H H.2.1 H.2.2.2) (O H) := by
  have hA' : fixedTrace (otherTypes G A ∪ fixedAbove H.1 M) H.1 = (↑) ⁻¹' fixedAbove H.1 M := by
    have hH := H.2.1
    rw [isotropyTypesOff_otherTypes hA] at hH
    ext x
    exact ⟨fun h => h.elim (fun h => otherTypes_inter_subset hH ⟨h, x.2⟩) id, .inr⟩
  have hH : H.1 ∈ isotropyTypesOff G A := (isotropyTypesOff_otherTypes hA).le H.2.1
  have hm := h2 H hH
  rw [P.relativeOrbitDegreeInjective_iff O φ H, hA']
  intro f g hf hg he ho
  by_cases hdim : coveringDim (fixedPoints H.1 M) = (finrank ℝ (fixedVec ρ H.1) - 1 : ℕ)
  · have hq : finrank ℝ (fixedVec ρ H.1) = hopfIndex M ρ H + 2 := by
      rw [hopfIndex, ite_eq_left hdim]
      omega
    have hdim' : coveringDim (fixedPoints H.1 M) = (hopfIndex M ρ H + 1 : ℕ) := by
      rw [hdim, hq]
      rfl
    exact (orbitInjective_iff_homotopicRel hρ K hq _ (O H) φ).mp
      (h25 H hH hdim _ hq (fixedPoints_subset_of_coveringDim_eq K hdim') (O H)) f g hf hg he ho
  · -- in this case `S^H` is a circle and `M^H` is a point
    have hq := finrank_eq_two_of_mem_relativeWeylSupport hρ hm hdim H.2
    have h₀ : coveringDim (fixedPoints H.1 M) ≤ 0 := by
      have h₁ := lt_of_le_of_ne (hd H hH) hdim
      rw [hq] at h₁
      exact ENat.WithBot.lt_add_one_iff.mp (by simpa using h₁)
    have := subsingleton_fixedPoints_of_coveringDim hM (hconn H hH) h₀
    exact homotopicRel_of_subsingleton hρ hq hH f g


/-- **Classification of equivariant maps to unit spheres by their degrees** (Kushkuley and Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps*, Theorem 5.5(d), 1996). Let a finite group
`G` act locally linearly on a compact space `M` with a `G`-CW structure `K`, let `A` be a closed
invariant subset and `S` the unit sphere of an orthogonal representation `V`. For the isotropy
groups `H` of the points outside `A` let `M^H` be connected with `dim M^H ≤ dim S^H ≥ 1`; for those
with `dim M^H = dim S^H` let `M^H` be a closed oriented manifold, and let the condition (5.25)
hold. Two `G`-maps `f₁, f₂ : M → S` which agree on `A` are `G`-homotopic, relative to the points
whose orbit types do not occur outside `A`, if and only if `deg f₁^H = deg f₂^H` for these `H`. -/
theorem equivariantHomotopicRel_iff_deg_eq (hM : IsLocallyLinear G M) {A : Set M}
    (hAc : IsClosed A) (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hconn : ∀ H ∈ isotropyTypesOff G A, IsPreconnected (fixedSubMulAction H M : Set M))
    (h2 : ∀ H ∈ isotropyTypesOff G A, 2 ≤ finrank ℝ (fixedVec ρ H))
    (hd : ∀ H ∈ isotropyTypesOff G A,
      coveringDim (fixedPoints H M) ≤ (finrank ℝ (fixedVec ρ H) - 1 : ℕ))
    (R : ∀ H ∈ isotropyTypesOff G A,
      coveringDim (fixedPoints H M) = (finrank ℝ (fixedVec ρ H) - 1 : ℕ) → FixedRow ρ M H)
    (h25 : ∀ H ∈ isotropyTypesOff G A,
      coveringDim (fixedPoints H M) = (finrank ℝ (fixedVec ρ H) - 1 : ℕ) →
        TopDegreeCondition ρ K H)
    {f₁ f₂ : GMap G M (sphere (0 : V) 1)} (he : EqOn f₁.1 f₂.1 A) :
    EquivariantHomotopicRel G f₁.1 f₂.1 (otherTypes G A) ↔
      ∀ H (hH : H ∈ isotropyTypesOff G A) (h : _),
        (R H hH h).mapDeg hρ (f₁.fixed H) = (R H hH h).mapDeg hρ (f₂.fixed H) := by
  have hE := isSubcomplex_otherTypes K (isClosed_otherTypes hM hAc hA hconn)
  have hF := isotropyTypesOff_otherTypes hA
  have P := relativeExtensionAssumptions_sphere hρ hE (by rwa [hF]) (by rwa [hF])
  obtain ⟨O⟩ := P.nonempty_relativeOrientations
  have : Finite (OrbitType G) := inferInstance
  rw [P.equivariantHomotopicRel_iff_integralPullback O (toFinite _)
    (relativeOrbitDegreeInjective_otherTypes hρ K hM hA hE hconn h2 hd h25 P O f₁)
    (he.mono (otherTypes_subset A))]
  constructor
  · intro h H hH hdim
    have hq : finrank ℝ (fixedVec ρ H) = (R H hH hdim).m + 2 := (R H hH hdim).fact.out
    have hm : hopfIndex M ρ H = (R H hH hdim).m := hopfIndex_of_eq hq (by rw [hdim, hq]; rfl)
    have hs : H ∈ relativeWeylSupport (otherTypes G A) (sphere (0 : V) 1)
        (fun H ↦ hopfIndex M ρ H + 1) := by
      refine ⟨hF.ge hH, ?_, inferInstance⟩
      obtain ⟨y⟩ := nonempty_fixedPoints_sphere hρ (H := H) (by omega)
      obtain ⟨e⟩ := nonempty_homotopyGroup_fixedPoints_sphere hρ (n := hopfIndex M ρ H)
        (by omega) y
      exact ⟨y, e.toEquiv.nontrivial⟩
    have h₁ := h ⟨H, hs⟩
    exact ((R H hH hdim).mapDeg_eq_iff_of_finrank hρ
      (hq.trans (congrArg (· + 2) hm.symm)) (O ⟨H, hs⟩) _ _).mpr h₁
  · intro h H
    have hH : H.1 ∈ isotropyTypesOff G A := hF.le H.2.1
    by_cases hdim : coveringDim (fixedPoints H.1 M) = (finrank ℝ (fixedVec ρ H.1) - 1 : ℕ)
    · have hq : finrank ℝ (fixedVec ρ H.1) = (R H hH hdim).m + 2 := (R H hH hdim).fact.out
      have hm : hopfIndex M ρ H = (R H hH hdim).m := hopfIndex_of_eq hq (by rw [hdim, hq]; rfl)
      exact ((R H hH hdim).mapDeg_eq_iff_of_finrank hρ (by omega) (O H) _ _).mp (h H hH hdim)
    · have hq := finrank_eq_two_of_mem_relativeWeylSupport hρ (h2 H hH) hdim H.2
      have h₀ : coveringDim (fixedPoints H.1 M) ≤ 0 := by
        have h₁ := lt_of_le_of_ne (hd H hH) hdim
        rw [hq] at h₁
        exact ENat.WithBot.lt_add_one_iff.mp (by simpa using h₁)
      have := subsingleton_fixedPoints_of_coveringDim hM (hconn H hH) h₀
      obtain ⟨F, -⟩ := homotopicRel_of_subsingleton hρ hq hH (f₁.fixed H.1) (f₂.fixed H.1)
      rw [integralPullback_eq_of_homotopic ⟨F⟩]

/-- **Classification of equivariant maps to unit spheres by their degrees**, for homotopies without
a condition on `A`: under the assumptions of
`TopComb.OrbitDegree.equivariantHomotopicRel_iff_deg_eq`, two `G`-maps `f₁, f₂ : M → S` which agree
on `A` are `G`-homotopic if and only if `deg f₁^H = deg f₂^H` for the isotropy groups `H` of the
points outside `A` with `dim M^H = dim S^H`. -/
theorem isGHomotopic_iff_deg_eq (hM : IsLocallyLinear G M) {A : Set M}
    (hAc : IsClosed A) (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hconn : ∀ H ∈ isotropyTypesOff G A, IsPreconnected (fixedSubMulAction H M : Set M))
    (h2 : ∀ H ∈ isotropyTypesOff G A, 2 ≤ finrank ℝ (fixedVec ρ H))
    (hd : ∀ H ∈ isotropyTypesOff G A,
      coveringDim (fixedPoints H M) ≤ (finrank ℝ (fixedVec ρ H) - 1 : ℕ))
    (R : ∀ H ∈ isotropyTypesOff G A,
      coveringDim (fixedPoints H M) = (finrank ℝ (fixedVec ρ H) - 1 : ℕ) → FixedRow ρ M H)
    (h25 : ∀ H ∈ isotropyTypesOff G A,
      coveringDim (fixedPoints H M) = (finrank ℝ (fixedVec ρ H) - 1 : ℕ) →
        TopDegreeCondition ρ K H)
    {f₁ f₂ : GMap G M (sphere (0 : V) 1)} (he : EqOn f₁.1 f₂.1 A) :
    IsGHomotopic G f₁.1 f₂.1 ↔
      ∀ H (hH : H ∈ isotropyTypesOff G A) (h : _),
        (R H hH h).mapDeg hρ (f₁.fixed H) = (R H hH h).mapDeg hρ (f₂.fixed H) := by
  constructor
  · rintro ⟨F, hF, h0, h1⟩ H hH hdim
    obtain ⟨o⟩ := (cyclicTarget_fixedPoints_sphere hρ
      (R H hH hdim).fact.out).nonempty_cohomologyOrientation
    refine ((R H hH hdim).mapDeg_eq_iff hρ o _ _).mpr
      (LinearMap.congr_fun (integralPullback_eq_of_homotopic ⟨?_⟩ _) _)
    exact
      { toFun := fun p => ⟨F (p.1, p.2), fun h => (hF h p.1 p.2).symm.trans
          (congrArg (fun x => F (p.1, x)) (p.2.2 h))⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun x => Subtype.ext (h0 x)
        map_one_left := fun x => Subtype.ext (h1 x) }
  · intro h
    obtain ⟨F, hF, -⟩ :=
      (equivariantHomotopicRel_iff_deg_eq hρ K hM hAc hA hconn h2 hd R h25 he).mpr h
    exact ⟨F.toContinuousMap, hF, F.map_zero_left, F.map_one_left⟩

end Classification

end TopComb.OrbitDegree

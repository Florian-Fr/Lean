module

public import TopComb.EquivariantHopf.CompactClassification.Extension
public import TopComb.EquivariantHopf.ExtensionClasses.RelativeDegrees
public import TopComb.EquivariantHopf.ManifoldClassification.Classification
public import TopComb.Index.OrbitDegreeCompact.GenericIsotropy
public import TopComb.Index.OrbitDegreeCompact.WeylCoefficient

/-!
# Maps to unit spheres for compact Lie groups: assumptions and the condition (5.25)

Let a compact Lie group `G` act on a compact space `M` with a `G`-CW structure `K`, and let `S` be
the unit sphere of an orthogonal representation `V`.

* `TopComb.OrbitDegree.relativeExtensionAssumptions_sphere_of_lie`: the assumptions of the relative
  equivariant Hopf theorem for the maps `M → S`, if `dim M^H ≤ dim S^H ≥ 1` for the isotropy groups
  `H` with finite `W(H)`, and `dim M^H < dim S^H + dim W(H)` for those with infinite `W(H)`.
* `TopComb.OrbitDegree.LieTopDegreeCondition`: the condition (5.25) of A. Kushkuley and Z. Balanov,
  *Geometric Methods in Degree Theory for Equivariant Maps* (1996), p. 106, for a subgroup `H` with
  finite `W(H)`: the homomorphism `𝔥ⁿ_{W(H)}(M^H, M^{>H}; πₙ(S^H)) → Hⁿ(M^H; ℤ)`, `n = dim S^H`, is
  injective.
* `TopComb.OrbitDegree.lieTopDegreeCondition_iff`: the condition holds for `H` if and only if two
  `W(H)`-maps `M^H → S^H` which agree on `M^{>H}` and have the same degree are `W(H)`-homotopic
  relative to `M^{>H}`.
* `TopComb.OrbitDegree.lieTopDegreeCondition_iff_topDegreeCondition`: the case of finite groups.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace unitInterval

namespace TopComb.OrbitDegree

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  {M V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [MulAction G (sphere (0 : V) 1)]
  [ContinuousSMul G (sphere (0 : V) 1)] {H : Subgroup G}
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

variable (ρ) in
/-- **The condition (5.25)** for a closed subgroup `H` with finite `W(H)` of a compact Lie group and
maps from `M` to the unit sphere `S` of `V`: if `dim S^H = n ≥ 1` and `M^H` has at most the
dimension `n`, the homomorphism `𝔥ⁿ_{W(H)}(M^H, M^{>H}; πₙ(S^H)) → Hⁿ(M^H; ℤ)` is injective. -/
def LieTopDegreeCondition (K : RelGCWComplex.{0, 0} G (univ : Set M) ∅) (H : Subgroup G) : Prop :=
  haveI := hG.isTopologicalGroup
  haveI := hG.t2Space
  haveI : FiniteFixedOrbits G := .of_isFiniteDimRealLieGroup hG
  ∀ (hHc : IsClosed (H : Set G)) (hW : Finite (NormalizerQuotient H)) (q : ℕ)
    (_ : finrank ℝ (fixedVec ρ H) = q + 2)
    (hdim : fixedPoints H M ⊆ fixedAbove H M ∪ K.skeletonLT (q + 2))
    (o : CohomologyOrientation (fixedPoints H (sphere (0 : V) 1)) (q + 1)),
      OrbitInjective K hHc hW hdim o

/-- For a finite group the condition is that of `TopComb.OrbitDegree.TopDegreeCondition`. -/
theorem lieTopDegreeCondition_iff_topDegreeCondition [Finite G] [DiscreteTopology G]
    (K : RelGCWComplex.{0, 0} G (univ : Set M) ∅) :
    LieTopDegreeCondition ρ hG K H ↔ TopDegreeCondition ρ K H :=
  ⟨fun h q hq hdim o => h (isClosed_discrete _) inferInstance q hq hdim o,
    fun h _ _ q hq hdim o => h q hq hdim o⟩

section Sphere

variable (hρ : ∀ (g : G) (x : sphere (0 : V) 1),
  ((g • x : sphere (0 : V) 1) : V) = ρ g x) (K : RelGCWComplex.{0, 0} G (univ : Set M) ∅)

omit [CompactSpace G] [ContinuousSMul G (sphere (0 : V) 1)] in
theorem fixedPoints_subset_skeleton_of_coveringDim_eq {q : ℕ}
    (h : coveringDim (fixedPoints H M) = (q + 1 : ℕ)) :
    fixedPoints H M ⊆ fixedAbove H M ∪ K.skeletonLT (q + 2) := by
  refine (K.fixedPoints_subset_of_hasCoveringDimLE (coveringDim_le_iff.1 h.le)).trans ?_
  rw [empty_union]
  exact subset_union_right

variable [FiniteDimensional ℝ V]

include hρ

/-- The injectivity in the condition (5.25) in terms of maps. -/
theorem orbitInjective_iff_homotopicRel_of_lie [IsTopologicalGroup G] [T2Space G]
    [FiniteFixedOrbits G] (hHc : IsClosed (H : Set G)) (hW : Finite (NormalizerQuotient H)) {q : ℕ}
    (hq : finrank ℝ (fixedVec ρ H) = q + 2)
    (hdim : fixedPoints H M ⊆ fixedAbove H M ∪ K.skeletonLT (q + 2))
    (o : CohomologyOrientation (fixedPoints H (sphere (0 : V) 1)) (q + 1))
    (φ : GMap G M (sphere (0 : V) 1)) :
    OrbitInjective K hHc hW hdim o ↔
      ∀ f g : C(fixedPoints H M, fixedPoints H (sphere (0 : V) 1)),
        (∀ (w : NormalizerQuotient H) x, f (w • x) = w • f x) →
        (∀ (w : NormalizerQuotient H) x, g (w • x) = w • g x) →
        EqOn f g ((↑) ⁻¹' fixedAbove H M) →
        integralPullback f (q + 1) o.generator = integralPullback g (q + 1) o.generator →
          EquivariantHomotopicRel (NormalizerQuotient H) f g ((↑) ⁻¹' fixedAbove H M) :=
  have := nonempty_fixedPoints_sphere hρ (hq.ge.trans' (Nat.succ_pos _))
  have := discreteTopology_normalizerQuotient hHc
  (closedOrbitComplex K hHc).absoluteForgetClass_injective_iff_homotopicRel
    (univ_subset_closedOrbitComplex K _ hdim) (cyclicTarget_fixedPoints_sphere hρ hq) o
    (CellExtensionAssumptions.stabilizer_closedOrbitComplex H)
    ⟨φ.fixed H, fixedPointsMap_smul φ.1 φ.2 H⟩

/-- **The condition (5.25) and degrees.** Suppose that there is a `G`-map from the compact space `M`
to the unit sphere `S` of `V`. For a closed subgroup `H` with finite `W(H)` for which `M^H` is a
closed connected oriented manifold of the dimension of `S^H`, the condition (5.25) holds if and only
if two `W(H)`-maps `M^H → S^H` which agree on `M^{>H}` and have the same degree are `W(H)`-homotopic
relative to `M^{>H}`. -/
theorem lieTopDegreeCondition_iff [CompactSpace M] [MetrizableSpace M] (hHc : IsClosed (H : Set G))
    (hW : Finite (NormalizerQuotient H)) (r : FixedRow ρ M H) (φ : GMap G M (sphere (0 : V) 1)) :
    LieTopDegreeCondition ρ hG K H ↔
      ∀ f g : C(fixedPoints H M, fixedPoints H (sphere (0 : V) 1)),
        (∀ (w : NormalizerQuotient H) x, f (w • x) = w • f x) →
        (∀ (w : NormalizerQuotient H) x, g (w • x) = w • g x) →
        EqOn f g ((↑) ⁻¹' fixedAbove H M) → r.mapDeg hρ f = r.mapDeg hρ g →
          EquivariantHomotopicRel (NormalizerQuotient H) f g ((↑) ⁻¹' fixedAbove H M) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : FiniteFixedOrbits G := .of_isFiniteDimRealLieGroup hG
  have hq : finrank ℝ (fixedVec ρ H) = r.m + 2 := r.fact.out
  constructor
  · intro h f g hf hg he hd
    obtain ⟨o⟩ := (cyclicTarget_fixedPoints_sphere hρ hq).nonempty_cohomologyOrientation
    exact (orbitInjective_iff_homotopicRel_of_lie hρ K hHc hW hq _ o φ).mp
      (h hHc hW r.m hq (fixedPoints_subset_skeleton_of_coveringDim_eq K r.coveringDim_eq) o)
        f g hf hg he ((r.mapDeg_eq_iff hρ o f g).mp hd)
  · intro h hHc' hW' q hq' hdim o
    obtain rfl : q = r.m := by omega
    refine (orbitInjective_iff_homotopicRel_of_lie hρ K hHc' hW' hq hdim o φ).mpr
      fun f g hf hg he hd => ?_
    exact h f g hf hg he ((r.mapDeg_eq_iff hρ o f g).mpr hd)

include hG in
variable {K} in
/-- **The assumptions of the relative equivariant Hopf theorem** for the maps from a `G`-complex `M`
to the unit sphere `S` of `V`, relative to a subcomplex `E`. For the isotropy groups `H` of the
points outside `E` let `dim M^H ≤ dim S^H ≥ 1` if `W(H)` is finite, and
`dim M^H < dim S^H + dim W(H)` if `W(H)` is infinite. -/
theorem relativeExtensionAssumptions_sphere_of_lie [MetrizableSpace M] {E : Set M}
    (hE : K.IsSubcomplex E ∅)
    (h2 : ∀ H ∈ isotropyTypesOff G E, Finite (NormalizerQuotient H) → 2 ≤ finrank ℝ (fixedVec ρ H))
    (hd : ∀ H ∈ isotropyTypesOff G E, Finite (NormalizerQuotient H) →
      coveringDim (fixedPoints H M) ≤ (finrank ℝ (fixedVec ρ H) - 1 : ℕ))
    (hi : ∀ H ∈ isotropyTypesOff G E, Infinite (NormalizerQuotient H) →
      coveringDim (fixedPoints H M) < coveringDim (fixedSubMulAction H (sphere (0 : V) 1)) +
        coveringDim (NormalizerQuotient H)) :
    RelativeExtensionAssumptions hE.rel (sphere (0 : V) 1) (hopfIndex M ρ) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hm {H : Subgroup G} (hH : H ∈ isotropyTypesOff G E) (hW : Finite (NormalizerQuotient H)) :
      hopfIndex M ρ H + 2 ≤ finrank ℝ (fixedVec ρ H) := by
    have := h2 H hH hW
    unfold hopfIndex
    split_ifs <;> omega
  -- the cells of a type with infinite Weyl group
  have key {H : Subgroup G} (hH : H ∈ isotropyTypesOff G E) (hW : Infinite (NormalizerQuotient H))
      {k : ℕ} {j : hE.rel.cell k} {x : M} (hx : x ∈ hE.rel.openCell k j)
      (hxH : stabilizer G x = H) : k + 2 ≤ finrank ℝ (fixedVec ρ H) := by
    have hHc := isClosed_of_mem_isotropyTypesOff hH
    obtain ⟨d, hdW, hloc, -⟩ := exists_coveringDim_normalizerQuotient hG hHc
    obtain ⟨ψ, hψ, -⟩ := hloc 1
    have h₁ := hi H hH hW
    rw [hdW] at h₁
    have h₂ : ∃ n, finrank ℝ (fixedVec ρ H) = n + 1 := by
      refine Nat.exists_eq_add_one.mpr ?_
      obtain ⟨x, hx, rfl⟩ := id hH
      refine finrank_pos_of_coveringDim_le_add hρ (x := x) ?_
      rw [← (fixedPointsEquivFixedSubMulAction M _).coveringDim_congr, hdW]
      exact h₁.le
    obtain ⟨n, hn⟩ := h₂
    rw [coveringDim_fixedSphere hρ hn, ← Nat.cast_add] at h₁
    have hd₀ : 0 < d := by
      obtain ⟨d', h₃, -, h₄⟩ := exists_coveringDim_normalizerQuotient hG hHc
      have h₅ : (d : WithBot ℕ∞) = d' := hdW.symm.trans h₃
      have h₆ : d = d' := by exact_mod_cast h₅
      exact h₆ ▸ h₄ hW
    obtain ⟨p, hp⟩ : ∃ p, n + d = p + 1 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
    rw [hp, Nat.cast_add_one, ENat.WithBot.lt_add_one_iff] at h₁
    have h₃ := hE.rel.add_le_of_hasCoveringDimLE_diff hx hxH ⟨ψ, hψ.continuous⟩ hψ.injective
      ((IsEmbedding.inclusion sdiff_subset).hasCoveringDimLE (coveringDim_le_iff.1 h₁))
    omega
  refine ⟨fun H hH => nonempty_fixedPoints_sphere hρ ?_, fun H hH hW => ?_,
    fun H hH hW k hk y => subsingleton_homotopyGroup_fixedPoints_sphere hρ (by
      have := hm hH hW; omega) y, fun H hH hW => ?_, fun H hH y => ?_⟩
  · rcases finite_or_infinite (NormalizerQuotient H) with hW | hW
    · have := h2 H hH hW
      omega
    · obtain ⟨x, hx, hxH⟩ := id hH
      obtain ⟨k, j, h⟩ := (hE.rel.mem_iff.1 (mem_univ x)).resolve_left hx
      have := key hH hW h hxH
      omega
  · have h₁ : coveringDim (fixedPoints H M) ≤ (hopfIndex M ρ H + 1 : ℕ) := by
      have h₂ := h2 H hH hW
      unfold hopfIndex
      split_ifs with h
      · rw [h]
        exact_mod_cast (by omega : finrank ℝ (fixedVec ρ H) - 1 ≤ _)
      · have h₃ := lt_of_le_of_ne (hd H hH hW) h
        obtain ⟨n, hn⟩ : ∃ n, finrank ℝ (fixedVec ρ H) - 1 = n + 1 := ⟨_, (Nat.sub_add_cancel
          (by omega)).symm⟩
        rw [hn, Nat.cast_add_one, ENat.WithBot.lt_add_one_iff] at h₃
        refine h₃.trans ?_
        exact_mod_cast (by omega : n ≤ _)
    refine (K.fixedPoints_subset_of_hasCoveringDimLE (coveringDim_le_iff.1 h₁)).trans ?_
    rw [empty_union]
    exact fun x hx => .inr (.inr hx)
  · refine ⟨finrank ℝ (fixedVec ρ H) - 2, fun x hx => ?_, fun k hk y =>
      subsingleton_homotopyGroup_fixedPoints_sphere hρ ?_ y⟩
    · by_cases hxH : stabilizer G x = H
      swap
      · exact .inl (.inr ⟨hx, hxH⟩)
      rcases hE.rel.mem_iff.1 (mem_univ x) with h | ⟨k, j, h⟩
      · exact .inl (.inl h)
      have := key hH hW h hxH
      exact .inr (hE.rel.skeletonLT_mono (by omega) (hE.rel.openCell_subset_skeletonLT k j h))
    · obtain ⟨x, hx, hxH⟩ := id hH
      obtain ⟨k', j, h⟩ := (hE.rel.mem_iff.1 (mem_univ x)).resolve_left hx
      have := key hH hW h hxH
      omega
  · by_cases h : finrank ℝ (fixedVec ρ H) = hopfIndex M ρ H + 2
    · exact nonempty_homotopyGroup_fixedPoints_sphere hρ h y
    · obtain ⟨y', hy'⟩ := hH.2.1
      exact (not_subsingleton_iff_nontrivial.mpr hy'
        (subsingleton_homotopyGroup_fixedPoints_sphere hρ (k := hopfIndex M ρ H + 1)
          (by have := hm hH.1 hH.2.2; omega) y')).elim

end Sphere

end TopComb.OrbitDegree

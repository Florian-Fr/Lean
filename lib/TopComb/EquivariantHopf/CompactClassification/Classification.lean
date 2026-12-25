module

public import TopComb.EquivariantHopf.CompactClassification.DegreeCondition
public import TopComb.EquivariantHopf.CompactClassification.OrbitTypeClosure

/-!
# Classification of equivariant maps from manifolds to spheres for compact Lie groups

Let a compact Lie group `G` act locally smoothly on a compact space `M` with a `G`-CW structure, and
let `S` be the unit sphere of an orthogonal representation `V`. Let `A` be a closed invariant subset
of `M`. For the isotropy groups `H` of the points outside `A` let `M^H` be connected, with
`dim M^H ≤ dim S^H ≥ 1` if `W(H)` is finite, and `dim M^H < dim S^H + dim W(H)` if `W(H)` is
infinite.

* `TopComb.OrbitDegree.equivariantHomotopicRel_iff_deg_eq_of_lie`: under the condition (5.25), two
  `G`-maps `M → S` which agree on `A` are `G`-homotopic, relative to the points whose orbit types do
  not occur outside `A`, if and only if their degrees on the sets `M^H` agree, for the isotropy
  groups `H` of the points outside `A` with finite `W(H)` and `dim M^H = dim S^H`.
* `TopComb.OrbitDegree.isGHomotopic_iff_deg_eq_of_lie`: the same for homotopies without a condition
  on `A`.

The condition (5.25) is also necessary for the classification of the maps on the fixed sets, by
`TopComb.OrbitDegree.lieTopDegreeCondition_iff`.

A. Kushkuley, Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, Theorem 5.5(d)
(1996).
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace unitInterval
  TopComb.OrbitDegreeCompact

namespace TopComb.OrbitDegree

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  {M V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M] [ContinuousSMul G M]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [MulAction G (sphere (0 : V) 1)]
  [ContinuousSMul G (sphere (0 : V) 1)]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M)

section Circle

variable (hρ : ∀ (g : G) (x : sphere (0 : V) 1),
  ((g • x : sphere (0 : V) 1) : V) = ρ g x) {H : Subgroup G}

include hρ

omit [TopologicalSpace G] [CompactSpace G] [FiniteDimensional ℝ V] [T2Space M] [CompactSpace M]
  [ContinuousSMul G M] [ContinuousSMul G (sphere (0 : V) 1)] in
/-- If `dim M^H < dim S^H` and `H` contributes to the equivariant Hopf theorem, then `S^H` is a
circle. -/
theorem finrank_eq_two_of_mem_relativeWeylSupport_of_lie {E : Set M}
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

omit [CompactSpace M] [ContinuousSMul G (sphere (0 : V) 1)] in
/-- If `M^H` is a point with isotropy group `H` and `S^H` is a circle, all maps `M^H → S^H` are
homotopic. -/
theorem homotopicRel_of_subsingleton_of_lie [IsTopologicalGroup G] {A : Set M}
    (h2 : finrank ℝ (fixedVec ρ H) = 2)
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

end Circle

include hG hM

/-- A connected fixed set of dimension `0` is a point. -/
theorem subsingleton_fixedPoints_of_coveringDim_of_lie {H : Subgroup G}
    (hHc : IsClosed (H : Set G)) (hH : IsPreconnected (fixedSubMulAction H M : Set M))
    (hd : coveringDim (fixedPoints H M) ≤ 0) : Subsingleton (fixedPoints H M) := by
  have : MetrizableSpace M := metrizableSpace_of_isLocallySmooth hG hM
  have : PreconnectedSpace (fixedSubMulAction H M) := isPreconnected_iff_preconnectedSpace.mp hH
  rw [(fixedPointsEquivFixedSubMulAction M H).coveringDim_congr] at hd
  have : MetrizableSpace (fixedSubMulAction H M) :=
    (IsEmbedding.subtypeVal (p := (· ∈ fixedSubMulAction H M))).metrizableSpace
  have h (x : fixedSubMulAction H M) : IsOpen ({x} : Set (fixedSubMulAction H M)) := by
    obtain ⟨T, _, _, _, ⟨χ⟩⟩ := exists_linearTube_of_mem hG hM hHc (x := x) fun k hk => x.2 k hk
    have h₃ := χ.isLocallyEuclideanAt
    have h₂ : finrank ℝ χ.fix = 0 := Nat.le_zero.mp (by exact_mod_cast h₃.le_coveringDim.trans hd)
    rw [h₂] at h₃
    exact TopComb.IsLocallyEuclideanAt.isOpen_singleton h₃
  have : DiscreteTopology (fixedSubMulAction H M) := discreteTopology_iff_isOpen_singleton.mpr h
  have : Subsingleton (fixedSubMulAction H M) := PreconnectedSpace.trivial_of_discrete
  exact (fixedPointsEquivFixedSubMulAction M H).toEquiv.subsingleton

variable (hρ : ∀ (g : G) (x : sphere (0 : V) 1),
  ((g • x : sphere (0 : V) 1) : V) = ρ g x) (K : RelGCWComplex.{0, 0} G (univ : Set M) ∅)

include hρ

/-- The condition for the relative equivariant Hopf theorem for the pair `(M, A')`, where `A'` is
the set of the points whose orbit types do not occur outside `A`. -/
theorem relativeOrbitDegreeInjective_otherTypes_of_lie [IsTopologicalGroup G] [T2Space G]
    [FiniteFixedOrbits G] {A : Set M}
    (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A) (hE : K.IsSubcomplex (otherTypes G A) ∅)
    (hconn : ∀ H ∈ isotropyTypesOff G A, IsPreconnected (fixedSubMulAction H M : Set M))
    (h2 : ∀ H ∈ isotropyTypesOff G A, Finite (NormalizerQuotient H) → 2 ≤ finrank ℝ (fixedVec ρ H))
    (hd : ∀ H ∈ isotropyTypesOff G A, Finite (NormalizerQuotient H) →
      coveringDim (fixedPoints H M) ≤ (finrank ℝ (fixedVec ρ H) - 1 : ℕ))
    (h25 : ∀ H ∈ isotropyTypesOff G A, Finite (NormalizerQuotient H) →
      coveringDim (fixedPoints H M) = (finrank ℝ (fixedVec ρ H) - 1 : ℕ) →
        LieTopDegreeCondition ρ hG K H)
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
  have hHc := isClosed_of_mem_isotropyTypesOff hH
  have hm := h2 H hH H.2.2.2
  rw [P.relativeOrbitDegreeInjective_iff O φ H, hA']
  intro f g hf hg he ho
  by_cases hdim : coveringDim (fixedPoints H.1 M) = (finrank ℝ (fixedVec ρ H.1) - 1 : ℕ)
  · have hq : finrank ℝ (fixedVec ρ H.1) = hopfIndex M ρ H + 2 := by
      rw [hopfIndex, ite_eq_left hdim]
      omega
    have hdim' : coveringDim (fixedPoints H.1 M) = (hopfIndex M ρ H + 1 : ℕ) := by
      rw [hdim, hq]
      rfl
    exact (orbitInjective_iff_homotopicRel_of_lie hρ K hHc H.2.2.2 hq _ (O H) φ).mp
      (h25 H hH H.2.2.2 hdim hHc H.2.2.2 _ hq
        (fixedPoints_subset_skeleton_of_coveringDim_eq K hdim') (O H)) f g hf hg he ho
  · -- in this case `S^H` is a circle and `M^H` is a point
    have hq := finrank_eq_two_of_mem_relativeWeylSupport_of_lie hρ hm hdim H.2
    have h₀ : coveringDim (fixedPoints H.1 M) ≤ 0 := by
      have h₁ := lt_of_le_of_ne (hd H hH H.2.2.2) hdim
      rw [hq] at h₁
      exact ENat.WithBot.lt_add_one_iff.mp (by simpa using h₁)
    have := subsingleton_fixedPoints_of_coveringDim_of_lie hG hM hHc (hconn H hH) h₀
    exact homotopicRel_of_subsingleton_of_lie hρ hq hH f g

/-- **Classification of equivariant maps to unit spheres by their degrees** (Kushkuley and Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps*, Theorem 5.5(d), 1996). Let a compact Lie
group `G` act locally smoothly on a compact space `M` with a `G`-CW structure `K`, let `A` be a
closed invariant subset and `S` the unit sphere of an orthogonal representation `V`. For the
isotropy groups `H` of the points outside `A` let `M^H` be connected, with `dim M^H ≤ dim S^H ≥ 1`
if `W(H)` is finite, and `dim M^H < dim S^H + dim W(H)` if `W(H)` is infinite; for those with finite
`W(H)` and `dim M^H = dim S^H` let `M^H` be a closed oriented manifold, and let the condition (5.25)
hold. Two `G`-maps `f₁, f₂ : M → S` which agree on `A` are `G`-homotopic, relative to the points
whose orbit types do not occur outside `A`, if and only if `deg f₁^H = deg f₂^H` for the latter
groups `H`. -/
theorem equivariantHomotopicRel_iff_deg_eq_of_lie {A : Set M}
    (hAc : IsClosed A) (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hconn : ∀ H ∈ isotropyTypesOff G A, IsPreconnected (fixedSubMulAction H M : Set M))
    (h2 : ∀ H ∈ isotropyTypesOff G A, Finite (NormalizerQuotient H) → 2 ≤ finrank ℝ (fixedVec ρ H))
    (hd : ∀ H ∈ isotropyTypesOff G A, Finite (NormalizerQuotient H) →
      coveringDim (fixedPoints H M) ≤ (finrank ℝ (fixedVec ρ H) - 1 : ℕ))
    (hi : ∀ H ∈ isotropyTypesOff G A, Infinite (NormalizerQuotient H) →
      coveringDim (fixedPoints H M) < coveringDim (fixedSubMulAction H (sphere (0 : V) 1)) +
        coveringDim (NormalizerQuotient H))
    (R : ∀ H ∈ isotropyTypesOff G A, Finite (NormalizerQuotient H) →
      coveringDim (fixedPoints H M) = (finrank ℝ (fixedVec ρ H) - 1 : ℕ) → FixedRow ρ M H)
    (h25 : ∀ H ∈ isotropyTypesOff G A, Finite (NormalizerQuotient H) →
      coveringDim (fixedPoints H M) = (finrank ℝ (fixedVec ρ H) - 1 : ℕ) →
        LieTopDegreeCondition ρ hG K H)
    {f₁ f₂ : GMap G M (sphere (0 : V) 1)} (he : EqOn f₁.1 f₂.1 A) :
    EquivariantHomotopicRel G f₁.1 f₂.1 (otherTypes G A) ↔
      ∀ H (hH : H ∈ isotropyTypesOff G A) (hW : _) (h : _),
        (R H hH hW h).mapDeg hρ (f₁.fixed H) = (R H hH hW h).mapDeg hρ (f₂.fixed H) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : FiniteFixedOrbits G := .of_isFiniteDimRealLieGroup hG
  have : MetrizableSpace M := metrizableSpace_of_isLocallySmooth hG hM
  have hE := isSubcomplex_otherTypes K (isClosed_otherTypes_of_lie hG hM hAc hA hconn)
  have hF := isotropyTypesOff_otherTypes hA
  have P := relativeExtensionAssumptions_sphere_of_lie hG hρ hE (by rwa [hF]) (by rwa [hF])
    (by rwa [hF])
  obtain ⟨O⟩ := P.nonempty_relativeOrientations
  rw [P.equivariantHomotopicRel_iff_integralPullback O
    ((hM.finite_image_orbitTypeOf hG isCompact_univ).subset (image_mono (subset_univ _)))
    (relativeOrbitDegreeInjective_otherTypes_of_lie hG hM hρ K hA hE hconn h2 hd h25 P O f₁)
    (he.mono (otherTypes_subset A))]
  constructor
  · intro h H hH hW hdim
    have hq : finrank ℝ (fixedVec ρ H) = (R H hH hW hdim).m + 2 := (R H hH hW hdim).fact.out
    have hm : hopfIndex M ρ H = (R H hH hW hdim).m := hopfIndex_of_eq hq (by rw [hdim, hq]; rfl)
    have hs : H ∈ relativeWeylSupport (otherTypes G A) (sphere (0 : V) 1)
        (fun H ↦ hopfIndex M ρ H + 1) := by
      refine ⟨hF.ge hH, ?_, hW⟩
      obtain ⟨y⟩ := nonempty_fixedPoints_sphere hρ (H := H) (by omega)
      obtain ⟨e⟩ := nonempty_homotopyGroup_fixedPoints_sphere hρ (n := hopfIndex M ρ H)
        (by omega) y
      exact ⟨y, e.toEquiv.nontrivial⟩
    exact ((R H hH hW hdim).mapDeg_eq_iff_of_finrank hρ
      (hq.trans (congrArg (· + 2) hm.symm)) (O ⟨H, hs⟩) _ _).mpr (h ⟨H, hs⟩)
  · intro h H
    have hH : H.1 ∈ isotropyTypesOff G A := hF.le H.2.1
    have hW := H.2.2.2
    by_cases hdim : coveringDim (fixedPoints H.1 M) = (finrank ℝ (fixedVec ρ H.1) - 1 : ℕ)
    · have hq : finrank ℝ (fixedVec ρ H.1) = (R H hH hW hdim).m + 2 :=
        (R H hH hW hdim).fact.out
      have hm : hopfIndex M ρ H = (R H hH hW hdim).m :=
        hopfIndex_of_eq hq (by rw [hdim, hq]; rfl)
      exact ((R H hH hW hdim).mapDeg_eq_iff_of_finrank hρ (by omega) (O H) _ _).mp
        (h H hH hW hdim)
    · have hq := finrank_eq_two_of_mem_relativeWeylSupport_of_lie hρ (h2 H hH hW) hdim H.2
      have h₀ : coveringDim (fixedPoints H.1 M) ≤ 0 := by
        have h₁ := lt_of_le_of_ne (hd H hH hW) hdim
        rw [hq] at h₁
        exact ENat.WithBot.lt_add_one_iff.mp (by simpa using h₁)
      have := subsingleton_fixedPoints_of_coveringDim_of_lie hG hM
        (isClosed_of_mem_isotropyTypesOff hH) (hconn H hH) h₀
      obtain ⟨F, -⟩ := homotopicRel_of_subsingleton_of_lie hρ hq hH (f₁.fixed H.1) (f₂.fixed H.1)
      rw [integralPullback_eq_of_homotopic ⟨F⟩]

/-- **Classification of equivariant maps to unit spheres by their degrees**, for homotopies without
a condition on `A`: under the assumptions of
`TopComb.OrbitDegree.equivariantHomotopicRel_iff_deg_eq_of_lie`, two `G`-maps `f₁, f₂ : M → S` which
agree on `A` are `G`-homotopic if and only if `deg f₁^H = deg f₂^H` for the isotropy groups `H` of
the points outside `A` with finite `W(H)` and `dim M^H = dim S^H`. -/
theorem isGHomotopic_iff_deg_eq_of_lie {A : Set M}
    (hAc : IsClosed A) (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hconn : ∀ H ∈ isotropyTypesOff G A, IsPreconnected (fixedSubMulAction H M : Set M))
    (h2 : ∀ H ∈ isotropyTypesOff G A, Finite (NormalizerQuotient H) → 2 ≤ finrank ℝ (fixedVec ρ H))
    (hd : ∀ H ∈ isotropyTypesOff G A, Finite (NormalizerQuotient H) →
      coveringDim (fixedPoints H M) ≤ (finrank ℝ (fixedVec ρ H) - 1 : ℕ))
    (hi : ∀ H ∈ isotropyTypesOff G A, Infinite (NormalizerQuotient H) →
      coveringDim (fixedPoints H M) < coveringDim (fixedSubMulAction H (sphere (0 : V) 1)) +
        coveringDim (NormalizerQuotient H))
    (R : ∀ H ∈ isotropyTypesOff G A, Finite (NormalizerQuotient H) →
      coveringDim (fixedPoints H M) = (finrank ℝ (fixedVec ρ H) - 1 : ℕ) → FixedRow ρ M H)
    (h25 : ∀ H ∈ isotropyTypesOff G A, Finite (NormalizerQuotient H) →
      coveringDim (fixedPoints H M) = (finrank ℝ (fixedVec ρ H) - 1 : ℕ) →
        LieTopDegreeCondition ρ hG K H)
    {f₁ f₂ : GMap G M (sphere (0 : V) 1)} (he : EqOn f₁.1 f₂.1 A) :
    IsGHomotopic G f₁.1 f₂.1 ↔
      ∀ H (hH : H ∈ isotropyTypesOff G A) (hW : _) (h : _),
        (R H hH hW h).mapDeg hρ (f₁.fixed H) = (R H hH hW h).mapDeg hρ (f₂.fixed H) := by
  constructor
  · rintro ⟨F, hF, h0, h1⟩ H hH hW hdim
    obtain ⟨o⟩ := (cyclicTarget_fixedPoints_sphere hρ
      (R H hH hW hdim).fact.out).nonempty_cohomologyOrientation
    refine ((R H hH hW hdim).mapDeg_eq_iff hρ o _ _).mpr
      (LinearMap.congr_fun (integralPullback_eq_of_homotopic ⟨?_⟩ _) _)
    exact
      { toFun := fun p => ⟨F (p.1, p.2), fun h => (hF h p.1 p.2).symm.trans
          (congrArg (fun x => F (p.1, x)) (p.2.2 h))⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun x => Subtype.ext (h0 x)
        map_one_left := fun x => Subtype.ext (h1 x) }
  · intro h
    obtain ⟨F, hF, -⟩ := (equivariantHomotopicRel_iff_deg_eq_of_lie hG hM hρ K hAc hA hconn h2 hd hi
      R h25 he).mpr h
    exact ⟨F.toContinuousMap, hF, F.map_zero_left, F.map_one_left⟩

end TopComb.OrbitDegree

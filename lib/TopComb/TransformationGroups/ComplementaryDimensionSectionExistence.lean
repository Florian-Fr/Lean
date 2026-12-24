module

public import TopComb.Homotopy.ManifoldCWType
public import TopComb.LieGroups.Finiteness.QuotientLieGroup
public import TopComb.TransformationGroups.ComplementaryDimensionSectionFixed
public import TopComb.TransformationGroups.ComplementaryDimensionSectionLift
public import TopComb.TransformationGroups.ComplementaryDimensionSectionQuotient

/-!
# The cross section in the complementary dimension theorem

In the situation of Theorem V.2.1 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 230, the orbit map `M → M/G` has a cross section in `M^H`.

Let `E = M - M^G` and `K = N(H)/H`. The orbits in `E` have type `G/H`, so `E^H → E/G` is a principal
`K`-bundle. Its base is an acyclic manifold, which has the homotopy type of a CW complex by Theorem
V.1.6. As `G/H` is the unit sphere of an orthogonal representation, `K` is connected or has two
elements. If `K` is connected, the bundle has a section by obstruction theory
(`TopComb.HasEquivariantCharts.exists_section_of_isZero_intSingularHomology`). If `K` has two
elements, it is a double cover, which has a section as `Ȟ¹(E/G; ℤ₂) = 0`. The section over `E/G`
extends to `M/G` by the fixed points, since the invariant neighbourhoods of a fixed point form a
basis of its neighbourhoods.

## Main results

* `TopComb.HasEquivariantCharts.exists_section_of_two_elements`: principal bundles whose group has
  two elements have sections over a space with trivial double covers.
* `TopComb.NonfixedSphere.exists_section_nonFixed`: the section over the nonfixed orbits.
* `TopComb.exists_section_of_nonFixed`: the extension over the fixed points.
* `TopComb.complementaryDimension_section`: Theorem V.2.1(d).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology TopologicalSpace MulAction Module TauCeti
open scoped Manifold ContDiff

namespace TopComb

/-- **Principal bundles whose group has two elements.** If the group of a principal bundle `P → X`,
`P` Hausdorff, consists of `1` and `δ ≠ 1`, and every double cover of `X` is trivial, then the
bundle has a section. -/
theorem HasEquivariantCharts.exists_section_of_two_elements {K P X : Type*} [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] [TopologicalSpace P] [T2Space P] [MulAction K P]
    [TopologicalSpace X] {p : P → X} (h : HasEquivariantCharts K p) {δ : K} (hδ : δ ≠ 1)
    (hK : ∀ k : K, k = 1 ∨ k = δ) (hX : Cech.TrivialDoubleCoversOn (univ : Set X)) :
    ∃ s : C(X, P), ∀ x, p (s x) = x := by
  have := h.continuousSMul
  have hne : ∀ z : P, δ • z ≠ z := fun z hz => hδ (h.eq_one_of_smul_eq hz)
  have hfib : ∀ y z : P, p z = p y → z = y ∨ z = δ • y := fun y z hyz => by
    obtain ⟨k, rfl⟩ := h.exists_smul_eq hyz.symm
    rcases hK k with rfl | rfl
    · exact .inl (one_smul K y)
    · exact .inr rfl
  refine exists_section_of_trivialDoubleCoversOn (δ := Homeomorph.smul δ)
    h.isOpenQuotientMap.isOpenMap h.surjective (fun z => ?_) (fun z => h.proj_smul δ z) hne hfib
    (fun z => ?_) hX
  · change δ • δ • z = z
    have h2 : δ * δ = 1 := (hK (δ * δ)).resolve_right fun h' => hδ (mul_eq_left.1 h')
    rw [smul_smul, h2, one_smul]
  · obtain ⟨U, W, hU, hW, hzU, hzW, hUW⟩ := t2_separation (hne z).symm
    refine ⟨U ∩ (δ • ·) ⁻¹' W, hU.inter (hW.preimage (continuous_const_smul δ)), ⟨hzU, hzW⟩,
      fun x hx y hy hxy => ?_⟩
    rcases hfib y x hxy with hx' | hx'
    · exact hx'
    · have hxW : x ∈ W := hx' ▸ hy.2
      exact absurd hxW (disjoint_left.1 hUW hx.1)

section Extension

variable {G M : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace M]
  [T2Space M] [CompactSpace M] [MulAction G M] [ContinuousSMul G M]

/-- **Extension of a section over the fixed points.** A section of the orbit map of the nonfixed
points extends to a section `t` of the orbit map `M → M/G`, which sends the class of a fixed point
to that point. The values of `t` are fixed points and values of `s`. -/
theorem exists_section_of_nonFixed
    (s : C(orbitRel.Quotient G (nonFixed G M), nonFixed G M))
    (hs : ∀ q, nonFixedProj G M (s q) = q) :
    ∃ t : C(orbitRel.Quotient G M, M), (∀ q, Quotient.mk (orbitRel G M) (t q) = q) ∧
      ∀ q, t q ∈ fixedPoints G M ∨ ∃ q', t q = s q' := by
  classical
  let e := nonFixedQuotientHomeomorph (G := G) (M := M)
  let t : orbitRel.Quotient G M → M := fun q =>
    if hq : q ∈ (fixedOrbits G M)ᶜ then (s (e.symm ⟨q, hq⟩) : M) else q.out
  have ht : ∀ q, Quotient.mk (orbitRel G M) (t q) = q := by
    intro q
    by_cases hq : q ∈ (fixedOrbits G M)ᶜ
    · have h₁ : t q = s (e.symm ⟨q, hq⟩) := dite_eq_left hq
      rw [h₁]
      have h₂ := congrArg (fun z => (e z : orbitRel.Quotient G M)) (hs (e.symm ⟨q, hq⟩))
      simp only [e.apply_symm_apply] at h₂
      exact h₂
    · have h₁ : t q = q.out := dite_eq_right hq
      rw [h₁, Quotient.out_eq]
  have hfix : ∀ q, q ∉ (fixedOrbits G M)ᶜ → t q ∈ fixedPoints G M := fun q hq => by
    rw [← mk_mem_fixedOrbits_iff, ht]
    exact not_not.1 hq
  refine ⟨⟨t, continuous_iff_continuousAt.2 fun q => ?_⟩, ht, fun q => ?_⟩
  swap
  · by_cases hq : q ∈ (fixedOrbits G M)ᶜ
    · exact .inr ⟨e.symm ⟨q, hq⟩, dite_eq_left hq⟩
    · exact .inl (hfix q hq)
  by_cases hq : q ∈ (fixedOrbits G M)ᶜ
  · have ho : IsOpen ((fixedOrbits G M)ᶜ : Set (orbitRel.Quotient G M)) :=
      isClosed_fixedOrbits.isOpen_compl
    refine ContinuousOn.continuousAt (s := (fixedOrbits G M)ᶜ) ?_ (ho.mem_nhds hq)
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (s.continuous.comp e.symm.continuous)).congr fun z => ?_
    have h₁ : t z = s (e.symm ⟨z, z.2⟩) := dite_eq_left z.2
    exact h₁.symm
  · rw [← continuousWithinAt_univ]
    refine continuousWithinAt_of_mem_fixedPoints (ψ := id) continuousWithinAt_id
      (fun z _ => ht z) (mem_univ q) (hfix q hq)

end Extension

section Compact

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MulAction G M]
  [ContinuousSMul G M]

/-- **The section over the nonfixed orbits** in the situation of Theorem V.2.1, with values in the
fixed set of `H`. -/
theorem NonfixedSphere.exists_section_nonFixed {H : Subgroup G} {d m : ℕ}
    (h : NonfixedSphere G M H d m) {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    ∃ s : C(orbitRel.Quotient G (nonFixed G M), nonFixed G M),
      (∀ q, nonFixedProj G M (s q) = q) ∧ ∀ q, ∀ h ∈ H, h • (s q : M) = s q := by
  have := h.isFiniteDimRealLieGroup.isTopologicalGroup
  have := h.pathConnectedSpace_quotient (n := n)
  obtain ⟨_, _, ⟨_⟩⟩ := h.nonempty_chartedSpace_nonFixed_quotient
  have : LocallyCompactSpace (orbitRel.Quotient G (nonFixed G M)) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (m + 1))) _
  have : MetrizableSpace (orbitRel.Quotient G (nonFixed G M)) :=
    metrizableSpace_of_t3_secondCountable _
  have : CWType (orbitRel.Quotient G (nonFixed G M)) := cwType_of_chartedSpace (𝓡 (m + 1)) _
  obtain ⟨y₀⟩ := h.nonempty_nonFixed
  have hH : IsClosed (H : Set G) := isClosed_of_isOrbitOfType h.isOrbitOfType y₀
  have hP : HasEquivariantCharts (NormalizerQuotient H)
      (fun x : fixedSubMulAction H (nonFixed G M) => nonFixedProj G M x) := by
    obtain ⟨_, k, _, hL⟩ := h.isFiniteDimRealLieGroup
    have : LieGroup (𝓡 k) ∞ G := hL
    exact hasEquivariantCharts_fixedSubMulAction (𝓡 k) h.isOrbitOfType
  have hNc := Subgroup.isClosed_normalizer hH
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.1 hNc.isCompact
  have hK : TopologicalGroup.IsFiniteDimRealLieGroup (NormalizerQuotient H) :=
    isFiniteDimRealLieGroup_quotient
      (isFiniteDimRealLieGroup_subgroup_of_isClosed h.isFiniteDimRealLieGroup _ hNc)
      (hH.preimage continuous_subtype_val)
  obtain ⟨ρ, -, e, he⟩ := h.representation
  obtain ⟨s, hs⟩ : ∃ s : C(orbitRel.Quotient G (nonFixed G M), fixedSubMulAction H (nonFixed G M)),
      ∀ q, nonFixedProj G M (s q) = q := by
    rcases connectedSpace_normalizerQuotient_or hH he with hc | ⟨δ, hδ, hδK⟩
    · exact hP.exists_section_of_isZero_intSingularHomology hK
        (h.isSingularAcyclic_quotient (n := n)).2
    · refine hP.exists_section_of_two_elements hδ hδK
        (Cech.trivialDoubleCoversOn_of_subsingleton_cohomology_one ?_)
      exact rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp
        (((h.isAcyclic_nonFixed_quotient (n := n)).isModCohomologyDisk 2 1).trans (by simp)))
  exact ⟨⟨fun q => s q, continuous_subtype_val.comp s.continuous⟩, hs, fun q h hh =>
    congrArg Subtype.val ((s q).2 h hh)⟩

/-- **Theorem V.2.1(d)** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.2.1,
p. 230). Let a compact Lie group `G` act locally smoothly on a compact `n`-manifold `M` that is an
integral Čech cohomology `n`-sphere, with principal isotropy group `H` and principal orbits of
dimension `d = dim G/H`. Let `n - d - 1 ≥ 1` and let some point of `M^G` have a neighbourhood in
`M^G` homeomorphic to `ℝⁿ⁻ᵈ⁻¹`. Then the orbit map `M → M* = M/G` has a cross section with values in
the fixed set `M^H`. -/
theorem complementaryDimension_section {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) (hS : Cech.IsIntCohomologySphere M n) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) {d : ℕ} (hd : coveringDim (G ⧸ H) = d)
    (hdn : 1 ≤ n - d - 1) {x₀ : M} (hx₀ : x₀ ∈ fixedPoints G M)
    (hloc : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : fixedPoints G M) (n - d - 1)) :
    ∃ s : C(orbitRel.Quotient G M, M), (∀ q, Quotient.mk (orbitRel G M) (s q) = q) ∧
      ∀ q, s q ∈ fixedPoints H M := by
  obtain ⟨m, hm⟩ : ∃ m, m = n - d - 1 := ⟨_, rfl⟩
  obtain rfl : n = m + d + 1 := by omega
  rw [← hm] at hloc hdn
  have h := nonfixedSphere_of_complementaryDimension hG hM hS hH hd (by omega) hx₀ hloc
  obtain ⟨s, hs, hsH⟩ := h.exists_section_nonFixed (n := m + d + 1)
  have := hG.isTopologicalGroup
  obtain ⟨t, ht, hts⟩ := exists_section_of_nonFixed s hs
  refine ⟨t, ht, fun q h => ?_⟩
  rcases hts q with hq | ⟨q', hq⟩
  · exact hq h
  · rw [hq]
    exact hsH q' h h.2

end Compact

end TopComb

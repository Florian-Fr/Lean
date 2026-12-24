module

public import TopComb.TransformationGroups.SmoothSpecial.SlicePieces
public import TopComb.TransformationGroups.SmoothActions.OrbitDimension
public import TopComb.TransformationGroups.SliceTheorem

/-!
# Special pieces at interior points

Let `φ : M → X` be the orbit map of a `G`-space over a smooth manifold `X` with boundary, with
constant orbit type over the interior of `X`. By the slice theorem there is a section of `φ` over a
neighbourhood of every interior point, with constant isotropy group `K`; composed with a smooth
parametrization of `X` it gives a special piece `G ×_K ℝᵐ⁺¹`
(`TopComb.exists_specialPiece_interior`). This is used for Theorem VI.6.3 of G. E. Bredon,
*Introduction to Compact Transformation Groups*, Academic Press, 1972.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Filter TauCeti TopologicalSpace Module

open scoped ContDiff Manifold Pointwise

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

open TwistedProduct

universe u v

section Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  {M : Type*} [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M] {X : Type*}
  [TopologicalSpace X] {φ : M → X}

/-- The total space of an orbit map of a compact group onto a locally compact space is locally
compact. -/
theorem IsOrbitMap.locallyCompactSpace [LocallyCompactSpace X] (hφ : IsOrbitMap G φ) :
    LocallyCompactSpace M := by
  have hk : Setoid.ker φ = orbitRel G M := Setoid.ext fun a b ↦ hφ.eq_iff a b
  have h1 : IsProperMap (Quotient.mk (Setoid.ker φ)) := hk ▸ isProperMap_orbitRel_mk
  let c : C(M, X) := ⟨φ, hφ.continuous⟩
  have h2 : IsProperMap ((IsQuotientMap.homeomorph (f := c) hφ.isOpenQuotientMap.isQuotientMap) ∘
    Quotient.mk (Setoid.ker φ)) := (Homeomorph.isProperMap _).comp h1
  have h2 : IsProperMap φ := h2
  have : WeaklyLocallyCompactSpace M := ⟨fun x ↦ by
    obtain ⟨B, hB, hxB⟩ := exists_compact_mem_nhds (φ x)
    exact ⟨φ ⁻¹' B, h2.isCompact_preimage hB, h2.continuous.continuousAt.preimage_mem_nhds hxB⟩⟩
  infer_instance

/-- **Local sections of the orbit map.** Let the orbit type be constant over the open set `W ⊆ X`.
Every point `x` over `W` has a slice that gives a section of `φ` over a neighbourhood of `φ(x)`,
with values in points with isotropy group `G_x`. -/
theorem IsOrbitMap.exists_section [LocallyCompactSpace X] [SecondCountableTopology M]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) [ChartedSpace HG G]
    [LieGroup I ∞ G] (hφ : IsOrbitMap G φ) {W : Set X} (hW : IsOpen W) {x : M} (hx : φ x ∈ W)
    (hconst : ∀ p, φ p ∈ W → orbitTypeOf G p = orbitTypeOf G x) :
    ∃ (U : Set X) (s : X → M), IsOpen U ∧ φ x ∈ U ∧ U ⊆ W ∧ ContinuousOn s U ∧
      ∀ b ∈ U, φ (s b) = b ∧ stabilizer G (s b) = stabilizer G x := by
  have := hφ.locallyCompactSpace
  obtain ⟨S, hS⟩ := exists_isSlice_of_lieGroup I (G := G) x
  let T := subMulActionOfSMulSubset (stabilizer G x) S hS.2.1.subset
  have hT : IsSlice G x (T : Set M) := hS
  have hstab : ∀ p ∈ S, φ p ∈ W → stabilizer G p = stabilizer G x := fun p hp hpW ↦ by
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (hconst p hpW).symm
    exact (eq_of_le_of_map_conj_eq
      (TauCeti.isClosed_stabilizer (x := p) (continuous_id.smul continuous_const))
      (fun g hg ↦ hS.mem_stabilizer hp (by rwa [mem_stabilizer_iff.1 hg])) ha).symm
  have hinj : ∀ p ∈ S, ∀ q ∈ S, φ p ∈ W → φ p = φ q → p = q := fun p hp q hq hpW h ↦ by
    obtain ⟨g, hg⟩ := hφ.exists_smul_eq h.symm
    have h1 : g ∈ stabilizer G p := by
      rw [hstab p hp hpW]
      exact hS.mem_stabilizer hp (hg ▸ hq)
    exact (mem_stabilizer_iff.1 h1).symm.trans hg
  have hopen : ∀ B : Set M, IsOpen B → IsOpen (φ '' (S ∩ B)) := fun B hB ↦ by
    have h1 := hφ.isOpenQuotientMap.isOpenMap _
      (IsSlice.isOpen_univ_smul T hT (hB.preimage continuous_subtype_val))
    convert h1 using 1
    ext b
    constructor
    · rintro ⟨p, ⟨hp, hpB⟩, rfl⟩
      exact ⟨p, subset_saturation (G := G) _ ⟨⟨p, hp⟩, hpB, rfl⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨g, ⟨q, hq, hqp⟩⟩ := mem_univ_smul_iff.1 hp
      refine ⟨q, ⟨q.2, hq⟩, ?_⟩
      rw [hqp, hφ.map_smul]
  have hex : ∀ b, ∃ p, b ∈ φ '' (S ∩ univ) → p ∈ S ∧ φ p = b := fun b ↦ by
    by_cases h : b ∈ φ '' (S ∩ univ)
    · obtain ⟨p, hp, rfl⟩ := h
      exact ⟨p, fun _ ↦ ⟨hp.1, rfl⟩⟩
    · exact ⟨x, fun h' ↦ (h h').elim⟩
  choose s hs using hex
  refine ⟨φ '' (S ∩ univ) ∩ W, s, (hopen univ isOpen_univ).inter hW,
    ⟨⟨x, ⟨hS.mem, mem_univ _⟩, rfl⟩, hx⟩, inter_subset_right, fun b hb B hB ↦ mem_map.2 ?_,
    fun b hb ↦ ⟨(hs b hb.1).2, ?_⟩⟩
  · obtain ⟨B', hB'B, hB', hbB'⟩ := mem_nhds_iff.1 hB
    have h1 : φ '' (S ∩ B') ∈ 𝓝 b :=
      (hopen B' hB').mem_nhds ⟨s b, ⟨(hs b hb.1).1, hbB'⟩, (hs b hb.1).2⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with b' hb' hb'U
    obtain ⟨p, ⟨hp, hpB⟩, hpb⟩ := hb'
    have h2 := hs b' hb'U.1
    rw [mem_preimage, hinj (s b') h2.1 p hp (by rw [h2.2]; exact hb'U.2) (h2.2.trans hpb.symm)]
    exact hB'B hpB
  · exact hstab _ (hs b hb.1).1 (by rw [(hs b hb.1).2]; exact hb.2)

end Topology

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type v} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  [CompactSpace G] [FiniteDimensional ℝ EG] [T2Space G]

variable (I) in
/-- Isomorphic closed subgroups have the same dimension. -/
theorem finrank_subgroupModelSpace_eq {K K' : Subgroup G} (hK : IsClosed (K : Set G))
    (hK' : IsClosed (K' : Set G)) (e : K ≃ₜ* K') :
    finrank ℝ (SubgroupModelSpace I K) = finrank ℝ (SubgroupModelSpace I K') := by
  let _ := subgroupChartedSpace I hK
  have := lieGroup_subgroupChartedSpace I hK
  let _ := subgroupChartedSpace I hK'
  have := lieGroup_subgroupChartedSpace I hK'
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  exact finrank_eq_of_continuousMulEquiv 𝓘(ℝ, SubgroupModelSpace I K)
    𝓘(ℝ, SubgroupModelSpace I K') e

variable (I) in
/-- Closed subgroups that define the same orbit type have the same dimension. -/
theorem finrank_subgroupModelSpace_eq_of_orbitType {K K' : Subgroup G} (hK : IsClosed (K : Set G))
    (hK' : IsClosed (K' : Set G)) (h : OrbitType.mk K = OrbitType.mk K') :
    finrank ℝ (SubgroupModelSpace I K) = finrank ℝ (SubgroupModelSpace I K') := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  obtain ⟨a, rfl⟩ := orbitType_mk_eq_mk_iff.1 h
  let e₀ := (MulAut.conj a).subgroupMap K
  have he₀ : Continuous e₀ := (by fun_prop : Continuous fun k : K ↦ a * k * a⁻¹).subtype_mk _
  exact finrank_subgroupModelSpace_eq I hK hK'
    { e₀ with
      continuous_toFun := he₀
      continuous_invFun := he₀.continuous_symm_of_equiv_compact_to_t2 (f := e₀.toEquiv) }

variable [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [MulAction G M] [ContinuousSMul G M] {X : Type*} [TopologicalSpace X] {φ : M → X} {m : ℕ}
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]

/-- **Special pieces at interior points.** -/
theorem exists_specialPiece_interior (hφ : IsOrbitMap G φ) {x : M}
    (hx : (𝓡∂ (m + 1)).IsInteriorPoint (φ x))
    (hint : ∀ p, (𝓡∂ (m + 1)).IsInteriorPoint (φ p) → orbitTypeOf G p = orbitTypeOf G x) :
    ∃ D, D + finrank ℝ (SubgroupModelSpace I (stabilizer G x)) = finrank ℝ EG + (m + 1) ∧
      ∃ U, IsOpen U ∧ φ x ∈ U ∧ Nonempty (SpecialPiece.{u, v} I G m φ D U) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace (EuclideanHalfSpace (m + 1)) := (𝓡∂ (m + 1)).locallyCompactSpace
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (m + 1)) X
  have hK : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  obtain ⟨U, s, hU, hxU, -, hs, hsU⟩ := hφ.exists_section I
    (W := (𝓡∂ (m + 1)).interior X) ((𝓡∂ (m + 1)).isOpen_interior (n := ∞) (by simp)) hx hint
  obtain ⟨χ, hχU, hχ0⟩ := exists_smoothParam_interior hx (hU.mem_nhds hxU)
  have hχU' : ∀ y, χ.toFun y ∈ U := fun y ↦ hχU ⟨y, mem_univ y, rfl⟩
  let ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin 0) ℝ := 1
  have hρ : Continuous ρ := continuous_const
  let _ := orthogonalDistribMulAction ρ
  -- the model
  let _ := specialDistribMulAction ρ (m + 1)
  have hS := isSmoothSubgroupAction_special I hK ρ hρ (m + 1)
  let _ := smoothChartedSpace I hS
  have := isManifold_smooth I hS
  have := contMDiffSMul_smooth I hS
  have := t2Space_smooth I hS
  have hdim := finrank_smoothModelSpace_add
    (ES := EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (m + 1))) I hK
  have htube : IsSmoothTube I 𝓘(ℝ, SmoothModelSpace I (stabilizer G x) _) hS
      (id : TwistedProduct (stabilizer G x) _ → _) :=
    ⟨fun _ _ ↦ rfl, injective_id, (Diffeomorph.refl _ _ _).isLocalDiffeomorph⟩
  have hσ := htube.isProductSlice fun _ _ _ ↦ rfl
  have htriv : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin 0)), k • v = v :=
    fun _ _ ↦ Subsingleton.elim _ _
  have hCt : ∀ z : TwistedProduct (stabilizer G x)
      (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (m + 1))),
      orbitTypeOf G z = OrbitType.mk (stabilizer G x) := fun z ↦ by
    obtain ⟨g, q, rfl⟩ := mk_surjective z
    have h1 : stabilizer G (mk 1 q : TwistedProduct (stabilizer G x) _) = stabilizer G x := by
      rw [stabilizer_mk_one]
      ext k
      refine ⟨fun ⟨k', _, hk'⟩ ↦ hk' ▸ k'.2, fun hk ↦ ⟨⟨k, hk⟩, ?_, rfl⟩⟩
      exact Prod.ext (htriv _ _) rfl
    refine (orbitType_mk_eq_mk_iff.2 ⟨g, ?_⟩).symm
    refine (congrArg (Subgroup.map (MulAut.conj g).toMonoidHom) h1.symm).trans ?_
    rw [← stabilizer_smul_eq_stabilizer_map_conj, smul_mk, mul_one]
  have hC : IsRigidSpecialManifold I G 𝓘(ℝ, SmoothModelSpace I (stabilizer G x)
      (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (m + 1))))
      (TwistedProduct (stabilizer G x)
        (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (m + 1)))) m := fun z ↦ by
    refine Or.inl ⟨Eventually.of_forall fun z' ↦ (hCt z').trans (hCt z).symm, ?_⟩
    rw [finrank_subgroupModelSpace_eq_of_orbitType I (isClosed_stabilizer_of_contMDiffSMul I
      𝓘(ℝ, SmoothModelSpace I (stabilizer G x)
        (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (m + 1)))) z) hK (hCt z), hdim]
    simp
  -- the slice of `M`
  let σ₁ : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (m + 1)) → M := fun q ↦ s (χ.toFun q.2)
  have hφσ₁ : φ ∘ σ₁ = χ.toFun ∘ Prod.snd := funext fun q ↦ (hsU _ (hχU' q.2)).1
  have hχc : Continuous χ.toFun := continuousOn_univ.1 χ.contMDiffOn_toFun.continuousOn
  have hχo : IsOpenMap χ.toFun := fun A hA ↦ by simpa using χ.isOpen_image_inter hA
  have hσ₁ : IsTopologicalSlice φ (stabilizer G x) σ₁ := by
    refine ⟨hs.comp_continuous (hχc.comp continuous_snd) fun q ↦ hχU' q.2, fun k v y ↦ ?_,
      fun g q q' h ↦ ?_, hφσ₁ ▸ hχo.comp isOpenMap_snd⟩
    · exact ((hsU _ (hχU' y)).2.ge k.2 : (k : G) ∈ stabilizer G (σ₁ (v, y))).symm
    · have h1 : q.2 = q'.2 := χ.injOn (mem_univ _) (mem_univ _) (by
        have h2 := congrArg φ h
        rw [hφ.map_smul] at h2
        exact (congrFun hφσ₁ q).symm.trans (h2.trans (congrFun hφσ₁ q')))
      have h2 : g ∈ stabilizer G (s (χ.toFun q.2)) := by
        have h3 : σ₁ q' = σ₁ q := congrArg (fun y ↦ s (χ.toFun y)) h1.symm
        exact h.trans h3
      rw [(hsU _ (hχU' q.2)).2] at h2
      exact ⟨⟨g, h2⟩, rfl, Prod.ext (Subsingleton.elim _ _) h1⟩
  have hdim' : finrank ℝ (SmoothModelSpace I (stabilizer G x) (EuclideanSpace ℝ (Fin 0) ×
      EuclideanSpace ℝ (Fin (m + 1)))) = finrank ℝ (EG × EuclideanSpace ℝ (Fin 0) ×
        EuclideanSpace ℝ (Fin (m + 1))) - finrank ℝ (SubgroupModelSpace I (stabilizer G x)) :=
    finrank_euclideanSpace_fin
  refine ⟨_, by rw [← hdim', hdim]; simp, range (φ ∘ σ₁), hσ₁.isOpenMap.isOpen_range, ⟨0, ?_⟩,
    hσ.nonempty_specialPiece hC hσ₁ hφ fun O hO hOo f ↦ ?_⟩
  · rw [hφσ₁]
    exact hχ0
  · rw [hφσ₁]
    constructor
    · intro h
      rw [← contMDiffOn_iff_contDiffOn]
      exact h.comp ((contMDiffOn_univ.1 χ.contMDiffOn_toFun).comp
        contDiff_snd.contMDiff).contMDiffOn fun q hq ↦ hq
    · intro h
      have hOim : O ⊆ χ.toFun '' univ := hO.trans (by
        rw [hφσ₁]
        rintro _ ⟨q, rfl⟩
        exact ⟨q.2, mem_univ _, rfl⟩)
      have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
        ((0 : EuclideanSpace ℝ (Fin 0)), y) := contDiff_const.prodMk contDiff_id
      refine (h.contMDiffOn.comp (h1.contMDiff.comp_contMDiffOn (χ.contMDiffOn_invFun.mono hOim))
        fun b hb ↦ ?_).congr fun b hb ↦ congrArg f (χ.right_inv (hOim hb)).symm
      change χ.toFun (χ.invFun b) ∈ O
      rwa [χ.right_inv (hOim hb)]

end TopComb

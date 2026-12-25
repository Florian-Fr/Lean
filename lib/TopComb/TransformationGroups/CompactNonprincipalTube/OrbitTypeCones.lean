module

public import TopComb.TransformationGroups.CompactNonprincipalTube.ConicSets
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TopComb.TransformationGroups.NonprincipalImages.Dimension
public import TopComb.TransformationGroups.SmoothActions.SliceTheorem

/-!
# Closed unions of orbit types are conic

Let a compact Lie group `G` act smoothly on the manifold `M` and let `A ⊆ M` be a closed invariant
set for which `x ∈ A` depends only on the isotropy group of `x`. Then `A` is conic at every point,
in the coordinates of a chart (`conicAt_chart_of_stabilizer`) and hence in the coordinates of every
smooth map with a local smooth section (`conicAt_iff_chart`).

The proof is an induction over the isotropy group `K` of the point. In a tube `G ×_K S` about the
orbit the set `A` corresponds to a closed subset `Z` of the representation `S` of `K`, which is
invariant under multiplication by positive numbers and under translation by the fixed vectors, since
these operations do not change the isotropy groups. The isotropy groups of the vectors that are not
fixed are proper subgroups of `K`, and `Z` is conic at these vectors by induction. So it is conic at
`0` by `ConicAt.of_cone`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Manifold Filter
open scoped ContDiff

namespace TopComb.CompactNonprincipalTube

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {U : Ultrafilter ℕ}

section Chart

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Conic sets in charts.** Let `h` be a smooth map from a vector space to a manifold with a local
smooth section `T` through the point `t`, and let the set `Z` be the preimage of `A` near `t`. Then
`Z` is conic at `t` exactly if the image of `A` in the chart at `h(t)` is conic. -/
theorem conicAt_iff_chart {h : V → M} {T : M → V} {t : V} {Z : Set V} {A : Set M}
    (hh : ContMDiffAt 𝓘(ℝ, V) IM ∞ h t) (hT : ContMDiffAt IM 𝓘(ℝ, V) ∞ T (h t))
    (hTt : T (h t) = t) (hhT : ∀ᶠ y in 𝓝 (h t), h (T y) = y)
    (hZ : ∀ᶠ z in 𝓝 t, z ∈ Z ↔ h z ∈ A) :
    ConicAt U Z t ↔ ConicAt U ((extChartAt IM (h t)).symm ⁻¹' A) (extChartAt IM (h t) (h t)) := by
  set κ := extChartAt IM (h t) with hκ
  have hκs : κ.symm (κ (h t)) = h t := extChartAt_to_inv (h t)
  have h1 : HasStrictFDerivAt (κ ∘ h) (fderiv ℝ (κ ∘ h) t) t :=
    (contMDiffAt_extChartAt.comp t hh).contDiffAt.hasStrictFDerivAt_fderiv (by simp)
  have h2 : ContMDiffAt 𝓘(ℝ, EM) IM ∞ κ.symm (κ (h t)) :=
    (contMDiffOn_extChartAt_symm (h t)).contMDiffAt (extChartAt_target_mem_nhds (h t))
  have h3 : HasStrictFDerivAt (T ∘ κ.symm) (fderiv ℝ (T ∘ κ.symm) (κ (h t))) (κ (h t)) :=
    (ContMDiffAt.comp (κ (h t)) (hκs.symm ▸ hT) h2).contDiffAt.hasStrictFDerivAt_fderiv (by simp)
  have h4 : (T ∘ κ.symm) (κ (h t)) = t := by rw [Function.comp_apply, hκs, hTt]
  refine conicAt_iff_of_surjective (h := κ ∘ h) h1 (fun w => ?_) ?_
  · have h5 := HasStrictFDerivAt.comp (κ (h t)) (g := κ ∘ h) (h4.symm ▸ h1) h3
    have h6 : (κ ∘ h) ∘ T ∘ κ.symm =ᶠ[𝓝 (κ (h t))] id := by
      have h7 : Tendsto κ.symm (𝓝 (κ (h t))) (𝓝 (h t)) := by
        have := h2.continuousAt.tendsto
        rwa [hκs] at this
      filter_upwards [h7.eventually hhT, extChartAt_target_mem_nhds (h t)] with y h8 h9
      change κ (h (T (κ.symm y))) = y
      rw [h8, κ.right_inv h9]
    have h7 := (h5.hasFDerivAt.congr_of_eventuallyEq h6.symm).unique (hasFDerivAt_id _)
    rw [h4] at h7
    exact ⟨_, DFunLike.congr_fun h7 w⟩
  · filter_upwards [hZ, hh.continuousAt.eventually
      (extChartAt_source_mem_nhds (I := IM) (h t))] with z h5 h6
    rw [h5, mem_preimage, Function.comp_apply, κ.left_inv h6]

end Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

include I

/-- **Closed unions of orbit types are conic.** The compact Lie group `G` acts smoothly on `M`, and
`A` is a closed invariant subset of `M` for which `x ∈ A` depends only on the isotropy group of `x`.
Then `A` is conic at every point, in the coordinates of the chart at this point. -/
theorem conicAt_chart_of_stabilizer {A : Set M} (hA : IsClosed A)
    (hinv : ∀ (g : G), ∀ x ∈ A, g • x ∈ A)
    (htype : ∀ x y : M, stabilizer G x = stabilizer G y → x ∈ A → y ∈ A) (x : M) :
    ConicAt U ((extChartAt IM x).symm ⁻¹' A) (extChartAt IM x x) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  suffices h : ∀ K : Subgroup G, IsClosed (K : Set G) → ∀ x : M, stabilizer G x = K →
      ConicAt U ((extChartAt IM x).symm ⁻¹' A) (extChartAt IM x x) from
    h _ (isClosed_stabilizer_of_continuousSMul x) x rfl
  refine fun K hK => closedSubgroup_induction (isFiniteDimRealLieGroup_of_lieGroup I G)
    (P := fun K => ∀ x : M, stabilizer G x = K →
      ConicAt U ((extChartAt IM x).symm ⁻¹' A) (extChartAt IM x x)) (fun K hK ih y hy => ?_) K hK
  subst hy
  -- a tube about the orbit of `y`
  obtain ⟨m, ρ, hρ, φ, hφ, h0⟩ := exists_isSmoothTube I IM (G := G) y
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  let S := EuclideanSpace ℝ (Fin m)
  let σ : S → M := fun v => φ (TwistedProduct.mk 1 v)
  have hσ : ContMDiff 𝓘(ℝ, S) IM ∞ σ := hφ.contMDiff_mk_one
  have hst (v : S) : stabilizer G (σ v) =
      (stabilizer (stabilizer G y) v).map (stabilizer G y).subtype := hφ.stabilizer_apply_mk_one v
  have hmem (v w : S) (h : stabilizer (stabilizer G y) v = stabilizer (stabilizer G y) w)
      (hv : v ∈ σ ⁻¹' A) : w ∈ σ ⁻¹' A := htype _ _ (by rw [hst, hst, h]) hv
  -- the comparison of the set `A` with its preimage in the slice
  have hslice (v : S) : ConicAt U (σ ⁻¹' A) v ↔
      ConicAt U ((extChartAt IM (σ v)).symm ⁻¹' A) (extChartAt IM (σ v) (σ v)) := by
    let χ := extChartAt I (1 : G)
    let Ψ : S × E → M := fun p => χ.symm p.2 • σ p.1
    have hχ1 : χ.symm (χ 1) = 1 := extChartAt_to_inv (1 : G)
    have hΨ1 : Ψ (v, χ 1) = σ v := by
      change χ.symm (χ 1) • σ v = σ v
      rw [hχ1, one_smul]
    have hΨ : ContMDiffAt 𝓘(ℝ, S × E) IM ∞ Ψ (v, χ 1) := by
      have h1 : ContMDiffAt 𝓘(ℝ, E) I ∞ χ.symm (χ 1) :=
        (contMDiffOn_extChartAt_symm (1 : G)).contMDiffAt (extChartAt_target_mem_nhds (1 : G))
      have h2 : ContMDiffAt 𝓘(ℝ, S × E) I ∞ (fun p : S × E => χ.symm p.2) (v, χ 1) :=
        ContMDiffAt.comp (v, χ 1) (g := χ.symm) (f := Prod.snd) h1
          contDiff_snd.contMDiff.contMDiffAt
      have h3 : ContMDiffAt 𝓘(ℝ, S × E) IM ∞ (fun p : S × E => σ p.1) (v, χ 1) :=
        ContMDiffAt.comp (v, χ 1) (g := σ) (f := Prod.fst) (hσ v)
          contDiff_fst.contMDiff.contMDiffAt
      exact h2.smul h3
    -- a local section
    let hS := isSmoothSubgroupAction_orthogonal I (isClosed_stabilizer_of_contMDiffSMul I IM y) ρ hρ
    let _ := TwistedProduct.smoothChartedSpace I hS
    obtain ⟨O, hO, hvO, s, hs1, hs, hsec⟩ :=
      (TwistedProduct.isSubmersion_mk' I hS).exists_contMDiffOn_section ((1 : G), v)
    have hl := hφ.isLocalDiffeomorph (TwistedProduct.mk 1 v)
    have hlv : hl.localInverse (σ v) = TwistedProduct.mk 1 v :=
      hl.localInverse_left_inv hl.localInverse_mem_target
    have hvO' : TwistedProduct.mk 1 v ∈ O := hvO
    have hs1' : s (TwistedProduct.mk 1 v) = (1, v) := hs1
    have hsl : ContMDiffAt IM (I.prod 𝓘(ℝ, S)) ∞ (s ∘ hl.localInverse) (σ v) :=
      ContMDiffAt.comp (σ v) (hlv.symm ▸ hs.contMDiffAt (hO.mem_nhds hvO'))
        hl.contMDiffAt_localInverse
    have hsl1 : (s ∘ hl.localInverse) (σ v) = (1, v) := by
      rw [Function.comp_apply, hlv, hs1']
    let T : M → S × E := fun z => ((s (hl.localInverse z)).2, χ (s (hl.localInverse z)).1)
    have hT1 : T (σ v) = (v, χ 1) := by
      have h1 : s (hl.localInverse (σ v)) = (1, v) := hsl1
      change ((s (hl.localInverse (σ v))).2, χ (s (hl.localInverse (σ v))).1) = _
      rw [h1]
    have hfst : ContMDiffAt IM I ∞ (fun z => (s (hl.localInverse z)).1) (σ v) :=
      contMDiffAt_fst.comp (σ v) hsl
    have hfst1 : (s (hl.localInverse (σ v))).1 = 1 := congrArg Prod.fst hsl1
    have hT : ContMDiffAt IM 𝓘(ℝ, S × E) ∞ T (σ v) := by
      refine (contMDiffAt_snd.comp (σ v) hsl).prodMk_space ?_
      have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞ χ (s (hl.localInverse (σ v))).1 := by
        rw [hfst1]
        exact contMDiffAt_extChartAt
      exact h1.comp (σ v) hfst
    have hΨT : ∀ᶠ z in 𝓝 (σ v), Ψ (T z) = z := by
      have h1 : ∀ᶠ z in 𝓝 (σ v), (s (hl.localInverse z)).1 ∈ χ.source :=
        hfst.continuousAt.eventually (by
          change ∀ᶠ g in 𝓝 (s (hl.localInverse (σ v))).1, g ∈ χ.source
          rw [hfst1]
          exact extChartAt_source_mem_nhds (1 : G))
      have h2 : ∀ᶠ z in 𝓝 (σ v), hl.localInverse z ∈ O :=
        hl.contMDiffAt_localInverse.continuousAt.eventually (by
          change ∀ᶠ z in 𝓝 (hl.localInverse (σ v)), z ∈ O
          rw [hlv]
          exact hO.mem_nhds hvO')
      filter_upwards [h1, h2, hl.localInverse_eventuallyEq_right] with z h3 h4 h5
      change χ.symm (χ (s (hl.localInverse z)).1) • σ (s (hl.localInverse z)).2 = z
      rw [χ.left_inv h3, ← hφ.apply_mk]
      have h6 : TwistedProduct.mk (s (hl.localInverse z)).1 (s (hl.localInverse z)).2 =
          hl.localInverse z := hsec _ h4
      rw [h6]
      exact h5
    have h1 := conicAt_iff_chart (U := U) (A := A) (Z := (σ ⁻¹' A) ×ˢ (univ : Set E)) hΨ
      (hΨ1.symm ▸ hT) (hΨ1.symm ▸ hT1) (by rwa [hΨ1]) (Eventually.of_forall fun p => by
        simp only [mem_prod, mem_preimage, mem_univ, and_true]
        refine ⟨fun h => hinv _ _ h, fun h => ?_⟩
        have h2 := hinv (χ.symm p.2)⁻¹ _ h
        rwa [inv_smul_smul] at h2)
    rw [conicAt_prod_univ, hΨ1] at h1
    exact h1
  -- the set is conic at the origin of the slice
  have hcone : ConicAt U (σ ⁻¹' A) 0 := by
    refine ConicAt.of_cone (hA.preimage hσ.continuous) (fun s hs v hv => hmem v _ ?_ hv)
      (fixedVectorSubspace (stabilizer G y) S) (fun a ha v hv => hmem v _ ?_ hv) fun v hv => ?_
    · ext k
      rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_comm k s v]
      exact (smul_right_injective S hs.ne').eq_iff.symm
    · ext k
      rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_add, ha k, add_left_inj]
    · rw [hslice]
      refine ih (stabilizer G (σ v)) (isClosed_stabilizer_of_continuousSMul _) ?_ _ rfl
      rw [hst]
      refine lt_of_le_of_ne (Subgroup.map_subtype_le _) fun h1 => hv fun k => ?_
      have h2 : (k : G) ∈ (stabilizer (stabilizer G y) v).map (stabilizer G y).subtype :=
        h1.symm ▸ k.2
      obtain ⟨k', hk', h3⟩ := h2
      rwa [← Subtype.ext h3]
  have h1 := (hslice 0).mp hcone
  rwa [show σ 0 = y from h0] at h1

end TopComb.CompactNonprincipalTube

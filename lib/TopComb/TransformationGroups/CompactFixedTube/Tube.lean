module

public import TopComb.TransformationGroups.CompactFixedTube.FixedRadialTube
public import TopComb.TransformationGroups.CompactFixedTube.LargerIsotropy
public import TopComb.TransformationGroups.CompactNonprincipalTube.Tube

/-!
# Foliated tubes about the points of `M^H` with a larger isotropy group

Let a compact Lie group `G` act smoothly on the closed manifold `M`, let `H` be a closed subgroup,
and let `M^{>H}` be the set of the points of `M^H` whose isotropy group is larger than `H`. There is
a continuous function `F ≥ 0` on `M` with zero set `M^{>H}`, smooth outside `M^{>H}` and invariant
under the normalizer `N(H)`, such that for all small `c` the part of `M^H` where `0 < F ≤ c` is the
product of the level `F = c` and `(0, 1]`: the factors `(0, 1]` are smooth curves in `M^H` that
reach `M^{>H}` at the parameter `0`, and the end point defines a continuous retraction to `M^{>H}`,
equivariant under `N(H)`. The function `exp(-1/F)` is smooth on `M` (`exists_isFoliatedTube_fixed`).

This extends Lemmas 3.6 and A of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory
for Equivariant Maps*, Lecture Notes in Mathematics 1632, Springer, 1996, pp. 58–61, in the form of
Remark 3.3, to compact Lie groups. For finite groups see
`TopComb.TransformationGroups.NonprincipalTube.Tube`. The function is a regularized power of the
distance to the image of `M^{>H}` in an equivariant embedding of `M` in an orthogonal
representation. The set `M^H` may have components of several dimensions; its smooth structure is not
used, since the image of `M^H` is a smooth retract of an open set.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric Manifold MulAction
open TopComb.NonprincipalTube (Realization IsFoliatedTube InvariantRetraction fixedLocus fixedBase)
open TopComb.CompactNonprincipalTube
open scoped ContDiff

namespace TopComb.CompactFixedTube

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

include I

/-- **Foliated tubes about the points of `M^H` with a larger isotropy group** (compare Kushkuley and
Balanov, Lemmas 3.6 and A and Remark 3.3, pp. 58–61). The compact Lie group `G` acts smoothly on the
closed manifold `M`, and `H` is a closed subgroup. There is a continuous function `F ≥ 0` on `M`,
invariant under the normalizer of `H`, whose zero set `M^{>H}` consists of the points of `M^H` with
an isotropy group larger than `H`. It is smooth outside `M^{>H}`, and `exp(-1/F)` is smooth on `M`.
Through every point of `M^H` with `0 < F ≤ c₀` there is a smooth curve in `M^H` along which the
derivative of `F` is positive. For `0 < c ≤ c₀` the part of `M^H` where `F ≤ c` is foliated by
smooth curves from the level `F = c` to `M^{>H}`, with a continuous end point map, equivariant under
the normalizer of `H`. -/
theorem exists_isFoliatedTube_fixed {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∃ F : M → ℝ, Continuous F ∧ ContMDiffOn IM 𝓘(ℝ, ℝ) ∞ F (largerIsotropy M H)ᶜ ∧
      ContMDiff IM 𝓘(ℝ, ℝ) ∞ (fun x => expNegInvGlue (F x)) ∧ (∀ x, 0 ≤ F x) ∧
      (∀ n ∈ Subgroup.normalizer (H : Set G), ∀ x, F (n • x) = F x) ∧
      (∀ x, F x = 0 ↔ x ∈ largerIsotropy M H) ∧
      ∃ c₀ > 0, (∀ x ∈ fixedLocus (toPermHom G M) H, 0 < F x → F x ≤ c₀ →
          ∃ σ : ℝ → M, σ 0 = x ∧ ContMDiffAt 𝓘(ℝ, ℝ) IM ∞ σ 0 ∧
            (∀ᶠ s in 𝓝 0, σ s ∈ fixedLocus (toPermHom G M) H) ∧
            HasDerivAt (fun s => F (σ s)) (F x) 0) ∧
        ∀ c, 0 < c → c ≤ c₀ → ∃ (γ : M → ℝ → M) (π q : M → M),
          IsFoliatedTube IM (toPermHom G M) H F c γ π q := by
  rcases (largerIsotropy M H).eq_empty_or_nonempty with he | hne
  · rw [he]
    exact ⟨fun _ => 1, continuous_const, contMDiffOn_const, contMDiff_const,
      fun _ => zero_le_one, fun _ _ _ => rfl, fun x => by simp, 1 / 2, by norm_num,
      fun x _ _ hx => absurd hx (by norm_num), fun c hc hcc => ⟨fun x _ => x, id, id,
        isFoliatedTube_const hc (Or.inr (by linarith))⟩⟩
  have : Nonempty M := hne.to_type
  have : SecondCountableTopology M := by
    have : LocallyCompactSpace HM := IM.locallyCompactSpace
    have : SecondCountableTopology HM := IM.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact HM M
  -- an equivariant realization
  obtain ⟨m, ρ₀, i, -, hi, hie⟩ := exists_equivariant_smoothEmbedding I IM (G := G) (M := M)
  let ρ := orthogonalEquiv ρ₀
  have hnorm : ∀ g v, ‖ρ g v‖ = ‖v‖ := fun g v => norm_orthogonalOp_apply ρ₀ g v
  have hie' : ∀ g x, i (toPermHom G M g x) = ρ g (i x) := hie
  obtain ⟨δ, r, hr, hW, hre⟩ :=
    EquivHopf.exists_equivariant_smooth_nearest_retraction (toPermHom G M) ρ hnorm hi hie'
  set W := thickening δ (range i) with hWdef
  have hmem : ∀ x, i x ∈ W := fun x => self_subset_thickening hr.pos _ (mem_range_self x)
  have h : Realization IM (toPermHom G M) ρ W i r :=
    { smooth := hi.contMDiff
      equivariant := hie'
      isOpen := isOpen_thickening
      mem := hmem
      retract_smooth := hr.smooth
      leftInverse := hr.leftInverse
      invariant :=
        { norm_map := hnorm
          isCompact := isCompact_range hi.contMDiff.continuous
          isOpen := isOpen_thickening
          subset := range_subset_iff.mpr hmem
          smooth := (hi.contMDiff.comp_contMDiffOn hr.smooth).contDiffOn
          mapsTo := fun z _ => mem_range_self (r z)
          fixed := by
            rintro _ ⟨x, rfl⟩
            exact congrArg i (hr.leftInverse x)
          smul_mem := hW
          equivariant := fun g z hz => by
            rw [Function.comp_apply, hre g z hz, hie', Function.comp_apply] } }
  have hinj : Function.Injective i := hr.leftInverse.injective
  have hcont : Continuous i := hi.contMDiff.continuous
  have hA := isClosed_largerIsotropy I IM (M := M) hH
  let Z : Set (EuclideanSpace ℝ (Fin m)) := i '' largerIsotropy M H
  have hZ : IsClosed Z := (hA.isCompact.image hcont).isClosed
  have hZi : ∀ x, i x ∈ Z ↔ x ∈ largerIsotropy M H := fun x => hinj.mem_set_image
  have hbase : ∀ x, H ≤ stabilizer G x ↔ i x ∈ fixedBase ρ H (range i) := fun x =>
    (h.mem_fixedBase_iff (H := H)).symm
  -- the retraction to the image of `M^H`
  have hinv := invariantRetraction_fixedBase (H := H) h.invariant
  have hPi : ∀ x, H ≤ stabilizer G x → fixedProjection ρ H (i x) = i x := fun x hx =>
    fixedProjection_eq_self ((hbase x).mp hx).2
  have hZc : ∀ t ∈ fixedBase ρ H (range i), ConicAt (hyperfilter ℕ)
      (fixedProjection ρ H ⁻¹' W ∩ ((i ∘ r) ∘ fixedProjection ρ H) ⁻¹' Z) t := by
    rintro t ht
    obtain ⟨x, rfl⟩ := ht.1
    refine conicAt_largerIsotropy I IM (r := r ∘ fixedProjection ρ H) hH h.smooth
      (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) ((hbase x).mpr ht)
    · have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) IM ∞ r
          (fixedProjection ρ H (i y)) := by
        rw [hPi y hy]
        exact h.retract_smooth.contMDiffAt (h.isOpen.mem_nhds (hmem y))
      exact h1.comp (i y) (fixedProjection ρ H).contDiff.contMDiff.contMDiffAt
    · rw [Function.comp_apply, hPi y hy, h.leftInverse]
    · filter_upwards [hinv.isOpen.mem_nhds (hinv.subset ((hbase y).mp hy))] with z hz
      exact ⟨(hbase _).mpr (hinv.mapsTo hz), fun h2 => (hZi _).mp h2.2,
        fun h2 => ⟨hz, (hZi _).mpr h2⟩⟩
  -- the radial function, its flow lines and their end points
  obtain ⟨η, hη, hη', c₁, hf⟩ := exists_isRadialFunction_regDist Nat.hyperfilter_le_atTop hinv hZ
    (hne.image i) (image_subset_iff.mpr fun x hx => (hbase x).mp (le_of_lt hx)) (fun n z hz => by
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨(n : G) • x, smul_mem_largerIsotropy n.2 hx, hie n x⟩) hZc
  obtain ⟨Φ, hΦ⟩ := exists_isFlowLines hf hinv
  obtain ⟨e, he⟩ := exists_isEndPoint hf hinv hΦ
  have hpos : ∀ x, 0 < regDist Z η (i x) ↔ x ∉ largerIsotropy M H := fun x =>
    (regDist_pos_iff hZ (hne.image i) hη hη').trans (not_congr (hZi x))
  refine ⟨fun x => regDist Z η (i x), hf.continuous.comp hcont, fun x hx => ?_,
    (contDiff_expNegInvGlue_regDist hZ (hne.image i) hη hη').contMDiff.comp h.smooth,
    fun x => hf.nonneg _, fun n hn x => ?_, fun x => ?_, c₁ / 2, half_pos hf.pos,
    fun x hx h0 h1 => exists_curve_of_isRadialFunction h hΦ hx h0
      (h1.trans_lt (half_lt_self hf.pos)),
    fun c hc hcc => ⟨_, _, _, isFoliatedTube_of_isRadialFunction h hinv hf hΦ he hc
      (hcc.trans_lt (half_lt_self hf.pos))⟩⟩
  · exact ((hf.smooth.contDiffAt (hf.isOpen_pos.mem_nhds ((hpos x).mpr hx))).contMDiffAt.comp x
      (h.smooth x)).contMDiffWithinAt
  · simp only
    rw [hie]
    exact hf.map ⟨n, hn⟩ (i x)
  · have h1 := hpos x
    rw [(hf.nonneg (i x)).lt_iff_ne'] at h1
    exact not_iff_not.mp h1

end TopComb.CompactFixedTube

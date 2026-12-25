module

public import TopComb.TransformationGroups.CompactNonprincipalTube.ConicRadialFunction
public import TopComb.TransformationGroups.CompactNonprincipalTube.OrbitTypeCones
public import TopComb.TransformationGroups.CompactNonprincipalTube.RadialTube
public import TopComb.TransformationGroups.CompactSmoothEmbedding

/-!
# Foliated tubes about closed unions of orbit types

Let a compact Lie group `G` act smoothly on the closed manifold `M`, and let `A` be a closed
invariant subset for which `x ∈ A` depends only on the isotropy group of `x`, such as the union of
the nonprincipal orbits. There is a continuous invariant function `F ≥ 0` on `M` with zero set `A`,
smooth outside `A`, such that for all small `c` the set where `0 < F ≤ c` is the product of the
level `F = c` and `(0, 1]`: the factors `(0, 1]` are smooth curves that reach `A` at the parameter
`0`, and the end point defines a continuous equivariant retraction to `A`. The function `exp(-1/F)`
is smooth on `M` (`exists_isFoliatedTube_of_stabilizer`). The same holds for every closed invariant
subset that is conic in the charts of `M` (`exists_isFoliatedTube_of_conic`).

This extends Lemmas 3.6 and A of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory
for Equivariant Maps*, Lecture Notes in Mathematics 1632, Springer, 1996, pp. 58–61, to compact Lie
groups, as announced in Remark 3.4. The function is a regularized power of the distance to the image
of `A` in an equivariant embedding of `M` in an orthogonal representation. The gradient of its
logarithm is bounded below by a multiple of the inverse of the distance, since `A` is conic.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric Manifold MulAction
open TopComb.NonprincipalTube (Realization IsFoliatedTube InvariantRetraction)
open scoped ContDiff

namespace TopComb.CompactNonprincipalTube

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- An orthogonal representation as a homomorphism to the continuous linear equivalences. -/
def orthogonalEquiv {G : Type*} [Group G] {m : ℕ} (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) :
    G →* (EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) where
  toFun g := .equivOfInverse (orthogonalOp ρ g) (orthogonalOp ρ g⁻¹)
    (fun v => by
      have h := DFunLike.congr_fun (orthogonalOp_mul ρ g⁻¹ g) v
      rw [inv_mul_cancel, orthogonalOp_one] at h
      exact h.symm)
    (fun v => by
      have h := DFunLike.congr_fun (orthogonalOp_mul ρ g g⁻¹) v
      rw [mul_inv_cancel, orthogonalOp_one] at h
      exact h.symm)
  map_one' := by
    ext1
    funext v
    exact DFunLike.congr_fun (orthogonalOp_one ρ) v
  map_mul' g h := by
    ext1
    funext v
    exact DFunLike.congr_fun (orthogonalOp_mul ρ g h) v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

include I

/-- **Foliated tubes about conic sets.** The compact Lie group `G` acts smoothly on the closed
manifold `M`, and `A` is a closed invariant subset which is conic at every point in the coordinates
of the chart at this point. There is a continuous invariant function `F ≥ 0` on `M` with zero set
`A` which is smooth outside `A` and for which `exp(-1/F)` is smooth on `M`. Through every point with
`0 < F ≤ c₀` there is a smooth curve along which the derivative of `F` is positive. For
`0 < c ≤ c₀` the set where `F ≤ c` is foliated by smooth curves from the level `F = c` to `A`, with
a continuous equivariant end point map. -/
theorem exists_isFoliatedTube_of_conic {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {A : Set M} (hA : IsClosed A) (hinv : ∀ (g : G), ∀ x ∈ A, g • x ∈ A)
    (hconic : ∀ x, ConicAt U ((extChartAt IM x).symm ⁻¹' A) (extChartAt IM x x)) :
    ∃ F : M → ℝ, Continuous F ∧ ContMDiffOn IM 𝓘(ℝ, ℝ) ∞ F Aᶜ ∧
      ContMDiff IM 𝓘(ℝ, ℝ) ∞ (fun x => expNegInvGlue (F x)) ∧ (∀ x, 0 ≤ F x) ∧
      (∀ (g : G) x, F (g • x) = F x) ∧ (∀ x, F x = 0 ↔ x ∈ A) ∧
      ∃ c₀ > 0, (∀ x, 0 < F x → F x ≤ c₀ → ∃ σ : ℝ → M, σ 0 = x ∧
          ContMDiffAt 𝓘(ℝ, ℝ) IM ∞ σ 0 ∧ HasDerivAt (fun s => F (σ s)) (F x) 0) ∧
        ∀ c, 0 < c → c ≤ c₀ → ∃ (γ : M → ℝ → M) (π q : M → M),
          IsFoliatedTube IM (toPermHom G M) ⊥ F c γ π q := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · have h1 : ∀ c : ℝ, c ≤ 1 / 2 → ¬ (1 : ℝ) = c := fun c hc h => by linarith
    have h2 : ∀ c : ℝ, c ≤ 1 / 2 → ¬ (1 : ℝ) ≤ c := fun c hc h => by linarith
    refine ⟨fun _ => 1, continuous_const, contMDiffOn_const, contMDiff_const,
      fun _ => zero_le_one, fun _ _ => rfl, fun x => by simp, 1 / 2, by norm_num,
      fun x _ hx => absurd hx (h2 _ le_rfl), fun c _ hc => ⟨fun x _ => x, id, id, ?_⟩⟩
    exact
      { one := fun x _ _ => rfl
        mem := fun x hx _ _ _ => hx
        value := fun x _ hx => absurd hx (h1 c hc)
        value_zero := fun x _ hx => absurd hx (h1 c hc)
        smooth_curve := fun x _ hx => absurd hx (h1 c hc)
        continuousOn := fun p hp => absurd hp.1.2 (h1 c hc)
        smoothOn := fun p hp => absurd hp.1.2 (h1 c hc)
        smul := fun _ _ x _ hx => absurd hx (h1 c hc)
        foot_mem := fun x _ _ hx => absurd hx (h2 c hc)
        foot_smooth := fun x hx => absurd hx.2.2 (h2 c hc)
        curve_foot := fun x _ _ hx => absurd hx (h2 c hc)
        foot_curve := fun x _ hx => absurd hx (h1 c hc)
        proj_mem := fun x _ hx => absurd hx (h2 c hc)
        proj_fixed := fun _ _ _ => rfl
        proj_curve := fun x _ hx => absurd hx (h1 c hc)
        proj_continuousOn := continuousOn_id
        proj_smul := fun _ _ _ _ _ => rfl }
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
  let Z : Set (EuclideanSpace ℝ (Fin m)) := i '' A
  have hZ : IsClosed Z := (hA.isCompact.image hcont).isClosed
  have hZi : ∀ x, i x ∈ Z ↔ x ∈ A := fun x => hinj.mem_set_image
  have hZc : ∀ t ∈ range i, ConicAt U (W ∩ (i ∘ r) ⁻¹' Z) t := by
    rintro _ ⟨x, rfl⟩
    have h1 : r (i x) = x := h.leftInverse x
    refine (conicAt_iff_chart (IM := IM) (h := r) (T := i) (t := i x) (A := A)
      (h.retract_smooth.contMDiffAt (h.isOpen.mem_nhds (hmem x))) (h.smooth _) (by rw [h1])
      (Eventually.of_forall h.leftInverse) ?_).mpr (by rw [h1]; exact hconic x)
    filter_upwards [h.isOpen.mem_nhds (hmem x)] with z hz
    exact ⟨fun h2 => (hZi _).mp h2.2, fun h2 => ⟨hz, (hZi _).mpr h2⟩⟩
  obtain ⟨η, hη, hη', c₁, hf⟩ := exists_isRadialFunction_regDist hU h.invariant hZ (hne.image i)
    (image_subset_range i A) (fun g z hz => by
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨g • x, hinv g x hx, hie g x⟩) hZc
  obtain ⟨Φ, hΦ⟩ := exists_isFlowLines hf h.invariant
  obtain ⟨e, he⟩ := exists_isEndPoint hf h.invariant hΦ
  have hpos : ∀ x, 0 < regDist Z η (i x) ↔ x ∉ A := fun x =>
    (regDist_pos_iff hZ (hne.image i) hη hη').trans (not_congr (hZi x))
  refine ⟨fun x => regDist Z η (i x), hf.continuous.comp hcont, fun x hx => ?_,
    (contDiff_expNegInvGlue_regDist hZ (hne.image i) hη hη').contMDiff.comp h.smooth,
    fun x => hf.nonneg _, fun g x => ?_, fun x => ?_, c₁ / 2, half_pos hf.pos, fun x h0 h1 => ?_,
    fun c hc hcc => ⟨_, _, _, isFoliatedTube_of_isRadialFunction h hf hΦ he hc
      (hcc.trans_lt (half_lt_self hf.pos))⟩⟩
  · exact ((hf.smooth.contDiffAt (hf.isOpen_pos.mem_nhds ((hpos x).mpr hx))).contMDiffAt.comp x
      (h.smooth x)).contMDiffWithinAt
  · simp only
    rw [hie]
    exact hf.map g (i x)
  · have h1 := hpos x
    rw [(hf.nonneg (i x)).lt_iff_ne'] at h1
    exact not_iff_not.mp h1
  · exact exists_curve_of_isRadialFunction h hΦ h0 (h1.trans_lt (half_lt_self hf.pos))

/-- **Foliated tubes about closed unions of orbit types** (compare Kushkuley and Balanov, Lemmas 3.6
and A and Remark 3.4, pp. 58–61). The compact Lie group `G` acts smoothly on the closed manifold
`M`, and `A` is a closed invariant subset for which `x ∈ A` depends only on the isotropy group of
`x`. There is a continuous invariant function `F ≥ 0` on `M` with zero set `A` which is smooth
outside `A` and for which `exp(-1/F)` is smooth on `M`. Through every point with `0 < F ≤ c₀` there
is a smooth curve along which the derivative of `F` is positive. For `0 < c ≤ c₀` the set where
`F ≤ c` is foliated by smooth curves from the level `F = c` to `A`, with a continuous equivariant
end point map. -/
theorem exists_isFoliatedTube_of_stabilizer {A : Set M} (hA : IsClosed A)
    (hinv : ∀ (g : G), ∀ x ∈ A, g • x ∈ A)
    (htype : ∀ x y : M, stabilizer G x = stabilizer G y → x ∈ A → y ∈ A) :
    ∃ F : M → ℝ, Continuous F ∧ ContMDiffOn IM 𝓘(ℝ, ℝ) ∞ F Aᶜ ∧
      ContMDiff IM 𝓘(ℝ, ℝ) ∞ (fun x => expNegInvGlue (F x)) ∧ (∀ x, 0 ≤ F x) ∧
      (∀ (g : G) x, F (g • x) = F x) ∧ (∀ x, F x = 0 ↔ x ∈ A) ∧
      ∃ c₀ > 0, (∀ x, 0 < F x → F x ≤ c₀ → ∃ σ : ℝ → M, σ 0 = x ∧
          ContMDiffAt 𝓘(ℝ, ℝ) IM ∞ σ 0 ∧ HasDerivAt (fun s => F (σ s)) (F x) 0) ∧
        ∀ c, 0 < c → c ≤ c₀ → ∃ (γ : M → ℝ → M) (π q : M → M),
          IsFoliatedTube IM (toPermHom G M) ⊥ F c γ π q := by
  have : SecondCountableTopology M := by
    have : LocallyCompactSpace HM := IM.locallyCompactSpace
    have : SecondCountableTopology HM := IM.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact HM M
  exact exists_isFoliatedTube_of_conic I IM (U := hyperfilter ℕ) Nat.hyperfilter_le_atTop hA hinv
    (conicAt_chart_of_stabilizer I IM hA hinv htype)

end TopComb.CompactNonprincipalTube

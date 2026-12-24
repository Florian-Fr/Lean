module

public import TopComb.TransformationGroups.SmoothActions.SliceTheorem
public import TopComb.TransformationGroups.SmoothApproximation.InvariantCutoff
public import TopComb.TransformationGroups.SmoothApproximation.LinearTube
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Equivariant smooth embeddings near an orbit

Let the compact Lie group `G` act smoothly on the manifold `M`. Every point `x ∈ M` has an open
invariant neighbourhood `{τ ≠ 0}`, for a smooth invariant function `τ`, on which an equivariant
smooth map `ψ` of `M` to an orthogonal representation is an embedding (G. E. Bredon, *Introduction
to Compact Transformation Groups*, Academic Press, 1972, p. 316).

* `TwistedProduct.normSq`: the function `[g, v] ↦ |v|²` on `G ×_H V`;
* `IsSmoothTube.contMDiff_extend`: smooth maps with compact support on `G ×_H S`, extended by zero
  along a smooth tube;
* `exists_embedding_near_orbit`: the maps `ψ` and `τ`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Module TauCeti TopologicalSpace

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

open TwistedProduct

section NormSq

variable {G : Type*} [Group G] {H : Subgroup G} {n : ℕ}
  (ρ : H →* Matrix.orthogonalGroup (Fin n) ℝ)

/-- The function `[g, v] ↦ |v|²` on `G ×_H V`, for an orthogonal representation `V` of `H`. -/
def TwistedProduct.normSq :
    letI := orthogonalDistribMulAction ρ
    TwistedProduct H (EuclideanSpace ℝ (Fin n)) → ℝ :=
  letI := orthogonalDistribMulAction ρ
  lift (fun _ v ↦ ‖v‖ ^ 2) fun _ h v ↦ by
    have h1 : ‖h • v‖ = ‖v‖ :=
      ContinuousLinearMap.norm_map_of_mem_unitary (orthogonalOp_mem_unitary ρ h) v
    rw [h1]

theorem TwistedProduct.normSq_mk (g : G) (v : EuclideanSpace ℝ (Fin n)) :
    letI := orthogonalDistribMulAction ρ
    normSq ρ (mk g v) = ‖v‖ ^ 2 :=
  letI := orthogonalDistribMulAction ρ
  lift_mk _ _ g v

/-- The function `[g, v] ↦ |v|²` is invariant under `G`. -/
theorem TwistedProduct.normSq_smul (g : G) :
    letI := orthogonalDistribMulAction ρ
    ∀ z, normSq ρ (g • z) = normSq ρ z :=
  letI := orthogonalDistribMulAction ρ
  ind fun g' v ↦ by rw [smul_mk, normSq_mk, normSq_mk]

end NormSq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]

/-- The function `[g, v] ↦ |v|²` is smooth. -/
theorem TwistedProduct.contMDiff_normSq {H : Subgroup G} (hH : IsClosed (H : Set G)) {n : ℕ}
    (ρ : H →* Matrix.orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ) :
    letI := orthogonalDistribMulAction ρ
    letI := smoothChartedSpace I (isSmoothSubgroupAction_orthogonal I hH ρ hρ)
    ContMDiff 𝓘(ℝ, SmoothModelSpace I H (EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) ∞ (normSq ρ) := by
  let _ := orthogonalDistribMulAction ρ
  have hS := isSmoothSubgroupAction_orthogonal I hH ρ hρ
  let _ := smoothChartedSpace I hS
  exact (contMDiff_iff_comp_mk' I hS).2 (((contDiff_norm_sq ℝ).contMDiff.comp
    contMDiff_snd).congr fun p ↦ normSq_mk ρ p.1 p.2)

omit [T2Space G] [FiniteDimensional ℝ E] [I.Boundaryless] in
include I in
/-- The sets `{|v|² ≤ c}` in `G ×_H V` are compact. -/
theorem TwistedProduct.isCompact_normSq_le {H : Subgroup G} {n : ℕ}
    (ρ : H →* Matrix.orthogonalGroup (Fin n) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    letI := orthogonalDistribMulAction ρ
    IsCompact {z | normSq ρ z ≤ c} := by
  let _ := orthogonalDistribMulAction ρ
  have h1 : IsCompact ((univ : Set G) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) √c) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have h2 := h1.image (continuous_mk' (H := H) (A := EuclideanSpace ℝ (Fin n)))
  convert h2 using 1
  ext z
  constructor
  · intro hz
    obtain ⟨g, v, rfl⟩ := mk_surjective z
    refine ⟨(g, v), ⟨mem_univ _, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact Real.le_sqrt_of_sq_le ((normSq_mk ρ g v).symm.trans_le hz)
  · rintro ⟨⟨g, v⟩, ⟨-, hv⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    refine (normSq_mk ρ g v).trans_le ?_
    exact (pow_le_pow_left₀ (norm_nonneg v) hv 2).trans_eq (Real.sq_sqrt hc)

section Extend

variable {H : Subgroup G} {hH : IsClosed (H : Set G)}
  {ES : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
  {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [IS.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S] [T2Space S]
  [MulAction H S]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Extension by zero along a smooth tube.** A smooth map `A` with compact support on `G ×_H S`,
extended by `0` from the image of a smooth tube `φ : G ×_H S → M` to `M`, is smooth. -/
theorem IsSmoothTube.contMDiff_extend [T2Space M] {hS : IsSmoothSubgroupAction I IS S hH}
    {φ : TwistedProduct H S → M} (hφ : IsSmoothTube I IM hS φ) {A : TwistedProduct H S → F}
    (hA : letI := smoothChartedSpace I hS
      ContMDiff 𝓘(ℝ, SmoothModelSpace I H ES) 𝓘(ℝ, F) ∞ A) (hc : HasCompactSupport A) :
    ContMDiff IM 𝓘(ℝ, F) ∞ (extend φ A 0) := by
  let _ := smoothChartedSpace I hS
  obtain ⟨Φ, hΦ⟩ := hφ.exists_diffeomorph
  have h1 : HasCompactSupport (A ∘ Φ.symm) :=
    hc.comp_homeomorph Φ.symm.toHomeomorph
  have h2 := ContMDiff.extend_zero h1 (hA.comp Φ.symm.contMDiff)
  have h3 : extend φ A 0 = Subtype.val.extend (A ∘ Φ.symm) 0 := by
    funext y
    by_cases hy : y ∈ range φ
    · obtain ⟨z, rfl⟩ := hy
      rw [hφ.injective.extend_apply, ← hΦ z, Subtype.val_injective.extend_apply]
      exact (congrArg A (Φ.symm_apply_apply z)).symm
    · rw [extend_apply' _ _ _ hy, extend_apply']
      rintro ⟨w, rfl⟩
      exact hy w.2
  rw [h3]
  exact h2

end Extend

variable
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

include I IM in
/-- **Equivariant embeddings near an orbit** (Bredon, *Introduction to Compact Transformation
Groups*, p. 316). For `x ∈ M` there are an equivariant smooth map `ψ` of `M` to an orthogonal
representation `ℝᵐ` of `G` and a smooth invariant function `τ` with `τ(x) ≠ 0` such that `ψ` has a
smooth left inverse `L` on the set `{τ ≠ 0}`: it maps this set into an open set `O` on which `L` is
smooth, and `L(ψ(y)) = y`. -/
theorem exists_embedding_near_orbit (x : M) :
    ∃ (m : ℕ) (η : G →* Matrix.orthogonalGroup (Fin m) ℝ) (ψ : M → EuclideanSpace ℝ (Fin m))
      (τ : M → ℝ) (O : Set (EuclideanSpace ℝ (Fin m))) (L : EuclideanSpace ℝ (Fin m) → M),
      Continuous η ∧ ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ ψ ∧
      (∀ (g : G) y, ψ (g • y) = orthogonalOp η g (ψ y)) ∧ ContMDiff IM 𝓘(ℝ, ℝ) ∞ τ ∧
      (∀ (g : G) y, τ (g • y) = τ y) ∧ τ x ≠ 0 ∧ IsOpen O ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) IM ∞ L O ∧
      ∀ y, τ y ≠ 0 → ψ y ∈ O ∧ L (ψ y) = y := by
  have hcl := isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x
  obtain ⟨n, ρ, hρ, φ, hφ, hφx⟩ := exists_isSmoothTube I IM (G := G) x
  let _ := orthogonalDistribMulAction ρ
  have hS := isSmoothSubgroupAction_orthogonal I hcl ρ hρ
  let _ := smoothChartedSpace I hS
  obtain ⟨m, η, Φ, O, L, hη, hO, hΦ, hΦe, hL, hLΦ⟩ := exists_linearTube I hcl ρ hρ
  have hq := contMDiff_normSq I hcl ρ hρ
  have hs (c : ℝ) : ContMDiff 𝓘(ℝ, SmoothModelSpace I (stabilizer G x)
      (EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) ∞ fun z ↦ Real.smoothTransition (c - normSq ρ z) :=
    (Real.smoothTransition.contDiff.contMDiff (n := ∞)).comp
      ((contDiff_const.sub contDiff_id).contMDiff.comp hq)
  have hsupp {F : Type} [NormedAddCommGroup F] {c : ℝ} (hc : 0 ≤ c)
      {A : TwistedProduct (stabilizer G x) (EuclideanSpace ℝ (Fin n)) → F}
      (hA : ∀ z, c < normSq ρ z → A z = 0) :
      HasCompactSupport A :=
    have := (hφ.isOpenEmbedding.isEmbedding.t2Space : T2Space (TwistedProduct (stabilizer G x)
      (EuclideanSpace ℝ (Fin n))))
    .intro (isCompact_normSq_le I ρ hc) fun z hz ↦ hA z (not_le.1 hz)
  let A : TwistedProduct (stabilizer G x) (EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) := fun z ↦ Real.smoothTransition (2 - normSq ρ z) • Φ z
  let T : TwistedProduct (stabilizer G x) (EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun z ↦ Real.smoothTransition (1 - normSq ρ z)
  have hA : HasCompactSupport A := hsupp zero_le_two fun z hz ↦ by
    simp only [A]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  have hT : HasCompactSupport T := hsupp zero_le_one fun z hz ↦
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hinv (g : G) {y : M} (hy : y ∉ range φ) : g • y ∉ range φ := fun ⟨z, hz⟩ ↦
    hy ⟨g⁻¹ • z, by rw [hφ.equivariant, hz, inv_smul_smul]⟩
  have hψφ (z) : extend φ A 0 (φ z) = A z := hφ.injective.extend_apply _ _ _
  have hτφ (z) : extend φ T 0 (φ z) = T z := hφ.injective.extend_apply _ _ _
  refine ⟨m, η, extend φ A 0, extend φ T 0, O, φ ∘ L, hη,
    hφ.contMDiff_extend I ((hs 2).smul hΦ) hA, fun g y ↦ ?_, hφ.contMDiff_extend I (hs 1) hT,
    fun g y ↦ ?_, ?_, hO, hφ.contMDiff.comp_contMDiffOn hL, fun y hy ↦ ?_⟩
  · by_cases hy : y ∈ range φ
    · obtain ⟨z, rfl⟩ := hy
      rw [← hφ.equivariant, hψφ, hψφ]
      simp only [A]
      rw [normSq_smul, hΦe, _root_.map_smul]
    · rw [extend_apply' _ _ _ (hinv g hy), extend_apply' _ _ _ hy]
      exact (map_zero _).symm
  · by_cases hy : y ∈ range φ
    · obtain ⟨z, rfl⟩ := hy
      rw [← hφ.equivariant, hτφ, hτφ]
      simp only [T]
      rw [normSq_smul]
    · rw [extend_apply' _ _ _ (hinv g hy), extend_apply' _ _ _ hy]
      rfl
  · have h1 : extend φ T 0 x = T (mk 1 0) := (congrArg (extend φ T 0) hφx).symm.trans (hτφ _)
    have h2 : normSq ρ (mk 1 0) = 0 := (normSq_mk ρ 1 0).trans (by simp)
    rw [h1]
    simp only [T]
    rw [h2, Real.smoothTransition.one_of_one_le (by norm_num)]
    exact one_ne_zero
  · by_cases hy' : y ∈ range φ
    · obtain ⟨z, rfl⟩ := hy'
      rw [hτφ] at hy
      have h1 : normSq ρ z < 1 := by
        by_contra h
        exact hy (Real.smoothTransition.zero_of_nonpos (by linarith))
      have h2 : A z = Φ z := by
        simp only [A]
        rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
      rw [hψφ, h2]
      exact ⟨(hLΦ z).1, congrArg φ (hLΦ z).2⟩
    · exact (hy (extend_apply' _ _ _ hy')).elim

end TopComb

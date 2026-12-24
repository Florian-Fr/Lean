module

public import TopComb.TransformationGroups.SmoothTubes.Isotopy
public import TopComb.Smooth.IsotopyEquivariant
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Extension

/-!
# Isotopic tubes and equivariant diffeomorphisms

Let a compact Lie group `G` act smoothly on the closed manifold `M`, and let `φ` and `ψ` be isotopic
open invariant tubes of `f : A → M`. The isotopy is realized on a compact invariant subset of the
bundle by an equivariant diffeomorphism of `M` (G. E. Bredon, *Introduction to Compact
Transformation Groups*, Academic Press, 1972, Sections VI.2 and VI.3).

* `TopComb.TubeIsotopic.exists_diffeomorph`: this statement. The isotopy of the compact subset
  extends to an isotopy of `M`, which Theorem VI.3.1 makes equivariant.
-/

@[expose] public section

noncomputable section

open Bundle Set Function Manifold TauCeti Topology

open scoped ContDiff Manifold

namespace TopComb

/-- **Local diffeomorphisms of manifolds without boundary are immersions.** -/
theorem _root_.IsLocalDiffeomorph.isImmersion_of_boundaryless {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
    {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A] {B : Type*}
    [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B] {f : A → B}
    (hf : IsLocalDiffeomorph I J ∞ f) : IsImmersion I J ∞ f := by
  refine TauCeti.isImmersion_iff_forall_isImmersionAt.2 fun y ↦ ?_
  exact hf.contMDiff.contMDiffOn.isImmersionAt_of_comp_eventuallyEq_id isOpen_univ (mem_univ y)
    (by simp) ((hf y).contMDiffAt_localInverse.mdifferentiableAt (by simp))
    (hf y).localInverse_eventuallyEq_left

variable {G : Type*} [Group G]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G] [CompactSpace G]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [IA.Boundaryless]
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ξ : A → Type*} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
  [FiberBundle F ξ] [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ IA]
  [MulAction G (TotalSpace F ξ)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {η : A → Type*} [TopologicalSpace (TotalSpace F' η)]
  [∀ x, TopologicalSpace (η x)] [∀ x, AddCommGroup (η x)] [∀ x, Module ℝ (η x)]
  [FiberBundle F' η] {f : A → M} {φ : TotalSpace F ξ → M} {ψ : TotalSpace F' η → M}
  {θ : SmoothBundleEquiv IA F ξ F' η}

include I in
/-- **Isotopic tubes are carried to each other by equivariant diffeomorphisms** (compare Bredon,
*Introduction to Compact Transformation Groups*, Theorems VI.2.6 (p. 310) and VI.3.1 (p. 313)). Let
`φ` and `ψ` be isotopic open invariant tubes in the closed `G`-manifold `M`, with the equivalence
`θ : ξ → η`. For every compact invariant set `C ⊆ E(ξ)` there is an equivariant diffeomorphism `D`
of `M` with `D(ψ(θ(p))) = φ(p)` for `p ∈ C`. -/
theorem TubeIsotopic.exists_diffeomorph (H : TubeIsotopic G IA IM f φ ψ θ)
    {C : Set (TotalSpace F ξ)} (hC : IsCompact C) (hCg : ∀ (g : G), ∀ p ∈ C, g • p ∈ C) :
    ∃ D : M ≃ₘ⟮IM, IM⟯ M, (∀ (g : G) x, D (g • x) = g • D x) ∧
      ∀ p ∈ C, D (ψ (θ.total p)) = φ p := by
  obtain ⟨Φ, hΦ, hΦt, hΦ0, hΦ1⟩ := H
  have hs : ∀ t : ℝ, ContMDiff (IA.prod 𝓘(ℝ, F)) IM ∞ fun p : TotalSpace F ξ ↦ Φ (t, p) :=
    fun t ↦ hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  let S : SmoothIsotopy (I := IA.prod 𝓘(ℝ, F)) (J := IM) (n := ∞) ⟨_, hs 0⟩ ⟨_, hs 1⟩ :=
    { toContMDiffMap := ⟨fun q : unitInterval × TotalSpace F ξ ↦ Φ (q.1, q.2),
        hΦ.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd)⟩
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl
      isSmoothEmbedding := fun t ↦
        ⟨(hΦt t).isLocalDiffeomorph.isImmersion_of_boundaryless,
          (IsOpenEmbedding.of_continuous_injective_isOpenMap (hs t).continuous
            (hΦt t).injective (hΦt t).isLocalDiffeomorph.isOpenMap).isEmbedding⟩ }
  obtain ⟨Λ, -, -, -, hΛ⟩ := S.exists_diffeotopy_apply_eq hC (m := ⊤) le_top (by simp)
  let s : ℝ → unitInterval := fun t ↦ projIcc 0 1 zero_le_one (tubeStep t)
  have hst : ∀ t, (s t : ℝ) = tubeStep t := fun t ↦
    congrArg Subtype.val (projIcc_of_mem _ ⟨tubeStep_nonneg t, tubeStep_le_one t⟩)
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod IM) ((𝓡∂ 1).prod IM) ∞ fun q : ℝ × M ↦ (s q.1, q.2) :=
    ((contMDiffOn_projIcc.comp_contMDiff contDiff_tubeStep.contMDiff
      fun t ↦ ⟨tubeStep_nonneg t, tubeStep_le_one t⟩).comp contMDiff_fst).prodMk contMDiff_snd
  have hs0 : s 0 = 0 := Subtype.ext ((hst 0).trans (tubeStep_of_le (by norm_num)))
  have hs1 : s 1 = 1 := Subtype.ext ((hst 1).trans (tubeStep_of_ge (by norm_num)))
  obtain ⟨Ψ, hΨ, hΨe, -⟩ := exists_equivariant_diffeotopy_of_real (J := I) (G := G)
    (F := fun q : ℝ × M ↦ Λ (s q.1, q.2)) (Finv := fun q ↦ Λ.symm (s q.1, q.2))
    (Λ.contMDiff.comp hsm) (Λ.symm.contMDiff.comp hsm)
    (fun q ↦ by
      rw [Diffeotopy.symm_apply, Diffeotopy.coe_apply]
      exact Λ.symm_apply_apply (_, _))
    (fun q ↦ by
      rw [Diffeotopy.symm_apply, Diffeotopy.coe_apply]
      exact Λ.apply_symm_apply (_, _))
    (fun x ↦ by rw [hs0, Λ.apply_zero]) isCompact_univ (fun x hx ↦ (hx (mem_univ x)).elim)
  have hΛ' : ∀ t : unitInterval, ∀ p ∈ C, Λ (t, Φ (0, p)) = Φ (Real.smoothTransition t, p) :=
    fun t p hp ↦ hΛ t p hp
  refine ⟨Ψ.final, fun g x ↦ ?_, fun p hp ↦ ?_⟩
  · rw [Diffeotopy.final_apply, Diffeotopy.final_apply, hΨ]
  · rw [Diffeotopy.final_apply, ← hΦ0 0 p (by norm_num), hΨe _ fun t g ↦ ?_]
    · change Λ (s 1, _) = _
      rw [hs1, hΛ' _ p hp, hΦ1 _ p]
      simp
      norm_num
    · change Λ (s t, g • Φ (0, p)) = g • Λ (s t, Φ (0, p))
      rw [← (hΦt 0).map_smul, hΛ' _ _ (hCg g p hp), hΛ' _ p hp, (hΦt _).map_smul]

end TopComb

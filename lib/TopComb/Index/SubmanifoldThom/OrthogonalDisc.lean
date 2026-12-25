module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Metric
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional

/-!
# Small discs orthogonal to a submanifold

Let `N` be a smooth submanifold of a manifold `M` whose tangent spaces carry inner products. At
each point of `N` there are smoothly embedded closed discs of complementary dimension, inside any
prescribed neighbourhood, which are orthogonal to `N` at their centre and meet `N` only there.
-/

@[expose] public section

noncomputable section

open Bundle Set Module Metric Filter Topology TauCeti Function
open scoped Manifold ContDiff InnerProductSpace

namespace TopComb.SubmanifoldThom

variable {N M E V P : Type*} [TopologicalSpace N] [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  (f : SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ N M) (x : N)

/-- A smoothly embedded disc with centre `f x` whose tangent space at the centre is a given
subspace of the ambient tangent space. The parametrization is a smooth embedding of the open ball
of radius two; the disc itself is the image of the closed unit ball. -/
structure IsDisc (σ : P → M) (y : M) (Q : Submodule ℝ (TangentSpace 𝓘(ℝ, V) y)) : Prop where
  center : σ 0 = y
  contMDiffOn : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, V) ∞ σ (ball 0 2)
  isEmbedding : IsEmbedding ((ball (0 : P) 2).domRestrict σ)
  mfderiv_injective : ∀ v ∈ ball (0 : P) 2, Injective (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, V) σ v)
  range_mfderiv : (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, V) σ 0).range = Q

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
/-- In coordinates a submanifold is locally met by a complementary affine subspace only in one
point. -/
theorem exists_nhds_eq_zero (B : P →L[ℝ] V)
    (hT : ∀ u p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f x u = B p → p = 0)
    (hd : finrank ℝ E + finrank ℝ P = finrank ℝ V) :
    ∃ Ω ∈ 𝓝 (f x), ∃ δ > 0, ∀ y p, ‖p‖ < δ → f y ∈ Ω →
      extChartAt 𝓘(ℝ, V) (f x) (f y) = extChartAt 𝓘(ℝ, V) (f x) (f x) + B p → p = 0 := by
  let c := extChartAt 𝓘(ℝ, V) (f x)
  let φ := extChartAt 𝓘(ℝ, E) x
  let F : E → V := c ∘ f ∘ φ.symm
  have hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f x := f.contMDiff x
  have hF : ContDiffAt ℝ ∞ F (φ x) := by
    have h := (contMDiffAt_iff.mp hf).2
    rwa [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
  have hD : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f x = fderiv ℝ F (φ x) := by
    rw [(hf.mdifferentiableAt (by simp)).mfderiv, ModelWithCorners.range_eq_univ,
      fderivWithin_univ]
    rfl
  have hinj : Injective (fderiv ℝ F (φ x)) := by
    have h := f.isImmersion.mfderiv_injective (by simp) x
    rwa [hD] at h
  let h : E × P → V := fun z => F z.1 - B z.2
  let h' : E × P →L[ℝ] V := (fderiv ℝ F (φ x)).comp (ContinuousLinearMap.fst ℝ E P) -
    B.comp (ContinuousLinearMap.snd ℝ E P)
  have hs : HasStrictFDerivAt h h' (φ x, (0 : P)) :=
    ((ContDiffAt.hasStrictFDerivAt_fderiv hF (by simp)).comp (φ x, (0 : P))
      hasStrictFDerivAt_fst).sub
      (B.hasStrictFDerivAt.comp (φ x, (0 : P)) hasStrictFDerivAt_snd)
  have hi : Injective h' := by
    refine (injective_iff_map_eq_zero h').mpr fun z hz => ?_
    have hz' : fderiv ℝ F (φ x) z.1 = B z.2 := sub_eq_zero.mp hz
    have h2 : z.2 = 0 := hT z.1 z.2 (by rw [hD]; exact hz')
    refine Prod.ext (hinj ?_) h2
    rw [hz', h2, map_zero]
    exact (map_zero _).symm
  let e : (E × P) ≃L[ℝ] V := (LinearEquiv.ofInjectiveOfFinrankEq h'.toLinearMap hi
    (by rw [finrank_prod, hd])).toContinuousLinearEquiv
  have hs' : HasStrictFDerivAt h (e : E × P →L[ℝ] V) (φ x, (0 : P)) := by
    convert hs using 1
    ext z <;> rfl
  let H := hs'.toOpenPartialHomeomorph h
  have hH : H.source ∈ 𝓝 (φ x, (0 : P)) :=
    H.open_source.mem_nhds hs'.mem_toOpenPartialHomeomorph_source
  obtain ⟨s, hs₁, t, ht, hst⟩ := mem_nhds_prod_iff.mp hH
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhds_iff.mp ht
  have hn : φ.source ∩ φ ⁻¹' s ∈ 𝓝 x :=
    inter_mem (extChartAt_source_mem_nhds x) ((continuousAt_extChartAt x).preimage_mem_nhds hs₁)
  rw [f.isEmbedding.isInducing.nhds_eq_comap] at hn
  obtain ⟨Ω, hΩ, hΩs⟩ := hn
  refine ⟨Ω, hΩ, δ, hδ, fun y p hp hy he => ?_⟩
  have hy' := hΩs hy
  have h₁ : (φ y, p) ∈ H.source := hst ⟨hy'.2, hδt (by simpa using hp)⟩
  have h₂ : h (φ y, p) = h (φ x, 0) := by
    change c (f (φ.symm (φ y))) - B p = c (f (φ.symm (φ x))) - B 0
    rw [φ.left_inv hy'.1, φ.left_inv (mem_extChartAt_source x), he, map_zero, sub_zero]
    exact add_sub_cancel_right _ _
  exact congrArg Prod.snd
    (H.injOn h₁ hs'.mem_toOpenPartialHomeomorph_source h₂)

/-- Small discs in a prescribed complementary direction. -/
theorem exists_isDisc (B : P →L[ℝ] V) (hB : Injective B)
    (hT : ∀ u p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f x u = B p → p = 0)
    (hd : finrank ℝ E + finrank ℝ P = finrank ℝ V)
    {Ω : Set M} (hΩ : Ω ∈ 𝓝 (f x)) (Q : Submodule ℝ (TangentSpace 𝓘(ℝ, V) (f x)))
    (hQ : (B : P →ₗ[ℝ] V).range = Q) :
    ∃ σ : P → M, IsDisc σ (f x) Q ∧ MapsTo σ (ball 0 2) Ω ∧
      ∀ v ∈ ball (0 : P) 2, σ v ∈ range f → v = 0 := by
  let c := extChartAt 𝓘(ℝ, V) (f x)
  let a := c (f x)
  obtain ⟨Ω', hΩ', δ, hδ, hex⟩ := exists_nhds_eq_zero f x B hT hd
  have hct : IsOpen c.target := isOpen_extChartAt_target _
  have ha : c.symm a = f x := extChartAt_to_inv _
  have hsymm : ContinuousAt c.symm a := continuousAt_extChartAt_symm _
  have hnear : ∀ᶠ p in 𝓝 (0 : P), a + B p ∈ c.target ∧ c.symm (a + B p) ∈ Ω ∩ Ω' := by
    have hl : Tendsto (fun p : P => a + B p) (𝓝 0) (𝓝 a) := by
      have h : Continuous fun p : P => a + B p := by fun_prop
      simpa using h.tendsto 0
    have h₁ : c.symm ⁻¹' (Ω ∩ Ω') ∈ 𝓝 a := hsymm.preimage_mem_nhds
      (by rw [ha]; exact inter_mem hΩ hΩ')
    filter_upwards [hl (hct.mem_nhds (mem_extChartAt_target _)), hl h₁] with p h₂ h₃
    exact ⟨h₂, h₃⟩
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  let ε := min r δ / 2
  have hε : 0 < ε := half_pos (lt_min hr hδ)
  have hsmall : ∀ v ∈ ball (0 : P) 2, ‖ε • v‖ < min r δ := fun v hv => by
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    have := mem_ball_zero_iff.mp hv
    calc ε * ‖v‖ < ε * 2 := mul_lt_mul_of_pos_left this hε
      _ = min r δ := by simp [ε]
  let A : P → V := fun v => a + B (ε • v)
  have hAt : ∀ v ∈ ball (0 : P) 2, A v ∈ c.target ∧ c.symm (A v) ∈ Ω ∩ Ω' := fun v hv =>
    hb _ (mem_ball_zero_iff.mpr ((hsmall v hv).trans_le (min_le_left _ _)))
  have hAi : Injective A := fun u v h =>
    smul_right_injective P hε.ne' (hB (add_left_cancel h))
  have hAs : ContDiff ℝ ∞ A := by fun_prop
  have hA' (v : P) : HasFDerivAt A (ε • B) v := by
    have h := ((ε • B).hasFDerivAt (x := v)).const_add a
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    simp [A]
  have hcs : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c.symm c.target := contMDiffOn_extChartAt_symm _
  have hder : ∀ v ∈ ball (0 : P) 2, HasMFDerivAt 𝓘(ℝ, P) 𝓘(ℝ, V) (c.symm ∘ A) v
      ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c.symm (A v)).comp (ε • B)) := fun v hv =>
    ((hcs.contMDiffAt (hct.mem_nhds (hAt v hv).1)).mdifferentiableAt (by simp)).hasMFDerivAt.comp v
      (hA' v).hasMFDerivAt
  have h02 : (0 : P) ∈ ball (0 : P) 2 := mem_ball_self two_pos
  have hA0 : A 0 = a := by simp [A]
  refine ⟨c.symm ∘ A, ⟨?_, ?_, ?_, ?_, ?_⟩, fun v hv => (hAt v hv).2.1, ?_⟩
  · exact (congrArg c.symm hA0).trans ha
  · exact hcs.comp hAs.contMDiff.contMDiffOn fun v hv => (hAt v hv).1
  · let g : ball (0 : P) 2 → c.source := fun v => ⟨c.symm (A v), c.map_target (hAt v v.2).1⟩
    have hgc : Continuous g := by
      refine Continuous.subtype_mk ?_ _
      exact hcs.continuousOn.comp_continuous (hAs.continuous.comp continuous_subtype_val)
        fun v => (hAt v v.2).1
    have hAe : IsEmbedding A := by
      have hinj : LinearMap.ker (ε • B : P →L[ℝ] V).toLinearMap = ⊥ :=
        LinearMap.ker_eq_bot.mpr fun u w huw => hB (smul_right_injective V hε.ne' huw)
      have h := (Homeomorph.addLeft a).isEmbedding.comp
        (LinearMap.isClosedEmbedding_of_injective hinj).isEmbedding
      refine (show A = _ from ?_) ▸ h
      funext v
      simp [A]
    have hcc : Continuous (c.source.domRestrict c) :=
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_extChartAt _)
    have hge : IsEmbedding g := by
      refine IsEmbedding.of_comp hgc hcc ?_
      refine (show c.source.domRestrict c ∘ g = A ∘ Subtype.val from ?_) ▸
        hAe.comp IsEmbedding.subtypeVal
      funext v
      exact c.right_inv (hAt v v.2).1
    exact IsEmbedding.subtypeVal.comp hge
  · intro v hv
    rw [(hder v hv).mfderiv]
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, V)) (hAt v hv).1
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    refine h.bijective.1.comp fun u w huw => ?_
    exact hB (smul_right_injective V hε.ne' huw)
  · have h := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ, V)) (x := f x)
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    have hid : ∀ b, b = a → ∀ u : V, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c.symm b u = u := by
      rintro _ rfl u
      exact congrArg (fun L : V →L[ℝ] V => L u) h
    have hv (v : P) : mfderiv 𝓘(ℝ, P) 𝓘(ℝ, V) (c.symm ∘ A) 0 v = ε • B v := by
      rw [(hder 0 h02).mfderiv]
      exact hid _ hA0 _
    rw [← hQ]
    ext u
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨ε • v, (map_smul B ε v).trans (hv v).symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨ε⁻¹ • v, (hv _).trans ?_⟩
      rw [map_smul, smul_inv_smul₀ hε.ne']
      rfl
  · rintro v hv ⟨y, hy⟩
    have h₁ : c (f y) = a + B (ε • v) := by
      rw [hy]
      exact c.right_inv (hAt v hv).1
    have h₂ := hex y (ε • v) ((hsmall v hv).trans_le (min_le_right _ _))
      (hy ▸ (hAt v hv).2.2) h₁
    exact (smul_eq_zero.mp h₂).resolve_left hε.ne'

/-- **Orthogonal discs.** In every neighbourhood of a point of a submanifold there is a smoothly
embedded disc of complementary dimension, centred at this point, orthogonal to the submanifold and
meeting it only in the centre. -/
theorem exists_orthogonal_disc [RiemannianBundle (fun y : M => TangentSpace 𝓘(ℝ, V) y)]
    (hd : finrank ℝ E + finrank ℝ P = finrank ℝ V) {Ω : Set M} (hΩ : Ω ∈ 𝓝 (f x)) :
    ∃ σ : P → M, IsDisc σ (f x) (f.tangentRange x (by simp))ᗮ ∧ MapsTo σ (ball 0 2) Ω ∧
      ∀ v ∈ ball (0 : P) 2, σ v ∈ range f → v = 0 := by
  let T := f.tangentRange x (by simp : (∞ : ℕ∞ω) ≠ 0)
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, V) (f x)) := inferInstanceAs (FiniteDimensional ℝ V)
  have hT : finrank ℝ T = finrank ℝ E :=
    LinearMap.finrank_range_of_inj (f.isImmersion.mfderiv_injective (by simp) x)
  have hQ : finrank ℝ P = finrank ℝ Tᗮ := by
    have h : finrank ℝ T + finrank ℝ Tᗮ = finrank ℝ V := T.finrank_add_finrank_orthogonal
    omega
  let L : P ≃ₗ[ℝ] Tᗮ := LinearEquiv.ofFinrankEq _ _ hQ
  let B₀ : P →ₗ[ℝ] V := Tᗮ.subtype.comp L.toLinearMap
  refine exists_isDisc f x (LinearMap.toContinuousLinearMap B₀)
    (Subtype.val_injective.comp L.injective) (fun u p h => ?_) hd hΩ _ ?_
  · have h₁ : (L p : TangentSpace 𝓘(ℝ, V) (f x)) ∈ T := ⟨u, h⟩
    have h₂ := Submodule.disjoint_def.mp T.orthogonal_disjoint _ h₁ (L p).2
    exact L.map_eq_zero_iff.mp (Subtype.ext h₂)
  · ext u
    constructor
    · rintro ⟨p, rfl⟩
      exact (L p).2
    · intro hu
      exact ⟨L.symm ⟨u, hu⟩, congrArg Subtype.val (L.apply_symm_apply ⟨u, hu⟩)⟩

end TopComb.SubmanifoldThom

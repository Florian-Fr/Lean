module

public import TopComb.Manifold.StrongWhitney.Defs
public import TopComb.Manifold.StrongWhitney.Generic
public import TopComb.Manifold.StrongWhitney.Veronese
public import TopComb.Manifold.StrongWhitney.Charts
public import Mathlib.Geometry.Manifold.WhitneyEmbedding

@[expose] public section

/-!
# Whitney's generic projection: the weak Whitney theorem and self-transverse immersions

Let `M` be a compact smooth manifold modelled on `ℝ^p`. Mathlib embeds `M` smoothly in some
`ℝ^N` (`exists_embedding_euclidean_of_compact`). After the cubic lift `veronese` the secants and
tangent spaces are in general position (`Veronese.lean`); in the finitely many charts covering
`M`, the pieces form a `GeneralPosition` family, and a generic linear projection
(`Generic.lean`) gives:

* `exists_embedding_two_mul_add_one`: **the weak Whitney embedding theorem**: a smooth embedding
  `M → ℝ^{2p+1}` (smooth, a closed embedding, with injective differential);
* `exists_isSelfTransverseImmersion`: for `1 ≤ p`, a self-transverse immersion `M → ℝ^{2p}`:
  finitely many double points, all transverse, and no triple points.

Finiteness of the double points: they form a closed set (an immersion is locally injective, so
they stay away from the diagonal), hence a compact one, and each of them is isolated (the
difference of the two branches has an invertible derivative there, by transversality and
`2p = p + p`).
-/

noncomputable section

open Set Function Topology Filter Module
open scoped Manifold ContDiff

namespace TopComb.StrongWhitney

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- The target `ℝ^N × ℝ × ℝ^N × L(ℝ^N, ℝ^N)` of the cubic lift of `ℝ^N`. -/
abbrev Lift (N : ℕ) := E N × ℝ × E N × (E N →L[ℝ] E N)

instance (N : ℕ) : Nontrivial (Lift N) := ⟨⟨(0, 1, 0, 0), 0, by simp [Prod.ext_iff]⟩⟩

variable {p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E p) M]
  [IsManifold 𝓘(ℝ, E p) ∞ M]

/-- **The setup.** A smooth embedding `e : M → ℝ^N` with injective differential and finitely many
charts covering `M`, in which the lifted pieces `veronese ∘ e ∘ (extChartAt x).symm` are in
general position. -/
theorem exists_generalPosition [T2Space M] [CompactSpace M] :
    ∃ (N : ℕ) (e : M → E N) (s : Finset M), ContMDiff 𝓘(ℝ, E p) 𝓘(ℝ, E N) ∞ e ∧ Injective e ∧
      (∀ x, ∃ i ∈ s, x ∈ (extChartAt 𝓘(ℝ, E p) i).source) ∧
      GeneralPosition (fun i : s => (extChartAt 𝓘(ℝ, E p) (i : M)).target)
        (fun i : s => veronese ∘ (e ∘ (extChartAt 𝓘(ℝ, E p) (i : M)).symm)) := by
  obtain ⟨N, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E p))
    (M := M)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (extChartAt 𝓘(ℝ, E p) x).source) (fun x => isOpen_extChartAt_source x)
    (fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩)
  refine ⟨N, e, s, he, hemb.injective, fun x => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    exact ⟨i, hi.1, hi.2⟩
  set ψ : M → E p → E N := fun i => e ∘ (extChartAt 𝓘(ℝ, E p) i).symm
  have hψ : ∀ i : M, ContDiffOn ℝ ∞ (ψ i) (extChartAt 𝓘(ℝ, E p) i).target := fun i =>
    contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm i))
  have hψd : ∀ i : M, ∀ u ∈ (extChartAt 𝓘(ℝ, E p) i).target, DifferentiableAt ℝ (ψ i) u :=
    fun i u hu => ((hψ i).differentiableOn (by simp) u hu).differentiableAt
      ((isOpen_extChartAt_target i).mem_nhds hu)
  have hψinj : ∀ i : M, ∀ u ∈ (extChartAt 𝓘(ℝ, E p) i).target,
      Injective (fderiv ℝ (ψ i) u) := fun i u hu =>
    (injective_fderiv_comp_extChartAt_symm_iff hu (he.mdifferentiableAt (by simp))).2 (hinj _)
  have hderiv : ∀ i : M, ∀ u ∈ (extChartAt 𝓘(ℝ, E p) i).target,
      fderiv ℝ (veronese ∘ ψ i) u = (fderiv ℝ veronese (ψ i u)).comp (fderiv ℝ (ψ i) u) :=
    fun i u hu => fderiv_comp u (contDiff_veronese.differentiable (by simp) _) (hψd i u hu)
  have hval : ∀ i j : M, ∀ u w, (veronese ∘ ψ i) u ≠ (veronese ∘ ψ j) w → ψ i u ≠ ψ j w :=
    fun i j u w h h' => h (by simp [h'])
  refine ⟨fun i => isOpen_extChartAt_target _, fun i => contDiff_veronese.comp_contDiffOn (hψ _),
    fun i u hu => ?_, fun i j u hu w hw hne α t s hrel => ?_,
    fun i j k u hu w hw z hz h12 h13 h23 α β hrel => ?_⟩
  · rw [hderiv _ u hu, ContinuousLinearMap.coe_comp]
    exact (fderiv_veronese_injective _).comp (hψinj _ u hu)
  · rw [hderiv _ u hu, hderiv _ w hw] at hrel
    obtain ⟨hα, ht, hs⟩ := veronese_secant_tangent_indep (hval _ _ u w hne) hrel
    exact ⟨hα, hψinj _ u hu (ht.trans (map_zero _).symm),
      hψinj _ w hw (hs.trans (map_zero _).symm)⟩
  · exact veronese_secant_indep (hval _ _ u w h12) (hval _ _ u z h13) (hval _ _ w z h23) hrel

/-- The derivative of a linear image of a piece. -/
theorem fderiv_clm_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (A : F →L[ℝ] G) {φ : E p → F} {u : E p}
    (hφ : DifferentiableAt ℝ φ u) : fderiv ℝ (A ∘ φ) u = A.comp (fderiv ℝ φ u) :=
  (A.hasFDerivAt.comp u hφ.hasFDerivAt).fderiv

omit [IsManifold 𝓘(ℝ, E p) ∞ M] in
/-- Writing a point in a chart. -/
theorem exists_eq_extChartAt_symm {i x : M} (hx : x ∈ (extChartAt 𝓘(ℝ, E p) i).source) :
    ∃ u ∈ (extChartAt 𝓘(ℝ, E p) i).target, (extChartAt 𝓘(ℝ, E p) i).symm u = x :=
  ⟨_, (extChartAt 𝓘(ℝ, E p) i).map_source hx, (extChartAt 𝓘(ℝ, E p) i).left_inv hx⟩

section Main

variable [T2Space M] [CompactSpace M]

/-- **The weak Whitney embedding theorem.** A compact smooth manifold of dimension `p` has a
smooth embedding into `ℝ^{2p+1}`: a smooth closed embedding with injective differential. -/
theorem exists_embedding_two_mul_add_one :
    ∃ f : M → E (2 * p + 1), ContMDiff 𝓘(ℝ, E p) 𝓘(ℝ, E (2 * p + 1)) ∞ f ∧
      IsClosedEmbedding f ∧ ∀ x, Injective (mfderiv 𝓘(ℝ, E p) 𝓘(ℝ, E (2 * p + 1)) f x) := by
  obtain ⟨N, e, s, he, heinj, hcov, hG⟩ := exists_generalPosition (p := p) (M := M)
  obtain ⟨A, hAimm, hAinj⟩ := hG.exists_odd
  set f : M → E (2 * p + 1) := fun x => A (veronese (e x))
  have hf : ContMDiff 𝓘(ℝ, E p) 𝓘(ℝ, E (2 * p + 1)) ∞ f :=
    A.contDiff.comp_contMDiff (contDiff_veronese.comp_contMDiff he)
  have hfinj : Injective f := by
    intro x y hxy
    by_contra hne
    obtain ⟨i, hi, hx⟩ := hcov x
    obtain ⟨j, hj, hy⟩ := hcov y
    obtain ⟨u, hu, rfl⟩ := exists_eq_extChartAt_symm hx
    obtain ⟨w, hw, rfl⟩ := exists_eq_extChartAt_symm hy
    exact hAinj ⟨i, hi⟩ ⟨j, hj⟩ u hu w hw
      (fun h => hne (heinj (veronese_injective h))) hxy
  refine ⟨f, hf, hf.continuous.isClosedEmbedding hfinj, fun x => ?_⟩
  obtain ⟨i, hi, hx⟩ := hcov x
  obtain ⟨u, hu, rfl⟩ := exists_eq_extChartAt_symm hx
  refine (injective_fderiv_comp_extChartAt_symm_iff hu (hf.mdifferentiableAt (by simp))).1 ?_
  have hd : DifferentiableAt ℝ (veronese ∘ (e ∘ (extChartAt 𝓘(ℝ, E p) i).symm)) u :=
    ((hG.contDiffOn ⟨i, hi⟩).differentiableOn (by simp) u hu).differentiableAt
      ((hG.isOpen ⟨i, hi⟩).mem_nhds hu)
  have := fderiv_clm_comp A hd
  rw [show f ∘ (extChartAt 𝓘(ℝ, E p) i).symm =
    A ∘ (veronese ∘ (e ∘ (extChartAt 𝓘(ℝ, E p) i).symm)) from rfl, this]
  exact hAimm ⟨i, hi⟩ u hu

/-- **Self-transverse immersions into `ℝ^{2p}`.** For `1 ≤ p`, a compact smooth manifold of
dimension `p` has a smooth immersion into `ℝ^{2p}` with finitely many double points, all
transverse, and no triple points. -/
theorem exists_isSelfTransverseImmersion (hp : 1 ≤ p) :
    ∃ f : M → E (2 * p), IsSelfTransverseImmersion p f := by
  obtain ⟨N, e, s, he, heinj, hcov, hG⟩ := exists_generalPosition (p := p) (M := M)
  obtain ⟨A, hAimm, hAtr, hAtri⟩ := hG.exists_even hp
  set f : M → E (2 * p) := fun x => A (veronese (e x))
  have hf : ContMDiff 𝓘(ℝ, E p) 𝓘(ℝ, E (2 * p)) ∞ f :=
    A.contDiff.comp_contMDiff (contDiff_veronese.comp_contMDiff he)
  have hfd : ∀ x, MDifferentiableAt 𝓘(ℝ, E p) 𝓘(ℝ, E (2 * p)) f x :=
    fun x => hf.mdifferentiableAt (by simp)
  have hpd : ∀ x y : M, x ≠ y → veronese (e x) ≠ veronese (e y) :=
    fun x y hxy h => hxy (heinj (veronese_injective h))
  -- the chart expressions
  set P : s → E p → Lift N := fun i => veronese ∘ (e ∘ (extChartAt 𝓘(ℝ, E p) (i : M)).symm)
  have hPd : ∀ i : s, ∀ u ∈ (extChartAt 𝓘(ℝ, E p) (i : M)).target, DifferentiableAt ℝ (P i) u :=
    fun i u hu => ((hG.contDiffOn i).differentiableOn (by simp) u hu).differentiableAt
      ((hG.isOpen i).mem_nhds hu)
  have hfP : ∀ i : s, f ∘ (extChartAt 𝓘(ℝ, E p) (i : M)).symm = A ∘ P i := fun i => rfl
  have hFd : ∀ i : s, ∀ u ∈ (extChartAt 𝓘(ℝ, E p) (i : M)).target,
      HasFDerivAt (A ∘ P i) (A.comp (fderiv ℝ (P i) u)) u :=
    fun i u hu => A.hasFDerivAt.comp u (hPd i u hu).hasFDerivAt
  have hFc : ∀ i : s, ∀ u ∈ (extChartAt 𝓘(ℝ, E p) (i : M)).target,
      ContDiffAt ℝ 1 (A ∘ P i) u := fun i u hu =>
    ((A.contDiff.comp_contDiffOn (hG.contDiffOn i)).contDiffAt
      ((hG.isOpen i).mem_nhds hu)).of_le (by simp)
  -- immersion
  have himm : ∀ x, Injective (mfderiv 𝓘(ℝ, E p) 𝓘(ℝ, E (2 * p)) f x) := by
    intro x
    obtain ⟨i, hi, hx⟩ := hcov x
    obtain ⟨u, hu, rfl⟩ := exists_eq_extChartAt_symm hx
    refine (injective_fderiv_comp_extChartAt_symm_iff hu (hfd _)).1 ?_
    rw [hfP ⟨i, hi⟩, (hFd ⟨i, hi⟩ u hu).fderiv]
    exact hAimm ⟨i, hi⟩ u hu
  -- local injectivity
  have hloc : ∀ x, ∃ U ∈ 𝓝 x, InjOn f U := by
    intro x
    obtain ⟨i, hi, hx⟩ := hcov x
    obtain ⟨u, hu, rfl⟩ := exists_eq_extChartAt_symm hx
    obtain ⟨S, hS, hinjS⟩ := exists_mem_nhds_injOn_of_injective_fderiv (hFc ⟨i, hi⟩ u hu)
      (by rw [(hFd ⟨i, hi⟩ u hu).fderiv]; exact hAimm ⟨i, hi⟩ u hu)
    have hsrc := (extChartAt 𝓘(ℝ, E p) i).map_target hu
    refine ⟨(extChartAt 𝓘(ℝ, E p) i).source ∩ extChartAt 𝓘(ℝ, E p) i ⁻¹' S,
      inter_mem (extChartAt_source_mem_nhds' hsrc)
        ((continuousAt_extChartAt' hsrc).preimage_mem_nhds
          (by rwa [(extChartAt 𝓘(ℝ, E p) i).right_inv hu])), ?_⟩
    rintro a ⟨ha, haS⟩ b ⟨hb, hbS⟩ hab
    refine (extChartAt 𝓘(ℝ, E p) i).injOn ha hb (hinjS haS hbS ?_)
    simp only [P, comp_apply, (extChartAt 𝓘(ℝ, E p) i).left_inv ha,
      (extChartAt 𝓘(ℝ, E p) i).left_inv hb]
    exact hab
  -- the double points
  set D := {q : M × M | q.1 ≠ q.2 ∧ f q.1 = f q.2}
  have hclosed : IsClosed D := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨x, y⟩ hq
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨U, hU, hinjU⟩ := hloc x
      filter_upwards [prod_mem_nhds hU hU] with q hqU hqD
      exact hqD.1 (hinjU hqU.1 hqU.2 hqD.2)
    · have hne : f x ≠ f y := fun h => hq ⟨hxy, h⟩
      have ho : IsOpen {q : M × M | f q.1 ≠ f q.2} :=
        isOpen_ne_fun (hf.continuous.comp continuous_fst) (hf.continuous.comp continuous_snd)
      filter_upwards [ho.mem_nhds hne] with q hqo hqD
      exact hqo hqD.2
  -- transversality in charts
  have htr : ∀ (i j : s) (u w : E p), u ∈ (extChartAt 𝓘(ℝ, E p) (i : M)).target →
      w ∈ (extChartAt 𝓘(ℝ, E p) (j : M)).target →
      (extChartAt 𝓘(ℝ, E p) (i : M)).symm u ≠ (extChartAt 𝓘(ℝ, E p) (j : M)).symm w →
      f ((extChartAt 𝓘(ℝ, E p) (i : M)).symm u) = f ((extChartAt 𝓘(ℝ, E p) (j : M)).symm w) →
      ∀ v : E (2 * p), ∃ t t' : E p,
        A (fderiv ℝ (P i) u t) + A (fderiv ℝ (P j) w t') = v := by
    intro i j u w hu hw hne heq v
    have htop := hAtr i j u hu w hw (hpd _ _ hne) heq
    have hv : v ∈ (⊤ : Submodule ℝ (E (2 * p))) := Submodule.mem_top
    rw [← htop, Submodule.mem_sup] at hv
    obtain ⟨y₁, hy₁, y₂, hy₂, hsum⟩ := hv
    obtain ⟨t, rfl⟩ := LinearMap.mem_range.1 hy₁
    obtain ⟨t', rfl⟩ := LinearMap.mem_range.1 hy₂
    exact ⟨t, t', hsum⟩
  -- isolated double points
  have hiso : ∀ q ∈ D, ∃ O ∈ 𝓝 q, ∀ q' ∈ O, q' ∈ D → q' = q := by
    rintro ⟨x, y⟩ ⟨hxy, hfxy⟩
    obtain ⟨i, hi, hx⟩ := hcov x
    obtain ⟨j, hj, hy⟩ := hcov y
    obtain ⟨u, hu, rfl⟩ := exists_eq_extChartAt_symm hx
    obtain ⟨w, hw, rfl⟩ := exists_eq_extChartAt_symm hy
    have h₁ : HasFDerivAt ((A ∘ P ⟨i, hi⟩) ∘ Prod.fst)
        ((A.comp (fderiv ℝ (P ⟨i, hi⟩) u)).comp (ContinuousLinearMap.fst ℝ (E p) (E p)))
        (u, w) := (hFd ⟨i, hi⟩ u hu).comp (u, w) hasFDerivAt_fst
    have h₂ : HasFDerivAt ((A ∘ P ⟨j, hj⟩) ∘ Prod.snd)
        ((A.comp (fderiv ℝ (P ⟨j, hj⟩) w)).comp (ContinuousLinearMap.snd ℝ (E p) (E p)))
        (u, w) := (hFd ⟨j, hj⟩ w hw).comp (u, w) hasFDerivAt_snd
    have hΨd := h₁.fun_sub h₂
    have hsurj : Surjective ((A.comp (fderiv ℝ (P ⟨i, hi⟩) u)).comp
        (ContinuousLinearMap.fst ℝ (E p) (E p)) - (A.comp (fderiv ℝ (P ⟨j, hj⟩) w)).comp
        (ContinuousLinearMap.snd ℝ (E p) (E p))) := fun v => by
      obtain ⟨t, t', h⟩ := htr ⟨i, hi⟩ ⟨j, hj⟩ u w hu hw hxy hfxy v
      refine ⟨(t, -t'), ?_⟩
      simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_neg, sub_neg_eq_add]
      exact h
    have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (((A.comp (fderiv ℝ (P ⟨i, hi⟩) u)).comp
        (ContinuousLinearMap.fst ℝ (E p) (E p)) - (A.comp (fderiv ℝ (P ⟨j, hj⟩) w)).comp
        (ContinuousLinearMap.snd ℝ (E p) (E p)) : E p × E p →L[ℝ] E (2 * p)) :
          E p × E p →ₗ[ℝ] E (2 * p)))
        (by simp only [finrank_prod, finrank_euclideanSpace_fin]; omega)).2 hsurj
    obtain ⟨S, hS, hinjS⟩ := exists_mem_nhds_injOn_of_injective_fderiv
      (((hFc ⟨i, hi⟩ u hu).comp (u, w) contDiffAt_fst).sub
        ((hFc ⟨j, hj⟩ w hw).comp (u, w) contDiffAt_snd)) (by rw [hΨd.fderiv]; exact hinj)
    have hsx := (extChartAt 𝓘(ℝ, E p) i).map_target hu
    have hsy := (extChartAt 𝓘(ℝ, E p) j).map_target hw
    refine ⟨{q' : M × M | q'.1 ∈ (extChartAt 𝓘(ℝ, E p) i).source ∧
      q'.2 ∈ (extChartAt 𝓘(ℝ, E p) j).source ∧
      (extChartAt 𝓘(ℝ, E p) i q'.1, extChartAt 𝓘(ℝ, E p) j q'.2) ∈ S}, ?_, ?_⟩
    · have h1 := prod_mem_nhds (extChartAt_source_mem_nhds' hsx) (extChartAt_source_mem_nhds' hsy)
      have h2 : (fun q' : M × M => (extChartAt 𝓘(ℝ, E p) i q'.1,
          extChartAt 𝓘(ℝ, E p) j q'.2)) ⁻¹' S ∈
          𝓝 ((extChartAt 𝓘(ℝ, E p) i).symm u, (extChartAt 𝓘(ℝ, E p) j).symm w) :=
        (((continuousAt_extChartAt' hsx).comp (f := Prod.fst)
          (x := ((extChartAt 𝓘(ℝ, E p) i).symm u, (extChartAt 𝓘(ℝ, E p) j).symm w))
          continuousAt_fst).prodMk ((continuousAt_extChartAt' hsy).comp (f := Prod.snd)
          (x := ((extChartAt 𝓘(ℝ, E p) i).symm u, (extChartAt 𝓘(ℝ, E p) j).symm w))
          continuousAt_snd)).preimage_mem_nhds
          (by simp only [comp_apply]; rwa [(extChartAt 𝓘(ℝ, E p) i).right_inv hu,
            (extChartAt 𝓘(ℝ, E p) j).right_inv hw])
      filter_upwards [h1, h2] with q' hq₁ hq₂ using ⟨hq₁.1, hq₁.2, hq₂⟩
    · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩ ⟨-, hfab⟩
      have h0 : (fun z : E p × E p => ((A ∘ P ⟨i, hi⟩) ∘ Prod.fst) z - ((A ∘ P ⟨j, hj⟩) ∘
          Prod.snd) z) (extChartAt 𝓘(ℝ, E p) i a, extChartAt 𝓘(ℝ, E p) j b) =
          (fun z : E p × E p => ((A ∘ P ⟨i, hi⟩) ∘ Prod.fst) z - ((A ∘ P ⟨j, hj⟩) ∘
          Prod.snd) z) (u, w) := by
        simp only [P, comp_apply, (extChartAt 𝓘(ℝ, E p) i).left_inv ha,
          (extChartAt 𝓘(ℝ, E p) j).left_inv hb]
        rw [sub_eq_zero.2 hfab, sub_eq_zero.2 hfxy]
      have := hinjS hab (mem_of_mem_nhds hS) h0
      simp only [Prod.mk.injEq] at this
      rw [← this.1, ← this.2, (extChartAt 𝓘(ℝ, E p) i).left_inv ha,
        (extChartAt 𝓘(ℝ, E p) j).left_inv hb]
  have hfin : D.Finite := by
    choose! O hO hOD using hiso
    obtain ⟨t, htD, hcov'⟩ := hclosed.isCompact.elim_nhds_subcover O hO
    refine t.finite_toSet.subset fun q hq => ?_
    obtain ⟨q₀, hq₀, hqO⟩ := mem_iUnion₂.1 (hcov' hq)
    rw [hOD q₀ (htD q₀ hq₀) q hqO hq]
    exact hq₀
  refine ⟨f, ⟨hf, himm, hfin, fun x y hxy hfxy v => ?_,
    fun x y z hxy hxz hyz h₁ h₂ => ?_⟩⟩
  · obtain ⟨i, hi, hx⟩ := hcov x
    obtain ⟨j, hj, hy⟩ := hcov y
    obtain ⟨u, hu, rfl⟩ := exists_eq_extChartAt_symm hx
    obtain ⟨w, hw, rfl⟩ := exists_eq_extChartAt_symm hy
    obtain ⟨t, t', h⟩ := htr ⟨i, hi⟩ ⟨j, hj⟩ u w hu hw hxy hfxy v
    have hri := range_fderiv_comp_extChartAt_symm hu (hfd ((extChartAt 𝓘(ℝ, E p) i).symm u))
    have hrj := range_fderiv_comp_extChartAt_symm hw (hfd ((extChartAt 𝓘(ℝ, E p) j).symm w))
    rw [hfP ⟨i, hi⟩, (hFd ⟨i, hi⟩ u hu).fderiv] at hri
    rw [hfP ⟨j, hj⟩, (hFd ⟨j, hj⟩ w hw).fderiv] at hrj
    obtain ⟨a, ha⟩ : A (fderiv ℝ (P ⟨i, hi⟩) u t) ∈ range (mvfderiv 𝓘(ℝ, E p) f
        ((extChartAt 𝓘(ℝ, E p) i).symm u)) := hri ▸ ⟨t, rfl⟩
    obtain ⟨b, hb⟩ : A (fderiv ℝ (P ⟨j, hj⟩) w t') ∈ range (mvfderiv 𝓘(ℝ, E p) f
        ((extChartAt 𝓘(ℝ, E p) j).symm w)) := hrj ▸ ⟨t', rfl⟩
    exact ⟨a, b, by rw [ha, hb, h]⟩
  · obtain ⟨i, hi, hx⟩ := hcov x
    obtain ⟨j, hj, hy⟩ := hcov y
    obtain ⟨k, hk, hz⟩ := hcov z
    obtain ⟨u, hu, rfl⟩ := exists_eq_extChartAt_symm hx
    obtain ⟨w, hw, rfl⟩ := exists_eq_extChartAt_symm hy
    obtain ⟨z', hz', rfl⟩ := exists_eq_extChartAt_symm hz
    exact hAtri ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ u hu w hw z' hz' (hpd _ _ hxy) (hpd _ _ hxz)
      (hpd _ _ hyz) h₁ h₂

end Main

end TopComb.StrongWhitney

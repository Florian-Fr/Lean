module

public import TopComb.Geometry.QuotientManifold.SliceCharts
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Quotients of manifolds by equivalence relations which are submanifolds

Let `R` be an equivalence relation on a finite-dimensional manifold `M` without boundary, and
suppose that `R ⊆ M × M` is a submanifold for which the first projection `R → M` is a submersion.
Then `M/R` is a manifold and `M → M/R` is a submersion (N. Bourbaki, *Variétés différentielles et
analytiques*, 5.9.5; T. tom Dieck, *Transformation Groups*, I.(5.1)). The submanifold is given by a
smooth embedding `ι : N → M × M` with image `R`.

Near a point `x₀` the coordinates of `M` are split as `F × K`, where `K` is the tangent space of the
class of `x₀`. By the inverse function theorem `(y, z) ↦ (y, K`-component of `z)` is a chart of `R`
near `(x₀, x₀)`. So for `y` near `x₀` there is a unique equivalent point `r(y)` near `x₀` with the
`K`-component of `x₀`, and `r` depends smoothly on `y`. The `F`-component of `r(y)` is the
coordinate map of a quotient slice.

* `exists_quotientSlice`: each point of `M` lies in a quotient slice;
* `hasSmoothTransports_of_isSubmersion`: equivalent points are related by germs of smooth maps;
* `exists_isManifold_quotient`: the manifold structure on `M/R`;
* `t2Space_quotient_of_isSubmersion`: if `R` is closed then `M/R` is a Hausdorff space.
-/

@[expose] public section

noncomputable section

open Set Filter Function Topology Manifold Module

open scoped ContDiff Manifold

namespace TopComb

section LinearAlgebra

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- For linear maps `a`, `b : E' → E` with `ker a ∩ ker b = 0` and `a` surjective let `K` be the
image of `ker a` under `b`. There is a splitting `E ≅ F × K` such that the map `E' → E × K` with the
components `a` and the `K`-component of `b` is injective, and `dim E' = dim E + dim K`. -/
theorem exists_splitting_of_surjective (a b : E' →L[ℝ] E) (hab : ∀ u, a u = 0 → b u = 0 → u = 0)
    (ha : Surjective a) (hF : finrank ℝ F = 2 * finrank ℝ E - finrank ℝ E') :
    ∃ (K : Submodule ℝ E) (Θ : E ≃L[ℝ] F × K),
      (∀ u, a u = 0 → (Θ (b u)).2 = 0 → u = 0) ∧ finrank ℝ E' = finrank ℝ E + finrank ℝ K := by
  let c : LinearMap.ker a.toLinearMap →ₗ[ℝ] E := b.toLinearMap ∘ₗ Submodule.subtype _
  have hc : Injective c := (injective_iff_map_eq_zero c).2 fun u hu => Subtype.ext (hab u u.2 hu)
  let K : Submodule ℝ E := LinearMap.range c
  have h1 : finrank ℝ K = finrank ℝ (LinearMap.ker a.toLinearMap) :=
    LinearMap.finrank_range_of_inj hc
  have h2 := a.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 ha, finrank_top] at h2
  obtain ⟨L, hL⟩ := Submodule.exists_isCompl K
  have h3 := Submodule.finrank_add_eq_of_isCompl hL
  let e : L ≃ₗ[ℝ] F := LinearEquiv.ofFinrankEq _ _ (by omega)
  let Θ : E ≃ₗ[ℝ] F × K :=
    ((Submodule.prodEquivOfIsCompl K L hL).symm.trans (LinearEquiv.prodComm ℝ K L)).trans
      (e.prodCongr (.refl ℝ K))
  refine ⟨K, Θ.toContinuousLinearEquiv, fun u hu h => ?_, by omega⟩
  let k : K := ⟨b u, ⟨u, hu⟩, rfl⟩
  have hk : (Θ (b u)).2 = k := by
    change ((Submodule.prodEquivOfIsCompl K L hL).symm (k : E)).1 = k
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
  exact hab u hu (congrArg Subtype.val (hk.symm.trans h))

end LinearAlgebra

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {n : ℕ∞ω} {R : Setoid M} {ι : N → M × M}

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [FiniteDimensional ℝ EN] in
/-- If `R` is a submanifold of `M × M` and the first projection `R → M` is a submersion, then
equivalent points are related by germs of smooth maps. -/
theorem hasSmoothTransports_of_isSubmersion (hι : IsSmoothEmbedding IN (IM.prod IM) n ι)
    (hR : range ι = {p | R p.1 p.2}) (hsub : IsSubmersion IN IM n fun a => (ι a).1) :
    HasSmoothTransports IM R n := by
  intro x x' hxx'
  obtain ⟨a, ha⟩ : (x, x') ∈ range ι := hR ▸ hxx'
  obtain ⟨U, hU, hxU, s, hsa, hs, hsU⟩ := hsub.exists_contMDiffOn_section a
  rw [show (ι a).1 = x from congrArg Prod.fst ha] at hxU hsa
  refine ⟨fun y => (ι (s y)).2, ?_, ?_, ?_⟩
  · exact (contMDiff_snd.comp hι.contMDiff).contMDiffAt.comp x (hs.contMDiffAt (hU.mem_nhds hxU))
  · exact (congrArg (fun b => (ι b).2) hsa).trans (congrArg Prod.snd ha)
  · filter_upwards [hU.mem_nhds hxU] with y hy
    have h : R (ι (s y)).1 (ι (s y)).2 := hR.subset (mem_range_self (s y))
    rw [hsU y hy] at h
    exact R.symm h

variable [IsManifold IM n M] [IsManifold IN n N]

/-- **Quotient slices.** If `R` is a submanifold of `M × M` and the first projection `R → M` is a
submersion, then each point of `M` lies in a quotient slice for `R`. -/
theorem exists_quotientSlice (hn : 1 ≤ n) (hι : IsSmoothEmbedding IN (IM.prod IM) n ι)
    (hR : range ι = {p | R p.1 p.2}) (hsub : IsSubmersion IN IM n fun a => (ι a).1)
    (hF : finrank ℝ F = 2 * finrank ℝ EM - finrank ℝ EN) (x₀ : M) :
    ∃ s : QuotientSlice IM R F n, x₀ ∈ s.source := by
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  have hRι (a : N) : R (ι a).1 (ι a).2 := hR.subset (mem_range_self a)
  obtain ⟨a₀, ha₀⟩ : (x₀, x₀) ∈ range ι := hR ▸ R.refl x₀
  let φ := extChartAt IM x₀
  have hφ : ContMDiffOn IM 𝓘(ℝ, EM) n φ φ.source := by
    rw [extChartAt_source]; exact contMDiffOn_extChartAt
  have hφo : IsOpen φ.source := isOpen_extChartAt_source x₀
  have hx₀ : x₀ ∈ φ.source := mem_extChartAt_source x₀
  have h1 : ContMDiff IN IM n fun a => (ι a).1 := contMDiff_fst.comp hι.contMDiff
  have h2 : ContMDiff IN IM n fun a => (ι a).2 := contMDiff_snd.comp hι.contMDiff
  have ha1 : (ι a₀).1 = x₀ := congrArg Prod.fst ha₀
  have ha2 : (ι a₀).2 = x₀ := congrArg Prod.snd ha₀
  -- The differentials of the two components of `ι` at `a₀`, in the chart `φ`.
  have hφ1 : ContMDiffAt IM 𝓘(ℝ, EM) n φ (ι a₀).1 := ha1 ▸ hφ.contMDiffAt (hφo.mem_nhds hx₀)
  have hφ2 : ContMDiffAt IM 𝓘(ℝ, EM) n φ (ι a₀).2 := ha2 ▸ hφ.contMDiffAt (hφo.mem_nhds hx₀)
  let g₁ : N → EM := fun a => φ (ι a).1
  let g₂ : N → EM := fun a => φ (ι a).2
  have hg1 : MDifferentiableAt IN 𝓘(ℝ, EM) g₁ a₀ :=
    (hφ1.comp a₀ h1.contMDiffAt).mdifferentiableAt hn0
  have hg2 : MDifferentiableAt IN 𝓘(ℝ, EM) g₂ a₀ :=
    (hφ2.comp a₀ h2.contMDiffAt).mdifferentiableAt hn0
  let A : EN →L[ℝ] EM := mfderiv IN 𝓘(ℝ, EM) g₁ a₀
  let B : EN →L[ℝ] EM := mfderiv IN 𝓘(ℝ, EM) g₂ a₀
  have hM1 : IsManifold IM 1 M := .of_le hn
  have hφd {y : M} (hy : y ∈ φ.source) : Bijective (mfderiv IM 𝓘(ℝ, EM) φ y) :=
    (isInvertible_mfderiv_extChartAt hy).bijective
  have hd1 : A = (mfderiv IM 𝓘(ℝ, EM) φ (ι a₀).1).comp (mfderiv IN IM (fun a => (ι a).1) a₀) :=
    mfderiv_comp a₀ (hφ1.mdifferentiableAt hn0) (h1.mdifferentiable hn0 a₀)
  have hd2 : B = (mfderiv IM 𝓘(ℝ, EM) φ (ι a₀).2).comp (mfderiv IN IM (fun a => (ι a).2) a₀) :=
    mfderiv_comp a₀ (hφ2.mdifferentiableAt hn0) (h2.mdifferentiable hn0 a₀)
  have hAB (u : EN) (hu : A u = 0) (hu' : B u = 0) : u = 0 := by
    rw [hd1] at hu
    rw [hd2] at hu'
    have h3 := (hφd (ha1 ▸ hx₀)).1 (hu.trans (map_zero _).symm)
    have h4 := (hφd (ha2 ▸ hx₀)).1 (hu'.trans (map_zero _).symm)
    refine hι.isImmersion.mfderiv_injective hn0 a₀ (Eq.trans ?_ (map_zero _).symm)
    have h5 := (h1.mdifferentiable hn0 a₀).hasMFDerivAt.prodMk
      (h2.mdifferentiable hn0 a₀).hasMFDerivAt
    exact (DFunLike.congr_fun h5.mfderiv u).trans (Prod.ext h3 h4)
  have hA : Surjective A := by
    rw [hd1]
    exact (hφd (ha1 ▸ hx₀)).2.comp (hsub.surjective_mfderiv hn0 a₀)
  obtain ⟨K, Θ, hΘ, hdim⟩ := exists_splitting_of_surjective (F := F) A B hAB hA hF
  -- The chart of `R` near `(x₀, x₀)`.
  let q : EM →L[ℝ] K := (ContinuousLinearMap.snd ℝ F K).comp (Θ : EM →L[ℝ] F × K)
  let Ψ : N → EM × K := fun a => (g₁ a, q (g₂ a))
  let s₀ : Set N := {a | (ι a).1 ∈ φ.source} ∩ {a | (ι a).2 ∈ φ.source}
  have hs₀ : IsOpen s₀ := (hφo.preimage h1.continuous).inter (hφo.preimage h2.continuous)
  have ha₀s : a₀ ∈ s₀ := ⟨show (ι a₀).1 ∈ φ.source from ha1 ▸ hx₀,
    show (ι a₀).2 ∈ φ.source from ha2 ▸ hx₀⟩
  have hΨ : ContMDiffOn IN 𝓘(ℝ, EM × K) n Ψ s₀ :=
    (hφ.comp h1.contMDiffOn (inter_subset_left : s₀ ⊆ _)).prodMk_space
      (q.contMDiff.comp_contMDiffOn (hφ.comp h2.contMDiffOn (inter_subset_right : s₀ ⊆ _)))
  have hΨd : MDifferentiableAt IN 𝓘(ℝ, EM × K) Ψ a₀ :=
    (hΨ.contMDiffAt (hs₀.mem_nhds ha₀s)).mdifferentiableAt hn0
  have hd3 : A = (ContinuousLinearMap.fst ℝ EM K).comp (mfderiv IN 𝓘(ℝ, EM × K) Ψ a₀) :=
    ((ContinuousLinearMap.fst ℝ EM K).hasMFDerivAt.comp a₀ hΨd.hasMFDerivAt).mfderiv
  have hd4 : q.comp B = (ContinuousLinearMap.snd ℝ EM K).comp (mfderiv IN 𝓘(ℝ, EM × K) Ψ a₀) :=
    (q.hasMFDerivAt.comp a₀ hg2.hasMFDerivAt).mfderiv.symm.trans
      ((ContinuousLinearMap.snd ℝ EM K).hasMFDerivAt.comp a₀ hΨd.hasMFDerivAt).mfderiv
  have hinj : Injective (mfderiv IN 𝓘(ℝ, EM × K) Ψ a₀) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    exact hΘ u ((DFunLike.congr_fun hd3 u).trans (congrArg Prod.fst hu))
      ((DFunLike.congr_fun hd4 u).trans (congrArg Prod.snd hu))
  have hΛ : IsLocalDiffeomorphAt IN 𝓘(ℝ, EM × K) n Ψ a₀ :=
    TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hΨ hs₀ ha₀s
      BoundarylessManifold.isInteriorPoint hn hinj (hdim.trans finrank_prod.symm)
  let Λ := hΛ.localInverse
  -- In a neighbourhood `U₀` of `x₀` the points of `R` are determined by these coordinates.
  obtain ⟨Q, hQ, hQΛ⟩ := hι.isEmbedding.isInducing.isOpen_iff.1 Λ.open_target
  have hx₀Q : (x₀, x₀) ∈ Q := by rw [← ha₀]; exact hQΛ.symm.subset hΛ.localInverse_mem_target
  obtain ⟨V₁, V₂, hV₁, hV₂, hxV₁, hxV₂, hVQ⟩ := isOpen_prod_iff.1 hQ x₀ x₀ hx₀Q
  let U₀ : Set M := φ.source ∩ (V₁ ∩ V₂)
  have hU₀ : IsOpen U₀ := hφo.inter (hV₁.inter hV₂)
  have hx₀U : x₀ ∈ U₀ := ⟨hx₀, hxV₁, hxV₂⟩
  have huniq (y z z' : M) (hy : y ∈ U₀) (hz : z ∈ U₀) (hz' : z' ∈ U₀) (hyz : R y z)
      (hyz' : R y z') (h : q (φ z) = q (φ z')) : z = z' := by
    obtain ⟨a, ha⟩ : (y, z) ∈ range ι := hR ▸ hyz
    obtain ⟨a', ha'⟩ : (y, z') ∈ range ι := hR ▸ hyz'
    have hm : a ∈ Λ.target := hQΛ ▸ (show ι a ∈ Q from ha ▸ hVQ ⟨hy.2.1, hz.2.2⟩)
    have hm' : a' ∈ Λ.target := hQΛ ▸ (show ι a' ∈ Q from ha' ▸ hVQ ⟨hy.2.1, hz'.2.2⟩)
    have he : Ψ a = Ψ a' := by
      change (φ (ι a).1, q (φ (ι a).2)) = (φ (ι a').1, q (φ (ι a').2))
      rw [ha, ha', h]
    have haa' : a = a' := (hΛ.localInverse_left_inv hm).symm.trans
      ((congrArg Λ he).trans (hΛ.localInverse_left_inv hm'))
    exact congrArg Prod.snd (ha.symm.trans ((congrArg ι haa').trans ha'))
  -- The retraction `r`.
  let k₀ : K := q (φ x₀)
  let σ : M → N := fun y => Λ (φ y, k₀)
  let r : M → M := fun y => (ι (σ y)).2
  let U₁ : Set M := φ.source ∩ (fun y => (φ y, k₀)) ⁻¹' Λ.source
  have hpair : ContMDiffOn IM 𝓘(ℝ, EM × K) n (fun y => (φ y, k₀)) φ.source :=
    hφ.prodMk_space contMDiffOn_const
  have hU₁ : IsOpen U₁ := hpair.continuousOn.isOpen_inter_preimage hφo Λ.open_source
  have hσ : ContMDiffOn IM IN n σ U₁ :=
    Λ.contMDiffOn_toFun.comp (hpair.mono inter_subset_left) fun _ h => h.2
  have hΨ₀ : Ψ a₀ = (φ x₀, k₀) := by
    change (φ (ι a₀).1, q (φ (ι a₀).2)) = _
    rw [ha₀]
  have hx₀U₁ : x₀ ∈ U₁ := ⟨hx₀, show (φ x₀, k₀) ∈ Λ.source from hΨ₀ ▸ hΛ.localInverse_mem_source⟩
  have hσx₀ : σ x₀ = a₀ := by
    change Λ (φ x₀, k₀) = a₀
    rw [← hΨ₀]; exact hΛ.localInverse_left_inv hΛ.localInverse_mem_target
  let U : Set M := (U₁ ∩ (fun y => ι (σ y)) ⁻¹' (U₀ ×ˢ U₀)) ∩ U₀
  have hU : IsOpen U :=
    ((hι.contMDiff.continuous.comp_continuousOn hσ.continuousOn).isOpen_inter_preimage
      hU₁ (hU₀.prod hU₀)).inter hU₀
  have hx₀' : x₀ ∈ U := by
    refine ⟨⟨hx₀U₁, ?_⟩, hx₀U⟩
    change ι (σ x₀) ∈ U₀ ×ˢ U₀
    rw [hσx₀, ha₀]
    exact ⟨hx₀U, hx₀U⟩
  have hr₀ (y : M) (hy : y ∈ U) : r y ∈ U₀ := hy.1.2.2
  have hval (y : M) (hy : y ∈ U) : Ψ (σ y) = (φ y, k₀) := hΛ.localInverse_right_inv hy.1.1.2
  have hrR (y : M) (hy : y ∈ U) : R y (r y) := by
    have h : (ι (σ y)).1 = y :=
      φ.injOn hy.1.2.1.1 hy.1.1.1 (congrArg Prod.fst (hval y hy))
    have h' := hRι (σ y)
    rwa [h] at h'
  have hrk (y : M) (hy : y ∈ U) : q (φ (r y)) = k₀ :=
    (Prod.ext_iff.1 (hval y hy)).2
  have hr_eq (y y' : M) (hy : y ∈ U) (hy' : y' ∈ U) (h : R y y') : r y = r y' :=
    huniq y _ _ hy.2 (hr₀ y hy) (hr₀ y' hy') (hrR y hy) (R.trans h (hrR y' hy'))
      ((hrk y hy).trans (hrk y' hy').symm)
  have hr_id (z : M) (hz : z ∈ U) (h : q (φ z) = k₀) : r z = z :=
    huniq z _ _ hz.2 (hr₀ z hz) hz.2 (hrR z hz) (R.refl z) ((hrk z hz).trans h.symm)
  have hr : ContMDiffOn IM IM n r U :=
    h2.comp_contMDiffOn (hσ.mono fun _ h => h.1.1)
  -- The quotient slice.
  have hφt : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hφs : ContMDiffOn 𝓘(ℝ, EM) IM n φ.symm φ.target := contMDiffOn_extChartAt_symm x₀
  let j : F → EM := fun w => Θ.symm (w, k₀)
  have hj : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, EM) n j :=
    (Θ.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hqj (w : F) : q (j w) = k₀ := by
    change (Θ (Θ.symm (w, k₀))).2 = k₀
    rw [Θ.apply_symm_apply]
  have hjq (v : EM) (hv : q v = k₀) : j (Θ v).1 = v := by
    change Θ.symm ((Θ v).1, k₀) = v
    rw [← hv]; exact Θ.symm_apply_apply v
  have hjo : IsOpen (j ⁻¹' φ.target) := hφt.preimage hj.continuous
  let pt : F → M := fun w => φ.symm (j w)
  have hpt : ContMDiffOn 𝓘(ℝ, F) IM n pt (j ⁻¹' φ.target) := hφs.comp hj.contMDiffOn fun _ h => h
  let co : M → F := fun y => (Θ (φ (r y))).1
  have hptco (y : M) (hy : y ∈ U) : pt (co y) = r y := by
    change φ.symm (j (Θ (φ (r y))).1) = r y
    rw [hjq _ (hrk y hy)]
    exact φ.left_inv (hr₀ y hy).1
  have hcopt (w : F) (hw : w ∈ j ⁻¹' φ.target) (hwU : pt w ∈ U) :
      co (pt w) = w ∧ r (pt w) = pt w := by
    have h3 : φ (pt w) = j w := φ.right_inv hw
    have h4 : r (pt w) = pt w := hr_id _ hwU (by rw [h3, hqj])
    refine ⟨?_, h4⟩
    change (Θ (φ (r (pt w)))).1 = w
    rw [h4, h3]
    change (Θ (Θ.symm (w, k₀))).1 = w
    rw [Θ.apply_symm_apply]
  refine ⟨{
    source := U ∩ r ⁻¹' U
    target := j ⁻¹' φ.target ∩ pt ⁻¹' U
    coord := co
    point := pt
    isOpen_source := hr.continuousOn.isOpen_inter_preimage hU hU
    isOpen_target := hpt.continuousOn.isOpen_inter_preimage hjo hU
    contMDiffOn_coord := ?_
    contMDiffOn_point := hpt.mono inter_subset_left
    mapsTo_coord := fun y hy => ⟨?_, ?_⟩
    mapsTo_point := fun w hw => ⟨hw.2, ?_⟩
    coord_point := fun w hw => (hcopt w hw.1 hw.2).1
    rel_point := fun y hy => ?_
    coord_eq := fun y hy y' hy' h => ?_ }, hx₀', ?_⟩
  · exact ((ContinuousLinearMap.fst ℝ F K).comp (Θ : EM →L[ℝ] F × K)).contMDiff.comp_contMDiffOn
      (hφ.comp (hr.mono inter_subset_left) fun y hy => (hr₀ y hy.1).1)
  · change j (Θ (φ (r y))).1 ∈ φ.target
    rw [hjq _ (hrk y hy.1)]
    exact φ.map_source (hr₀ y hy.1).1
  · change pt (co y) ∈ U
    rw [hptco y hy.1]; exact hy.2
  · change r (pt w) ∈ U
    rw [(hcopt w hw.1 hw.2).2]; exact hw.2
  · rw [hptco y hy.1]; exact R.symm (hrR y hy.1)
  · exact congrArg (fun z => (Θ (φ z)).1) (hr_eq y y' hy.1 hy'.1 h)
  · change r x₀ ∈ U
    have h : r x₀ = x₀ := (congrArg (fun a => (ι a).2) hσx₀).trans ha2
    rw [h]; exact hx₀'

/-- **Quotients by submanifold relations** (T. tom Dieck, *Transformation Groups*, I.(5.1)). Let `R`
be an equivalence relation on `M` which is a submanifold of `M × M`, given by a smooth embedding `ι`
with image `R`, such that the first projection `R → M` is a submersion. Then `M/R` has a manifold
structure for which `M → M/R` is a submersion. Its dimension is `2 dim M - dim R`. -/
theorem exists_isManifold_quotient (hn : 1 ≤ n) (hι : IsSmoothEmbedding IN (IM.prod IM) n ι)
    (hR : range ι = {p | R p.1 p.2}) (hsub : IsSubmersion IN IM n fun a => (ι a).1)
    (hF : finrank ℝ F = 2 * finrank ℝ EM - finrank ℝ EN) :
    ∃ _ : ChartedSpace F (Quotient R), IsManifold 𝓘(ℝ, F) n (Quotient R) ∧
      IsSubmersion IM 𝓘(ℝ, F) n (Quotient.mk R) := by
  have hT := hasSmoothTransports_of_isSubmersion hι hR hsub
  choose S hS using fun x => exists_quotientSlice (F := F) hn hι hR hsub hF x
  exact ⟨quotientChartedSpaceOfSlices hT S hS, isManifold_quotientChartedSpaceOfSlices hT S hS,
    isSubmersion_quotientMk_of_slices hT S hS hn⟩

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [FiniteDimensional ℝ EN] [IsManifold IM n M]
  [IsManifold IN n N] in
/-- The space `M/R` in `exists_isManifold_quotient` is a Hausdorff space if `R` is closed. -/
theorem t2Space_quotient_of_isSubmersion (hι : IsSmoothEmbedding IN (IM.prod IM) n ι)
    (hR : range ι = {p | R p.1 p.2}) (hsub : IsSubmersion IN IM n fun a => (ι a).1)
    (hcl : IsClosed (range ι)) : T2Space (Quotient R) := by
  refine (t2Space_iff_of_isOpenQuotientMap
    (hasSmoothTransports_of_isSubmersion hι hR hsub).isOpenQuotientMap).2 ?_
  convert hcl using 1
  rw [hR]
  ext p
  exact Quotient.eq

end TopComb

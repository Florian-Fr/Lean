module

public import TopComb.CircleBoundaryIndex.EquivariantRetraction
public import TopComb.TransformationGroups.SmoothKnots.BaseTube

/-!
# Equivariant collars

Let `X` be a compact smooth manifold with boundary with a smooth action of a compact Lie group `G`.

* `TopComb.exists_collar_inverse_near`: for a smooth defining function `f` of the boundary and a
  smooth retraction `r` onto the boundary, the map `(f, r)` is near every boundary point a chart of
  `X` with values in `ℝ₊ × ∂X`.
* `TopComb.exists_collar_of_retraction`: `(f, r)` is a diffeomorphism of `{f < ε}` onto
  `[0, ε) × ∂X` for some `ε > 0`.
* `TopComb.exists_equivariant_smoothCollar`: the boundary of `X` has an equivariant smooth collar.
-/

@[expose] public section

noncomputable section

open Set Function Manifold Topology Module Filter TauCeti
open TopComb.Whitney

open scoped ContDiff Manifold

namespace TopComb

section Collar

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) ∞ X] {f : X → ℝ}

/-- A defining function of the boundary, read in a parametrization at a boundary point, extends to a
smooth function that is negative for negative first coordinates. -/
theorem exists_defining_extension (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) (hf0 : ∀ x, 0 ≤ f x)
    (hfb : ∀ x, f x = 0 ↔ (𝓡∂ (m + 1)).IsBoundaryPoint x)
    (hfd : ∀ x, f x = 0 → ∃ u : EuclideanSpace ℝ (Fin (m + 1)),
      (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x u : ℝ) ≠ 0)
    (χ : SmoothParam (𝓡∂ (m + 1)) X (halfSpace (EuclideanSpace ℝ (Fin m))))
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    ∃ (U : Set (ℝ × EuclideanSpace ℝ (Fin m))) (f' : ℝ × EuclideanSpace ℝ (Fin m) → ℝ),
      IsOpen U ∧ (0, y₀) ∈ U ∧ ContDiffOn ℝ ∞ f' U ∧
      (∀ p ∈ U, p ∈ halfSpace _ → f (χ.toFun p) = f' p) ∧
      ∀ p ∈ U, 0 ≤ f' p → 0 ≤ p.1 := by
  have h1 : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ × ℂ) ∞ fun x ↦ (f x, (1 : ℂ)) :=
    hf.prodMk_space contMDiff_const
  have hs : IsRegularFamily m fun x ↦ (f x, (1 : ℂ)) := by
    refine ⟨h1, hf0, hfb, fun x hx ↦ ?_, fun x hx ↦ absurd (congrArg Prod.snd hx) one_ne_zero⟩
    obtain ⟨u, hu⟩ := hfd x hx
    refine ⟨u, fun h ↦ hu ?_⟩
    have h2 : mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x u =
        (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ × ℂ) (fun x ↦ (f x, (1 : ℂ))) x u : ℝ × ℂ).1 := by
      have h3 := mfderiv_comp x (I := 𝓡∂ (m + 1)) (I' := 𝓘(ℝ, ℝ × ℂ)) (I'' := 𝓘(ℝ, ℝ))
        (g := (Prod.fst : ℝ × ℂ → ℝ)) (f := fun x ↦ (f x, (1 : ℂ)))
        (contMDiff_iff_contDiff.2 contDiff_fst |>.mdifferentiableAt (n := ∞) (by simp))
        ((h1 x).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv, fderiv_fst] at h3
      exact congrArg (fun L ↦ L u) h3
    exact h2.trans h
  obtain ⟨U, s', hU, h0U, hs', hss', hneg, -⟩ := hs.exists_extension χ y₀
  exact ⟨U, fun p ↦ (s' p).1, hU, h0U, contDiff_fst.comp_contDiffOn hs',
    fun p hp hp0 ↦ congrArg Prod.fst (hss' p hp hp0), hneg⟩

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold (𝓡 m) ∞ N] {j : N → X}

/-- **The chart `(f, r)` near a boundary point.** Let `f` be a defining function of the boundary and
`r` a smooth retraction of an open set `O` onto the boundary `j(N)`. Near `j(y₀)` the map `(f, r)`
is injective, and it has a smooth inverse on the points `(t, y)`, `t ≥ 0`, near `(0, y₀)`. -/
theorem exists_collar_inverse_near (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hf0 : ∀ x, 0 ≤ f x) (hfb : ∀ x, f x = 0 ↔ (𝓡∂ (m + 1)).IsBoundaryPoint x)
    (hfd : ∀ x, f x = 0 → ∃ u : EuclideanSpace ℝ (Fin (m + 1)),
      (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x u : ℝ) ≠ 0)
    (hj : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin m)) (𝓡∂ (m + 1)) j)
    (h0 : ∀ y, f (j y) = 0) {O : Set X} {r : X → N} (hO : IsOpen O)
    (hr : ContMDiffOn (𝓡∂ (m + 1)) (𝓡 m) ∞ r O) (hrj : ∀ y, r (j y) = y) (y₀ : N)
    (hy₀ : j y₀ ∈ O) {B : Set X} (hB : B ∈ 𝓝 (j y₀)) :
    (∃ (A : Set (ℝ × N)) (κ : ℝ × N → X), IsOpen A ∧ (0, y₀) ∈ A ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ κ (A ∩ {q | 0 ≤ q.1}) ∧
      ∀ q ∈ A, 0 ≤ q.1 → κ q ∈ B ∧ f (κ q) = q.1 ∧ r (κ q) = q.2) ∧
    ∃ B' ∈ 𝓝 (j y₀), InjOn (fun x ↦ (f x, r x)) B' := by
  let E := EuclideanSpace ℝ (Fin m)
  let c := chartAt (EuclideanSpace ℝ (Fin m)) y₀
  have hcy : y₀ ∈ c.source := mem_chart_source _ y₀
  have hB₁ : B ∩ (O ∩ r ⁻¹' c.source) ∈ 𝓝 (j y₀) :=
    inter_mem hB ((hr.continuousOn.isOpen_inter_preimage hO c.open_source).mem_nhds
      ⟨hy₀, by rwa [mem_preimage, hrj]⟩)
  have hb : (𝓡∂ (m + 1)).IsBoundaryPoint (j y₀) :=
    (hfb _).1 (h0 y₀)
  obtain ⟨χ, hχB, hχ0⟩ := exists_smoothParam_boundary hb hB₁
  obtain ⟨U₁, s', hU₁, hqU₁, hs', hss', hneg⟩ := exists_defining_extension hf hf0 hfb hfd χ 0
  have hq : ((0 : ℝ), (0 : E)) ∈ halfSpace E := le_refl (0 : ℝ)
  have hχB' : ∀ q ∈ halfSpace E, χ.toFun q ∈ B ∩ (O ∩ r ⁻¹' c.source) := fun q hq ↦
    hχB (mem_image_of_mem _ hq)
  have hcr : ContMDiffOn (𝓡∂ (m + 1)) (𝓡 m) ∞ (c ∘ r) (B ∩ (O ∩ r ⁻¹' c.source)) :=
    (contMDiffOn_chart (I := 𝓡 m) (x := y₀)).comp (hr.mono fun x hx ↦ hx.2.1) fun x hx ↦ hx.2.2
  obtain ⟨U₂, f', hU₂, hqU₂, hf', hff'⟩ := χ.exists_extension hq
    (W := B ∩ (O ∩ r ⁻¹' c.source)) (by rw [hχ0]; exact hB₁) hcr
  let G : ℝ × E → ℝ × EuclideanSpace ℝ (Fin m) := fun q ↦ (s' q, f' q)
  have hG : ContDiffOn ℝ ∞ G (U₁ ∩ U₂) :=
    (hs'.mono inter_subset_left).prodMk (hf'.mono inter_subset_right)
  have hU : IsOpen (U₁ ∩ U₂) := hU₁.inter hU₂
  have hGd : HasFDerivAt G ((fderiv ℝ s' (0, 0)).prod (fderiv ℝ f' (0, 0))) (0, 0) :=
    ((hs'.contDiffAt (hU₁.mem_nhds hqU₁)).differentiableAt (by simp)).hasFDerivAt.prodMk
      ((hf'.contDiffAt (hU₂.mem_nhds hqU₂)).differentiableAt (by simp)).hasFDerivAt
  -- the zero set as a curve in the parameters
  let γ : EuclideanSpace ℝ (Fin m) → ℝ × E := fun u ↦ χ.invFun (j (c.symm u))
  have hγ0 : γ (c y₀) = (0, 0) := by
    change χ.invFun (j (c.symm (c y₀))) = _
    rw [c.left_inv hcy, ← hχ0, χ.left_inv _ hq]
  have himg : χ.toFun '' halfSpace E ∈ 𝓝 (j y₀) :=
    χ.isOpen_image.mem_nhds ⟨_, hq, hχ0⟩
  have hjc : ContMDiffAt (𝓡 m) (𝓡∂ (m + 1)) ∞ (j ∘ c.symm) (c y₀) :=
    hj.contMDiff.contMDiffAt.comp _ ((contMDiffOn_chart_symm (I := 𝓡 m) (x := y₀)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hcy)))
  have hjc0 : (j ∘ c.symm) (c y₀) = j y₀ := congrArg j (c.left_inv hcy)
  have hγ : DifferentiableAt ℝ γ (c y₀) := by
    have h1 : ContMDiffAt (𝓡 m) 𝓘(ℝ, ℝ × E) ∞ γ (c y₀) :=
      ContMDiffAt.comp (c y₀) (g := χ.invFun) (f := j ∘ c.symm)
        (χ.contMDiffOn_invFun.contMDiffAt (by rw [hjc0]; exact himg)) hjc
    exact (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)
  have hγG : G ∘ γ =ᶠ[𝓝 (c y₀)] fun u ↦ (0, u) := by
    have h1 : ∀ᶠ u in 𝓝 (c y₀), (j ∘ c.symm) u ∈ χ.toFun '' halfSpace E :=
      hjc.continuousAt.eventually_mem (by rwa [hjc0])
    have h2 : ∀ᶠ u in 𝓝 (c y₀), γ u ∈ U₁ ∩ U₂ :=
      hγ.continuousAt.eventually_mem (by rw [hγ0]; exact hU.mem_nhds ⟨hqU₁, hqU₂⟩)
    filter_upwards [h1, h2, c.open_target.mem_nhds (c.map_source hcy)] with u hu hu' hut
    have h3 : χ.toFun (γ u) = j (c.symm u) := χ.right_inv hu
    have h4 : γ u ∈ halfSpace E := χ.invFun_mem hu
    refine Prod.ext ?_ ?_
    · exact (hss' _ hu'.1 h4).symm.trans (by rw [h3, h0])
    · refine (hff' _ hu'.2 h4).symm.trans ?_
      rw [Function.comp_apply, h3, hrj, c.right_inv hut]
  have hsurj : Surjective ((fderiv ℝ s' (0, 0)).prod (fderiv ℝ f' (0, 0))) := by
    rintro ⟨a, b⟩
    obtain ⟨u₀, hu₀⟩ := hfd (χ.toFun (0, 0)) (by rw [hχ0, h0])
    let D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f (χ.toFun (0, 0))
    obtain ⟨u, hu⟩ : ∃ u, D u = a := ⟨(a / D u₀) • u₀, by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu₀]⟩
    obtain ⟨v, hv⟩ := χ.exists_fderiv_eq hq hU₁ hqU₁ hs' hss' u
    have h1 : ∀ w, ((fderiv ℝ s' (0, 0)).prod (fderiv ℝ f' (0, 0))) (fderiv ℝ γ (c y₀) w) =
        (0, w) := fun w ↦ by
      have h2 := HasFDerivAt.comp (c y₀) (g := G) (f := γ)
        (g' := (fderiv ℝ s' (0, 0)).prod (fderiv ℝ f' (0, 0))) (by rw [hγ0]; exact hGd)
          hγ.hasFDerivAt
      have h3 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin m) ↦ ((0 : ℝ), u))
          (ContinuousLinearMap.inr ℝ ℝ _) (c y₀) := hasFDerivAt_prodMk_right _ _
      exact congrArg (fun D ↦ D w) (h2.unique (h3.congr_of_eventuallyEq hγG))
    refine ⟨v + fderiv ℝ γ (c y₀) (b - fderiv ℝ f' (0, 0) v), ?_⟩
    have h2 : fderiv ℝ s' (0, 0) v = a := hv.trans hu
    rw [map_add, h1, ContinuousLinearMap.prod_apply, h2]
    simp
  have hinv : (fderiv ℝ G (0, 0)).IsInvertible := by
    rw [hGd.fderiv]
    have hdim : finrank ℝ (ℝ × E) = finrank ℝ (ℝ × EuclideanSpace ℝ (Fin m)) := by
      simp [E]
    let L : (ℝ × E) ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin m) :=
      LinearEquiv.ofBijective _ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
        (f := (((fderiv ℝ s' (0, 0)).prod (fderiv ℝ f' (0, 0)) :
          ℝ × E →L[ℝ] ℝ × EuclideanSpace ℝ (Fin m)) : _ →ₗ[ℝ] _))).2 hsurj, hsurj⟩
    exact ⟨L.toContinuousLinearEquiv, by ext <;> rfl⟩
  obtain ⟨e, he0, heU, heG, hesymm⟩ :=
    exists_openPartialHomeomorph_of_isInvertible hU ⟨hqU₁, hqU₂⟩ hG hinv
  have hG0 : G (0, 0) = (0, c y₀) := by
    refine Prod.ext ?_ ?_
    · exact (hss' _ hqU₁ hq).symm.trans (by rw [hχ0, h0])
    · exact (hff' _ hqU₂ hq).symm.trans (by rw [Function.comp_apply, hχ0, hrj])
  refine ⟨⟨{q | q.2 ∈ c.source ∧ (q.1, c q.2) ∈ e.target}, fun q ↦ χ.toFun (e.symm (q.1, c q.2)),
    ?_, ⟨hcy, ?_⟩, ?_, ?_⟩, χ.toFun '' (halfSpace E ∩ e.source),
      (χ.isOpen_image_inter e.open_source).mem_nhds ⟨_, ⟨hq, he0⟩, hχ0⟩, ?_⟩
  · have h1 : ContinuousOn (fun q : ℝ × N ↦ (q.1, c q.2)) (Prod.snd ⁻¹' c.source) :=
      continuousOn_fst.prodMk (c.continuousOn.comp continuousOn_snd fun q hq ↦ hq)
    exact h1.isOpen_inter_preimage (c.open_source.preimage continuous_snd) e.open_target
  · rw [← hG0, ← heG]
    exact e.map_source he0
  · have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞
        (fun q : ℝ × N ↦ (q.1, c q.2))
        {q | q.2 ∈ c.source ∧ (q.1, c q.2) ∈ e.target} :=
      contMDiffOn_fst.prodMk_space ((contMDiffOn_chart (I := 𝓡 m) (x := y₀)).comp contMDiffOn_snd
        fun q hq ↦ hq.1)
    refine χ.contMDiffOn_toFun.comp ((hesymm.contMDiffOn.comp h1 fun q hq ↦ hq.2).mono
      inter_subset_left) fun q hq ↦ ?_
    have h2 := e.map_target hq.1.2
    refine hneg _ (heU h2).1 ?_
    have h3 : G (e.symm (q.1, c q.2)) = (q.1, c q.2) := (heG _).symm.trans (e.right_inv hq.1.2)
    rw [show s' (e.symm (q.1, c q.2)) = q.1 from congrArg Prod.fst h3]
    exact hq.2
  · intro q hq h0q
    have h2 := e.map_target hq.2
    have h3 : G (e.symm (q.1, c q.2)) = (q.1, c q.2) := (heG _).symm.trans (e.right_inv hq.2)
    have h3₁ : s' (e.symm (q.1, c q.2)) = q.1 := congrArg Prod.fst h3
    have h3₂ : f' (e.symm (q.1, c q.2)) = c q.2 := congrArg Prod.snd h3
    have h4 : e.symm (q.1, c q.2) ∈ halfSpace E := hneg _ (heU h2).1 (by rw [h3₁]; exact h0q)
    have h5 := hχB' _ h4
    refine ⟨h5.1, (hss' _ (heU h2).1 h4).trans h3₁, c.injOn h5.2.2 hq.1 ?_⟩
    exact (hff' _ (heU h2).2 h4).trans h3₂
  · rintro _ ⟨q, ⟨hq, hqe⟩, rfl⟩ _ ⟨q', ⟨hq', hqe'⟩, rfl⟩ h
    have h1 : G q = G q' := Prod.ext
      ((hss' _ (heU hqe).1 hq).symm.trans
        ((congrArg Prod.fst h).trans (hss' _ (heU hqe').1 hq')))
      ((hff' _ (heU hqe).2 hq).symm.trans
        ((congrArg (fun p : ℝ × N ↦ c p.2) h).trans (hff' _ (heU hqe').2 hq')))
    rw [e.injOn hqe hqe' ((heG q).trans (h1.trans (heG q').symm))]

/-- **Collars from a defining function and a retraction.** Let `X` be compact with the boundary
`j(N)`, `f` a defining function of the boundary and `r` a smooth retraction of a neighbourhood `O`
of the boundary to `N`. For some `ε > 0` the set `{f < ε}` lies in `O`, and `(f, r)` maps it
diffeomorphically onto `[0, ε) × N`: the inverse map `κ` is smooth. -/
theorem exists_collar_of_retraction [CompactSpace X] [T2Space N] [CompactSpace N]
    [Nonempty N] (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hf0 : ∀ x, 0 ≤ f x) (hfb : ∀ x, f x = 0 ↔ (𝓡∂ (m + 1)).IsBoundaryPoint x)
    (hfd : ∀ x, f x = 0 → ∃ u : EuclideanSpace ℝ (Fin (m + 1)),
      (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x u : ℝ) ≠ 0)
    (hj : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin m)) (𝓡∂ (m + 1)) j)
    (hjb : range j = (𝓡∂ (m + 1)).boundary X) {O : Set X} {r : X → N} (hO : IsOpen O)
    (hjO : range j ⊆ O) (hr : ContMDiffOn (𝓡∂ (m + 1)) (𝓡 m) ∞ r O) (hrj : ∀ y, r (j y) = y) :
    ∃ (ε : ℝ) (κ : ℝ × N → X), 0 < ε ∧ (∀ x, f x < ε → x ∈ O) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ κ {q | 0 ≤ q.1 ∧ q.1 < ε} ∧
      (∀ q : ℝ × N, 0 ≤ q.1 → q.1 < ε → f (κ q) = q.1 ∧ r (κ q) = q.2) ∧
      ∀ x, f x < ε → κ (f x, r x) = x := by
  classical
  have hzero : ∀ x, f x = 0 ↔ x ∈ range j := fun x ↦ by rw [hjb, hfb]; rfl
  have h0 : ∀ y, f (j y) = 0 := fun y ↦ (hzero _).2 (mem_range_self y)
  have hloc := fun (y : N) (B : Set X) (hB : B ∈ 𝓝 (j y)) ↦
    exists_collar_inverse_near hf hf0 hfb hfd hj h0 hO hr hrj y (hjO (mem_range_self y)) hB
  -- the map `(f, r)` is injective near the boundary
  obtain ⟨t, ht, htinj⟩ : ∃ t ∈ 𝓝ˢ (range j), InjOn (fun x ↦ (f x, r x)) t := by
    refine InjOn.exists_mem_nhdsSet ?_ (isCompact_range hj.contMDiff.continuous) ?_ ?_
    · rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ h
      have h1 : r (j y) = r (j y') := congrArg Prod.snd h
      rw [hrj, hrj] at h1
      rw [h1]
    · rintro _ ⟨y, rfl⟩
      exact hf.continuous.continuousAt.prodMk
        (hr.continuousOn.continuousAt (hO.mem_nhds (hjO (mem_range_self y))))
    · rintro _ ⟨y, rfl⟩
      exact (hloc y univ univ_mem).2
  obtain ⟨O', hO', hjO', hO't⟩ := mem_nhdsSet_iff_exists.1 ht
  let W := O' ∩ O
  have hW : IsOpen W := hO'.inter hO
  have hjW : ∀ y, j y ∈ W := fun y ↦ ⟨hjO' (mem_range_self y), hjO (mem_range_self y)⟩
  -- `f` is bounded below outside of `W`
  obtain ⟨ε₁, hε₁, hε₁W⟩ : ∃ ε₁ > 0, ∀ x, f x < ε₁ → x ∈ W := by
    rcases (Wᶜ).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x _ ↦ by rw [compl_empty_iff.1 h]; trivial⟩
    · obtain ⟨x₀, hx₀, hmin⟩ :=
        hW.isClosed_compl.isCompact.exists_isMinOn h hf.continuous.continuousOn
      refine ⟨f x₀, lt_of_le_of_ne (hf0 x₀) fun h1 ↦ hx₀ ?_, fun x hx ↦ ?_⟩
      · obtain ⟨y, rfl⟩ := (hzero x₀).1 h1.symm
        exact hjW y
      · by_contra hxW
        exact absurd (hmin hxW) (not_le.2 hx)
  choose A κ' hA hyA hκ' hκA using fun y ↦ (hloc y W (hW.mem_nhds (hjW y))).1
  obtain ⟨U₁, U₂, hU₁, -, h0U₁, hU₂, hUA⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_univ (X := N))
    (n := ⋃ y, A y) (isOpen_iUnion hA) (by
      rintro ⟨p, y⟩ ⟨hp, -⟩
      obtain rfl : p = 0 := hp
      exact mem_iUnion.2 ⟨y, hyA y⟩)
  obtain ⟨ε₂, hε₂, hεU⟩ := Metric.mem_nhds_iff.1 (hU₁.mem_nhds (singleton_subset_iff.1 h0U₁))
  have hex : ∀ q : ℝ × N, 0 ≤ q.1 → q.1 < ε₂ → ∃ y, q ∈ A y := fun q hq hqε ↦
    mem_iUnion.1 (hUA (mk_mem_prod (hεU (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hq]
      exact hqε)) (hU₂ (mem_univ q.2))))
  let y₀ : N := Classical.arbitrary N
  let κ : ℝ × N → X := fun q ↦ if h : ∃ x ∈ W, (f x, r x) = q then h.choose else j y₀
  have hκ : ∀ x ∈ W, κ (f x, r x) = x := fun x hx ↦ by
    have h1 : ∃ x' ∈ W, (f x', r x') = (f x, r x) := ⟨x, hx, rfl⟩
    have h2 : κ (f x, r x) = h1.choose := dite_eq_left h1
    rw [h2]
    exact htinj (hO't h1.choose_spec.1.1) (hO't hx.1) h1.choose_spec.2
  have hκκ : ∀ y, ∀ q ∈ A y, 0 ≤ q.1 → κ q = κ' y q := fun y q hq hq0 ↦ by
    obtain ⟨h1, h2, h3⟩ := hκA y q hq hq0
    have h4 := hκ _ h1
    rwa [h2, h3] at h4
  refine ⟨min ε₁ ε₂, κ, lt_min hε₁ hε₂, fun x hx ↦ (hε₁W x (hx.trans_le (min_le_left _ _))).2,
    ?_, ?_, fun x hx ↦ hκ x (hε₁W x (hx.trans_le (min_le_left _ _)))⟩
  · rintro q ⟨hq, hqε⟩
    obtain ⟨y, hy⟩ := hex q hq (hqε.trans_le (min_le_right _ _))
    have h1 := (hκ' y).congr (f₁ := κ) fun q hq ↦ hκκ y q hq.1 hq.2
    refine (h1 q ⟨hy, hq⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨A y, hA y, hy, fun q' hq' ↦ ⟨hq'.1, hq'.2.1⟩⟩
  · intro q hq hqε
    obtain ⟨y, hy⟩ := hex q hq (hqε.trans_le (min_le_right _ _))
    obtain ⟨-, h2, h3⟩ := hκA y q hy hq
    rw [hκκ y q hy hq]
    exact ⟨h2, h3⟩

end Collar

section Equivariant

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G]
  {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) ∞ X] [T2Space X] [CompactSpace X]
  [MulAction G X] [ContMDiffSMul I (𝓡∂ (m + 1)) ∞ G X]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold (𝓡 m) ∞ N] [T2Space N] [CompactSpace N] [Nonempty N]
  [MulAction G N] [ContMDiffSMul I (𝓡 m) ∞ G N] {j : N → X}

include I in
/-- **Equivariant smooth collars.** Let `X` be a compact smooth `G`-manifold with boundary and
`j : N → X` an equivariant smooth embedding with image `∂X`. There are an invariant smooth function
`f ≥ 0` on `X` with zero set `∂X`, a map `r : X → N` with `r ∘ j = id`, a number `ε > 0` and a map
`κ : ℝ × N → X` such that `r` is smooth and equivariant on `{f < ε}`, `κ` is smooth and equivariant
on `[0, ε) × N`, and `(f, r)` and `κ` are inverse bijections between `{f < ε}` and
`[0, ε) × N`. -/
theorem exists_equivariant_smoothCollar
    (hj : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin m)) (𝓡∂ (m + 1)) j)
    (hjb : range j = (𝓡∂ (m + 1)).boundary X) (hjG : ∀ (g : G) y, j (g • y) = g • j y) :
    ∃ (f : X → ℝ) (r : X → N) (ε : ℝ) (κ : ℝ × N → X),
      ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, f x = 0 ↔ (𝓡∂ (m + 1)).IsBoundaryPoint x) ∧ (∀ (g : G) x, f (g • x) = f x) ∧
      0 < ε ∧ ContMDiffOn (𝓡∂ (m + 1)) (𝓡 m) ∞ r {x | f x < ε} ∧ (∀ y, r (j y) = y) ∧
      (∀ (g : G) x, f x < ε → r (g • x) = g • r x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ κ {q | 0 ≤ q.1 ∧ q.1 < ε} ∧
      (∀ q : ℝ × N, 0 ≤ q.1 → q.1 < ε → f (κ q) = q.1 ∧ r (κ q) = q.2) ∧
      (∀ x, f x < ε → κ (f x, r x) = x) ∧
      ∀ (g : G) (t : ℝ) y, 0 ≤ t → t < ε → κ (t, g • y) = g • κ (t, y) := by
  obtain ⟨f, hf, hf0, hfb, hfG, hfd⟩ := exists_invariant_boundaryDefiningFunction I (G := G)
    (m := m) (X := X)
  obtain ⟨O, r, hO, hjO, -, hr, hrj, hrG⟩ := exists_equivariant_boundaryRetraction I hj hjG
  obtain ⟨ε, κ, hε, hεO, hκ, hκq, hκx⟩ :=
    exists_collar_of_retraction hf hf0 hfb hfd hj hjb hO hjO hr hrj
  refine ⟨f, r, ε, κ, hf, hf0, hfb, hfG, hε, hr.mono fun x hx ↦ hεO x hx, hrj,
    fun g x hx ↦ hrG g x (hεO x hx), hκ, hκq, hκx, fun g t y ht htε ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hκq (t, y) ht htε
  have h3 : f (κ (t, y)) < ε := h1.trans_lt htε
  have h4 := hκx (g • κ (t, y)) ((hfG _ _).trans_lt h3)
  rwa [hfG, h1, hrG g _ (hεO _ h3), h2] at h4

end Equivariant

end TopComb

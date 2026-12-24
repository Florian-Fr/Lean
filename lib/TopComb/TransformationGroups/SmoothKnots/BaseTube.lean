module

public import TopComb.TransformationGroups.SmoothKnots.EmbeddedExtension
public import TopComb.TransformationGroups.SmoothKnots.Model

/-!
# Tubes of the zero set of a regular family

Let `s : X → ℝ₊ × ℂ` be a regular family on a compact manifold with boundary of dimension `k + 3`
and let `j : N → X` be a smooth embedding of a compact manifold of dimension `k` with image the zero
set of `s`.

* `TopComb.IsRegularFamily.exists_local_inverse`: for a smooth retraction `r` onto `N` the map
  `(s, r)` is near every point of the zero set a chart of `X` with values in `(ℝ₊ × ℂ) × N`.
* `TopComb.IsRegularFamily.exists_baseTube`: there are `ε > 0` and a diffeomorphism `κ` of
  `{p ∈ ℝ₊ × ℂ : p₀ + |p₁|² < ε} × N` onto an open neighbourhood of the zero set in `X` with
  `s(κ(p, y)) = p`.
-/

@[expose] public section

noncomputable section

open Set Function Manifold Topology Module Filter TauCeti
open TopComb.Whitney

open scoped ContDiff Manifold

namespace TopComb

variable {k : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  {s : X → ℝ × ℂ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N] {j : N → X}

/-- **The chart `(s, r)` near a zero of a regular family.** Let `r` be a smooth retraction of an
open set `O` onto the zero set `j(N)`. Near `j(y₀)` the map `(s, r)` is injective, and it has a
smooth inverse on the points `(p, y)`, `p₀ ≥ 0`, near `(0, y₀)`. -/
theorem IsRegularFamily.exists_local_inverse (hs : IsRegularFamily (k + 2) s)
    (hj : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin k)) (𝓡∂ (k + 2 + 1)) j)
    (h0 : ∀ y, s (j y) = 0) {O : Set X} {r : X → N} (hO : IsOpen O)
    (hr : ContMDiffOn (𝓡∂ (k + 2 + 1)) (𝓡 k) ∞ r O) (hrj : ∀ y, r (j y) = y) (y₀ : N)
    (hy₀ : j y₀ ∈ O) {B : Set X} (hB : B ∈ 𝓝 (j y₀)) :
    (∃ (A : Set ((ℝ × ℂ) × N)) (κ : (ℝ × ℂ) × N → X), IsOpen A ∧ (0, y₀) ∈ A ∧
      ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) (𝓡∂ (k + 2 + 1)) ∞ κ (A ∩ {q | 0 ≤ q.1.1}) ∧
      ∀ q ∈ A, 0 ≤ q.1.1 → κ q ∈ B ∧ s (κ q) = q.1 ∧ r (κ q) = q.2) ∧
    ∃ B' ∈ 𝓝 (j y₀), InjOn (fun x ↦ (s x, r x)) B' := by
  let E := EuclideanSpace ℝ (Fin (k + 2))
  let c := chartAt (EuclideanSpace ℝ (Fin k)) y₀
  have hcy : y₀ ∈ c.source := mem_chart_source _ y₀
  have hB₁ : B ∩ (O ∩ r ⁻¹' c.source) ∈ 𝓝 (j y₀) :=
    inter_mem hB ((hr.continuousOn.isOpen_inter_preimage hO c.open_source).mem_nhds
      ⟨hy₀, by rwa [mem_preimage, hrj]⟩)
  have hb : (𝓡∂ (k + 2 + 1)).IsBoundaryPoint (j y₀) :=
    (hs.fst_eq_zero_iff _).1 (by rw [h0]; rfl)
  obtain ⟨χ, hχB, hχ0⟩ := exists_smoothParam_boundary hb hB₁
  obtain ⟨U₁, s', hU₁, hqU₁, hs', hss', hneg, -⟩ := hs.exists_extension χ 0
  have hq : ((0 : ℝ), (0 : E)) ∈ halfSpace E := le_refl (0 : ℝ)
  have hχB' : ∀ q ∈ halfSpace E, χ.toFun q ∈ B ∩ (O ∩ r ⁻¹' c.source) := fun q hq ↦
    hχB (mem_image_of_mem _ hq)
  have hcr : ContMDiffOn (𝓡∂ (k + 2 + 1)) (𝓡 k) ∞ (c ∘ r) (B ∩ (O ∩ r ⁻¹' c.source)) :=
    (contMDiffOn_chart (I := 𝓡 k) (x := y₀)).comp (hr.mono fun x hx ↦ hx.2.1) fun x hx ↦ hx.2.2
  obtain ⟨U₂, f', hU₂, hqU₂, hf', hff'⟩ := χ.exists_extension hq
    (W := B ∩ (O ∩ r ⁻¹' c.source)) (by rw [hχ0]; exact hB₁) hcr
  let G : ℝ × E → (ℝ × ℂ) × EuclideanSpace ℝ (Fin k) := fun q ↦ (s' q, f' q)
  have hG : ContDiffOn ℝ ∞ G (U₁ ∩ U₂) :=
    (hs'.mono inter_subset_left).prodMk (hf'.mono inter_subset_right)
  have hU : IsOpen (U₁ ∩ U₂) := hU₁.inter hU₂
  have hGd : HasFDerivAt G ((fderiv ℝ s' (0, 0)).prod (fderiv ℝ f' (0, 0))) (0, 0) :=
    ((hs'.contDiffAt (hU₁.mem_nhds hqU₁)).differentiableAt (by simp)).hasFDerivAt.prodMk
      ((hf'.contDiffAt (hU₂.mem_nhds hqU₂)).differentiableAt (by simp)).hasFDerivAt
  -- the zero set as a curve in the parameters
  let γ : EuclideanSpace ℝ (Fin k) → ℝ × E := fun u ↦ χ.invFun (j (c.symm u))
  have hγ0 : γ (c y₀) = (0, 0) := by
    change χ.invFun (j (c.symm (c y₀))) = _
    rw [c.left_inv hcy, ← hχ0, χ.left_inv _ hq]
  have himg : χ.toFun '' halfSpace E ∈ 𝓝 (j y₀) :=
    χ.isOpen_image.mem_nhds ⟨_, hq, hχ0⟩
  have hjc : ContMDiffAt (𝓡 k) (𝓡∂ (k + 2 + 1)) ∞ (j ∘ c.symm) (c y₀) :=
    hj.contMDiff.contMDiffAt.comp _ ((contMDiffOn_chart_symm (I := 𝓡 k) (x := y₀)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hcy)))
  have hjc0 : (j ∘ c.symm) (c y₀) = j y₀ := congrArg j (c.left_inv hcy)
  have hγ : DifferentiableAt ℝ γ (c y₀) := by
    have h1 : ContMDiffAt (𝓡 k) 𝓘(ℝ, ℝ × E) ∞ γ (c y₀) :=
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
    obtain ⟨u, hu⟩ := hs.regular (χ.toFun (0, 0)) (by rw [hχ0, h0]) a
    obtain ⟨v, hv⟩ := χ.exists_fderiv_eq hq hU₁ hqU₁ hs' hss' u
    have h1 : ∀ w, ((fderiv ℝ s' (0, 0)).prod (fderiv ℝ f' (0, 0))) (fderiv ℝ γ (c y₀) w) =
        (0, w) := fun w ↦ by
      have h2 := HasFDerivAt.comp (c y₀) (g := G) (f := γ)
        (g' := (fderiv ℝ s' (0, 0)).prod (fderiv ℝ f' (0, 0))) (by rw [hγ0]; exact hGd)
          hγ.hasFDerivAt
      have h3 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin k) ↦ ((0 : ℝ × ℂ), u))
          (ContinuousLinearMap.inr ℝ (ℝ × ℂ) _) (c y₀) := hasFDerivAt_prodMk_right _ _
      exact congrArg (fun D ↦ D w) (h2.unique (h3.congr_of_eventuallyEq hγG))
    refine ⟨v + fderiv ℝ γ (c y₀) (b - fderiv ℝ f' (0, 0) v), ?_⟩
    rw [map_add, h1, ContinuousLinearMap.prod_apply, hv, hu]
    simp
  have hinv : (fderiv ℝ G (0, 0)).IsInvertible := by
    rw [hGd.fderiv]
    have hdim : finrank ℝ (ℝ × E) = finrank ℝ ((ℝ × ℂ) × EuclideanSpace ℝ (Fin k)) := by
      simp [E]
      omega
    let L : (ℝ × E) ≃ₗ[ℝ] (ℝ × ℂ) × EuclideanSpace ℝ (Fin k) :=
      LinearEquiv.ofBijective _ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
        (f := (((fderiv ℝ s' (0, 0)).prod (fderiv ℝ f' (0, 0)) :
          ℝ × E →L[ℝ] (ℝ × ℂ) × EuclideanSpace ℝ (Fin k)) : _ →ₗ[ℝ] _))).2 hsurj, hsurj⟩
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
  · have h1 : ContinuousOn (fun q : (ℝ × ℂ) × N ↦ (q.1, c q.2)) (Prod.snd ⁻¹' c.source) :=
      continuousOn_fst.prodMk (c.continuousOn.comp continuousOn_snd fun q hq ↦ hq)
    exact h1.isOpen_inter_preimage (c.open_source.preimage continuous_snd) e.open_target
  · rw [← hG0, ← heG]
    exact e.map_source he0
  · have h1 : ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) 𝓘(ℝ, (ℝ × ℂ) × EuclideanSpace ℝ (Fin k)) ∞
        (fun q : (ℝ × ℂ) × N ↦ (q.1, c q.2))
        {q | q.2 ∈ c.source ∧ (q.1, c q.2) ∈ e.target} :=
      contMDiffOn_fst.prodMk_space ((contMDiffOn_chart (I := 𝓡 k) (x := y₀)).comp contMDiffOn_snd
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
        ((congrArg (fun p : (ℝ × ℂ) × N ↦ c p.2) h).trans (hff' _ (heU hqe').2 hq')))
    rw [e.injOn hqe hqe' ((heG q).trans (h1.trans (heG q').symm))]

/-- Small neighbourhoods of `0` in `ℝ₊ × ℂ` in terms of `p₀ + |p₁|²`. -/
theorem exists_quadratic_subset {U : Set (ℝ × ℂ)} (hU : U ∈ 𝓝 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℝ × ℂ, 0 ≤ p.1 → p.1 + Complex.normSq p.2 < ε → p ∈ U := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨min δ (δ ^ 2), lt_min hδ (by positivity), fun p hp hpε ↦ hδU ?_⟩
  have h1 := Complex.normSq_nonneg p.2
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_of_nonneg hp]
  refine ⟨by linarith [min_le_left δ (δ ^ 2)], ?_⟩
  refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
  rw [← Complex.normSq_eq_norm_sq]
  linarith [min_le_right δ (δ ^ 2)]

/-- **Tubes of the zero set.** Let `j : N → X` be a smooth embedding of a compact manifold with
image the zero set of the regular family `s`. There are `ε > 0`, an open neighbourhood `V` of the
zero set, a smooth retraction `r : V → N` and a smooth map `κ` such that `κ` and `(s, r)` are
inverse bijections between `{(p, y) : p₀ ≥ 0, p₀ + |p₁|² < ε}` and `V`. -/
theorem IsRegularFamily.exists_baseTube [T2Space X] [SigmaCompactSpace X] [T2Space N]
    [CompactSpace N] [Nonempty N] (hs : IsRegularFamily (k + 2) s)
    (hj : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin k)) (𝓡∂ (k + 2 + 1)) j)
    (hzero : ∀ x, s x = 0 ↔ x ∈ range j) :
    ∃ (ε : ℝ) (κ : (ℝ × ℂ) × N → X) (V : Set X) (r : X → N), 0 < ε ∧ IsOpen V ∧
      ContMDiffOn (𝓡∂ (k + 2 + 1)) (𝓡 k) ∞ r V ∧ (∀ y, r (j y) = y) ∧
      ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) (𝓡∂ (k + 2 + 1)) ∞ κ
        {q | 0 ≤ q.1.1 ∧ q.1.1 + Complex.normSq q.1.2 < ε} ∧
      (∀ q : (ℝ × ℂ) × N, 0 ≤ q.1.1 → q.1.1 + Complex.normSq q.1.2 < ε →
        κ q ∈ V ∧ s (κ q) = q.1 ∧ r (κ q) = q.2) ∧
      ∀ x ∈ V, (s x).1 + Complex.normSq (s x).2 < ε ∧ κ (s x, r x) = x := by
  classical
  obtain ⟨O, r, hO, hjO, hr, hrj⟩ := hj.exists_smooth_retraction
  have h0 : ∀ y, s (j y) = 0 := fun y ↦ (hzero _).2 (mem_range_self y)
  have hloc := fun (y : N) (B : Set X) (hB : B ∈ 𝓝 (j y)) ↦
    hs.exists_local_inverse hj h0 hO hr hrj y (hjO (mem_range_self y)) hB
  -- the map `(s, r)` is injective near the zero set
  obtain ⟨t, ht, htinj⟩ : ∃ t ∈ 𝓝ˢ (range j), InjOn (fun x ↦ (s x, r x)) t := by
    refine InjOn.exists_mem_nhdsSet ?_ (isCompact_range hj.contMDiff.continuous) ?_ ?_
    · rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ h
      have h1 : r (j y) = r (j y') := congrArg Prod.snd h
      rw [hrj, hrj] at h1
      rw [h1]
    · rintro _ ⟨y, rfl⟩
      exact hs.contMDiff.continuous.continuousAt.prodMk
        (hr.continuousOn.continuousAt (hO.mem_nhds (hjO (mem_range_self y))))
    · rintro _ ⟨y, rfl⟩
      exact (hloc y univ univ_mem).2
  obtain ⟨O', hO', hjO', hO't⟩ := mem_nhdsSet_iff_exists.1 ht
  let W := O' ∩ O
  have hW : IsOpen W := hO'.inter hO
  have hjW : ∀ y, j y ∈ W := fun y ↦ ⟨hjO' (mem_range_self y), hjO (mem_range_self y)⟩
  choose A κ' hA hyA hκ' hκA using fun y ↦ (hloc y W (hW.mem_nhds (hjW y))).1
  obtain ⟨U₁, U₂, hU₁, -, h0U₁, hU₂, hUA⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ × ℂ))) (isCompact_univ (X := N))
    (n := ⋃ y, A y) (isOpen_iUnion hA) (by
      rintro ⟨p, y⟩ ⟨hp, -⟩
      obtain rfl : p = 0 := hp
      exact mem_iUnion.2 ⟨y, hyA y⟩)
  obtain ⟨ε, hε, hεU⟩ := exists_quadratic_subset
    (hU₁.mem_nhds (singleton_subset_iff.1 h0U₁))
  have hex : ∀ q : (ℝ × ℂ) × N, 0 ≤ q.1.1 → q.1.1 + Complex.normSq q.1.2 < ε →
      ∃ y, q ∈ A y := fun q hq hqε ↦
    mem_iUnion.1 (hUA (mk_mem_prod (hεU _ hq hqε) (hU₂ (mem_univ q.2))))
  let y₀ : N := Classical.arbitrary N
  let κ : (ℝ × ℂ) × N → X := fun q ↦ if h : ∃ x ∈ W, (s x, r x) = q then h.choose else j y₀
  have hκ : ∀ x ∈ W, κ (s x, r x) = x := fun x hx ↦ by
    have h1 : ∃ x' ∈ W, (s x', r x') = (s x, r x) := ⟨x, hx, rfl⟩
    have h2 : κ (s x, r x) = h1.choose := dite_eq_left h1
    rw [h2]
    exact htinj (hO't h1.choose_spec.1.1) (hO't hx.1) h1.choose_spec.2
  have hκκ : ∀ y, ∀ q ∈ A y, 0 ≤ q.1.1 → κ q = κ' y q := fun y q hq hq0 ↦ by
    obtain ⟨h1, h2, h3⟩ := hκA y q hq hq0
    have h4 := hκ _ h1
    rwa [h2, h3] at h4
  have hquad : Continuous fun p : ℝ × ℂ ↦ p.1 + Complex.normSq p.2 :=
    continuous_fst.add (Complex.continuous_normSq.comp continuous_snd)
  refine ⟨ε, κ, W ∩ {x | (s x).1 + Complex.normSq (s x).2 < ε}, r, hε,
    hW.inter (isOpen_lt (hquad.comp hs.contMDiff.continuous) continuous_const),
    hr.mono fun x hx ↦ hx.1.2, hrj, ?_, ?_, fun x hx ↦ ⟨hx.2, hκ x hx.1⟩⟩
  · rintro q ⟨hq, hqε⟩
    obtain ⟨y, hy⟩ := hex q hq hqε
    have h1 := (hκ' y).congr (f₁ := κ) fun q hq ↦ hκκ y q hq.1 hq.2
    refine (h1 q ⟨hy, hq⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨A y, hA y, hy, fun q' hq' ↦ ⟨hq'.1, hq'.2.1⟩⟩
  · intro q hq hqε
    obtain ⟨y, hy⟩ := hex q hq hqε
    obtain ⟨h1, h2, h3⟩ := hκA y q hy hq
    rw [hκκ y q hy hq]
    refine ⟨⟨h1, ?_⟩, h2, h3⟩
    rw [mem_ofPred_eq, h2]
    exact hqε

end TopComb

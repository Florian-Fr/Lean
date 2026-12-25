module

public import TopComb.TransformationGroups.SmoothKnots.ModelOrbitMap
public import TopComb.TransformationGroups.SmoothKnots.BoundaryDefiningFunction
public import TopComb.TransformationGroups.SmoothSpecial.CollarIsotopiesInverse
public import TopComb.Smooth.HaarAverage

/-!
# Averages of smooth functions on manifolds with boundary

* `TopComb.contMDiff_integral_of_boundary`: for a compact manifold `N` with a finite measure and a
  smooth function `f` on `X × N`, `X` a manifold with boundary, the function `x ↦ ∫ f(x, a) da` is
  smooth on `X`, up to the boundary. Near a boundary point this is reduced to the case without
  boundary by the substitution `t = v²` for the normal coordinate, with Whitney's theorem on even
  functions.
* `TopComb.isBoundaryPoint_smul_iff`: a smooth action preserves the boundary.
* `TopComb.exists_invariant_boundaryDefiningFunction`: a compact smooth `G`-manifold with boundary
  has an invariant smooth function `f ≥ 0` that vanishes exactly on the boundary and has a nonzero
  differential there.
-/

@[expose] public section

noncomputable section

open Set Function Manifold Topology Module Filter MeasureTheory TauCeti
open TopComb.Whitney

open scoped ContDiff Manifold

namespace TopComb

section Average

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) ∞ X]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [CompactSpace N] [T2Space N]
  [MeasurableSpace N] [OpensMeasurableSpace N] {μ : Measure N} [IsFiniteMeasure μ]
  [IsManifold J ∞ N] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Smooth averages on manifolds with boundary.** For a compact manifold `N` carrying a finite
measure `μ` and a smooth function `f` on `X × N`, the function `x ↦ ∫ f(x, a) dμ(a)` is smooth on
the manifold with boundary `X`. -/
theorem contMDiff_integral_of_boundary {f : X → N → F}
    (hf : ContMDiff ((𝓡∂ (m + 1)).prod J) 𝓘(ℝ, F) ∞ (uncurry f)) :
    ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, F) ∞ (fun x ↦ ∫ a, f x a ∂μ) := by
  intro x
  rcases (𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x with hx | hx
  · obtain ⟨χ, -, hχ⟩ := exists_smoothParam_interior hx univ_mem
    have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡∂ (m + 1)) ∞ χ.toFun :=
      contMDiffOn_univ.1 χ.contMDiffOn_toFun
    have h2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, F) ∞
        fun q ↦ ∫ a, f (χ.toFun q) a ∂μ := by
      refine contMDiff_integral_haar (n := (⊤ : ℕ∞)) (J := J) (f := fun q a ↦ f (χ.toFun q) a) ?_
      exact hf.comp ((h1.comp contMDiff_fst).prodMk contMDiff_snd)
    have h3 := (h2.contMDiffOn (s := univ)).comp χ.contMDiffOn_invFun fun _ _ ↦ mem_univ _
    refine (h3.congr fun y hy ↦ ?_).contMDiffAt
      (χ.isOpen_image.mem_nhds (hχ ▸ mem_image_of_mem _ (mem_univ _)))
    rw [Function.comp_apply, χ.right_inv hy]
  · obtain ⟨χ, -, rfl⟩ := exists_smoothParam_boundary hx univ_mem
    refine χ.contMDiffAt_of_sq (W := univ) univ_mem (contMDiff_iff_contDiff.1 ?_).contDiffOn
    refine contMDiff_integral_haar (n := (⊤ : ℕ∞)) (J := J)
      (f := fun (q : ℝ × EuclideanSpace ℝ (Fin m)) a ↦ f (χ.toFun (q.1 ^ 2, q.2)) a) ?_
    have h1 : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) (𝓡∂ (m + 1)) ∞
        fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ χ.toFun (q.1 ^ 2, q.2) :=
      χ.contMDiffOn_toFun.comp_contMDiff
        ((contDiff_fst.pow 2).prodMk contDiff_snd).contMDiff fun q ↦ sq_nonneg q.1
    exact hf.comp ((h1.comp contMDiff_fst).prodMk contMDiff_snd)

end Average

section NormalDerivative

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) ∞ X]
  (χ : SmoothParam (𝓡∂ (m + 1)) X (halfSpace (EuclideanSpace ℝ (Fin m)))) {f : X → ℝ}

omit [IsManifold (𝓡∂ (m + 1)) ∞ X] in
/-- The quotients `f(χ(t, 0)) / t` of a function with `f(χ(0, 0)) = 0` tend to the normal derivative
of an extension. -/
theorem SmoothParam.tendsto_div {U : Set (ℝ × EuclideanSpace ℝ (Fin m))}
    {f' : ℝ × EuclideanSpace ℝ (Fin m) → ℝ} (hU : IsOpen U) (h0U : ((0 : ℝ), 0) ∈ U)
    (hf' : ContDiffOn ℝ ∞ f' U) (h : ∀ p ∈ U, p ∈ halfSpace _ → f (χ.toFun p) = f' p)
    (h0 : f (χ.toFun (0, 0)) = 0) :
    Tendsto (fun t : ℝ ↦ f (χ.toFun (t, 0)) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ f' (0, 0) (1, 0))) := by
  have h1 : HasFDerivAt f' (fderiv ℝ f' (0, 0)) (0, 0) :=
    ((hf'.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ ((t, 0) : ℝ × EuclideanSpace ℝ (Fin m))) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin m)))
  have h3 : HasDerivAt (fun t : ℝ ↦ f' (t, 0)) (fderiv ℝ f' (0, 0) (1, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) h1 h2
  have h4 := (hasDerivAt_iff_tendsto_slope.1 h3).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun t ht ↦ ne_of_gt (mem_Ioi.1 ht))
  refine h4.congr' ?_
  have h5 : ∀ᶠ t : ℝ in 𝓝[>] 0, ((t, 0) : ℝ × EuclideanSpace ℝ (Fin m)) ∈ U :=
    nhdsWithin_le_nhds ((h2.continuousAt).preimage_mem_nhds (hU.mem_nhds h0U))
  filter_upwards [h5, self_mem_nhdsWithin] with t ht ht0
  have h6 : f' (0, 0) = 0 := by rw [← h _ h0U (le_refl (0 : ℝ)), h0]
  rw [slope_def_field, h _ ht (le_of_lt ht0), h6, sub_zero, sub_zero]

/-- **The normal derivative of a defining function is positive.** -/
theorem SmoothParam.exists_tendsto_div_pos (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hf0 : ∀ x, 0 ≤ f x) (hfb : ∀ x, f x = 0 ↔ (𝓡∂ (m + 1)).IsBoundaryPoint x)
    (hd : ∃ u : EuclideanSpace ℝ (Fin (m + 1)),
      (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f (χ.toFun (0, 0)) u : ℝ) ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ Tendsto (fun t : ℝ ↦ f (χ.toFun (t, 0)) / t) (𝓝[>] 0) (𝓝 d) := by
  have hq : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) ∈ halfSpace _ := le_refl (0 : ℝ)
  obtain ⟨U, f', hU, h0U, hf', h⟩ := χ.exists_extension hq univ_mem (hf.contMDiffOn (s := univ))
  have hb : ∀ y : EuclideanSpace ℝ (Fin m), f (χ.toFun (0, y)) = 0 := fun y ↦
    (hfb _).2 ((χ.isBoundaryPoint_iff (p := (0, y)) (le_refl (0 : ℝ))).2 rfl)
  have ht := χ.tendsto_div hU h0U hf' h (hb 0)
  refine ⟨_, lt_of_le_of_ne (ge_of_tendsto ht ?_) (Ne.symm fun h1 ↦ ?_), ht⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht0
    exact div_nonneg (hf0 _) (le_of_lt ht0)
  · obtain ⟨u, hu⟩ := hd
    obtain ⟨v, hv⟩ := χ.exists_fderiv_eq hq hU h0U hf' h u
    refine hu (hv.symm.trans ?_)
    have h2 : HasFDerivAt f' (fderiv ℝ f' (0, 0)) (0, 0) :=
      ((hf'.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ f' (0, y))
        ((fderiv ℝ f' (0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin m)))) 0 :=
      HasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin m)) (f := fun y ↦ ((0 : ℝ), y)) h2
        (hasFDerivAt_prodMk_right (0 : ℝ) (0 : EuclideanSpace ℝ (Fin m)))
    have h4 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ f' (0, y))
        (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) 0 := by
      refine (hasFDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin m))).congr_of_eventuallyEq ?_
      have h5 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin m) ↦ ((0 : ℝ), y)) 0 := by fun_prop
      filter_upwards [h5.preimage_mem_nhds (hU.mem_nhds h0U)] with y hy
      rw [← h _ hy (le_refl (0 : ℝ)), hb]
    have h5 := DFunLike.congr_fun (h3.unique h4) v.2
    have h6 : v = v.1 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) + (0, v.2) := by
      ext <;> simp
    rw [h6, map_add, map_smul, h1, smul_zero, zero_add]
    exact h5

omit [IsManifold (𝓡∂ (m + 1)) ∞ X] in
/-- If the differential of `f` at `χ(0, 0)` vanishes, then so does the normal derivative. -/
theorem SmoothParam.tendsto_div_zero (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (h0 : f (χ.toFun (0, 0)) = 0)
    (hd : ∀ u : EuclideanSpace ℝ (Fin (m + 1)),
      (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f (χ.toFun (0, 0)) u : ℝ) = 0) :
    Tendsto (fun t : ℝ ↦ f (χ.toFun (t, 0)) / t) (𝓝[>] 0) (𝓝 0) := by
  have hq : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) ∈ halfSpace _ := le_refl (0 : ℝ)
  obtain ⟨U, f', hU, h0U, hf', h⟩ := χ.exists_extension hq univ_mem (hf.contMDiffOn (s := univ))
  obtain ⟨u, hu⟩ := χ.exists_mfderiv_eq hq (uniqueDiffOn_halfSpace _ hq) hU h0U hf' h
    ((hf _).mdifferentiableAt (by simp)) (1, 0)
  have h1 := χ.tendsto_div hU h0U hf' h h0
  rwa [← hu, hd] at h1

end NormalDerivative

section Invariant

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) ∞ X] [MulAction G X] [ContMDiffSMul I (𝓡∂ (m + 1)) ∞ G X]

include I in
omit [LieGroup I ∞ G] [IsManifold (𝓡∂ (m + 1)) ∞ X] in
/-- **A smooth action preserves the boundary.** -/
theorem isBoundaryPoint_smul_iff (g : G) (x : X) :
    (𝓡∂ (m + 1)).IsBoundaryPoint (g • x) ↔ (𝓡∂ (m + 1)).IsBoundaryPoint x :=
  ((Diffeomorph.smul I (𝓡∂ (m + 1)) ∞ g).toHomeomorph.toOpenPartialHomeomorph.isBoundaryPoint_iff
    (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) rfl (mem_univ x)).symm

include I in
/-- **Invariant defining functions of the boundary.** A compact smooth `G`-manifold `X` with
boundary, `G` a compact Lie group, has an invariant smooth function `f ≥ 0` that vanishes exactly on
the boundary and has a nonzero differential there. -/
theorem exists_invariant_boundaryDefiningFunction [CompactSpace G] [T2Space G] [T2Space X]
    [CompactSpace X] :
    ∃ f : X → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, f x = 0 ↔ (𝓡∂ (m + 1)).IsBoundaryPoint x) ∧ (∀ (g : G) x, f (g • x) = f x) ∧
      ∀ x, f x = 0 → ∃ u : EuclideanSpace ℝ (Fin (m + 1)),
        (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x u : ℝ) ≠ 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨f, hf, hf0, hfb, hfd⟩ := exists_boundaryDefiningFunction (m := m) (X := X)
  have h1 : ContMDiff ((𝓡∂ (m + 1)).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry fun (x : X) (g : G) ↦ f (g • x)) :=
    hf.comp ((contMDiff_smul (I := I) (I' := 𝓡∂ (m + 1)) (n := ∞)).comp
      (contMDiff_snd.prodMk contMDiff_fst))
  have hc : ∀ x, Continuous fun g : G ↦ f (g • x) := fun x ↦
    h1.continuous.comp (Continuous.prodMk continuous_const continuous_id)
  have hint : ∀ x, Integrable (fun g : G ↦ f (g • x)) (haarProb G) := fun x ↦
    (hc x).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb : ∀ (g : G) x, f (g • x) = 0 ↔ f x = 0 := fun g x ↦ by
    rw [hfb, hfb, isBoundaryPoint_smul_iff I]
  have hF : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ fun x ↦ ∫ g, f (g • x) ∂haarProb G :=
    contMDiff_integral_of_boundary h1
  have hF0 : ∀ x, f x = 0 → ∫ g, f (g • x) ∂haarProb G = 0 := fun x hx ↦
    (integral_congr_ae (ae_of_all _ fun g ↦ (hb g x).2 hx)).trans (integral_zero _ _)
  refine ⟨_, hF, fun x ↦ integral_nonneg fun g ↦ hf0 _, fun x ↦ ?_, fun h x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← hfb]
    refine ⟨fun h ↦ ?_, hF0 x⟩
    have h2 := (integral_eq_zero_iff_of_nonneg (fun g ↦ hf0 _) (hint x)).1 h
    obtain ⟨g, hg⟩ := h2.exists
    exact (hb g x).1 hg
  · simp only [← mul_smul]
    exact integral_mul_right_eq_self (fun g ↦ f (g • x)) h
  · -- Fatou's lemma for the quotients `f(g χ(t, 0)) / t`
    by_contra hcon
    push Not at hcon
    have hx0 : f x = 0 := by
      have h2 := (integral_eq_zero_iff_of_nonneg (fun g ↦ hf0 _) (hint x)).1 hx
      obtain ⟨g, hg⟩ := h2.exists
      exact (hb g x).1 hg
    obtain ⟨χ, -, rfl⟩ := exists_smoothParam_boundary ((hfb x).1 hx0) univ_mem
    have h2 : ∀ g : G, ∃ d : ℝ, 0 < d ∧
        Tendsto (fun t : ℝ ↦ f (g • χ.toFun (t, 0)) / t) (𝓝[>] 0) (𝓝 d) := fun g ↦ by
      have hs : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ fun x : X ↦ g • x :=
        (Diffeomorph.smul I (𝓡∂ (m + 1)) ∞ g).contMDiff
      refine χ.exists_tendsto_div_pos (f := fun x ↦ f (g • x)) (hf.comp hs) (fun x ↦ hf0 _)
        (fun x ↦ by rw [hb, hfb]) ?_
      obtain ⟨u, hu⟩ := hfd (g • χ.toFun (0, 0)) ((hb g _).2 hx0)
      obtain ⟨v, hv⟩ := ((Diffeomorph.smul I (𝓡∂ (m + 1)) ∞ g).isInvertible_mfderiv (by simp)
        (x := χ.toFun (0, 0))).surjective u
      refine ⟨v, fun h3 ↦ hu ?_⟩
      rw [← hv]
      refine Eq.trans ?_ h3
      exact (DFunLike.congr_fun (mfderiv_comp (χ.toFun (0, 0))
        ((hf (g • χ.toFun (0, 0))).mdifferentiableAt (by simp))
        ((hs (χ.toFun (0, 0))).mdifferentiableAt (by simp))) v).symm
    choose d hd hdt using h2
    have ht : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n ↦ Nat.one_div_pos_of_nat⟩
    let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have ht0 : ∀ n, 0 < t n := fun n ↦ Nat.one_div_pos_of_nat
    have h3 := lintegral_liminf_le (μ := haarProb G) (u := atTop)
      (f := fun n (g : G) ↦ ENNReal.ofReal (f (g • χ.toFun (t n, 0)) / t n))
      fun n ↦ (((hc _).div_const _).measurable).ennreal_ofReal
    have h4 : ∀ g : G, liminf (fun n ↦ ENNReal.ofReal (f (g • χ.toFun (t n, 0)) / t n)) atTop =
        ENNReal.ofReal (d g) := fun g ↦
      ((ENNReal.continuous_ofReal.tendsto _).comp ((hdt g).comp ht)).liminf_eq
    have h5 : liminf (fun n ↦ ∫⁻ g, ENNReal.ofReal (f (g • χ.toFun (t n, 0)) / t n) ∂haarProb G)
        atTop = 0 := by
      have h6 : ∀ n, ∫⁻ g, ENNReal.ofReal (f (g • χ.toFun (t n, 0)) / t n) ∂haarProb G =
          ENNReal.ofReal ((∫ g, f (g • χ.toFun (t n, 0)) ∂haarProb G) / t n) := fun n ↦ by
        rw [← integral_div, ofReal_integral_eq_lintegral_ofReal ((hint _).div_const _)
          (ae_of_all _ fun g ↦ div_nonneg (hf0 _) (ht0 n).le)]
      simp only [h6]
      have h7 := (ENNReal.continuous_ofReal.tendsto _).comp
        ((χ.tendsto_div_zero hF hx hcon).comp ht)
      rw [ENNReal.ofReal_zero] at h7
      exact h7.liminf_eq
    have h8 : Measurable fun g : G ↦ ENNReal.ofReal (d g) := by
      simp only [← h4]
      exact .liminf fun n ↦ (((hc _).div_const _).measurable).ennreal_ofReal
    rw [h5, nonpos_iff_eq_zero] at h3
    simp only [h4] at h3
    obtain ⟨g, hg⟩ := ((lintegral_eq_zero_iff h8).1 h3).exists
    exact absurd (ENNReal.ofReal_eq_zero.1 hg) (not_le.2 (hd g))

end Invariant

end TopComb

module

public import TopComb.TransformationGroups.SmoothSpecial.CollarIsotopiesLocal
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Isotopies of collars are smooth families with smooth inverses

An isotopy of collars of the boundary `B` of `X` is a smooth map `F : J × (ℝ₊ × B) → X` such that
every `F_t` is a diffeomorphism onto an open subset of `X` and `F_t(0, b)` is a boundary point that
does not depend on `t` (G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic
Press, 1972, Section VI.6, p. 328). The inverse function theorem, used on both sides of the boundary
for a smooth extension of `F`, shows that `(t, s, b) ↦ (t, F_t(s, b))` is a diffeomorphism onto an
open subset.

* `TopComb.Whitney.exists_rightInverse_half`: the inverse function theorem on the half-space;
* `TopComb.IsCollarIsotopy`: isotopies of collars, over a set of times;
* `TopComb.IsCollarIsotopy.exists_isCollarMotion`: smoothness of the family of inverses.
-/

@[expose] public section

noncomputable section

open Set Function Manifold Topology Module Filter

open scoped ContDiff Manifold

namespace TopComb

namespace Whitney

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Derivatives within the half-space are unique. -/
theorem uniqueDiffOn_halfSpace : UniqueDiffOn ℝ (halfSpace E) := by
  have h : halfSpace E = Ici (0 : ℝ) ×ˢ univ := by
    ext p
    simp [halfSpace]
  rw [h]
  exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

/-- **The inverse function theorem on the half-space.** Let `f` be smooth on a relatively open
subset of `ℝ₊ × E`, with values in `ℝ₊ × E`, and let it map boundary points to boundary points. If
the derivative of `f` at `q₀` is injective, then `f` has a smooth right inverse near `f(q₀)`. -/
theorem exists_rightInverse_half {f : ℝ × E → ℝ × E} {U : Set (ℝ × E)} (hU : IsOpen U)
    (hf : SmoothOnHalf f U) (hfn : ∀ p ∈ U, 0 ≤ p.1 → 0 ≤ (f p).1)
    (hf0 : ∀ y, (0, y) ∈ U → (f (0, y)).1 = 0) {q₀ : ℝ × E} (hq₀ : q₀ ∈ U) (hq₀n : 0 ≤ q₀.1)
    (hD : ∀ L : ℝ × E →L[ℝ] ℝ × E, HasFDerivWithinAt f L (halfSpace E) q₀ → Injective L) :
    ∃ Ω ∈ 𝓝 (f q₀), ∃ g : ℝ × E → ℝ × E, ContDiffOn ℝ ∞ g Ω ∧ g (f q₀) = q₀ ∧
      ∀ p ∈ Ω, 0 ≤ p.1 → 0 ≤ (g p).1 ∧ g p ∈ U ∧ f (g p) = p := by
  obtain ⟨W, hW, G₀, hG₀, hfG₀⟩ := hf _ hq₀ hq₀n
  obtain ⟨G, hG, hGG₀⟩ := exists_contDiff_eventuallyEq hW hG₀
  have hfG : ∀ᶠ p in 𝓝 q₀, p ∈ U ∧ (0 ≤ p.1 → f p = G p) := by
    filter_upwards [hW, hGG₀, hU.mem_nhds hq₀] with p hp hpG hpU
    exact ⟨hpU, fun hp0 ↦ (hfG₀ p hp hp0).trans hpG.symm⟩
  have hfq₀ : f q₀ = G q₀ := hfG.self_of_nhds.2 hq₀n
  have hGd : HasFDerivAt G (fderiv ℝ G q₀) q₀ := (hG.differentiable (by simp) q₀).hasFDerivAt
  have hinj : Injective (fderiv ℝ G q₀) := by
    refine hD _ (hGd.hasFDerivWithinAt.congr_of_eventuallyEq ?_ hfq₀)
    filter_upwards [hfG.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p hp hp0
    exact hp.2 hp0
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) ∞ G q₀ := by
    refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv (hG.contMDiff.contMDiffOn (s := univ))
      isOpen_univ (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp) ?_ rfl
    rw [mfderiv_eq_fderiv]
    exact hinj
  let g := hloc.localInverse
  have hgq₀ : g (G q₀) = q₀ := hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hgc : Tendsto g (𝓝 (G q₀)) (𝓝 q₀) := by
    have h1 : ContinuousAt g (G q₀) := hloc.continuousAt_localInverse
    rwa [ContinuousAt, hgq₀] at h1
  -- The local inverse maps points of the half-space into the half-space.
  have hsign : ∀ᶠ p in 𝓝 (G q₀), 0 ≤ p.1 → G (g p) = p → 0 ≤ (g p).1 := by
    rcases hq₀n.lt_or_eq with hpos | hzero
    · have h1 : ∀ᶠ q : ℝ × E in 𝓝 q₀, 0 < q.1 :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds hpos
      filter_upwards [hgc.eventually h1] with p hp _ _
      exact hp.le
    · -- At a boundary point, the first coordinate is `s c(s, y)` with `c > 0`.
      have hG1 : ContDiff ℝ ∞ fun p ↦ (G p).1 := contDiff_fst.comp hG
      let c := hadamardQuot fun p ↦ (G p).1
      have hc : ContDiff ℝ ∞ c := contDiff_hadamardQuot hG1
      obtain ⟨s₀, y₀⟩ := q₀
      obtain rfl : 0 = s₀ := hzero
      have h1 : Tendsto (fun p : ℝ × E ↦ ((0 : ℝ), p.2)) (𝓝 (0, y₀)) (𝓝 (0, y₀)) :=
        (continuous_const.prodMk continuous_snd).tendsto' _ _ rfl
      have h2 : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), (G p).1 = p.1 * c p := by
        filter_upwards [h1.eventually hfG] with p hp
        rw [hadamardQuot_spec hG1 p, ← hp.2 le_rfl, hf0 _ hp.1, zero_add, smul_eq_mul]
      have h3 : 0 ≤ c (0, y₀) := by
        have h4 : Tendsto (fun t : ℝ ↦ (t, y₀)) (𝓝[>] 0) (𝓝 (0, y₀)) :=
          ((continuous_id.prodMk continuous_const).tendsto' 0 _ rfl).mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto ((hc.continuous.tendsto _).comp h4) ?_
        filter_upwards [h4.eventually h2, h4.eventually hfG, self_mem_nhdsWithin] with t ht ht' ht0
        have h5 := hfn _ ht'.1 (le_of_lt ht0)
        rw [ht'.2 (le_of_lt ht0), ht] at h5
        exact nonneg_of_mul_nonneg_right h5 ht0
      have h4 : c (0, y₀) ≠ 0 := fun h0 ↦ by
        have h5 : HasFDerivAt (fun p : ℝ × E ↦ p.1 * c p) (0 : ℝ × E →L[ℝ] ℝ) (0, y₀) := by
          have h6 := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), y₀))).mul
            (hc.differentiable (by simp) (0, y₀)).hasFDerivAt
          simp only [h0, zero_smul, add_zero] at h6
          exact h6
        have h6 := hGd.fst.unique (h5.congr_of_eventuallyEq h2)
        obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective
          (f := (fderiv ℝ G (0, y₀) : ℝ × E →ₗ[ℝ] ℝ × E))).1 hinj (1, 0)
        have h7 := DFunLike.congr_fun h6 v
        have h8 : (fderiv ℝ G (0, y₀) v).1 = 1 := congrArg Prod.fst hv
        exact one_ne_zero (h8.symm.trans h7)
      have h5 : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), 0 < c p :=
        (isOpen_lt continuous_const hc.continuous).mem_nhds (lt_of_le_of_ne h3 h4.symm)
      filter_upwards [hgc.eventually (h2.and h5)] with p hp hp0 hGp
      rw [← hGp, hp.1] at hp0
      exact nonneg_of_mul_nonneg_left hp0 hp.2
  rw [hfq₀]
  refine ⟨_, inter_mem (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)
    ((hgc.eventually hfG).and hsign), g, ?_, hgq₀, fun p hp hp0 ↦ ?_⟩
  · exact (contMDiffOn_iff_contDiffOn.1 hloc.contMDiffOn_localInverse).mono fun p hp ↦ hp.1
  · have h1 : G (g p) = p := hloc.localInverse_right_inv hp.1
    have h2 := hp.2.2 hp0 h1
    exact ⟨h2, hp.2.1.1, (hp.2.1.2 h2).trans h1⟩

end Whitney

open Whitney

variable {m : ℕ} {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin m)) HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]

variable (IB) in
/-- **Isotopies of collars** (Bredon, *Introduction to Compact Transformation Groups*, Section VI.6,
p. 328), for the times in `J`: the map `(t, s, b) ↦ F_t(s, b)` is smooth for `t ∈ J` and `s ≥ 0`,
every `F_t` is a diffeomorphism of `ℝ₊ × B` onto an open subset of `X`, and `F_t(0, b)` is a
boundary point that does not depend on `t`. -/
structure IsCollarIsotopy (J : Set ℝ) (F : ℝ × (ℝ × B) → X) : Prop where
  smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IB)) (𝓡∂ (m + 1)) ∞ F
    {p | p.1 ∈ J ∧ 0 ≤ p.2.1}
  exists_inv : ∀ t ∈ J, IsOpen ((fun q ↦ F (t, q)) '' {q | 0 ≤ q.1}) ∧ ∃ k : X → ℝ × B,
    ContMDiffOn (𝓡∂ (m + 1)) (𝓘(ℝ, ℝ).prod IB) ∞ k ((fun q ↦ F (t, q)) '' {q | 0 ≤ q.1}) ∧
      ∀ q : ℝ × B, 0 ≤ q.1 → k (F (t, q)) = q
  const : ∀ t ∈ J, ∀ t' ∈ J, ∀ b, F (t, (0, b)) = F (t', (0, b))
  boundary : ∀ t ∈ J, ∀ b, (𝓡∂ (m + 1)).IsBoundaryPoint (F (t, (0, b)))

/-- A parametrization of an open subset by an open subset of `ℝ₊ × ℝᵐ` maps points with positive
first coordinate to interior points. -/
theorem SmoothParam.fst_eq_zero {O : Set (ℝ × EuclideanSpace ℝ (Fin m))} (hO : IsOpen O)
    (χ : SmoothParam (𝓡∂ (m + 1)) X (halfSpace (EuclideanSpace ℝ (Fin m)) ∩ O)) {x : X}
    (hx : x ∈ χ.toFun '' (halfSpace _ ∩ O)) (hb : (𝓡∂ (m + 1)).IsBoundaryPoint x) :
    (χ.invFun x).1 = 0 := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [χ.left_inv p hp]
  by_contra h0
  have hS : IsOpen (O ∩ {p | 0 < p.1}) := hO.inter (isOpen_lt continuous_const continuous_fst)
  have hsub : O ∩ {p : ℝ × EuclideanSpace ℝ (Fin m) | 0 < p.1} ⊆ halfSpace _ ∩ O :=
    fun q hq ↦ ⟨mem_halfSpace.2 (le_of_lt hq.2), hq.1⟩
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) (𝓡∂ (m + 1))
      (ℝ × EuclideanSpace ℝ (Fin m)) X ∞ := ⟨⟨χ.toFun, χ.invFun, O ∩ {p | 0 < p.1},
    χ.toFun '' (O ∩ {p | 0 < p.1}), fun q hq ↦ mem_image_of_mem _ hq, by
      rintro _ ⟨q, hq, rfl⟩
      rwa [χ.left_inv q (hsub hq)], fun q hq ↦ χ.left_inv q (hsub hq), by
      rintro _ ⟨q, hq, rfl⟩
      rw [χ.left_inv q (hsub hq)]⟩, hS, by
      have h1 := χ.isOpen_image_inter hS
      rwa [inter_eq_right.2 hsub] at h1,
    χ.contMDiffOn_toFun.mono hsub, χ.contMDiffOn_invFun.mono (image_mono hsub)⟩
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) (𝓡∂ (m + 1)) ∞ χ.toFun p :=
    Φ.isLocalDiffeomorphAt (hx := ⟨hp.2, lt_of_le_of_ne hp.1 (Ne.symm h0)⟩)
  have h2 := (h1.isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 h2 hb

namespace IsCollarIsotopy

variable {F : ℝ × (ℝ × B) → X} [IB.Boundaryless] [IsManifold IB ∞ B]
  [IsManifold (𝓡∂ (m + 1)) ∞ X]

/-- Local smooth inverses of an isotopy of collars. -/
theorem exists_local_inverse (h : IsCollarIsotopy IB univ F) (t₀ : ℝ) {c₀ : ℝ × B}
    (hc₀ : 0 ≤ c₀.1) :
    ∃ Ω ∈ 𝓝 (t₀, F (t₀, c₀)), ∃ g : ℝ × X → ℝ × B,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) (𝓘(ℝ, ℝ).prod IB) ∞ g Ω ∧
        ∀ p ∈ Ω, 0 ≤ (g p).1 ∧ F (p.1, g p) = p.2 := by
  let E := EuclideanSpace ℝ (Fin m)
  set x₀ := F (t₀, c₀)
  have hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IB)) (𝓡∂ (m + 1)) ∞ F {p | 0 ≤ p.2.1} :=
    h.smooth.mono fun p hp ↦ ⟨mem_univ _, hp⟩
  obtain ⟨O, hO, χ, -, hzO, hzx⟩ := exists_smoothParam_chart (m := m) x₀ isOpen_univ (mem_univ _)
  set z₀ := splitFirst m ((𝓡∂ (m + 1)) (chartAt (EuclideanHalfSpace (m + 1)) x₀ x₀))
  have hz₀ : z₀ ∈ halfSpace E ∩ O := ⟨splitFirst_nonneg _, hzO⟩
  have hx₀ : x₀ ∈ χ.toFun '' (halfSpace E ∩ O) := ⟨z₀, hz₀, hzx⟩
  have hχx₀ : χ.invFun x₀ = z₀ := by rw [← hzx, χ.left_inv _ hz₀]
  set β := extChartAt IB c₀.2
  obtain ⟨hU, hf⟩ := isOpen_and_smoothOnHalf_motionCoord hsm χ c₀.2
  set f := motionCoord F χ.invFun β.symm
  set U : Set (ℝ × (E × ℝ)) := {p | p.2.1 ∈ β.target} ∩
    (fun p ↦ F (p.2.2, (max p.1 0, β.symm p.2.1))) ⁻¹' (χ.toFun '' (halfSpace E ∩ O))
  let q₀ : ℝ × (E × ℝ) := (c₀.1, (β c₀.2, t₀))
  have hβ : β.symm (β c₀.2) = c₀.2 := β.left_inv (mem_extChartAt_source _)
  have hFq₀ : F (t₀, (max c₀.1 0, β.symm (β c₀.2))) = x₀ := by rw [hβ, max_eq_left hc₀]
  have hq₀ : q₀ ∈ U := ⟨mem_extChartAt_target _, by rw [mem_preimage, hFq₀]; exact hx₀⟩
  have hfq₀ : f q₀ = (z₀.1, (z₀.2, t₀)) := by
    simp only [f, motionCoord, q₀, hFq₀, hχx₀]
  have hf0 : ∀ y, (0, y) ∈ U → (f (0, y)).1 = 0 := fun y hy ↦ by
    refine χ.fst_eq_zero hO hy.2 ?_
    simp only [max_self]
    exact h.boundary _ (mem_univ _) _
  -- The derivative of `f` is injective, by the smooth inverse of `F_{t₀}`.
  have hD : ∀ L : ℝ × (E × ℝ) →L[ℝ] ℝ × (E × ℝ),
      HasFDerivWithinAt f L (halfSpace (E × ℝ)) q₀ → Injective L := fun L hL ↦ by
    obtain ⟨hkO, k, hk, hkF⟩ := h.exists_inv t₀ (mem_univ _)
    let v₀ : ℝ × E := (c₀.1, β c₀.2)
    let j : ℝ × E →L[ℝ] ℝ × (E × ℝ) := (ContinuousLinearMap.fst ℝ ℝ E).prod
      ((ContinuousLinearMap.snd ℝ ℝ E).prod 0)
    let pr : ℝ × (E × ℝ) →L[ℝ] ℝ × E := (ContinuousLinearMap.fst ℝ ℝ (E × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (E × ℝ)))
    let A : ℝ × E → ℝ × (E × ℝ) := fun v ↦ (v.1, (v.2, t₀))
    let K : ℝ × E → ℝ × E := fun a ↦ ((k (χ.toFun a)).1, β (k (χ.toFun a)).2)
    have hA : HasFDerivAt A j v₀ :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const t₀ v₀))
    have hkx₀ : k x₀ = c₀ := hkF c₀ hc₀
    have hK : DifferentiableWithinAt ℝ K (halfSpace E) z₀ := by
      have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × E) (𝓡∂ (m + 1)) ∞ χ.toFun (halfSpace E) z₀ :=
        (χ.contMDiffOn_toFun z₀ hz₀).mono_of_mem_nhdsWithin
          (inter_mem_nhdsWithin _ (hO.mem_nhds hzO))
      have h2 : ContMDiffAt (𝓡∂ (m + 1)) (𝓘(ℝ, ℝ).prod IB) ∞ k (χ.toFun z₀) :=
        hzx.symm ▸ hk.contMDiffAt (hkO.mem_nhds ⟨c₀, hc₀, rfl⟩)
      have h3 := h2.comp_contMDiffWithinAt z₀ h1
      have h4 : ContMDiffAt IB 𝓘(ℝ, E) ∞ β (k (χ.toFun z₀)).2 := by
        rw [hzx, hkx₀]
        exact contMDiffAt_extChartAt
      have h5 := (contMDiffAt_fst.comp_contMDiffWithinAt z₀ h3).prodMk_space
        (h4.comp_contMDiffWithinAt z₀ (contMDiffAt_snd.comp_contMDiffWithinAt z₀ h3))
      exact h5.contDiffWithinAt.differentiableWithinAt (by simp)
    have hAhalf : MapsTo A (halfSpace E) (halfSpace (E × ℝ)) := fun v hv ↦ hv
    have hKfA : K ∘ pr ∘ f ∘ A =ᶠ[𝓝[halfSpace E] v₀] id := by
      have h0 : A ⁻¹' U ∈ 𝓝 v₀ := hA.continuousAt.preimage_mem_nhds (hU.mem_nhds hq₀)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h0, self_mem_nhdsWithin] with v hv hv0
      have h1 := χ.right_inv hv.2
      simp only [A, max_eq_left (mem_halfSpace.1 hv0)] at h1
      change ((k (χ.toFun (χ.invFun (F (t₀, (max v.1 0, β.symm v.2)))))).1,
        β (k (χ.toFun (χ.invFun (F (t₀, (max v.1 0, β.symm v.2)))))).2) = v
      rw [max_eq_left (mem_halfSpace.1 hv0), h1, hkF _ (mem_halfSpace.1 hv0)]
      exact Prod.ext rfl (β.right_inv hv.1)
    have hfA := (hL.comp v₀ hA.hasFDerivWithinAt hAhalf)
    have hK' : HasFDerivWithinAt K (fderivWithin ℝ K (halfSpace E) z₀) (halfSpace E)
        ((pr ∘ f ∘ A) v₀) := by
      have h1 : (pr ∘ f ∘ A) v₀ = z₀ := congrArg pr hfq₀
      rw [h1]
      exact hK.hasFDerivWithinAt
    have hmaps : ∀ᶠ v in 𝓝[halfSpace E] v₀, (pr ∘ f ∘ A) v ∈ halfSpace E := by
      have h0 : A ⁻¹' U ∈ 𝓝 v₀ := hA.continuousAt.preimage_mem_nhds (hU.mem_nhds hq₀)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h0] with v hv
      exact (χ.invFun_mem hv.2).1
    have hv₀ : v₀ ∈ halfSpace E := hc₀
    have hprfA := pr.hasFDerivAt.comp_hasFDerivWithinAt v₀ hfA
    have hid := (uniqueDiffOn_halfSpace v₀ hv₀).eq (hK'.comp_of_tendsto v₀ hprfA
      (tendsto_nhdsWithin_iff.2 ⟨hprfA.continuousWithinAt, hmaps⟩))
      ((hasFDerivWithinAt_id v₀ _).congr_of_eventuallyEq hKfA (hKfA.self_of_nhdsWithin hv₀))
    -- The last coordinate of `f` is the time.
    let ti : ℝ × (E × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (E × ℝ))
    have hti := (uniqueDiffOn_halfSpace q₀ hc₀).eq (ti.hasFDerivAt.comp_hasFDerivWithinAt q₀ hL)
      (ti.hasFDerivAt.hasFDerivWithinAt (s := halfSpace (E × ℝ)))
    refine (injective_iff_map_eq_zero L).2 fun w hw ↦ ?_
    have h1 : w.2.2 = 0 := by
      have h2 := DFunLike.congr_fun hti w
      change (L w).2.2 = w.2.2 at h2
      rw [← h2, hw]
      rfl
    have h2 : w = j (w.1, w.2.1) := Prod.ext rfl (Prod.ext rfl h1)
    have h3 := DFunLike.congr_fun hid (w.1, w.2.1)
    change (fderivWithin ℝ K (halfSpace E) z₀) (pr (L (j (w.1, w.2.1)))) = (w.1, w.2.1) at h3
    rw [← h2, hw, map_zero, map_zero] at h3
    rw [h2, ← h3, map_zero]
  obtain ⟨Ω, hΩ, g, hg, hgq₀, hgΩ⟩ := exists_rightInverse_half hU hf
    (fun p hp _ ↦ (χ.invFun_mem hp.2).1) hf0 hq₀ hc₀ hD
  -- Back to `X` and `B`.
  let C : ℝ × X → ℝ × (E × ℝ) := fun p ↦ ((χ.invFun p.2).1, ((χ.invFun p.2).2, p.1))
  have hC : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) 𝓘(ℝ, ℝ × (E × ℝ)) ∞ C
      {p | p.2 ∈ χ.toFun '' (halfSpace E ∩ O)} := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) 𝓘(ℝ, ℝ × E) ∞
        (fun p : ℝ × X ↦ χ.invFun p.2) {p | p.2 ∈ χ.toFun '' (halfSpace E ∩ O)} :=
      χ.contMDiffOn_invFun.comp contMDiffOn_snd fun p hp ↦ hp
    exact (contDiff_fst.contMDiff.comp_contMDiffOn h1).prodMk_space
      ((contDiff_snd.contMDiff.comp_contMDiffOn h1).prodMk_space contMDiffOn_fst)
  have hΩ' := hC.continuousOn.isOpen_inter_preimage (χ.isOpen_image.preimage continuous_snd)
    (isOpen_interior (s := Ω))
  have hCq₀ : C (t₀, x₀) = f q₀ := by
    rw [hfq₀]
    simp only [C, hχx₀]
  refine ⟨_, hΩ'.mem_nhds ⟨hx₀, ?_⟩, fun p ↦ ((g (C p)).1, β.symm (g (C p)).2.1), ?_,
    fun p hp ↦ ?_⟩
  · rw [mem_preimage, hCq₀]
    exact mem_interior_iff_mem_nhds.2 hΩ
  · have h1 := (hg.mono interior_subset).contMDiffOn.comp
      (hC.mono (inter_subset_left (t := C ⁻¹' interior Ω))) fun p hp ↦ hp.2
    refine (contDiff_fst.contMDiff.comp_contMDiffOn h1).prodMk
      ((contMDiffOn_extChartAt_symm (I := IB) (n := ∞) c₀.2).comp
        ((contDiff_fst.comp contDiff_snd).contMDiff.comp_contMDiffOn h1) fun p hp ↦ ?_)
    exact (hgΩ _ (interior_subset hp.2) (χ.invFun_mem hp.1).1).2.1.1
  · obtain ⟨h1, h2, h3⟩ := hgΩ _ (interior_subset hp.2) (χ.invFun_mem hp.1).1
    have h4 : (g (C p)).2.2 = p.1 := congrArg (fun q ↦ q.2.2) h3
    have h5 : χ.invFun (F ((g (C p)).2.2, (max (g (C p)).1 0, β.symm (g (C p)).2.1))) =
        χ.invFun p.2 :=
      Prod.ext (congrArg (fun q ↦ q.1) h3 :) (congrArg (fun q ↦ q.2.1) h3 :)
    have h6 := congrArg χ.toFun h5
    have h7 := χ.right_inv h2.2
    beta_reduce at h7
    rw [h7, χ.right_inv hp.1, h4, max_eq_left h1] at h6
    exact ⟨h1, h6⟩

omit [IB.Boundaryless] [IsManifold IB ∞ B] [IsManifold (𝓡∂ (m + 1)) ∞ X] in
/-- A smooth change of the time in an isotopy of collars. -/
theorem comp_time {J : Set ℝ} (h : IsCollarIsotopy IB J F) {ν : ℝ → ℝ} (hν : ContDiff ℝ ∞ ν)
    (hJ : ∀ t, ν t ∈ J) : IsCollarIsotopy IB univ fun p ↦ F (ν p.1, p.2) where
  smooth := h.smooth.comp ((hν.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
    fun p hp ↦ ⟨hJ p.1, hp.2⟩
  exists_inv t _ := h.exists_inv (ν t) (hJ t)
  const t _ t' _ := h.const (ν t) (hJ t) (ν t') (hJ t')
  boundary t _ := h.boundary (ν t) (hJ t)

/-- **The inverses of an isotopy of collars form a smooth family.** -/
theorem exists_isCollarMotion (h : IsCollarIsotopy IB univ F) :
    ∃ F' : ℝ × X → ℝ × B, IsCollarMotion IB F F' := by
  choose k hk using fun t ↦ (h.exists_inv t (mem_univ t)).2
  refine ⟨fun p ↦ k p.1 p.2, h.smooth.mono fun p hp ↦ ⟨mem_univ _, hp⟩, ?_, ?_,
    fun p hp ↦ (hk p.1).2 p.2 hp, fun t b ↦ h.const _ (mem_univ _) _ (mem_univ _) b⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨⟨t, c⟩, hc, rfl⟩
    obtain ⟨Ω, hΩ, g, -, hgΩ⟩ := h.exists_local_inverse t hc
    filter_upwards [hΩ] with p hp
    exact ⟨(p.1, g p), (hgΩ p hp).1, Prod.ext rfl (hgΩ p hp).2⟩
  · rintro _ ⟨⟨t, c⟩, hc, rfl⟩
    obtain ⟨Ω, hΩ, g, hg, hgΩ⟩ := h.exists_local_inverse t hc
    refine ((hg.contMDiffAt hΩ).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hΩ] with p hp
    have h1 := (hk p.1).2 (g p) (hgΩ p hp).1
    rwa [(hgΩ p hp).2] at h1

end IsCollarIsotopy

end TopComb

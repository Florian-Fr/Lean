module

public import TopComb.CircleBoundaryIndex.EquivariantCollar
public import TopComb.TransformationGroups.SmoothKnots.HalfSpaceParam
public import TopComb.TransformationGroups.SmoothKnots.EmbeddedCharts

/-!
# Coordinates of a regular domain in a manifold with boundary

Let `h` be a smooth function on a smooth manifold `X` with boundary. The set `{h ≥ 0}` is a manifold
with boundary near its point `x` if `x` is an interior point of `X` with `h(x) > 0`, or if the
differential of `h` at `x` is not zero, `h(x) = 0`, and `x` is an interior point or `{h ≥ 0}` lies
in `X` for a smooth extension of `h` across the boundary. The coordinates near a point with
`h(x) = 0` are `(h, y)`.

* `TopComb.exists_scalarNormalForm`: a function with non-zero differential is a coordinate;
* `TopComb.DomainParam`: parametrizations of open subsets of `{h ≥ 0}` by open subsets of the
  half-space;
* `TopComb.DomainParam.exists_of_extension`: parametrizations near points with `h(x) = 0`;
* `TopComb.DomainParam.exists_of_pos`: parametrizations near interior points with `h(x) > 0`.
-/

@[expose] public section

noncomputable section

open Set Function Manifold Topology Module

open scoped ContDiff Manifold

namespace TopComb

open Whitney

variable {m : ℕ}

/-- **A function with non-zero differential is the first coordinate of a chart.** -/
theorem exists_scalarNormalForm {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : E → ℝ} {a : E} {U : Set E} (hU : IsOpen U) (haU : a ∈ U) (hF : ContDiffOn ℝ ∞ F U)
    (hs : fderiv ℝ F a ≠ 0) (hdim : finrank ℝ E = finrank ℝ V + 1) :
    ∃ T : OpenPartialHomeomorph E (ℝ × V), a ∈ T.source ∧ T.source ⊆ U ∧ (∀ x, (T x).1 = F x) ∧
      ContDiffOn ℝ ∞ T T.source ∧ ContDiffOn ℝ ∞ T.symm T.target := by
  let D := fderiv ℝ F a
  have hsurj : Surjective (D : E →ₗ[ℝ] ℝ) := LinearMap.surjective fun h => hs (by
    ext v
    exact LinearMap.congr_fun h v)
  have hker : finrank ℝ (LinearMap.ker (D : E →ₗ[ℝ] ℝ)) = finrank ℝ V := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (D : E →ₗ[ℝ] ℝ)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_self] at h1
    omega
  obtain ⟨Q, hQ⟩ := (LinearMap.ker (D : E →ₗ[ℝ] ℝ)).exists_isCompl
  let π : E →ₗ[ℝ] V := (LinearEquiv.ofFinrankEq _ _ hker : _ →ₗ[ℝ] V) ∘ₗ
    Submodule.projectionOnto _ Q hQ
  have hπ : ∀ v, D v = 0 → π v = 0 → v = 0 := by
    intro v hv h0
    have h1 : Submodule.projectionOnto _ Q hQ v = 0 := by simpa [π] using h0
    exact congrArg Subtype.val ((Submodule.projectionOnto_apply_left hQ
      (⟨v, hv⟩ : LinearMap.ker (D : E →ₗ[ℝ] ℝ))).symm.trans h1)
  let e : E →L[ℝ] V := LinearMap.toContinuousLinearMap π
  let A : E →ₗ[ℝ] ℝ × V := (D : E →ₗ[ℝ] ℝ).prod π
  have hA : Injective A := by
    rw [injective_iff_map_eq_zero]
    exact fun v hv => hπ v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  have hdimA : finrank ℝ E = finrank ℝ (ℝ × V) := by
    rw [finrank_prod, finrank_self, hdim, add_comm]
  let L : E ≃L[ℝ] ℝ × V := (LinearEquiv.ofInjectiveOfFinrankEq A hA hdimA).toContinuousLinearEquiv
  have hΦ : ContDiffOn ℝ ∞ (fun x ↦ (F x, e x)) U := hF.prodMk e.contDiff.contDiffOn
  have hΦ' : HasFDerivAt (fun x ↦ (F x, e x)) (L : E →L[ℝ] ℝ × V) a := by
    have h1 : HasFDerivAt (fun x ↦ (F x, e x)) (D.prod e) a := by
      refine HasFDerivAt.prodMk (𝕜 := ℝ) (DifferentiableAt.hasFDerivAt ?_) e.hasFDerivAt
      exact (hF.contDiffAt (hU.mem_nhds haU)).differentiableAt (by simp)
    have h2 : (L : E →L[ℝ] ℝ × V) = D.prod e := ContinuousLinearMap.ext fun v ↦ rfl
    rw [h2]
    exact h1
  obtain ⟨T, haT, hTU, hT, hTs⟩ :=
    exists_openPartialHomeomorph_of_isInvertible hU haU hΦ ⟨L, hΦ'.fderiv.symm⟩
  exact ⟨T, haT, hTU, fun x => by rw [hT], (hΦ.mono hTU).congr fun x _ => hT x, hTs⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]

/-- **Parametrizations of a regular domain.** A diffeomorphism of the part `t ≥ 0` of an open subset
of `ℝ × ℝᵐ` onto an open subset of `{h ≥ 0}`. Either `h` is the coordinate `t`, or both `t` and `h`
are positive. -/
structure DomainParam (h : X → ℝ) where
  /-- The open subset of `ℝ × ℝᵐ`. -/
  dom : Set (ℝ × EuclideanSpace ℝ (Fin m))
  /-- The parametrization. -/
  toFun : ℝ × EuclideanSpace ℝ (Fin m) → X
  /-- The coordinates, on the open subset `nhd` of `X`. -/
  invFun : X → ℝ × EuclideanSpace ℝ (Fin m)
  /-- The open subset of `X`. -/
  nhd : Set X
  isOpen_dom : IsOpen dom
  isOpen_nhd : IsOpen nhd
  smooth_toFun : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) (𝓡∂ (m + 1)) ∞ toFun
    (halfSpace _ ∩ dom)
  smooth_invFun : ContMDiffOn (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ invFun nhd
  map_mem : ∀ p ∈ halfSpace _ ∩ dom, toFun p ∈ nhd ∧ 0 ≤ h (toFun p) ∧ invFun (toFun p) = p
  inv_mem : ∀ x ∈ nhd, 0 ≤ h x → invFun x ∈ halfSpace _ ∩ dom ∧ toFun (invFun x) = x
  coordinate : (∀ p ∈ halfSpace _ ∩ dom, h (toFun p) = p.1) ∨
    ∀ p ∈ halfSpace _ ∩ dom, 0 < p.1 ∧ 0 < h (toFun p)

namespace DomainParam

/-- **Parametrizations near points of the level.** Let `χ` be a parametrization of an open subset of
`X` by `S`, and let `f` be a smooth extension of `h ∘ χ` near `q ∈ S` with `f'(q) ≠ 0`, such that
the points with `f ≥ 0` belong to `S`. -/
theorem exists_of_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : finrank ℝ E = m + 1) {S : Set E} {h : X → ℝ}
    (χ : SmoothParam (𝓡∂ (m + 1)) X S) {q : E} (hq : q ∈ S) {U : Set E} (hU : IsOpen U)
    (hqU : q ∈ U) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hfh : ∀ p ∈ U, p ∈ S → h (χ.toFun p) = f p) (hfS : ∀ p ∈ U, 0 ≤ f p → p ∈ S)
    (hd : fderiv ℝ f q ≠ 0) : ∃ θ : DomainParam (m := m) h, χ.toFun q ∈ θ.nhd := by
  obtain ⟨T, hqT, hTU, hT, hT1, hT2⟩ := exists_scalarNormalForm
    (V := EuclideanSpace ℝ (Fin m)) hU hqU hf hd (by rw [hdim, finrank_euclideanSpace_fin])
  have key : ∀ p ∈ halfSpace (EuclideanSpace ℝ (Fin m)) ∩ T.target,
      T.symm p ∈ T.source ∧ T.symm p ∈ S ∧ h (χ.toFun (T.symm p)) = p.1 := by
    rintro p ⟨hp0, hp⟩
    have h1 := T.map_target hp
    have h2 : f (T.symm p) = p.1 := by rw [← hT, T.right_inv hp]
    have h3 := hfS _ (hTU h1) (h2.symm ▸ hp0)
    exact ⟨h1, h3, (hfh _ (hTU h1) h3).trans h2⟩
  refine ⟨{
    dom := T.target
    toFun := χ.toFun ∘ T.symm
    invFun := T ∘ χ.invFun
    nhd := χ.toFun '' (S ∩ T.source)
    isOpen_dom := T.open_target
    isOpen_nhd := χ.isOpen_image_inter T.open_source
    smooth_toFun := χ.contMDiffOn_toFun.comp (hT2.contMDiffOn.mono inter_subset_right)
      fun p hp => (key p hp).2.1
    smooth_invFun := hT1.contMDiffOn.comp
      (χ.contMDiffOn_invFun.mono (image_mono inter_subset_left)) ?_
    map_mem := fun p hp => ?_
    inv_mem := ?_
    coordinate := .inl fun p hp => (key p hp).2.2 }, mem_image_of_mem _ ⟨hq, hqT⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_preimage, χ.left_inv z hz.1]
    exact hz.2
  · obtain ⟨h1, h2, h3⟩ := key p hp
    refine ⟨mem_image_of_mem _ ⟨h2, h1⟩, h3.symm ▸ hp.1, ?_⟩
    simp only [comp_apply]
    rw [χ.left_inv _ h2, T.right_inv hp.2]
  · rintro _ ⟨z, hz, rfl⟩ h0
    simp only [comp_apply]
    rw [χ.left_inv z hz.1, T.left_inv hz.2]
    refine ⟨⟨?_, T.map_source hz.2⟩, rfl⟩
    rw [mem_halfSpace, hT, ← hfh z (hTU hz.2) hz.1]
    exact h0

/-- **Parametrizations near interior points with `h > 0`.** -/
theorem exists_of_pos [IsManifold (𝓡∂ (m + 1)) ∞ X] {h : X → ℝ} (hh : Continuous h) {x : X}
    (hx : (𝓡∂ (m + 1)).IsInteriorPoint x) (h0 : 0 < h x) :
    ∃ θ : DomainParam (m := m) h, x ∈ θ.nhd := by
  obtain ⟨χ, hχ, hχx⟩ := exists_smoothParam_interior hx
    ((isOpen_lt continuous_const hh).mem_nhds h0)
  have hpos : ∀ z, 0 < h (χ.toFun z) := fun z => hχ (mem_image_of_mem _ (mem_univ z))
  let L := splitFirst m
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin m) => L.symm (Real.log p.1, p.2))
      {p | 0 < p.1} := L.symm.contDiff.comp_contDiffOn
    ((contDiff_fst.contDiffOn.log fun p hp => (ne_of_gt hp)).prodMk contDiff_snd.contDiffOn)
  have h2 : ContDiff ℝ ∞ fun z => (Real.exp (L z).1, (L z).2) :=
    (Real.contDiff_exp.comp (contDiff_fst.comp L.contDiff)).prodMk (contDiff_snd.comp L.contDiff)
  refine ⟨{
    dom := {p | 0 < p.1}
    toFun := fun p => χ.toFun (L.symm (Real.log p.1, p.2))
    invFun := fun y => (Real.exp (L (χ.invFun y)).1, (L (χ.invFun y)).2)
    nhd := χ.toFun '' univ
    isOpen_dom := isOpen_lt continuous_const continuous_fst
    isOpen_nhd := χ.isOpen_image
    smooth_toFun := χ.contMDiffOn_toFun.comp (h1.contMDiffOn.mono inter_subset_right)
      fun _ _ => mem_univ _
    smooth_invFun := h2.contMDiff.comp_contMDiffOn χ.contMDiffOn_invFun
    map_mem := fun p hp => ⟨mem_image_of_mem _ (mem_univ _), (hpos _).le, ?_⟩
    inv_mem := ?_
    coordinate := .inr fun p hp => ⟨hp.2, hpos _⟩ }, ⟨0, mem_univ _, hχx⟩⟩
  · rw [χ.left_inv _ (mem_univ _), L.apply_symm_apply, Real.exp_log hp.2]
  · rintro _ ⟨z, -, rfl⟩ -
    refine ⟨⟨(Real.exp_pos _).le, Real.exp_pos _⟩, ?_⟩
    simp only [Real.log_exp]
    rw [L.symm_apply_apply, χ.left_inv z (mem_univ z)]

end DomainParam

end TopComb

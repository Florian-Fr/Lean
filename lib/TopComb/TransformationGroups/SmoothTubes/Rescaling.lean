module

public import TopComb.TransformationGroups.SmoothTubes.Division
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# The rescaling of a map between vector bundles

Let `ξ` and `η` be smooth vector bundles over a manifold `B` and let `h : E(ξ) → E(η)` be a map that
is the identity on the zero sections and smooth near the zero section of `ξ`. The rescaled maps
`h_t(v) = t⁻¹ h(t v)` converge for `t → 0` to a homomorphism of vector bundles `θ`, the derivative
of `h` in the direction of the fibres, and `(t, v) ↦ h_t(v)`, with `h_0 = θ`, is smooth. This is the
isotopy in the proof of the uniqueness of tubular neighbourhoods (G. E. Bredon, *Introduction to
Compact Transformation Groups*, Academic Press, 1972, p. 310).

* `TopComb.fiberScale c`: the multiplication by the number `c` in the fibres;
* `TopComb.verticalDeriv h`: the maps `θ_x : ξ x → η x`;
* `TopComb.rescale h (t, v)`: the vector `h_t(v)`;
* `TopComb.contMDiffAt_rescale_zero`, `TopComb.contMDiffAt_rescale`: the smoothness;
* `TopComb.verticalDerivLinear`: the map `θ_x` as a linear map;
* `TopComb.verticalDeriv_comp`: if `k ∘ h` is the identity near the zero section, then so is the
  composite of the derivatives.
-/

@[expose] public section

noncomputable section

open Bundle Set Filter Function Manifold

open scoped Topology ContDiff Manifold

namespace TopComb

section Algebra

variable {B F : Type*} {ξ : B → Type*} [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]

/-- **Multiplication in the fibres.** The map `v ↦ c v` of the total space of a vector bundle. -/
def fiberScale (c : ℝ) (p : TotalSpace F ξ) : TotalSpace F ξ :=
  ⟨p.proj, c • p.2⟩

@[simp]
theorem fiberScale_proj (c : ℝ) (p : TotalSpace F ξ) : (fiberScale c p).proj = p.proj := rfl

theorem fiberScale_mk (c : ℝ) (x : B) (v : ξ x) :
    fiberScale c (⟨x, v⟩ : TotalSpace F ξ) = ⟨x, c • v⟩ := rfl

@[simp]
theorem fiberScale_one (p : TotalSpace F ξ) : fiberScale 1 p = p := by
  obtain ⟨x, v⟩ := p
  simp [fiberScale]

theorem fiberScale_fiberScale (c d : ℝ) (p : TotalSpace F ξ) :
    fiberScale c (fiberScale d p) = fiberScale (c * d) p := by
  exact congrArg (TotalSpace.mk p.proj) (smul_smul c d p.2)

theorem fiberScale_zero (p : TotalSpace F ξ) : fiberScale 0 p = ⟨p.proj, 0⟩ := by
  obtain ⟨x, v⟩ := p
  simp [fiberScale]

theorem fiberScale_mk_zero (c : ℝ) (x : B) :
    fiberScale c (⟨x, 0⟩ : TotalSpace F ξ) = ⟨x, 0⟩ := by
  rw [fiberScale_mk, smul_zero]

theorem fiberScale_inv_cancel {c : ℝ} (hc : c ≠ 0) (p : TotalSpace F ξ) :
    fiberScale c⁻¹ (fiberScale c p) = p := by
  rw [fiberScale_fiberScale, inv_mul_cancel₀ hc, fiberScale_one]

theorem fiberScale_cancel_inv {c : ℝ} (hc : c ≠ 0) (p : TotalSpace F ξ) :
    fiberScale c (fiberScale c⁻¹ p) = p := by
  rw [fiberScale_fiberScale, mul_inv_cancel₀ hc, fiberScale_one]

end Algebra

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ξ : B → Type*} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
  [FiberBundle F ξ]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {η : B → Type*} [TopologicalSpace (TotalSpace F' η)]
  [∀ x, TopologicalSpace (η x)] [∀ x, AddCommGroup (η x)] [∀ x, Module ℝ (η x)]
  [FiberBundle F' η]

section Scale

variable [VectorBundle ℝ F ξ]

variable (IB) in
/-- The multiplication in the fibres is smooth in the number and the vector. -/
theorem contMDiff_fiberScale :
    ContMDiff (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) ∞
      (fun z : ℝ × TotalSpace F ξ ↦ fiberScale z.1 z.2) :=
  contMDiff_fst.smul_totalSpace contMDiff_snd

variable (IB) in
/-- The multiplication by a number `c ≠ 0` in the fibres as a diffeomorphism. -/
def fiberScaleDiffeomorph {c : ℝ} (hc : c ≠ 0) :
    TotalSpace F ξ ≃ₘ⟮IB.prod 𝓘(ℝ, F), IB.prod 𝓘(ℝ, F)⟯ TotalSpace F ξ where
  toFun := fiberScale c
  invFun := fiberScale c⁻¹
  left_inv := fiberScale_inv_cancel hc
  right_inv := fiberScale_cancel_inv hc
  contMDiff_toFun := (contMDiff_fiberScale IB).comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := (contMDiff_fiberScale IB).comp (contMDiff_const.prodMk contMDiff_id)

theorem fiberScaleDiffeomorph_apply {c : ℝ} (hc : c ≠ 0) (p : TotalSpace F ξ) :
    fiberScaleDiffeomorph IB hc p = fiberScale c p := rfl

/-- In a trivialization the multiplication in the fibres is the multiplication in the model. -/
theorem trivialization_fiberScale (e : Trivialization F (π F ξ)) [MemTrivializationAtlas e]
    (c : ℝ) {p : TotalSpace F ξ} (hp : p.proj ∈ e.baseSet) :
    (e (fiberScale c p)).2 = c • (e p).2 :=
  (e.linear ℝ hp).map_smul c p.2

end Scale

section Limit

omit [NormedSpace ℝ F'] [(x : B) → Module ℝ (η x)] in
/-- A limit in the total space of a vector bundle is determined by its base point. -/
theorem eq_of_tendsto_totalSpace {α : Type*} {l : Filter α} [l.NeBot] {u : α → TotalSpace F' η}
    {x : B} {w w' : η x} (h : Tendsto u l (𝓝 ⟨x, w⟩)) (h' : Tendsto u l (𝓝 ⟨x, w'⟩)) :
    w = w' := by
  let e := trivializationAt F' η x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F' η x
  have key : ∀ {v : η x}, Tendsto u l (𝓝 ⟨x, v⟩) →
      Tendsto (fun a ↦ (e (u a)).2) l (𝓝 (e ⟨x, v⟩).2) := fun {v} hv ↦
    (continuous_snd.tendsto _).comp ((e.continuousAt (e.mem_source.2 hx)).tendsto.comp hv)
  have h1 := tendsto_nhds_unique (key h) (key h')
  rw [← e.symm_apply_apply_mk hx w, h1, e.symm_apply_apply_mk hx]

/-- The vector `w` is the limit of `t⁻¹ h(t v)` for `t → 0`. -/
def IsVerticalDeriv (h : TotalSpace F ξ → TotalSpace F' η) (p : TotalSpace F ξ)
    (w : η p.proj) : Prop :=
  Tendsto (fun t : ℝ ↦ fiberScale t⁻¹ (h (fiberScale t p))) (𝓝[≠] 0)
    (𝓝 (⟨p.proj, w⟩ : TotalSpace F' η))

open Classical in
/-- **Derivative in the direction of the fibres.** The limit of `t⁻¹ h(t v)` for `t → 0`. -/
def verticalDeriv (h : TotalSpace F ξ → TotalSpace F' η) (p : TotalSpace F ξ) : η p.proj :=
  if H : ∃ w, IsVerticalDeriv h p w then H.choose else 0

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F ξ)]
  [(x : B) → TopologicalSpace (ξ x)] [FiberBundle F ξ] in
omit [NormedSpace ℝ F'] in
theorem IsVerticalDeriv.eq {h : TotalSpace F ξ → TotalSpace F' η} {p : TotalSpace F ξ}
    {w : η p.proj} (H : IsVerticalDeriv h p w) : verticalDeriv h p = w := by
  have H' : ∃ w, IsVerticalDeriv h p w := ⟨w, H⟩
  rw [verticalDeriv, dite_eq_left H']
  exact eq_of_tendsto_totalSpace H'.choose_spec H

open Classical in
/-- **Rescaling.** The map `(t, v) ↦ t⁻¹ h(t v)`, with the derivative of `h` in the direction of
the fibres as value for `t = 0`. -/
def rescale (h : TotalSpace F ξ → TotalSpace F' η) (z : ℝ × TotalSpace F ξ) : TotalSpace F' η :=
  if z.1 = 0 then ⟨z.2.proj, verticalDeriv h z.2⟩ else fiberScale z.1⁻¹ (h (fiberScale z.1 z.2))

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F ξ)] [(x : B) → TopologicalSpace (ξ x)] [FiberBundle F ξ]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [(x : B) → TopologicalSpace (η x)]
  [FiberBundle F' η] in
theorem rescale_zero (h : TotalSpace F ξ → TotalSpace F' η) (p : TotalSpace F ξ) :
    rescale h (0, p) = ⟨p.proj, verticalDeriv h p⟩ :=
  ite_eq_left rfl

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F ξ)] [(x : B) → TopologicalSpace (ξ x)] [FiberBundle F ξ]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [(x : B) → TopologicalSpace (η x)]
  [FiberBundle F' η] in
theorem rescale_of_ne (h : TotalSpace F ξ → TotalSpace F' η) {t : ℝ} (ht : t ≠ 0)
    (p : TotalSpace F ξ) : rescale h (t, p) = fiberScale t⁻¹ (h (fiberScale t p)) :=
  ite_eq_right ht

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F ξ)] [(x : B) → TopologicalSpace (ξ x)] [FiberBundle F ξ]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [(x : B) → TopologicalSpace (η x)]
  [FiberBundle F' η] in
theorem rescale_one (h : TotalSpace F ξ → TotalSpace F' η) (p : TotalSpace F ξ) :
    rescale h (1, p) = h p := by
  rw [rescale_of_ne h one_ne_zero, inv_one, fiberScale_one, fiberScale_one]

end Limit

section Smooth

variable [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ IB]
  [VectorBundle ℝ F' η] [ContMDiffVectorBundle ∞ F' η IB]
  {h : TotalSpace F ξ → TotalSpace F' η}

omit [(x : B) → Module ℝ (η x)] [ContMDiffVectorBundle ∞ F ξ IB] [VectorBundle ℝ F' η]
  [ContMDiffVectorBundle ∞ F' η IB] in
omit [(x : B) → AddCommGroup (η x)] in
/-- The map `(t, v) ↦ h(t v)` is smooth where `h` is smooth at `t v`. -/
theorem contMDiffAt_comp_fiberScale {z : ℝ × TotalSpace F ξ}
    (hh : ContMDiffAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F')) ∞ h (fiberScale z.1 z.2)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F')) ∞
      (fun z : ℝ × TotalSpace F ξ ↦ h (fiberScale z.1 z.2)) z :=
  ContMDiffAt.comp z (f := fun z : ℝ × TotalSpace F ξ ↦ fiberScale z.1 z.2) hh
    (contMDiff_fiberScale IB z)

omit [ContMDiffVectorBundle ∞ F ξ IB] [ContMDiffVectorBundle ∞ F' η IB] in
/-- The rescaling is smooth at `(t, v)` for `t ≠ 0` if `h` is smooth at `t v`. -/
theorem contMDiffAt_rescale {t : ℝ} (ht : t ≠ 0) {p : TotalSpace F ξ}
    (hh : ContMDiffAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F')) ∞ h (fiberScale t p)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F')) ∞ (rescale h) (t, p) := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × TotalSpace F ξ ↦ z.1⁻¹) (t, p) :=
    ContMDiffAt.comp (t, p) (f := Prod.fst) (contDiffAt_inv ℝ ht).contMDiffAt contMDiffAt_fst
  refine (h1.smul_totalSpace (contMDiffAt_comp_fiberScale (z := (t, p)) hh)).congr_of_eventuallyEq
    ?_
  have h2 : ∀ᶠ z : ℝ × TotalSpace F ξ in 𝓝 (t, p), z.1 ≠ 0 :=
    (continuous_fst.tendsto (t, p)).eventually (isOpen_ne.mem_nhds ht)
  filter_upwards [h2] with z hz
  exact rescale_of_ne h hz z.2

variable [IB.Boundaryless] [IsManifold IB ∞ B] [CompleteSpace F']
  (hh : ∀ x : B, ContMDiffAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F')) ∞ h ⟨x, 0⟩)
  (h0 : ∀ x : B, h ⟨x, 0⟩ = ⟨x, 0⟩)

include hh h0

/-- In a trivialization the rescaling is the division of a smooth function by the parameter. -/
theorem exists_local_rescale (p₀ : TotalSpace F ξ) (e : Trivialization F' (π F' η))
    [MemTrivializationAtlas e] (he : p₀.proj ∈ e.baseSet) :
    ∃ D : ℝ × TotalSpace F ξ → F',
      ContMDiffAt (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) 𝓘(ℝ, F') ∞ D (0, p₀) ∧
      ∀ᶠ z in 𝓝 ((0 : ℝ), p₀), (h (fiberScale z.1 z.2)).proj ∈ e.baseSet ∧
        (z.1 ≠ 0 → (e (fiberScale z.1⁻¹ (h (fiberScale z.1 z.2)))).2 = D z) := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F')) ∞
      (fun z : ℝ × TotalSpace F ξ ↦ h (fiberScale z.1 z.2)) (0, p₀) :=
    contMDiffAt_comp_fiberScale (z := (0, p₀)) (by rw [fiberScale_zero]; exact hh _)
  have h2 : h (fiberScale 0 p₀) = ⟨p₀.proj, 0⟩ := by rw [fiberScale_zero, h0]
  have h3 : h (fiberScale 0 p₀) ∈ e.source := by rw [h2]; exact e.mem_source.2 he
  let q : ℝ × TotalSpace F ξ → F' := fun z ↦ (e (h (fiberScale z.1 z.2))).2
  have hq : ContMDiffAt (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) 𝓘(ℝ, F') ∞ q (0, p₀) :=
    ((e.contMDiffAt_iff (f := fun z : ℝ × TotalSpace F ξ ↦ h (fiberScale z.1 z.2)) h3).1 h1).2
  have hq0 : ∀ᶠ p in 𝓝 p₀, q (0, p) = 0 := by
    filter_upwards [((FiberBundle.continuous_proj F ξ).tendsto p₀).eventually
      (e.open_baseSet.mem_nhds he)] with p hp
    change (e (h (fiberScale 0 p))).2 = 0
    rw [fiberScale_zero, h0]
    exact (e.linear ℝ hp).map_zero
  refine ⟨divideByParameter q, contMDiffAt_divideByParameter hq hq0, ?_⟩
  filter_upwards [h1.continuousAt.eventually (e.open_source.mem_nhds h3)] with z hz
  refine ⟨e.mem_source.1 hz, fun hz0 ↦ ?_⟩
  rw [divideByParameter_of_ne q hz0]
  exact trivialization_fiberScale e _ (e.mem_source.1 hz)

/-- The limit of `t⁻¹ h(t v)` for `t → 0` exists. -/
theorem isVerticalDeriv_verticalDeriv (p : TotalSpace F ξ) :
    IsVerticalDeriv h p (verticalDeriv h p) := by
  let e := trivializationAt F' η p.proj
  have he : p.proj ∈ e.baseSet := mem_baseSet_trivializationAt F' η p.proj
  obtain ⟨D, hD, hz⟩ := exists_local_rescale hh h0 p e he
  suffices H : IsVerticalDeriv h p (e.symm p.proj (D (0, p))) by rwa [H.eq]
  have h1 : Tendsto (fun t : ℝ ↦ (t, p)) (𝓝[≠] 0) (𝓝 (0, p)) :=
    ((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F')) ∞
      (fun z : ℝ × TotalSpace F ξ ↦ h (fiberScale z.1 z.2)) (0, p) :=
    contMDiffAt_comp_fiberScale (z := (0, p)) (by rw [fiberScale_zero]; exact hh _)
  have h3 : Tendsto (fun t : ℝ ↦ (h (fiberScale t p)).proj) (𝓝[≠] 0) (𝓝 p.proj) := by
    have h4 := ((FiberBundle.continuous_proj F' η).tendsto _).comp
      (h2.continuousAt.tendsto.comp h1)
    have h5 : (h (fiberScale 0 p)).proj = p.proj := by rw [fiberScale_zero, h0]
    change Tendsto _ _ (𝓝 (h (fiberScale 0 p)).proj) at h4
    rwa [h5] at h4
  have h6 : Tendsto (fun t : ℝ ↦ ((h (fiberScale t p)).proj, D (t, p))) (𝓝[≠] 0)
      (𝓝 (p.proj, D (0, p))) := h3.prodMk_nhds (hD.continuousAt.tendsto.comp h1)
  have h7 : (p.proj, D (0, p)) ∈ e.target := e.mem_target.2 he
  have h8 := (e.toOpenPartialHomeomorph.symm.continuousAt h7).tendsto.comp h6
  rw [← e.mk_symm he] at h8
  refine h8.congr' ?_
  filter_upwards [h1.eventually hz, self_mem_nhdsWithin] with t ht ht0
  have h9 := ht.2 ht0
  change e.toOpenPartialHomeomorph.symm ((h (fiberScale t p)).proj, D (t, p)) = _
  rw [← h9, ← e.mk_symm ht.1]
  exact congrArg (TotalSpace.mk' F' _) (e.symm_apply_apply_mk ht.1 _)

/-- The rescaling in a trivialization near `t = 0`. -/
theorem eventually_rescale (p₀ : TotalSpace F ξ) (e : Trivialization F' (π F' η))
    [MemTrivializationAtlas e] (he : p₀.proj ∈ e.baseSet) :
    ∃ D : ℝ × TotalSpace F ξ → F',
      ContMDiffAt (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) 𝓘(ℝ, F') ∞ D (0, p₀) ∧
      ∀ᶠ z in 𝓝 ((0 : ℝ), p₀), (e (rescale h z)).2 = D z := by
  obtain ⟨D, hD, hz⟩ := exists_local_rescale hh h0 p₀ e he
  refine ⟨D, hD, ?_⟩
  have h1 : ∀ᶠ z in 𝓝 ((0 : ℝ), p₀),
      ContMDiffAt (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) 𝓘(ℝ, F') 1 D z :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hD.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  filter_upwards [hz.eventually_nhds, h1] with z hz h1
  by_cases h2 : z.1 = 0
  · obtain ⟨t, p⟩ := z
    obtain rfl : t = 0 := h2
    -- Both sides are the limit of the values for `t ≠ 0`.
    have h3 : p.proj ∈ e.baseSet := by
      have h4 := hz.self_of_nhds.1
      rwa [fiberScale_zero, h0] at h4
    rw [rescale_zero]
    have h5 : Tendsto (fun t : ℝ ↦ (t, p)) (𝓝[≠] 0) (𝓝 (0, p)) :=
      ((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have h6 : Tendsto (fun t : ℝ ↦ (e (fiberScale t⁻¹ (h (fiberScale t p)))).2) (𝓝[≠] 0)
        (𝓝 (e ⟨p.proj, verticalDeriv h p⟩).2) :=
      (continuous_snd.tendsto _).comp ((e.continuousAt (e.mem_source.2 h3)).tendsto.comp
        (isVerticalDeriv_verticalDeriv hh h0 p))
    refine tendsto_nhds_unique h6 ((h1.continuousAt.tendsto.comp h5).congr' ?_)
    filter_upwards [h5.eventually hz, self_mem_nhdsWithin] with t ht ht0
    exact (ht.2 ht0).symm
  · rw [show z = (z.1, z.2) from rfl, rescale_of_ne h h2]
    exact hz.self_of_nhds.2 h2

/-- **Smoothness of the rescaling for `t = 0`.** Let `h : E(ξ) → E(η)` be the identity on the zero
sections and smooth at the points of the zero section of `ξ`. Then `(t, v) ↦ t⁻¹ h(t v)`, continued
by the derivative in the direction of the fibres, is smooth at the points `(0, v)`. -/
theorem contMDiffAt_rescale_zero (p₀ : TotalSpace F ξ) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F')) ∞ (rescale h) (0, p₀) := by
  have h1 : (rescale h (0, p₀)).proj = p₀.proj := by rw [rescale_zero]
  let e := trivializationAt F' η p₀.proj
  have he : p₀.proj ∈ e.baseSet := mem_baseSet_trivializationAt F' η p₀.proj
  have h2 : rescale h (0, p₀) ∈ e.source := e.mem_source.2 (by rw [h1]; exact he)
  refine (e.contMDiffAt_iff h2).2 ⟨?_, ?_⟩
  · have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F')) ∞
        (fun z : ℝ × TotalSpace F ξ ↦ h (fiberScale z.1 z.2)) (0, p₀) :=
      contMDiffAt_comp_fiberScale (z := (0, p₀)) (by rw [fiberScale_zero]; exact hh _)
    refine (ContMDiffAt.comp (0, p₀) (contMDiff_proj η _) h3).congr_of_eventuallyEq
      (.of_forall fun z ↦ ?_)
    change (rescale h z).proj = (h (fiberScale z.1 z.2)).proj
    by_cases hz : z.1 = 0
    · obtain ⟨t, p⟩ := z
      obtain rfl : t = 0 := hz
      rw [rescale_zero, fiberScale_zero, h0]
    · rw [show z = (z.1, z.2) from rfl, rescale_of_ne h hz]
      rfl
  · obtain ⟨D, hD, hz⟩ := eventually_rescale hh h0 p₀ e he
    exact hD.congr_of_eventuallyEq hz

end Smooth

section Linear

variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] in
/-- A differentiable map between normed spaces that commutes with the multiplication by numbers is
its derivative at `0`. -/
theorem _root_.DifferentiableAt.eq_fderiv_of_homogeneous {Θ : F → F'}
    (hΘ : DifferentiableAt ℝ Θ 0) (hs : ∀ (c : ℝ) y, Θ (c • y) = c • Θ y) (y : F) :
    Θ y = fderiv ℝ Θ 0 y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t • y) y 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const y
  have h2 : HasFDerivAt Θ (fderiv ℝ Θ 0) ((0 : ℝ) • y) := by
    rw [zero_smul]; exact hΘ.hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have h4 : HasDerivAt (fun t : ℝ ↦ t • Θ y) (Θ y) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Θ y)
  exact h4.unique (h3.congr_of_eventuallyEq (.of_forall fun t ↦ (hs t y).symm))

variable [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ IB]
  [VectorBundle ℝ F' η] [ContMDiffVectorBundle ∞ F' η IB]
  {h : TotalSpace F ξ → TotalSpace F' η}
  [IB.Boundaryless] [IsManifold IB ∞ B] [CompleteSpace F']
  (hh : ∀ x : B, ContMDiffAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F')) ∞ h ⟨x, 0⟩)
  (h0 : ∀ x : B, h ⟨x, 0⟩ = ⟨x, 0⟩)

include hh h0

/-- The derivative in the direction of the fibres is a smooth map of the total spaces. -/
theorem contMDiff_verticalDeriv :
    ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F')) ∞
      (fun p : TotalSpace F ξ ↦ (⟨p.proj, verticalDeriv h p⟩ : TotalSpace F' η)) := fun p ↦ by
  have h1 := ContMDiffAt.comp p (f := fun p : TotalSpace F ξ ↦ ((0 : ℝ), p))
    (contMDiffAt_rescale_zero hh h0 p) (contMDiffAt_const.prodMk contMDiffAt_id)
  exact h1.congr_of_eventuallyEq (.of_forall fun p ↦ (rescale_zero h p).symm)

/-- The derivative in the direction of the fibres commutes with the multiplication by numbers. -/
theorem verticalDeriv_smul (x : B) (c : ℝ) (v : ξ x) :
    verticalDeriv h ⟨x, c • v⟩ = c • verticalDeriv h ⟨x, v⟩ := by
  refine IsVerticalDeriv.eq (p := (⟨x, c • v⟩ : TotalSpace F ξ)) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · refine tendsto_const_nhds.congr fun t ↦ ?_
    rw [show fiberScale t (⟨x, (0 : ℝ) • v⟩ : TotalSpace F ξ) = ⟨x, 0⟩ by
      rw [fiberScale_mk, zero_smul, smul_zero], h0, fiberScale_mk, smul_zero]
    exact congrArg (TotalSpace.mk x) (zero_smul ℝ _)
  · have h1 : Tendsto (fun t : ℝ ↦ t * c) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : Tendsto (fun t : ℝ ↦ t * c) (𝓝 0) (𝓝 (0 * c)) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_ne_zero ht hc
    have h3 := (isVerticalDeriv_verticalDeriv hh h0 (⟨x, v⟩ : TotalSpace F ξ)).comp h1
    have h4 : Continuous (fiberScale (F := F') (ξ := η) c) :=
      ((contMDiff_fiberScale IB (F := F') (ξ := η)).continuous.comp
        (continuous_const.prodMk continuous_id))
    refine ((h4.tendsto _).comp h3).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change fiberScale c (fiberScale (t * c)⁻¹ (h (fiberScale (t * c) ⟨x, v⟩))) = _
    rw [fiberScale_fiberScale, mul_inv, mul_comm t⁻¹, mul_inv_cancel_left₀ hc,
      fiberScale_mk (t * c) x v, fiberScale_mk t x (c • v), mul_smul]

/-- The derivative in the direction of the fibres is additive. -/
theorem verticalDeriv_add (x : B) (v w : ξ x) :
    verticalDeriv h ⟨x, v + w⟩ = verticalDeriv h ⟨x, v⟩ + verticalDeriv h ⟨x, w⟩ := by
  let e := trivializationAt F ξ x
  let e' := trivializationAt F' η x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt F ξ x
  have he' : x ∈ e'.baseSet := mem_baseSet_trivializationAt F' η x
  let L := e.continuousLinearEquivAt ℝ x he
  let L' := e'.continuousLinearEquivAt ℝ x he'
  let Θ : F → F' := fun y ↦ L' (verticalDeriv h ⟨x, L.symm y⟩)
  have h1 : ContMDiff 𝓘(ℝ, F) (IB.prod 𝓘(ℝ, F)) ∞
      (fun y : F ↦ (⟨x, L.symm y⟩ : TotalSpace F ξ)) := fun y ↦ by
    refine (e.contMDiffAt_iff (f := fun y : F ↦ (⟨x, L.symm y⟩ : TotalSpace F ξ))
      (e.mem_source.2 he)).2 ⟨contMDiffAt_const, ?_⟩
    refine contMDiffAt_id.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    exact L.apply_symm_apply z
  have h2 : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ Θ := fun y ↦ by
    have h3 := ((contMDiff_verticalDeriv hh h0).comp h1) y
    exact ((e'.contMDiffAt_iff
      (f := fun y : F ↦ (⟨x, verticalDeriv h ⟨x, L.symm y⟩⟩ : TotalSpace F' η))
      (e'.mem_source.2 he')).1 h3).2
  have h4 : DifferentiableAt ℝ Θ 0 := h2.contDiff.differentiable (by simp) 0
  have h5 : ∀ (c : ℝ) y, Θ (c • y) = c • Θ y := fun c y ↦ by
    change L' (verticalDeriv h ⟨x, L.symm (c • y)⟩) = _
    rw [map_smul, verticalDeriv_smul hh h0, map_smul]
  have h6 : ∀ v : ξ x, L' (verticalDeriv h ⟨x, v⟩) = fderiv ℝ Θ 0 (L v) := fun v ↦ by
    rw [← h4.eq_fderiv_of_homogeneous h5]
    change _ = L' (verticalDeriv h ⟨x, L.symm (L v)⟩)
    rw [L.symm_apply_apply]
  apply L'.injective
  rw [map_add, h6, h6, h6, map_add, map_add]

/-- **The derivative in the direction of the fibres as a linear map** `ξ x → η x`. -/
def verticalDerivLinear (x : B) : ξ x →ₗ[ℝ] η x where
  toFun v := verticalDeriv h ⟨x, v⟩
  map_add' := verticalDeriv_add hh h0 x
  map_smul' := verticalDeriv_smul hh h0 x

theorem verticalDerivLinear_apply (x : B) (v : ξ x) :
    verticalDerivLinear hh h0 x v = verticalDeriv h ⟨x, v⟩ := rfl

/-- If `k ∘ h` is the identity near the zero section, then the composite of the derivatives in the
direction of the fibres is the identity. -/
theorem verticalDeriv_comp [CompleteSpace F] {k : TotalSpace F' η → TotalSpace F ξ}
    (hk : ∀ x : B, ContMDiffAt (IB.prod 𝓘(ℝ, F')) (IB.prod 𝓘(ℝ, F)) ∞ k ⟨x, 0⟩)
    (k0 : ∀ x : B, k ⟨x, 0⟩ = ⟨x, 0⟩)
    (hkh : ∀ x : B, ∀ᶠ p in 𝓝 (⟨x, 0⟩ : TotalSpace F ξ), k (h p) = p) (x : B) (v : ξ x) :
    verticalDeriv k ⟨x, verticalDeriv h ⟨x, v⟩⟩ = v := by
  let p : TotalSpace F ξ := ⟨x, v⟩
  have h1 : Tendsto (fun t : ℝ ↦ (t, rescale h (t, p))) (𝓝[≠] 0)
      (𝓝 (0, rescale h (0, p))) := by
    have h2 : ContinuousAt (fun t : ℝ ↦ rescale h (t, p)) 0 :=
      ContinuousAt.comp (f := fun t : ℝ ↦ (t, p))
        (contMDiffAt_rescale_zero hh h0 p).continuousAt (by fun_prop)
    exact (continuousAt_id.prodMk h2).tendsto.mono_left nhdsWithin_le_nhds
  have h3 := (contMDiffAt_rescale_zero hk k0 (rescale h (0, p))).continuousAt.tendsto.comp h1
  rw [rescale_zero, rescale_zero] at h3
  refine eq_of_tendsto_totalSpace h3 (tendsto_const_nhds.congr' ?_)
  have h4 : Tendsto (fun t : ℝ ↦ fiberScale t p) (𝓝[≠] 0) (𝓝 ⟨x, 0⟩) := by
    have h5 : Tendsto (fun t : ℝ ↦ fiberScale t p) (𝓝 0) (𝓝 (fiberScale 0 p)) :=
      ((contMDiff_fiberScale IB (F := F) (ξ := ξ)).continuous.comp
        (continuous_id.prodMk continuous_const)).tendsto 0
    rw [fiberScale_zero] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  filter_upwards [h4.eventually (hkh x), self_mem_nhdsWithin] with t ht ht0
  change p = rescale k (t, rescale h (t, p))
  rw [rescale_of_ne k ht0, rescale_of_ne h ht0, fiberScale_cancel_inv ht0, ht,
    fiberScale_inv_cancel ht0]

end Linear

end TopComb

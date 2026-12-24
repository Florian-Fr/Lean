module

public import TopComb.Smooth.WhitneyLift
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Lifting changes of coordinates of the half-space

Let `f` be a diffeomorphism between relatively open subsets of `ℝ₊ × E` that preserves the boundary
`0 × E`. The map `ψ(v, y) = (f₀(‖v‖², y)^{1/2} v / ‖v‖, f₁(‖v‖², y))` of `V × E` covers `f` with
respect to `θ(v, y) = (‖v‖², y)`. It is smooth, with smooth inverse the lift of `f⁻¹`. This is the
local form of G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
Theorem VI.5.5 (p. 325), for diffeomorphisms that need not fix the points of the boundary.

* `TopComb.Whitney.IsHalfInverse`: `f` and `g` are inverse to each other on open subsets of the
  half-space and preserve the boundary;
* `TopComb.Whitney.IsHalfInverse.of_inverse`: smooth inverse functions preserve the boundary;
* `TopComb.Whitney.IsHalfInverse.contDiffOn_liftMap`: the lift is smooth;
* `TopComb.Whitney.IsHalfInverse.liftMap_liftMap`: the lifts are inverse to each other.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function

open scoped ContDiff

namespace TopComb.Whitney

/-- A function that is smooth near a point agrees near the point with a smooth function. -/
theorem exists_contDiff_eventuallyEq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {V : Set E}
    {p : E} (hV : V ∈ 𝓝 p) (hg : ContDiffOn ℝ ∞ g V) :
    ∃ g' : E → F, ContDiff ℝ ∞ g' ∧ g' =ᶠ[𝓝 p] g := by
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  let b : ContDiffBump p := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun x ↦ b x • g x, contDiff_iff_contDiffAt.2 fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ Metric.ball p ε
    · exact b.contDiffAt.smul (hg.contDiffAt (mem_of_superset (Metric.isOpen_ball.mem_nhds hx) hεV))
    · refine contDiffAt_const (c := (0 : F)) |>.congr_of_eventuallyEq ?_
      have h1 : x ∉ tsupport b := by
        rw [b.tsupport_eq]
        intro h
        exact hx (Metric.closedBall_subset_ball (by simp [b]; linarith) h)
      filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds h1] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  · filter_upwards [b.eventuallyEq_one] with x hx
    rw [hx, Pi.one_apply, one_smul]

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Diffeomorphisms of open subsets of the half-space.** The function `f` maps the points of
`U ∩ (ℝ₊ × E)` into `U' ∩ (ℝ₊ × E)`, both functions are smooth on these sets and map boundary
points to boundary points, and `g ∘ f = 1` on `U ∩ (ℝ₊ × E)`. -/
structure IsHalfInverse (f g : ℝ × E → ℝ × E) (U U' : Set (ℝ × E)) : Prop where
  smooth : SmoothOnHalf f U
  smooth_inv : SmoothOnHalf g U'
  nonneg : ∀ p ∈ U, 0 ≤ p.1 → 0 ≤ (f p).1
  mapsTo : ∀ p ∈ U, 0 ≤ p.1 → f p ∈ U'
  left_inv : ∀ p ∈ U, 0 ≤ p.1 → g (f p) = p
  boundary : ∀ y, (0, y) ∈ U → (f (0, y)).1 = 0
  boundary_inv : ∀ y, (0, y) ∈ U' → (g (0, y)).1 = 0

namespace IsHalfInverse

variable {f g : ℝ × E → ℝ × E} {U U' : Set (ℝ × E)}

theorem pos (h : IsHalfInverse f g U U') {p : ℝ × E} (hp : p ∈ U) (h0 : 0 < p.1) :
    0 < (f p).1 := by
  refine lt_of_le_of_ne (h.nonneg p hp h0.le) fun h1 ↦ ?_
  have h2 : f p = (0, (f p).2) := Prod.ext h1.symm rfl
  have h3 := h.boundary_inv (f p).2 (h2 ▸ h.mapsTo p hp h0.le)
  rw [← h2, h.left_inv p hp h0.le] at h3
  exact h0.ne' h3

/-- The lift covers `f`. -/
theorem normSqMap_liftMap (h : IsHalfInverse f g U U') {q : V × E} (hq : normSqMap q ∈ U) :
    normSqMap (liftMap f q) = f (normSqMap q) := by
  obtain ⟨x, y⟩ := q
  refine Prod.ext ?_ rfl
  simp only [liftMap, normSqMap]
  by_cases hx : x = 0
  · subst hx
    have h1 := h.boundary y (by simpa [normSqMap] using hq)
    simp [h1]
  · have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have hpos := h.nonneg _ hq (normSqMap_nonneg _)
    rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx', mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sq_sqrt hpos

/-- The lift of the inverse is inverse to the lift. -/
theorem liftMap_liftMap (h : IsHalfInverse f g U U') {q : V × E} (hq : normSqMap q ∈ U) :
    liftMap g (liftMap f q) = q := by
  have hcov := h.normSqMap_liftMap hq
  have hθ : g (normSqMap (liftMap f q)) = normSqMap q := by
    rw [hcov, h.left_inv _ hq (normSqMap_nonneg _)]
  obtain ⟨x, y⟩ := q
  refine Prod.ext ?_ (congrArg (fun p : ℝ × E ↦ p.2) hθ)
  by_cases hx : x = 0
  · subst hx
    simp [liftMap]
  · have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hpos : 0 < (f (normSqMap (x, y))).1 := h.pos hq (by simp only [normSqMap]; positivity)
    have h1 : (liftMap g (liftMap f (x, y))).1 =
        √(g (normSqMap (liftMap f (x, y)))).1 • ‖(liftMap f (x, y)).1‖⁻¹ •
          (liftMap f (x, y)).1 := rfl
    have h2 : ‖(liftMap f (x, y)).1‖ = √(f (normSqMap (x, y))).1 := by
      rw [← hcov]
      exact (Real.sqrt_sq (norm_nonneg _)).symm
    have h3 : (liftMap f (x, y)).1 = √(f (normSqMap (x, y))).1 • ‖x‖⁻¹ • x := rfl
    have hs := (Real.sqrt_pos.2 hpos).ne'
    rw [h1, hθ, h2, h3, inv_smul_smul₀ hs]
    simp only [normSqMap]
    rw [Real.sqrt_sq (norm_nonneg x), smul_inv_smul₀ hx'.ne']

variable [FiniteDimensional ℝ E]

/-- Near a boundary point, `f₀(t, y) = t c(t, y)` with a smooth function `c`. -/
private theorem exists_quot (h : SmoothOnHalf f U) (hU : IsOpen U)
    (h0 : ∀ y, (0, y) ∈ U → (f (0, y)).1 = 0) {y₀ : E} (hy₀ : (0, y₀) ∈ U) :
    ∃ (F : ℝ × E → ℝ × E) (c : ℝ × E → ℝ), ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ c ∧
      ∀ᶠ p in 𝓝 (0, y₀), 0 ≤ p.1 → f p = F p ∧ (f p).1 = p.1 * c p := by
  obtain ⟨W, hW, G, hG, hfG⟩ := h _ hy₀ le_rfl
  obtain ⟨F, hF, hFG⟩ := exists_contDiff_eventuallyEq hW hG
  have hF0 : ContDiff ℝ ∞ fun p ↦ (F p).1 := contDiff_fst.comp hF
  refine ⟨F, hadamardQuot fun p ↦ (F p).1, hF, contDiff_hadamardQuot hF0, ?_⟩
  have h1 : Tendsto (fun p : ℝ × E ↦ ((0 : ℝ), p.2)) (𝓝 (0, y₀)) (𝓝 (0, y₀)) :=
    (continuous_const.prodMk continuous_snd).tendsto' _ _ rfl
  filter_upwards [hW, hFG, h1.eventually hW, h1.eventually hFG, h1.eventually (hU.mem_nhds hy₀)]
    with p hp hpF hp0 hp0F hp0U hpn
  have h2 : f p = F p := (hfG p hp hpn).trans hpF.symm
  refine ⟨h2, ?_⟩
  have h3 : (F (0, p.2)).1 = 0 := by
    rw [hp0F, ← hfG _ hp0 le_rfl]
    exact h0 _ hp0U
  rw [h2, hadamardQuot_spec hF0 p, h3, zero_add, smul_eq_mul]

/-- **The lift is smooth.** -/
theorem contDiffOn_liftMap (h : IsHalfInverse f g U U') (hU : IsOpen U) (hU' : IsOpen U') :
    ContDiffOn ℝ ∞ (liftMap (V := V) f) (normSqMap ⁻¹' U) := by
  have hθ : ContDiff ℝ ∞ (normSqMap (V := V) (E := E)) := contDiff_normSqMap
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hx : q.1 = 0
  · obtain ⟨x, y₀⟩ := q
    obtain rfl : x = 0 := hx
    have hθ0 : normSqMap ((0 : V), y₀) = ((0 : ℝ), y₀) := by simp [normSqMap]
    rw [mem_preimage, hθ0] at hq
    obtain ⟨F, c, hF, hc, hFc⟩ := exists_quot h.smooth hU h.boundary hq
    have hq' : ((0 : ℝ), (f (0, y₀)).2) ∈ U' := by
      have h1 := h.mapsTo _ hq le_rfl
      rwa [show f (0, y₀) = (0, (f (0, y₀)).2) from Prod.ext (h.boundary _ hq) rfl] at h1
    obtain ⟨F', c', -, hc', hFc'⟩ := exists_quot h.smooth_inv hU' h.boundary_inv hq'
    -- `c c' = 1` at the boundary point.
    have hray : Tendsto (fun t : ℝ ↦ (t, y₀)) (𝓝[>] 0) (𝓝 (0, y₀)) :=
      ((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) _ rfl).mono_left
        nhdsWithin_le_nhds
    have hF0 : F (0, y₀) = (0, (f (0, y₀)).2) := by
      rw [← (hFc.self_of_nhds le_rfl).1]
      exact Prod.ext (h.boundary _ hq) rfl
    have hFray : Tendsto (fun t : ℝ ↦ F (t, y₀)) (𝓝[>] 0) (𝓝 (0, (f (0, y₀)).2)) := by
      rw [← hF0]
      exact (hF.continuous.tendsto _).comp hray
    have hprod : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < c (t, y₀) ∧ c (t, y₀) * c' (F (t, y₀)) = 1 := by
      filter_upwards [hray.eventually hFc, hFray.eventually hFc', self_mem_nhdsWithin,
        hray.eventually (hU.mem_nhds hq)] with t h1 h2 (ht : 0 < t) htU
      obtain ⟨h3, h4⟩ := h1 ht.le
      have h5 := h.pos htU ht
      rw [← h3] at h2
      have h6 := (h2 h5.le).2
      rw [h.left_inv _ htU ht.le, h4] at h6
      rw [h4] at h5
      refine ⟨pos_of_mul_pos_right h5 ht.le, ?_⟩
      rw [← h3]
      have h7 : t * (c (t, y₀) * c' (f (t, y₀))) = t * 1 := by
        rw [mul_one, ← mul_assoc]
        exact h6.symm
      exact mul_left_cancel₀ ht.ne' h7
    have hlim : Tendsto (fun t : ℝ ↦ c (t, y₀)) (𝓝[>] 0) (𝓝 (c (0, y₀))) :=
      (hc.continuous.tendsto _).comp hray
    have hlim' := hlim.mul ((hc'.continuous.tendsto _).comp hFray)
    have h1 : c (0, y₀) * c' (0, (f (0, y₀)).2) = 1 :=
      tendsto_nhds_unique (hlim'.congr' (hprod.mono fun t ht ↦ ht.2)) tendsto_const_nhds
    have hcpos : 0 < c (0, y₀) := by
      refine lt_of_le_of_ne (ge_of_tendsto hlim (hprod.mono fun t ht ↦ ht.1.le)) fun h2 ↦ ?_
      rw [← h2, zero_mul] at h1
      exact zero_ne_one h1
    -- The formula for the lift without square roots of functions that vanish.
    have heq : (fun q : V × E ↦ (√(c (normSqMap q)) • q.1, (F (normSqMap q)).2))
        =ᶠ[𝓝 (0, y₀)] liftMap f := by
      have h2 := (hθ.continuous.tendsto' ((0 : V), y₀) _ hθ0).eventually hFc
      filter_upwards [h2] with q hq2
      obtain ⟨h3, h4⟩ := hq2 (normSqMap_nonneg q)
      refine Prod.ext ?_ (congrArg Prod.snd h3).symm
      have h5 : (liftMap f q).1 = √(f (normSqMap q)).1 • ‖q.1‖⁻¹ • q.1 := rfl
      rw [h5, h4]
      by_cases hq1 : q.1 = 0
      · simp [hq1]
      · have h6 : (normSqMap q).1 = ‖q.1‖ ^ 2 := rfl
        rw [h6, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), smul_smul]
        have := norm_ne_zero_iff.2 hq1
        field_simp
    refine ContDiffAt.congr_of_eventuallyEq ?_ heq.symm
    refine ContDiffAt.prodMk ?_ (contDiff_snd.comp (hF.comp hθ)).contDiffAt
    refine ((hc.comp hθ).contDiffAt.sqrt ?_).smul contDiff_fst.contDiffAt
    rw [comp_apply, hθ0]
    exact hcpos.ne'
  · have h1 : ContDiffAt ℝ ∞ (f ∘ normSqMap (V := V) (E := E)) q :=
      (h.smooth.contDiffOn_comp hθ normSqMap_nonneg).contDiffAt
        ((hU.preimage hθ.continuous).mem_nhds hq)
    have hpos : 0 < (f (normSqMap q)).1 := by
      refine h.pos hq ?_
      have := norm_pos_iff.2 hx
      change 0 < ‖q.1‖ ^ 2
      positivity
    have h2 : ContDiffAt ℝ ∞ (fun q : V × E ↦ ‖q.1‖⁻¹) q :=
      (contDiffAt_fst.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)
    exact ((h1.fst.sqrt hpos.ne').smul (h2.smul contDiffAt_fst)).prodMk h1.snd

/-- **Invariance of the interior.** Let `f` be a smooth function near `p ∈ E₁` with values in the
half-space `ℝ₊ × E`, where `E₁` and `ℝ × E` have the same dimension. If `f` has a differentiable
left inverse near `p`, then `f(p)` is not on the boundary. -/
theorem fst_pos_of_leftInverse {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] (hdim : Module.finrank ℝ E₁ = Module.finrank ℝ (ℝ × E))
    {f : E₁ → ℝ × E} {G : ℝ × E → E₁} {p : E₁} (hdf : DifferentiableAt ℝ f p)
    (hdG : DifferentiableAt ℝ G (f p)) (hGf : G ∘ f =ᶠ[𝓝 p] id)
    (hf : ∀ᶠ q in 𝓝 p, 0 ≤ (f q).1) : 0 < (f p).1 := by
  refine lt_of_le_of_ne hf.self_of_nhds fun h0 ↦ ?_
  have h1 : (fderiv ℝ G (f p)).comp (fderiv ℝ f p) = ContinuousLinearMap.id ℝ E₁ := by
    rw [← fderiv_comp p hdG hdf, hGf.fderiv_eq, fderiv_id]
  have hinj : Injective (fderiv ℝ f p) := fun v w hvw ↦ by
    have h2 := congrArg (fderiv ℝ G (f p)) hvw
    have h3 := fun v ↦ DFunLike.congr_fun h1 v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h3
    rwa [h3, h3] at h2
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ f p : E₁ →ₗ[ℝ] ℝ × E)) hdim).1 hinj (1, 0)
  have hmin : IsLocalMin (fun q ↦ (f q).1) p := by
    filter_upwards [hf] with q hq
    rwa [← h0]
  have h4 := hmin.fderiv_eq_zero
  rw [fderiv.fst hdf] at h4
  have h5 := DFunLike.congr_fun h4 v
  have h6 : (fderiv ℝ f p v).1 = 1 := congrArg Prod.fst hv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    zero_apply] at h5
  exact one_ne_zero (h6.symm.trans h5)

/-- Invariance of the interior for functions on the half-space. -/
private theorem pos_of_leftInverse (hf : SmoothOnHalf f U) (hg : SmoothOnHalf g U')
    (hU : IsOpen U) (hfn : ∀ p ∈ U, 0 ≤ p.1 → 0 ≤ (f p).1)
    (hfU : ∀ p ∈ U, 0 ≤ p.1 → f p ∈ U') (hgf : ∀ p ∈ U, 0 ≤ p.1 → g (f p) = p) {p : ℝ × E}
    (hp : p ∈ U) (hp0 : 0 < p.1) : 0 < (f p).1 := by
  have hpos : ∀ᶠ q : ℝ × E in 𝓝 p, 0 ≤ q.1 :=
    (continuous_fst.tendsto p).eventually (eventually_ge_nhds hp0)
  have hfp : ContDiffAt ℝ ∞ f p :=
    ((hf.contDiffOn hU).contDiffAt (inter_mem (hU.mem_nhds hp) hpos))
  obtain ⟨W, hW, G, hG, hgG⟩ := hg (f p) (hfU p hp hp0.le) (hfn p hp hp0.le)
  refine fst_pos_of_leftInverse rfl (hfp.differentiableAt (by simp))
    ((hG.contDiffAt hW).differentiableAt (by simp)) ?_ ?_
  · filter_upwards [hfp.continuousAt hW, hpos, hU.mem_nhds hp] with q hq hq0 hqU
    rw [comp_apply, ← hgG _ hq (hfn q hqU hq0), hgf q hqU hq0]
    rfl
  · filter_upwards [hpos, hU.mem_nhds hp] with q hq0 hqU
    exact hfn q hqU hq0

/-- **Invariance of the boundary.** Smooth functions that are inverse to each other between
relatively open subsets of the half-space preserve the boundary. -/
theorem of_inverse (hU : IsOpen U) (hU' : IsOpen U') (hf : SmoothOnHalf f U)
    (hg : SmoothOnHalf g U') (hfn : ∀ p ∈ U, 0 ≤ p.1 → 0 ≤ (f p).1)
    (hgn : ∀ p ∈ U', 0 ≤ p.1 → 0 ≤ (g p).1) (hfU : ∀ p ∈ U, 0 ≤ p.1 → f p ∈ U')
    (hgU : ∀ p ∈ U', 0 ≤ p.1 → g p ∈ U) (hgf : ∀ p ∈ U, 0 ≤ p.1 → g (f p) = p)
    (hfg : ∀ p ∈ U', 0 ≤ p.1 → f (g p) = p) : IsHalfInverse f g U U' where
  smooth := hf
  smooth_inv := hg
  nonneg := hfn
  mapsTo := hfU
  left_inv := hgf
  boundary y hy := by
    by_contra h
    have h1 := pos_of_leftInverse hg hf hU' hgn hgU hfg (hfU _ hy le_rfl)
      (lt_of_le_of_ne (hfn _ hy le_rfl) (Ne.symm h))
    rw [hgf _ hy le_rfl] at h1
    exact lt_irrefl _ h1
  boundary_inv y hy := by
    by_contra h
    have h1 := pos_of_leftInverse hf hg hU hfn hfU hgf (hgU _ hy le_rfl)
      (lt_of_le_of_ne (hgn _ hy le_rfl) (Ne.symm h))
    rw [hfg _ hy le_rfl] at h1
    exact lt_irrefl _ h1

end IsHalfInverse

end TopComb.Whitney

module

public import TopComb.Smooth.IsotopyEquivariant
public import TauCeti.Geometry.Manifold.GroupAction.CompactLinearization
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Moving fixed points by equivariant isotopies

Let a compact Lie group `G` act smoothly on a boundaryless Hausdorff manifold `M`. Two points `x`
and `y` in the same connected component of the fixed point set `M^G` are joined by an equivariant
diffeotopy `Ψ` of `M` with `Ψ_1(x) = y`, which is constant in `t` outside a compact set and
independent of `t` near `0` and near `1` (`TopComb.exists_equivariant_diffeotopy_apply_eq`). This
is G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
Corollary VI.3.2 (p. 314).

Bredon deduces the corollary from Theorem VI.3.1 and a nonequivariant isotopy moving `x` to `y`
along a path in `M^G`. Here that isotopy is built near each fixed point `p`, in a chart `e` at `p`
in which `G` acts linearly and which carries `M^G` to a linear subspace
(`TauCeti.exists_contMDiff_chart_fixedPoints`): for a fixed point `q` near `p` the flow of the
constant field `e q`, cut off by a bump function and read in the chart
(`TopComb.isotopyChartField`), moves `p` to `q` along the segment from `0` to `e q`, which lies
in `M^G`. Theorem VI.3.1 (`TopComb.exists_equivariant_diffeotopy_of_real`) makes it equivariant.
The relation `TopComb.EquivariantlyIsotopic` of being joined in this way is an equivalence
relation, so its classes in a connected component of `M^G` are open there and fill it.
-/

@[expose] public section

noncomputable section

open Set Filter Function Metric MulAction TauCeti VectorField
open scoped Topology ContDiff Manifold

namespace TopComb

section Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- A diffeotopy followed by its inverse at the same time fixes every point. -/
theorem diffeotopy_symm_apply_apply (Φ : Diffeotopy I n M) (t : unitInterval) (x : M) :
    Φ.symm (t, Φ (t, x)) = x := by
  rw [Diffeotopy.symm_apply, Diffeotopy.coe_apply]
  exact Φ.symm_apply_apply (t, x)

/-- The inverse of a diffeotopy followed by the diffeotopy at the same time fixes every point. -/
theorem diffeotopy_apply_symm_apply (Φ : Diffeotopy I n M) (t : unitInterval) (x : M) :
    Φ (t, Φ.symm (t, x)) = x := by
  rw [Diffeotopy.symm_apply, Diffeotopy.coe_apply]
  exact Φ.apply_symm_apply (t, x)

end Inverse

section ChartField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

open scoped Classical in
variable (I) in
/-- **A vector field read in a chart.** For a partial homeomorphism `e : M → E` and a vector field
`w` on `E`, the vector field `z ↦ (d e_z)⁻¹ (w (e z))` on the source of `e`, extended by zero. -/
def isotopyChartField (e : OpenPartialHomeomorph M E) (w : E → E) (z : M) : TangentSpace I z :=
  if z ∈ e.source then mpullback I 𝓘(ℝ, E) e w z else 0

variable {e : OpenPartialHomeomorph M E} {w : E → E}

theorem isotopyChartField_of_mem {z : M} (hz : z ∈ e.source) :
    isotopyChartField I e w z = mpullback I 𝓘(ℝ, E) e w z := by
  simp only [isotopyChartField, hz, ite_true]

/-- If `w` vanishes outside `K`, the field read in the chart vanishes outside `e⁻¹(K)`. -/
theorem isotopyChartField_eq_zero {K : Set E} (hwK : ∀ p ∉ K, w p = 0) {z : M}
    (hz : z ∉ e.symm '' K) : isotopyChartField I e w z = 0 := by
  by_cases hs : z ∈ e.source
  · have hK : e z ∉ K := fun h ↦ hz ⟨_, h, e.left_inv hs⟩
    rw [isotopyChartField_of_mem hs]
    change (mfderiv I 𝓘(ℝ, E) e z).inverse (w (e z)) = 0
    rw [hwK _ hK]
    exact map_zero _
  · simp only [isotopyChartField, hs, ite_false]

variable [IsManifold I ∞ M] (he : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source)
  (hes : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target)

omit [IsManifold I ∞ M] in
include he hes in
/-- A chart which is smooth with smooth inverse has invertible derivatives on its source. -/
theorem isInvertible_mfderiv_of_mem_source {z : M} (hz : z ∈ e.source) :
    (mfderiv I 𝓘(ℝ, E) e z).IsInvertible := by
  let Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := he
      contMDiffOn_invFun := hes }
  exact (Φ.isLocalDiffeomorphAt _ _ _ hz).isInvertible_mfderiv (by simp)

omit [IsManifold I ∞ M] in
include he hes in
/-- The derivative of a chart at `e⁻¹ p` inverts the derivative of the inverse chart at `p`. -/
theorem mfderiv_apply_mfderiv_symm {p : E} (hp : p ∈ e.target) (v : E) :
    mfderiv I 𝓘(ℝ, E) e (e.symm p) (mfderiv 𝓘(ℝ, E) I e.symm p v) = v := by
  have hs := e.map_target hp
  have hd : MDifferentiableAt I 𝓘(ℝ, E) e (e.symm p) :=
    ((he _ hs).contMDiffAt (e.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have hds : MDifferentiableAt 𝓘(ℝ, E) I e.symm p :=
    ((hes _ hp).contMDiffAt (e.open_target.mem_nhds hp)).mdifferentiableAt (by simp)
  have hid : e ∘ e.symm =ᶠ[𝓝 p] id :=
    eventually_of_mem (e.open_target.mem_nhds hp) fun y hy ↦ e.right_inv hy
  refine (mfderiv_comp_apply p hd hds v).symm.trans ?_
  rw [hid.mfderiv_eq, mfderiv_id]
  rfl

omit [IsManifold I ∞ M] in
include he hes in
/-- At a point `e⁻¹ p` of the chart, the field read in the chart is the image of `w p` under the
derivative of the inverse chart. -/
theorem isotopyChartField_symm {p : E} (hp : p ∈ e.target) :
    (isotopyChartField I e w (e.symm p) : E) = mfderiv 𝓘(ℝ, E) I e.symm p (w p) := by
  have hs := e.map_target hp
  rw [isotopyChartField_of_mem hs]
  change (mfderiv I 𝓘(ℝ, E) e (e.symm p)).inverse (w (e (e.symm p))) = _
  refine (isInvertible_mfderiv_of_mem_source he hes hs).inverse_apply_eq.2 ?_
  exact (congrArg w (e.right_inv hp)).trans (mfderiv_apply_mfderiv_symm he hes hp (w p)).symm

include he hes in
/-- **Smoothness of a field read in a chart.** If `w` is smooth and vanishes outside a compact
subset `K` of the target of `e`, the field read in the chart is a smooth vector field on `M`. -/
theorem contMDiff_isotopyChartField [T2Space M] [CompleteSpace E] (hw : ContDiff ℝ ∞ w)
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ e.target) (hwK : ∀ p ∉ K, w p = 0) :
    ContMDiff I I.tangent ∞ (fun z ↦ (⟨z, isotopyChartField I e w z⟩ : TangentBundle I M)) := by
  intro z
  by_cases hz : z ∈ e.symm '' K
  · obtain ⟨p, hp, rfl⟩ := hz
    have hs := e.map_target (hKt hp)
    have hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun q : E ↦ (⟨q, w q⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
      contMDiff_vectorSpace_iff_contDiff.2 hw
    refine (ContMDiffAt.mpullback_vectorField_preimage (hV _)
      ((he _ hs).contMDiffAt (e.open_source.mem_nhds hs))
      (isInvertible_mfderiv_of_mem_source he hes hs) (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hs] with y hy
    rw [isotopyChartField_of_mem hy]
  · have hL : IsClosed (e.symm '' K) :=
      (hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)).isClosed
    refine (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _) z).congr_of_eventuallyEq
      ?_
    filter_upwards [hL.isOpen_compl.mem_nhds hz] with y hy
    rw [isotopyChartField_eq_zero hwK hy]
    rfl

omit [IsManifold I ∞ M] in
include he hes in
/-- **Segments are integral curves.** At a time `τ` at which `τ d` lies in the target of `e` and
`w (τ d) = d`, the curve `s ↦ e⁻¹(s d)` has velocity the field read in the chart. -/
theorem hasMFDerivAt_isotopyChartField {d : E} {τ : ℝ} (hτ : τ • d ∈ e.target)
    (hwd : w (τ • d) = d) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ e.symm (s • d)) τ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (isotopyChartField I e w (e.symm (τ • d)))) := by
  have hds : MDifferentiableAt 𝓘(ℝ, E) I e.symm (τ • d) :=
    ((hes _ hτ).contMDiffAt (e.open_target.mem_nhds hτ)).mdifferentiableAt (by simp)
  have hseg : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ ↦ s • d) τ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (show TangentSpace 𝓘(ℝ, E) (τ • d) from d)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id τ).smul_const d)
  have heq : (1 : ℝ →L[ℝ] ℝ).smulRight (isotopyChartField I e w (e.symm (τ • d))) =
      (mfderiv 𝓘(ℝ, E) I e.symm (τ • d)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (show TangentSpace 𝓘(ℝ, E) (τ • d) from d)) := by
    refine ContinuousLinearMap.ext_ring (R₁ := ℝ) ?_
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      one_smul]
    exact (isotopyChartField_symm he hes hτ).trans (by rw [hwd])
  rw [heq]
  exact hds.hasMFDerivAt.comp τ hseg

end ChartField

section Relation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (G : Type*) [Group G] [MulAction G M]

/-- **Points joined by an equivariant isotopy.** `x` and `y` are joined by a smooth equivariant
diffeotopy `Ψ` of `M` with `Ψ_1(x) = y` which is constant in `t` outside a compact set and
independent of `t` for `t < ε` and for `t > 1 - ε`, for some `ε > 0` (an equivariant isotopy in the
sense of Bredon, Section VI.3, starting at the identity). -/
def EquivariantlyIsotopic (x y : M) : Prop :=
  ∃ Ψ : Diffeotopy I ∞ M,
    (∀ (t : unitInterval) (g : G) (z : M), Ψ (t, g • z) = g • Ψ (t, z)) ∧
    (∃ C : Set M, IsCompact C ∧ ∀ (t : unitInterval) (z : M), z ∉ C → Ψ (t, z) = z) ∧
    (∃ ε > (0 : ℝ), (∀ t : unitInterval, (t : ℝ) < ε → ∀ z, Ψ (t, z) = z) ∧
      ∀ t : unitInterval, 1 - ε < (t : ℝ) → ∀ z, Ψ (t, z) = Ψ (1, z)) ∧
    Ψ (1, x) = y

variable {I G}

theorem EquivariantlyIsotopic.refl (x : M) : EquivariantlyIsotopic I G x x :=
  ⟨Diffeotopy.refl I ∞ M, fun _ _ _ ↦ by simp only [Diffeotopy.refl_apply],
    ⟨∅, isCompact_empty, fun _ _ _ ↦ by rw [Diffeotopy.refl_apply]⟩,
    ⟨1, one_pos, fun _ _ _ ↦ by rw [Diffeotopy.refl_apply],
      fun _ _ _ ↦ by simp only [Diffeotopy.refl_apply]⟩, by rw [Diffeotopy.refl_apply]⟩

theorem EquivariantlyIsotopic.symm {x y : M} (h : EquivariantlyIsotopic I G x y) :
    EquivariantlyIsotopic I G y x := by
  obtain ⟨Ψ, he, ⟨C, hC, hCs⟩, ⟨ε, hε, h0, h1⟩, hxy⟩ := h
  refine ⟨Ψ.symm, fun t g z ↦ ?_, ⟨C, hC, fun t z hz ↦ ?_⟩,
    ⟨ε, hε, fun t ht z ↦ ?_, fun t ht z ↦ ?_⟩, ?_⟩
  · rw [show g • z = Ψ (t, g • Ψ.symm (t, z)) by rw [he, diffeotopy_apply_symm_apply],
      diffeotopy_symm_apply_apply]
  · rw [Ψ.symm_apply_eq_self_iff]
    exact hCs t z hz
  · rw [Ψ.symm_apply_eq_self_iff]
    exact h0 t ht z
  · conv_rhs => rw [← diffeotopy_apply_symm_apply Ψ t z, h1 t ht]
    rw [diffeotopy_symm_apply_apply]
  · rw [← hxy, diffeotopy_symm_apply_apply]

theorem EquivariantlyIsotopic.trans {x y z : M} (h₁ : EquivariantlyIsotopic I G x y)
    (h₂ : EquivariantlyIsotopic I G y z) : EquivariantlyIsotopic I G x z := by
  obtain ⟨Φ, hΦe, ⟨C₁, hC₁, hΦC⟩, ⟨ε₁, hε₁, hΦ0, hΦ1⟩, hxy⟩ := h₁
  obtain ⟨Ψ, hΨe, ⟨C₂, hC₂, hΨC⟩, ⟨ε₂, hε₂, hΨ0, hΨ1⟩, hyz⟩ := h₂
  refine ⟨Φ.trans Ψ, fun t g w ↦ ?_, ⟨C₁ ∪ C₂, hC₁.union hC₂, fun t w hw ↦ ?_⟩,
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht w ↦ ?_, fun t ht w ↦ ?_⟩, ?_⟩
  · rw [Diffeotopy.trans_apply, Diffeotopy.trans_apply, hΦe, hΨe]
  · rw [Diffeotopy.trans_apply, hΦC t w fun h ↦ hw (Or.inl h), hΨC t w fun h ↦ hw (Or.inr h)]
  · rw [Diffeotopy.trans_apply, hΦ0 t (ht.trans_le (min_le_left _ _)),
      hΨ0 t (ht.trans_le (min_le_right _ _))]
  · rw [Diffeotopy.trans_apply, Diffeotopy.trans_apply, hΦ1 t (by linarith [min_le_left ε₁ ε₂]),
      hΨ1 t (by linarith [min_le_right ε₁ ε₂])]
  · rw [Diffeotopy.trans_apply, hxy, hyz]

end Relation

section FixedPoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {J : ModelWithCorners ℝ EG HG} [J.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  [CompactSpace G] [MulAction G M] [ContMDiffSMul J I ∞ G M]

include J

/-- **Fixed points near a fixed point.** Every fixed point `q` near a fixed point `p` is joined
to `p` by an equivariant isotopy: the classes of `TopComb.EquivariantlyIsotopic` are open in the
fixed point set. -/
theorem eventually_equivariantlyIsotopic {p : M} (hp : p ∈ fixedPoints G M) :
    ∀ᶠ q in 𝓝[fixedPoints G M] p, EquivariantlyIsotopic I G p q := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := J) (I' := I) ∞
  have hpx : ∀ g : G, g • p = p := hp
  have hd : ∀ g ∈ stabilizer G p, MDifferentiableAt I I (fun y : M ↦ g • y) p := fun g _ ↦
    ((ContMDiffSMul.contMDiff_const_smul (I := J) (n := ∞) g) p).mdifferentiableAt (by simp)
  obtain ⟨e, hpe, hep, he, hes, -, -, hfix⟩ :=
    exists_contMDiff_chart_fixedPoints J (n := ⊤) (by simp) hpx hd
  -- A ball `B(0, R)` in the target of the chart, and a bump function `ρ` with support in
  -- `B(0, R / 2)`, equal to `1` on `B(0, R / 4)`.
  obtain ⟨R, hR, hRt⟩ := Metric.isOpen_iff.1 e.open_target 0 (hep ▸ e.map_source hpe)
  set r := R / 4 with hr
  have hr0 : 0 < r := by positivity
  let ρ : ContDiffBump (0 : E) := ⟨r, 2 * r, hr0, by linarith⟩
  have hρt : closedBall (0 : E) (2 * r) ⊆ e.target :=
    (closedBall_subset_ball (by linarith)).trans hRt
  filter_upwards [nhdsWithin_le_nhds (inter_mem (e.open_source.mem_nhds hpe)
    ((e.continuousAt hpe).preimage_mem_nhds (ball_mem_nhds (e p) (half_pos hr0)))),
    self_mem_nhdsWithin] with q ⟨hqs, hqr⟩ hqfix
  set d := e q with hd_def
  have hdV : d ∈ (tangentRepresentation hd).toRepresentation.invariants := (hfix q hqs).1 hqfix
  have hdr : ‖d‖ < r / 2 := by
    rw [mem_preimage, hep, mem_ball, dist_zero_right] at hqr
    exact hqr
  -- The cut-off constant field `ρ • d`, read in the chart.
  set w : E → E := fun v ↦ (ρ v : ℝ) • d with hw_def
  have hw : ContDiff ℝ ∞ w := ρ.contDiff.smul contDiff_const
  have hwK : ∀ v ∉ closedBall (0 : E) (2 * r), w v = 0 := fun v hv ↦ by
    have hρv : ρ v = 0 := Function.notMem_support.1 fun h ↦
      hv (ball_subset_closedBall (ρ.support_eq ▸ h))
    simp only [w, hρv, zero_smul]
  set K' := e.symm '' closedBall (0 : E) (2 * r) with hK'_def
  have hK' : IsCompact K' :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hρt)
  set V := isotopyChartField I e w with hV_def
  have hV := contMDiff_isotopyChartField he hes hw (isCompact_closedBall _ _) hρt hwK
  have hVK : ∀ z ∉ K', V z = 0 := fun z hz ↦ isotopyChartField_eq_zero hwK hz
  -- Its flow, run with the time change `σ`, which is `0` before `1 / 4` and `1` after `3 / 4`.
  set X : ℝ → (z : M) → TangentSpace I z := fun _ ↦ V with hX_def
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) := hV.comp contMDiff_snd
  have hX1 := hX.of_le (m := 1) (by simp)
  have hc := isCompleteVectorField_timeDependentSuspensionField hX1 hK' fun _ z hz ↦ hVK z hz
  have hfl := contMDiff_timeDependentFlowOf hc (n := ⊤) (by simp) hX
  set σ : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 * t - 1 / 2) with hσ_def
  have hσ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ σ := contMDiff_iff_contDiff.2
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hσ0 : ∀ t, t ≤ 1 / 4 → σ t = 0 := fun t ht ↦
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hσ1 : ∀ t, 3 / 4 ≤ t → σ t = 1 := fun t ht ↦
    Real.smoothTransition.one_of_one_le (by linarith)
  set F : ℝ × M → M := fun p ↦ timeDependentFlowOf X 0 (σ p.1) p.2 with hF_def
  set Finv : ℝ × M → M := fun p ↦ timeDependentFlowOf X (σ p.1) 0 p.2 with hFinv_def
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F :=
    hfl.comp ((contMDiff_const.prodMk (hσ.comp contMDiff_fst)).prodMk contMDiff_snd)
  have hFinv : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Finv :=
    hfl.comp (((hσ.comp contMDiff_fst).prodMk contMDiff_const).prodMk contMDiff_snd)
  have hFF : ∀ p : ℝ × M, Finv (p.1, F p) = p.2 := fun p ↦ by
    simp only [F, Finv]
    rw [timeDependentFlowOf_trans hc hX1, timeDependentFlowOf_self]
  have hFF' : ∀ p : ℝ × M, F (p.1, Finv p) = p.2 := fun p ↦ by
    simp only [F, Finv]
    rw [timeDependentFlowOf_trans hc hX1, timeDependentFlowOf_self]
  have hF0 : ∀ z, F (0, z) = z := fun z ↦ by
    simp only [F]
    rw [hσ0 0 (by norm_num), timeDependentFlowOf_self]
  -- The flow line of `p` is the segment `τ ↦ e⁻¹(τ d)`, which consists of fixed points.
  have hτd : ∀ τ ∈ Ioo (-1 : ℝ) 2, τ • d ∈ ball (0 : E) r := fun τ hτ ↦ by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have : |τ| < 2 := abs_lt.2 ⟨by linarith [hτ.1], hτ.2⟩
    nlinarith [norm_nonneg d, abs_nonneg τ]
  have hτt : ∀ τ ∈ Ioo (-1 : ℝ) 2, τ • d ∈ e.target := fun τ hτ ↦
    hρt (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall (hτd τ hτ)))
  have hγ : ∀ τ ∈ Ioo (-1 : ℝ) 2, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ e.symm (s • d)) τ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X τ (e.symm (τ • d)))) := fun τ hτ ↦
    hasMFDerivAt_isotopyChartField he hes (hτt τ hτ) (by
      simp only [w, ρ.one_of_mem_closedBall (ball_subset_closedBall (hτd τ hτ)), one_smul])
  have hγ0 : e.symm ((0 : ℝ) • d) = p := by rw [zero_smul, ← hep, e.left_inv hpe]
  have hσI : ∀ t, σ t ∈ Ioo (-1 : ℝ) 2 := fun t ↦
    ⟨by linarith [Real.smoothTransition.nonneg (2 * t - 1 / 2)],
      by linarith [Real.smoothTransition.le_one (2 * t - 1 / 2)]⟩
  have hFp : ∀ t, F (t, p) = e.symm (σ t • d) := fun t ↦ by
    have h := timeDependentFlowOf_eq_of_hasMFDerivAt hX1 hγ
      (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 by norm_num) (hσI t)
    rw [hγ0] at h
    exact h
  have hFpfix : ∀ (t : ℝ) (g : G), g • F (t, p) = F (t, p) := fun t g ↦ by
    rw [hFp t]
    refine (hfix _ (e.map_target (hτt _ (hσI t)))).2 ?_ g
    rw [e.right_inv (hτt _ (hσI t))]
    exact Submodule.smul_mem _ _ hdV
  have hpFG : ∀ (t : ℝ) (g : G), F (t, g • p) = g • F (t, p) := fun t g ↦ by
    rw [hpx g, hFpfix]
  -- Outside the compact set `G K'`, the motion is the identity, hence equivariant.
  set K := (fun a : G × M ↦ a.1 • a.2) '' (univ ×ˢ K') with hK_def
  have hK : IsCompact K := (isCompact_univ.prod hK').image continuous_smul
  have hK'K : K' ⊆ K := fun z hz ↦ ⟨(1, z), ⟨trivial, hz⟩, one_smul G z⟩
  have hFout : ∀ z ∉ K', ∀ t, F (t, z) = z := fun z hz t ↦
    timeDependentFlowOf_eq_self_of_forall_eq_zero hX1 (fun _ ↦ hVK z hz) 0 (σ t)
  have hnotK : ∀ z ∉ K, ∀ g : G, g • z ∉ K' := fun z hz g hg ↦
    hz ⟨(g⁻¹, g • z), ⟨trivial, hg⟩, inv_smul_smul g z⟩
  have hKe : ∀ z ∉ K, ∀ (t : ℝ) (g : G), F (t, g • z) = g • F (t, z) := fun z hz t g ↦ by
    rw [hFout _ (hnotK z hz g), hFout _ fun h ↦ hz (hK'K h)]
  obtain ⟨Ψ, hequi, hcoin, hstat⟩ :=
    exists_equivariant_diffeotopy_of_real (J := J) hF hFinv hFF hFF' hF0 hK hKe
  refine ⟨Ψ, hequi, ⟨K, hK, fun t z hz ↦ ?_⟩, ⟨1 / 4, by norm_num, fun t ht z ↦ ?_,
    fun t ht z ↦ ?_⟩, ?_⟩
  · rw [hcoin z (hKe z hz) t]
    exact hFout z (fun h ↦ hz (hK'K h)) t
  · have hst : ∀ u ∈ Ioo (-1 : ℝ) (1 / 4), ∀ y, F (u, y) = F (0, y) := fun u hu y ↦ by
      simp only [F]
      rw [hσ0 u hu.2.le, hσ0 0 (by norm_num)]
    rw [hstat (-1) (1 / 4) 0 hst t 0 ⟨by linarith [t.2.1], ht⟩ ⟨by norm_num, by norm_num⟩ z,
      Ψ.apply_zero]
  · have hst : ∀ u ∈ Ioo (3 / 4 : ℝ) 2, ∀ y, F (u, y) = F (1, y) := fun u hu y ↦ by
      simp only [F]
      rw [hσ1 u hu.1.le, hσ1 1 (by norm_num)]
    exact hstat (3 / 4) 2 1 hst t 1 ⟨by linarith, by linarith [t.2.2]⟩
      ⟨by norm_num, by norm_num⟩ z
  · rw [hcoin p hpFG 1, Set.Icc.coe_one, hFp, hσ1 1 (by norm_num), one_smul, hd_def,
      e.left_inv hqs]

/-- **Equivariant isotopies between fixed points.** Let a compact Lie group `G` act smoothly on a
boundaryless Hausdorff manifold `M`, and let `x` and `y` be points in the same connected component
of the fixed point set `M^G`. Then there is an equivariant diffeotopy `Ψ` of `M` with
`Ψ_1(x) = y`, which is constant in `t` outside a compact set and independent of `t` for `t < ε`
and for `t > 1 - ε`, for some `ε > 0`. Bredon, *Introduction to Compact Transformation Groups*,
Corollary VI.3.2 (p. 314). -/
theorem exists_equivariant_diffeotopy_apply_eq {x y : M}
    (hy : y ∈ connectedComponentIn (fixedPoints G M) x) :
    ∃ Ψ : Diffeotopy I ∞ M,
      (∀ (t : unitInterval) (g : G) (z : M), Ψ (t, g • z) = g • Ψ (t, z)) ∧
      (∃ C : Set M, IsCompact C ∧ ∀ (t : unitInterval) (z : M), z ∉ C → Ψ (t, z) = z) ∧
      (∃ ε > (0 : ℝ), (∀ t : unitInterval, (t : ℝ) < ε → ∀ z, Ψ (t, z) = z) ∧
        ∀ t : unitInterval, 1 - ε < (t : ℝ) → ∀ z, Ψ (t, z) = Ψ (1, z)) ∧
      Ψ (1, x) = y := by
  have hx : x ∈ fixedPoints G M := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
  exact isPreconnected_connectedComponentIn.induction₂ (EquivariantlyIsotopic I G)
    (fun a ha ↦ (eventually_equivariantlyIsotopic (J := J)
      (connectedComponentIn_subset _ _ ha)).filter_mono
        (nhdsWithin_mono _ (connectedComponentIn_subset _ _)))
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) (fun _ _ _ _ h ↦ h.symm)
    (mem_connectedComponentIn hx) hy

end FixedPoints

end TopComb

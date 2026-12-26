module

public import TopComb.CarnotCaratheodory.ControlNorm
public import TopComb.CarnotCaratheodory.FinslerOn
public import TopComb.CarnotCaratheodory.ManifoldLocal
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Carnot–Carathéodory distances on manifolds

Let `M` be a manifold and let `F(x, v)` be a function on its tangent vectors with values in `[0, ∞]`
and `F(x, k v) = |k| F(x, v)`. The length of a piecewise continuously differentiable path `γ` in `M`
is the integral of `F(γ(t), γ'(t))` (`finslerManifold`). For vector fields `V i`, with `i` in a
finite type, the choice of the norm of the smallest control for `F` gives the *Carnot–Carathéodory
distance* of the fields (`mcontrolDistance`).

The theorem of Chow and Rashevsky says: if `M` is connected and if the values of the iterated Lie
brackets of the fields span the tangent space at each point, then the distances are finite
(`mcontrolDistance_ne_top`), and they induce the topology of `M` (`mcontrolHomeomorph`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 5.4.2 and
  Exercise 5.4.9.
-/

@[expose] public section

open Set Filter MeasureTheory VectorField Manifold TopComb.LengthStructures
open scoped Topology ENNReal ContDiff

namespace TopComb.CarnotCaratheodory

open LengthStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
  {γ : ℝ → M} {a b c d : ℝ}

/-! ### Piecewise continuously differentiable paths -/

variable (I) in
/-- The path `γ` on `[a, b]` in a manifold is piecewise continuously differentiable. -/
def IsPiecewiseMC1 (γ : ℝ → M) (a b : ℝ) : Prop :=
  Piecewise (fun (γ : ℝ → M) a b => ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) γ a b

theorem isPathClass_isPiecewiseMC1 : IsPathClass (IsPiecewiseMC1 I (M := M)) := by
  refine Piecewise.isPathClass (fun _ _ _ _ h e => h.congr e.symm)
    (fun _ _ _ _ => contMDiffOn_const)
    (fun _ _ _ _ _ h hac _ hdb => h.mono (Icc_subset_Icc hac hdb)) (fun γ α β c d hα h => ?_)
    fun γ c d h => ?_
  · refine h.comp (f := fun t => α * t + β)
      (contMDiff_iff_contDiff.2 (by fun_prop)).contMDiffOn fun t ht => ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left ht.1 hα.le
      linarith
    · have := mul_le_mul_of_nonneg_left ht.2 hα.le
      linarith
  · exact h.comp (f := fun t => -t) (contMDiff_iff_contDiff.2 (by fun_prop)).contMDiffOn
      fun t ht => ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩

theorem IsPiecewiseMC1.continuousOn (h : IsPiecewiseMC1 I γ a b) : ContinuousOn γ (Icc a b) :=
  Piecewise.continuousOn (fun _ _ _ h => h.continuousOn) h

/-! ### The length structure -/

variable (I) in
/-- The velocity vector of the path `γ` at the time `t`. -/
noncomputable def velocity (γ : ℝ → M) (t : ℝ) : TangentSpace I (γ t) :=
  mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)

/-- Paths that agree near `t` have the same velocity vector at `t`. -/
theorem velocity_congr {δ : ℝ → M} {t : ℝ} (h : γ =ᶠ[𝓝 t] δ) :
    (⟨γ t, velocity I γ t⟩ : TangentBundle I M) = ⟨δ t, velocity I δ t⟩ := by
  refine Bundle.TotalSpace.ext h.self_of_nhds (heq_of_eq ?_)
  exact DFunLike.congr_fun (F := ℝ →L[ℝ] E) h.mfderiv_eq (1 : ℝ)

/-- The velocity of the path `t ↦ γ (α t + β)`. -/
theorem velocity_comp_affine (γ : ℝ → M) {α : ℝ} (hα : α ≠ 0) (β t : ℝ) :
    velocity I (fun t => γ (α * t + β)) t = α • velocity I γ (α * t + β) := by
  have hd : HasDerivAt (fun t : ℝ => α * t + β) α t := by
    simpa using ((hasDerivAt_id t).const_mul α).add_const β
  by_cases h : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (α * t + β)
  · have h1 := (h.hasMFDerivAt.comp t hd.hasFDerivAt.hasMFDerivAt).mfderiv
    have h2 : mfderiv 𝓘(ℝ, ℝ) I γ (α * t + β) ((1 : ℝ) • α) = α • velocity I γ (α * t + β) := by
      have h3 (W : Type _) [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (L : ℝ →L[ℝ] W) :
          L ((1 : ℝ) • α) = α • L 1 := by
        rw [← map_smul]
        congr 1
        simp
      exact h3 _ _
    exact (DFunLike.congr_fun h1 (1 : ℝ)).trans h2
  · have h1 : ¬MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t => γ (α * t + β)) t := by
      intro h1
      -- Compose with the inverse affine map.
      have hd' : HasDerivAt (fun s : ℝ => α⁻¹ * (s - β)) α⁻¹ (α * t + β) := by
        simpa using ((hasDerivAt_id (α * t + β)).sub_const β).const_mul α⁻¹
      have e1 : α⁻¹ * (α * t + β - β) = t := by field_simp; ring
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) I ((fun t => γ (α * t + β)) ∘ fun s => α⁻¹ * (s - β))
          (α * t + β) :=
        MDifferentiableAt.comp (I' := 𝓘(ℝ, ℝ)) _ (by rwa [e1])
          hd'.differentiableAt.mdifferentiableAt
      refine h (h2.congr_of_eventuallyEq (.of_forall fun s => ?_))
      simp only [Function.comp_apply]
      congr 1
      field_simp
      ring
    rw [velocity, velocity, mfderiv_zero_of_not_mdifferentiableAt h1,
      mfderiv_zero_of_not_mdifferentiableAt h]
    exact (smul_zero α).symm

variable {F : (x : M) → TangentSpace I x → ℝ≥0∞}

/-- **Affine changes of the variable** in the integral of `F(γ, γ')`. -/
theorem lintegral_velocity_image_affine (hF : ∀ x (k : ℝ) v, F x (k • v) = ‖k‖ₑ * F x v)
    (γ : ℝ → M) {α : ℝ} (hα : α ≠ 0) (β : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ t in (fun t => α * t + β) '' s, F (γ t) (velocity I γ t) =
      ∫⁻ t in s, F (γ (α * t + β)) (velocity I (fun t => γ (α * t + β)) t) := by
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun _ => α) hs (fun t _ => by
    simpa using (((hasDerivAt_id t).const_mul α).add_const β).hasDerivWithinAt)
    (fun p _ q _ h => mul_left_cancel₀ hα (add_right_cancel h))]
  refine lintegral_congr fun t => ?_
  rw [velocity_comp_affine γ hα, hF, Real.eNorm_eq_ofReal_abs]

variable (I) in
/-- **The Finsler length structure on a manifold.** For a function `F` on the tangent vectors with
`F(x, k v) = |k| F(x, v)` the length of a piecewise continuously differentiable path `γ` is the
integral of `F(γ(t), γ'(t))`. -/
noncomputable def finslerManifold (F : (x : M) → TangentSpace I x → ℝ≥0∞)
    (hF : ∀ x (k : ℝ) v, F x (k • v) = ‖k‖ₑ * F x v) : LengthStructure M where
  Adm := IsPiecewiseMC1 I
  len γ a b := ∫⁻ t in Ioc a b, F (γ t) (velocity I γ t)
  le_of_adm h := h.le
  continuousOn_of_adm h := h.continuousOn
  adm_congr := isPathClass_isPiecewiseMC1.congr
  len_congr {γ δ a b} _ e := by
    refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
    filter_upwards [volume.ae_ne b] with t htb ht
    have h1 : γ =ᶠ[𝓝 t] δ :=
      e.eventuallyEq_of_mem (Icc_mem_nhds ht.1 (ht.2.lt_of_ne htb))
    exact congrArg (fun p : TangentBundle I M => F p.1 p.2) (velocity_congr h1)
  adm_const := isPathClass_isPiecewiseMC1.const
  len_const x a b _ := by
    have h0 : F x 0 = 0 := by simpa using hF x 0 0
    have h1 (t : ℝ) : velocity I (fun _ : ℝ => x) t = 0 := by
      simp only [velocity, mfderiv_const]
      rfl
    simp [h0, h1]
  adm_mono := isPathClass_isPiecewiseMC1.mono
  adm_trans := isPathClass_isPiecewiseMC1.trans
  adm_comp_affine := isPathClass_isPiecewiseMC1.comp_affine
  adm_comp_neg := isPathClass_isPiecewiseMC1.comp_neg
  len_add_len _ hab hbc := by
    rw [← Ioc_union_Ioc_eq_Ioc hab hbc,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  continuousOn_len _ hfin := continuousOn_lintegral_Ioc hfin
  len_comp_affine {γ α β c d} hα _ := by
    rw [← lintegral_velocity_image_affine hF γ hα.ne' β measurableSet_Ioc]
    congr 2
    ext t
    refine ⟨?_, fun ht => ⟨(t - β) / α, ⟨?_, ?_⟩, by field_simp; ring⟩⟩
    · rintro ⟨s, hs, rfl⟩
      have h1 := mul_lt_mul_of_pos_left hs.1 hα
      have h2 := mul_le_mul_of_nonneg_left hs.2 hα.le
      exact ⟨by linarith, by linarith⟩
    · rw [lt_div_iff₀ hα]
      linarith [ht.1]
    · rw [div_le_iff₀ hα]
      linarith [ht.2]
  len_comp_neg {γ c d} _ := by
    have h := lintegral_velocity_image_affine hF γ (neg_ne_zero.2 one_ne_zero) 0
      (measurableSet_Ioc (a := c) (b := d))
    have e : (fun t => γ (-1 * t + 0)) = fun t => γ (-t) := by
      ext t
      simp
    have h' := congrArg (fun δ : ℝ → M => ∫⁻ t in Ioc c d, F (δ t) (velocity I δ t)) e
    refine h'.symm.trans (h.symm.trans ?_)
    simp only [neg_mul, one_mul, add_zero]
    rw [image_neg_eq_neg, neg_Ioc]
    exact setLIntegral_congr Ico_ae_eq_Ioc

variable {hF : ∀ x (k : ℝ) v, F x (k • v) = ‖k‖ₑ * F x v}

theorem finslerManifold_adm_iff : (finslerManifold I F hF).Adm γ a b ↔ IsPiecewiseMC1 I γ a b :=
  Iff.rfl

theorem finslerManifold_len :
    (finslerManifold I F hF).len γ a b = ∫⁻ t in Ioc a b, F (γ t) (velocity I γ t) := rfl

/-- A piecewise continuously differentiable path is differentiable at almost all times. -/
theorem IsPiecewiseMC1.ae_mdifferentiableAt (h : IsPiecewiseMC1 I γ a b) :
    ∀ᵐ t, t ∈ Ioc a b → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := by
  induction h with
  | @of a b hab h =>
    filter_upwards [volume.ae_ne b] with t htb ht
    exact (h.mdifferentiableOn one_ne_zero t (Ioc_subset_Icc_self ht)).mdifferentiableAt
      (Icc_mem_nhds ht.1 (ht.2.lt_of_ne htb))
  | @trans a c b h h' ih ih' =>
    filter_upwards [ih, ih'] with t h1 h2 ht
    rcases le_total t c with htc | htc
    · exact h1 ⟨ht.1, htc⟩
    · rcases htc.eq_or_lt with rfl | htc
      · exact h1 ⟨ht.1, le_rfl⟩
      · exact h2 ⟨htc, ht.2⟩

/-- The image of a piecewise continuously differentiable path under a chart. -/
theorem IsPiecewiseMC1.comp_extChartAt [IsManifold I 1 M] (h : IsPiecewiseMC1 I γ a b) (x : M)
    (hs : MapsTo γ (Icc a b) (extChartAt I x).source) :
    IsPiecewiseC1 (extChartAt I x ∘ γ) a b := by
  induction h with
  | @of a b hab h =>
    refine .of hab (contMDiffOn_iff_contDiffOn.1 ?_)
    exact (contMDiffOn_extChartAt (n := 1)).comp h fun t ht => by simpa using hs ht
  | trans h h' ih ih' =>
    exact .trans (ih (hs.mono_left (Icc_subset_Icc le_rfl h'.le)))
      (ih' (hs.mono_left (Icc_subset_Icc h.le le_rfl)))

variable (I) in
/-- The coordinate vector of the tangent vector `v` at `y` in the chart at `x`. -/
noncomputable def chartVector (x y : M) (v : TangentSpace I y) : E :=
  mfderiv I 𝓘(ℝ, E) (extChartAt I x) y v

/-- The derivative of a path in a chart is the coordinate vector of the velocity. -/
theorem deriv_extChartAt_comp [IsManifold I 1 M] {x : M} {t : ℝ}
    (h : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hx : γ t ∈ (extChartAt I x).source) :
    deriv (extChartAt I x ∘ γ) t = chartVector I x (γ t) (velocity I γ t) := by
  have h1 : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x) (γ t) :=
    mdifferentiableAt_extChartAt (by simpa using hx)
  let L : ℝ →L[ℝ] E :=
    (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) I γ t)
  have h2 : HasFDerivAt (extChartAt I x ∘ γ) L t :=
    hasMFDerivAt_iff_hasFDerivAt.1 (h1.hasMFDerivAt.comp t h.hasMFDerivAt)
  exact h2.hasDerivAt.deriv

/-- **Compatibility with the topology.** The length structure is compatible with the topology if `F`
is bounded from below, near each point `x`, by a positive multiple of the norm of the coordinate
vectors in the chart at `x`. -/
theorem isCompatible_finslerManifold [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    [IsManifold I 1 M]
    (h : ∀ x, ∃ c > 0, ∀ᶠ y in 𝓝 x, ∀ v,
      c * ‖chartVector I x y v‖ₑ ≤ F y v) :
    (finslerManifold I F hF).IsCompatible := by
  have := FiniteDimensional.proper ℝ E
  intro x U hU
  obtain ⟨c, hc, h⟩ := h x
  set φ := extChartAt I x
  have hT : IsOpen φ.target := isOpen_extChartAt_target x
  -- A ball about `φ x` whose preimage is contained in `U` and in the set with the bound.
  have hN : ∀ᶠ z in 𝓝 (φ x), φ.symm z ∈ U ∧ ∀ v,
      c * ‖chartVector I x (φ.symm z) v‖ₑ ≤ F (φ.symm z) v := by
    have h1 : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
      have := continuousAt_extChartAt_symm (I := I) x
      rwa [ContinuousAt, extChartAt_to_inv] at this
    exact h1.eventually (Filter.Eventually.and hU h)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem hN (hT.mem_nhds (mem_extChartAt_target x)))
  have hK : IsClosed (φ.symm '' Metric.closedBall (φ x) r) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm x).mono fun z hz => (hball hz).2)).isClosed
  let W : Set M := φ.source ∩ φ ⁻¹' Metric.ball (φ x) r
  have hW : IsOpen W := (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) Metric.isOpen_ball
  have hWK : W ⊆ φ.symm '' Metric.closedBall (φ x) r := fun y hy =>
    ⟨φ y, Metric.ball_subset_closedBall hy.2, φ.left_inv hy.1⟩
  refine ⟨c * ENNReal.ofReal r, ENNReal.mul_pos hc.ne' (ENNReal.ofReal_pos.2 hr).ne',
    fun γ a b hγ hx hb => ?_⟩
  have hab := hγ.le
  have hγW (y : M) (hy : y ∈ W) : y ∈ U ∧ ∀ v, c * ‖chartVector I x y v‖ₑ ≤ F y v := by
    have := (hball (Metric.ball_subset_closedBall hy.2)).1
    rwa [mem_ofPred_eq, φ.left_inv hy.1] at this
  -- The first parameter `T` for which the path is not in `W`.
  have hS : IsCompact (Icc a b ∩ γ ⁻¹' Wᶜ) := isCompact_Icc.of_isClosed_subset
    (hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hW.isClosed_compl) inter_subset_left
  obtain ⟨T, ⟨hT, hTW⟩, hmin⟩ := hS.exists_isLeast
    ⟨b, right_mem_Icc.2 hab, fun h => hb (hγW _ h).1⟩
  have hin (t : ℝ) (ht : t ∈ Icc a T) (htT : t ≠ T) : γ t ∈ W := by
    by_contra hle
    exact htT (le_antisymm ht.2 (hmin ⟨⟨ht.1, ht.2.trans hT.2⟩, hle⟩))
  have haW : γ a ∈ W := by
    rw [hx]
    exact ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩
  have haT : a < T := hT.1.lt_of_ne fun h => hTW (h ▸ haW)
  have hTK : γ T ∈ φ.symm '' Metric.closedBall (φ x) r := by
    have h1 : T ∈ closure (Ico a T) := by
      rw [closure_Ico haT.ne]
      exact right_mem_Icc.2 haT.le
    have h2 : ContinuousWithinAt γ (Ico a T) T :=
      (hγ.continuousOn T hT).mono fun t ht => ⟨ht.1, ht.2.le.trans hT.2⟩
    exact hK.closure_subset (h2.mem_closure h1 fun t ht =>
      hWK (hin t ⟨ht.1, ht.2.le⟩ ht.2.ne))
  have hTs : γ T ∈ φ.source := by
    obtain ⟨z, hz, hz'⟩ := hTK
    exact hz' ▸ φ.map_target (hball hz).2
  have hmaps : MapsTo γ (Icc a T) φ.source := fun t ht => by
    by_cases htT : t = T
    · exact htT ▸ hTs
    · exact (hin t ht htT).1
  have hγT : IsPiecewiseMC1 I γ a T := isPathClass_isPiecewiseMC1.mono hγ le_rfl hT.1 hT.2
  have h1 : ENNReal.ofReal r ≤ ∫⁻ t in Ioc a T, ‖deriv (φ ∘ γ) t‖ₑ := by
    rw [← (hγT.comp_extChartAt x hmaps).eVariationOn_eq]
    refine le_trans ?_
      (eVariationOn.edist_le (φ ∘ γ) (right_mem_Icc.2 hT.1) (left_mem_Icc.2 hT.1))
    rw [Function.comp_apply, Function.comp_apply, hx, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    exact hTW ⟨hTs, Metric.mem_ball.2 (not_le.1 hlt)⟩
  calc c * ENNReal.ofReal r ≤ c * ∫⁻ t in Ioc a T, ‖deriv (φ ∘ γ) t‖ₑ := by gcongr
    _ ≤ ∫⁻ t in Ioc a T, c * ‖deriv (φ ∘ γ) t‖ₑ := lintegral_const_mul_le _ _
    _ ≤ ∫⁻ t in Ioc a T, F (γ t) (velocity I γ t) := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2 ?_)
        filter_upwards [volume.ae_ne T, hγT.ae_mdifferentiableAt] with t htT htd ht
        rw [deriv_extChartAt_comp (htd ht) (hmaps (Ioc_subset_Icc_self ht))]
        exact (hγW _ (hin t (Ioc_subset_Icc_self ht) htT)).2 _
    _ ≤ ∫⁻ t in Ioc a b, F (γ t) (velocity I γ t) := lintegral_mono_set (Ioc_subset_Ioc_right hT.2)

/-! ### The theorem of Chow and Rashevsky -/

section Chow

variable [IsManifold I ∞ M]

/-- The coordinate vectors of a field of class `C^n` in the chart at `x` are functions of
class `C^n` of the coordinates. -/
theorem contDiffOn_chartVector [CompleteSpace E] [I.Boundaryless] {n : ℕ∞}
    {X : (x : M) → TangentSpace I x} (hX : CMDiff n (T% X)) (x : M) :
    ContDiffOn ℝ n (fun z => chartVector I x ((extChartAt I x).symm z)
      (X ((extChartAt I x).symm z))) (extChartAt I x).target := by
  have hT : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  intro z hz
  have hinv (w : E) (hw : w ∈ (extChartAt I x).target) :
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm w).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) hw
    rwa [I.range_eq_univ, mfderivWithin_univ] at h
  have h1 : CMDiffAt n (T% (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm X)) z :=
    ContMDiffAt.mpullback_vectorField_preimage (n := ∞) (hX _)
      ((contMDiffOn_extChartAt_symm x).contMDiffAt (hT.mem_nhds hz)) (hinv z hz)
      (by exact_mod_cast le_top)
  refine ContDiffAt.contDiffWithinAt
    ((contMDiffAt_vectorSpace_iff_contDiffAt.1 h1).congr_of_eventuallyEq ?_)
  filter_upwards [hT.mem_nhds hz] with w hw
  have h2 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I) hw
  rw [I.range_eq_univ, mfderivWithin_univ] at h2
  obtain ⟨e, he⟩ := hinv w hw
  rw [mpullback_apply, ← he, ContinuousLinearMap.inverse_equiv]
  rw [← he] at h2
  refine e.injective ((DFunLike.congr_fun h2 (X ((extChartAt I x).symm w))).trans ?_)
  exact (e.apply_symm_apply _).symm

omit [IsManifold I ∞ M] in
/-- The velocity of an integral curve. -/
theorem velocity_of_hasMFDerivAt {v : TangentSpace I (γ a)}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) I γ a ((1 : ℝ →L[ℝ] ℝ).smulRight v)) : velocity I γ a = v := by
  rw [velocity, h.mfderiv]
  exact one_smul ℝ v

/-- An integral curve in the domain of a chart of a field of class `C¹` is continuously
differentiable. -/
theorem isPiecewiseMC1_of_hasMFDerivAt [CompleteSpace E] [I.Boundaryless]
    {X : (x : M) → TangentSpace I x} (hX : CMDiff 1 (T% X)) (x : M) (hab : a ≤ b)
    (h : ∀ s ∈ Icc a b, HasMFDerivAt 𝓘(ℝ, ℝ) I γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ s))) ∧
      γ s ∈ (extChartAt I x).source) : IsPiecewiseMC1 I γ a b := by
  refine .of hab ?_
  have h1 : ContDiffOn ℝ 1 (extChartAt I x ∘ γ) (Icc a b) := by
    refine contDiffOn_one_of_hasDerivAt
      (contDiffOn_chartVector (n := 1) hX x).continuousOn fun s hs => ?_
    obtain ⟨h2, h3⟩ := h s hs
    have h4 := deriv_extChartAt_comp h2.mdifferentiableAt h3
    have h5 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (extChartAt I x ∘ γ) s :=
      (mdifferentiableAt_extChartAt (by simpa using h3)).comp s h2.mdifferentiableAt
    rw [velocity_of_hasMFDerivAt h2] at h4
    refine ⟨?_, (extChartAt I x).map_source h3⟩
    have h6 := h5.differentiableAt.hasDerivAt
    rw [h4] at h6
    rwa [Function.comp_apply, (extChartAt I x).left_inv h3]
  have h2 : CMDiff[Icc a b] 1 ((extChartAt I x).symm ∘ (extChartAt I x ∘ γ)) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).of_le (by simp)).comp
      (contMDiffOn_iff_contDiffOn.2 h1) fun s hs => (extChartAt I x).map_source (h s hs).2
  exact h2.congr fun s hs => ((extChartAt I x).left_inv (h s hs).2).symm

variable {V : ι → (x : M) → TangentSpace I x}

/-- **The theorem of Chow and Rashevsky on manifolds**, general form. Let the iterated brackets of
the fields `V i` of class `C²` span the tangent space at each point of the smooth manifold `M` of
finite dimension without boundary, and let `F(x, V i x)` be locally bounded for each `i`. Then the
distance of the length structure `finslerManifold I F hF` is continuous for the topology of `M`. -/
theorem continuous_toSpace_finslerManifold [FiniteDimensional ℝ E] [I.Boundaryless]
    (hV : ∀ i, CMDiff 2 (T% (V i))) (hspan : IsMBracketGenerating I V)
    (hb : ∀ i a, ∃ C ≠ (∞ : ℝ≥0∞), ∀ᶠ x in 𝓝 a, F x (V i x) ≤ C) :
    Continuous (finslerManifold I F hF).toSpace := by
  have := FiniteDimensional.completeSpace ℝ E
  refine continuous_toSpace_iff.2 fun p ε hε => ?_
  refine eventually_lt_of_isMBracketGenerating (pathEDist_triangle _) (pathEDist_comm _)
    (pathEDist_self _) hV hspan (fun i a ε hε => ?_) p hε
  obtain ⟨C, hC, h⟩ := hb i a
  obtain ⟨τ, hτ, hτC⟩ : ∃ τ > 0, C * ENNReal.ofReal τ < ε := by
    have h1 : Tendsto (fun τ : ℝ => C * ENNReal.ofReal τ) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun τ : ℝ => C * ENNReal.ofReal τ) (𝓝 0) (𝓝 (C * ENNReal.ofReal 0)) :=
        ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.tendsto 0) (.inr hC)
      simpa using h2.mono_left nhdsWithin_le_nhds
    obtain ⟨τ, h2, h3⟩ := ((h1.eventually_lt_const hε).and self_mem_nhdsWithin).exists
    exact ⟨τ, h3, h2⟩
  have key (γ : ℝ → M) (c d : ℝ) (hcd : c ≤ d) (hγ : ∀ s ∈ Icc c d, HasMFDerivAt 𝓘(ℝ, ℝ) I γ s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V i (γ s))) ∧ γ s ∈ {x | F x (V i x) ≤ C} ∩
        (extChartAt I a).source) :
      (finslerManifold I F hF).pathEDist (γ c) (γ d) ≤ C * ENNReal.ofReal (d - c) := by
    refine (pathEDist_le_len (finslerManifold_adm_iff.2 (isPiecewiseMC1_of_hasMFDerivAt
      ((hV i).of_le (by norm_num)) a hcd fun s hs => ⟨(hγ s hs).1, (hγ s hs).2.2⟩))).trans ?_
    calc ∫⁻ s in Ioc c d, F (γ s) (velocity I γ s) ≤ ∫⁻ _ in Ioc c d, C := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          rw [velocity_of_hasMFDerivAt (hγ s (Ioc_subset_Icc_self hs)).1]
          exact (hγ s (Ioc_subset_Icc_self hs)).2.1
      _ = C * ENNReal.ofReal (d - c) := by simp
  refine ⟨_, inter_mem h (extChartAt_source_mem_nhds (I := I) a), τ, hτ, fun γ t ht hγ => ?_⟩
  refine lt_of_le_of_lt ?_ hτC
  rcases le_total 0 t with h1 | h1
  · rw [uIcc_of_le h1] at hγ
    refine (key γ 0 t h1 hγ).trans ?_
    rw [abs_of_nonneg h1] at ht
    gcongr
    linarith
  · rw [uIcc_of_ge h1] at hγ
    rw [pathEDist_comm]
    refine (key γ t 0 h1 hγ).trans ?_
    rw [abs_of_nonpos h1] at ht
    gcongr
    linarith

/-! ### Vector fields -/

section Fields

variable [Fintype ι]

variable (I) in
/-- **The Carnot–Carathéodory length structure** of the vector fields `V i` on the manifold `M`: the
length of a piecewise continuously differentiable path is the integral of the Euclidean norm of the
smallest control with `γ' = Σ uᵢ Vᵢ(γ)`. -/
noncomputable def mcontrolStructure (V : ι → (x : M) → TangentSpace I x) : LengthStructure M :=
  finslerManifold I (fun x v => combinationNorm (fun i => V i x) v) fun _ k v =>
    combinationNorm_smul _ k v

variable (I) in
/-- **The Carnot–Carathéodory distance** of the vector fields `V i` on the manifold `M`, with values
in `[0, ∞]`. The type `(mcontrolStructure I V).Space` is `M` with this distance. -/
noncomputable def mcontrolDistance (V : ι → (x : M) → TangentSpace I x) (x y : M) : ℝ≥0∞ :=
  (mcontrolStructure I V).pathEDist x y

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- The Carnot–Carathéodory length structure of continuously differentiable fields is compatible
with the topology. -/
theorem isCompatible_mcontrolStructure [T2Space M] (hV : ∀ i, CMDiff 1 (T% (V i))) :
    (mcontrolStructure I V).IsCompatible := by
  have := FiniteDimensional.completeSpace ℝ E
  refine isCompatible_finslerManifold fun x => ?_
  -- The coordinate vectors of the fields in the chart at `x`.
  let w : M → ι → E := fun y i => chartVector I x y (V i y)
  have hc : ContinuousAt (fun y => ∑ i, ‖w y i‖ₑ) x := by
    refine tendsto_finsetSum _ fun i _ => ContinuousAt.eNorm ?_
    have h1 := (contDiffOn_chartVector (n := 1) (hV i) x).continuousOn.continuousAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
    refine (h1.comp (continuousAt_extChartAt x)).congr ?_
    filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
    exact congrArg (fun q => chartVector I x q (V i q)) ((extChartAt I x).left_inv hy)
  have hC0 : ∑ i, ‖w x i‖ₑ + 1 ≠ 0 := by simp
  have hC : ∑ i, ‖w x i‖ₑ + 1 ≠ (∞ : ℝ≥0∞) := by simp
  refine ⟨(∑ i, ‖w x i‖ₑ + 1)⁻¹, by simp, ?_⟩
  filter_upwards [hc.eventually_lt_const (ENNReal.lt_add_right (by simp) one_ne_zero)] with y hy v
  rw [ENNReal.inv_mul_le_iff hC0 hC]
  by_cases hv : combinationNorm (fun i => V i y) v = (∞ : ℝ≥0∞)
  · rw [hv, ENNReal.mul_top hC0]
    exact le_top
  · obtain ⟨u, hu, hu'⟩ := exists_enorm_eq_combinationNorm hv
    have h2 : chartVector I x y v = controlMap (fun i (_ : E) => w y i) 0 u := by
      rw [← hu, controlMap_apply]
      simp only [chartVector, w]
      exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
    rw [← hu', h2]
    exact (enorm_controlMap_apply_le _ _ _).trans (by gcongr)

/-- **The theorem of Chow and Rashevsky on manifolds**, continuity of the distance. -/
theorem continuous_toSpace_mcontrolStructure (hV : ∀ i, CMDiff 2 (T% (V i)))
    (hspan : IsMBracketGenerating I V) : Continuous (mcontrolStructure I V).toSpace :=
  continuous_toSpace_finslerManifold hV hspan fun i _ =>
    ⟨1, ENNReal.one_ne_top, .of_forall fun x => combinationNorm_self_le (fun i => V i x) i⟩

/-- **The theorem of Chow and Rashevsky on manifolds** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Section 5.4.2 and Exercise 5.4.9). Let `M` be a connected smooth manifold
of finite dimension without boundary, and let the values of the iterated Lie brackets of the fields
`V i` of class `C²` span the tangent space at each point. Then the Carnot–Carathéodory distances are
finite. -/
theorem mcontrolDistance_ne_top [PreconnectedSpace M] (hV : ∀ i, CMDiff 2 (T% (V i)))
    (hspan : IsMBracketGenerating I V) (x y : M) : mcontrolDistance I V x y ≠ (∞ : ℝ≥0∞) :=
  pathEDist_ne_top_of_continuous_toSpace (continuous_toSpace_mcontrolStructure hV hspan) x y

/-- **The theorem of Chow and Rashevsky on manifolds**, topology of the distance: the
Carnot–Carathéodory distance of a bracket generating family of fields of class `C²` induces the
topology of the manifold. -/
noncomputable def mcontrolHomeomorph [T2Space M] (hV : ∀ i, CMDiff 2 (T% (V i)))
    (hspan : IsMBracketGenerating I V) : M ≃ₜ (mcontrolStructure I V).Space :=
  LengthStructure.homeomorph
    (isCompatible_mcontrolStructure fun i => (hV i).of_le (by norm_num))
    (continuous_toSpace_mcontrolStructure hV hspan)

end Fields

end Chow

end TopComb.CarnotCaratheodory

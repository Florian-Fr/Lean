module

public import TopComb.LengthStructures.Finsler
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
public import TopComb.HeisenbergGroup.ShortestPaths
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import TopComb.CarnotCaratheodory.Curves
import TopComb.MetricCurves.FinslerLength
import TauCeti.Analysis.Green.Jordan
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Connections with a line as fibre: lifts, holonomy and curvature

Let `α` be a `1`-form on a normed space `E`, a continuous map `E → E →L[ℝ] ℝ`. The hyperplanes
`{(v, s) | s = α x v}` at the points `(x, z)` of `E × ℝ` form a distribution that is transversal to
the fibres `{x} × ℝ` and invariant under the translations of the fibres. A curve `Γ` in `E × ℝ` is
*horizontal* if its velocity lies in the distribution at almost all times. For `E = ℂ` and
`α = x dy` (`areaConnection`) this is the distribution of the Heisenberg group in the coordinates
`(x, y, z)`.

* `IsHorizontalLift`: `Γ` is a horizontal piecewise `C¹` lift of `γ`. Every piecewise `C¹` curve has
  exactly one lift for every initial point in the fibre (`isHorizontalLift_horizontalLift`,
  `IsHorizontalLift.eqOn`).
* `holonomy α γ a b`: the map of the fibre over `γ a` to the fibre over `γ b` along the lifts
  (`IsHorizontalLift.holonomy_eq`). It is the translation by the integral `transport α γ a b` of `α`
  along `γ`, hence a diffeomorphism.
* `holonomyGroup α p`: the maps of the loops at `p` form a group; concatenation of paths corresponds
  to composition (`holonomy_trans`).
* `exists_horizontal_iff`: two points can be joined by a horizontal curve if and only if a path in
  the base has a suitable holonomy; `forall_joined_iff`: any two points can be joined if and only if
  the holonomy group at one point acts transitively on the fibre.
* `curvature α`: the `2`-form `dα`. The vertical component of the Lie bracket of the horizontal
  lifts of two vector fields is `curvature α x (X x) (Y x)` (`vertical_lieBracket_horizontalField`).
* `transport_eq_integral_curvature`: the holonomy of a simple closed plane curve is the translation
  by the integral of the curvature over the region that the curve bounds.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 5.4.3.
-/

@[expose] public section

open Set MeasureTheory TauCeti Complex TopComb.CarnotCaratheodory TopComb.LengthStructures
open scoped Topology ComplexConjugate

namespace TopComb.HeisenbergGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : E → E →L[ℝ] ℝ} {γ : ℝ → E}
  {a b c : ℝ}

/-! ### The integral of the form along a curve -/

/-- The integral of the form `α` along the curve `γ` on `[a, b]`. -/
noncomputable def transport (α : E → E →L[ℝ] ℝ) (γ : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, α (γ t) (deriv γ t)

@[simp] theorem transport_self (α : E → E →L[ℝ] ℝ) (γ : ℝ → E) (a : ℝ) : transport α γ a a = 0 :=
  intervalIntegral.integral_same

theorem intervalIntegrable_transport (hα : Continuous α) (hγ : IsPiecewiseC1 γ a b) :
    IntervalIntegrable (fun t => α (γ t) (deriv γ t)) volume a b := by
  induction hγ with
  | @of a b hab h =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact IntervalIntegrable.refl
    have h1 : ContinuousOn (fun t => α (γ t) (derivWithin γ (Icc a b) t)) (Icc a b) :=
      (hα.comp_continuousOn h.continuousOn).clm_apply
        (h.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl)
    refine (h1.intervalIntegrable_of_Icc hab).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
    filter_upwards [volume.ae_ne b] with t htb ht
    rw [uIoc_of_le hab] at ht
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.lt_of_ne htb))]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem transport_add (hα : Continuous α) (h1 : IsPiecewiseC1 γ a b) (h2 : IsPiecewiseC1 γ b c) :
    transport α γ a b + transport α γ b c = transport α γ a c :=
  intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_transport hα h1)
    (intervalIntegrable_transport hα h2)

/-- The integral depends only on the curve on the interval. -/
theorem transport_congr {δ : ℝ → E} (hab : a ≤ b) (h : EqOn γ δ (Icc a b)) :
    transport α γ a b = transport α δ a b := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [volume.ae_ne b] with t htb ht
  rw [uIoc_of_le hab] at ht
  have h1 : γ =ᶠ[𝓝 t] δ :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 (ht.2.lt_of_ne htb)) h
  rw [h1.deriv_eq, h (Ioc_subset_Icc_self ht)]

/-- An affine change of the parameter does not change the integral. -/
theorem transport_comp_affine (α : E → E →L[ℝ] ℝ) (γ : ℝ → E) (k m a b : ℝ) :
    transport α (fun t => γ (k * t + m)) a b = transport α γ (k * a + m) (k * b + m) := by
  have h (t : ℝ) : deriv (fun t => γ (k * t + m)) t = k • deriv γ (k * t + m) := by
    have h1 := deriv_comp_mul_left k (fun s => γ (s + m)) t
    rwa [deriv_comp_add_const] at h1
  rw [transport, transport, ← intervalIntegral.mul_integral_comp_mul_add,
    ← intervalIntegral.integral_const_mul]
  simp only [h, map_smul, smul_eq_mul]

theorem transport_comp_neg (α : E → E →L[ℝ] ℝ) (γ : ℝ → E) (a b : ℝ) :
    transport α (fun t => γ (-t)) a b = -transport α γ (-b) (-a) := by
  have h := transport_comp_affine α γ (-1) 0 a b
  simp only [neg_mul, one_mul, add_zero] at h
  rw [h, transport, transport, intervalIntegral.integral_symm]

/-! ### Horizontal lifts -/

/-- **Horizontal lifts**: `Γ` is a piecewise `C¹` curve in `E × ℝ` over the curve `γ` in `E`, and
its velocity vectors `(v, s)` satisfy `s = α x v` at almost all times. -/
structure IsHorizontalLift (α : E → E →L[ℝ] ℝ) (Γ : ℝ → E × ℝ) (γ : ℝ → E) (a b : ℝ) : Prop where
  /-- The lift is piecewise `C¹`. -/
  isPiecewiseC1 : IsPiecewiseC1 Γ a b
  /-- The lift lies over the curve. -/
  fst_eq : ∀ t ∈ Icc a b, (Γ t).1 = γ t
  /-- The lift is tangent to the distribution. -/
  horizontal : ∀ᵐ t, t ∈ Ioc a b → (deriv Γ t).2 = α (Γ t).1 (deriv Γ t).1

/-- The curve over `γ` that starts at the time `a` at the point `z` of the fibre. -/
noncomputable def horizontalLift (α : E → E →L[ℝ] ℝ) (γ : ℝ → E) (a z : ℝ) (t : ℝ) : E × ℝ :=
  (γ t, z + transport α γ a t)

private theorem isPiecewiseC1_horizontalLift (hα : Continuous α) (hγ : IsPiecewiseC1 γ a b) :
    ∀ z, IsPiecewiseC1 (horizontalLift α γ a z) a b := by
  induction hγ with
  | @of a b hab h =>
    intro z
    refine .of hab (h.prodMk (contDiffOn_const.add ?_))
    rcases hab.eq_or_lt with rfl | hlt
    · rw [Icc_self]
      exact fun x hx => by
        rw [mem_singleton_iff.1 hx]
        exact contDiffWithinAt_singleton
    set g : ℝ → ℝ := fun t => α (γ t) (derivWithin γ (Icc a b) t) with hg
    have h1 : ContinuousOn g (Icc a b) := (hα.comp_continuousOn h.continuousOn).clm_apply
      (h.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl)
    set G : ℝ → ℝ := IccExtend hab ((Icc a b).domRestrict g) with hG
    have h2 : Continuous G := h1.domRestrict.Icc_extend'
    have h3 : ContDiff ℝ 1 fun t => ∫ s in a..t, G s := by
      have h4 (t : ℝ) := (h2.integral_hasStrictDerivAt a t).hasDerivAt
      refine contDiff_one_iff_deriv.2 ⟨fun t => (h4 t).differentiableAt, ?_⟩
      rwa [show deriv (fun t => ∫ s in a..t, G s) = G from funext fun t => (h4 t).deriv]
    refine h3.contDiffOn.congr fun t ht => ?_
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne b] with s hsb hs
    rw [uIoc_of_le ht.1] at hs
    have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [hG, IccExtend_of_mem _ _ hs']
    simp only [domRestrict_apply, hg]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 (hs'.2.lt_of_ne hsb))]
  | @trans a b c h1 h2 ih1 ih2 =>
    intro z
    refine isPathClass_isPiecewiseC1.trans (ih1 z) (isPathClass_isPiecewiseC1.congr
      (ih2 (z + transport α γ a b)) fun t ht => ?_)
    have h3 := isPathClass_isPiecewiseC1.mono h2 le_rfl ht.1 ht.2
    simp only [horizontalLift, ← transport_add hα h1 h3, add_assoc]

/-- A piecewise `C¹` curve is differentiable at almost all times. -/
theorem ae_hasDerivAt_of_isPiecewiseC1 (hγ : IsPiecewiseC1 γ a b) :
    ∀ᵐ t, t ∈ Ioc a b → HasDerivAt γ (deriv γ t) t := by
  induction hγ with
  | @of a b hab h =>
    filter_upwards [volume.ae_ne b] with t htb ht
    exact ((h.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds ht.1 (ht.2.lt_of_ne htb))).hasDerivAt
  | @trans a b c h1 h2 ih1 ih2 =>
    filter_upwards [ih1, ih2] with t h3 h4 ht
    rcases le_or_gt t b with h5 | h5
    · exact h3 ⟨ht.1, h5⟩
    · exact h4 ⟨h5, ht.2⟩

/-- The height of the lift has the derivative `α (γ t) (γ' t)` at almost all times. -/
private theorem ae_hasDerivAt_transport (hα : Continuous α) (hγ : IsPiecewiseC1 γ a b) (z : ℝ) :
    ∀ᵐ t, t ∈ Ioc a b → HasDerivAt (horizontalLift α γ a z) (deriv γ t, α (γ t) (deriv γ t)) t := by
  have h1 := IntervalIntegrable.ae_hasDerivAt_integral (intervalIntegrable_transport hα hγ)
  filter_upwards [h1, ae_hasDerivAt_of_isPiecewiseC1 hγ] with t h2 h3 ht
  have h4 : t ∈ uIcc a b := by
    rw [uIcc_of_le hγ.le]
    exact Ioc_subset_Icc_self ht
  exact (h3 ht).prodMk ((h2 h4 a left_mem_uIcc).const_add z)

/-- **Existence of lifts**: a piecewise `C¹` curve has a horizontal lift for every initial point in
the fibre. -/
theorem isHorizontalLift_horizontalLift (hα : Continuous α) (hγ : IsPiecewiseC1 γ a b) (z : ℝ) :
    IsHorizontalLift α (horizontalLift α γ a z) γ a b where
  isPiecewiseC1 := isPiecewiseC1_horizontalLift hα hγ z
  fst_eq _ _ := rfl
  horizontal := by
    filter_upwards [ae_hasDerivAt_transport hα hγ z] with t ht htI
    rw [(ht htI).deriv]
    rfl

variable {Γ : ℝ → E × ℝ}

theorem IsHorizontalLift.isPiecewiseC1_base (h : IsHorizontalLift α Γ γ a b) :
    IsPiecewiseC1 γ a b :=
  isPathClass_isPiecewiseC1.congr (h.isPiecewiseC1.clm_comp (ContinuousLinearMap.fst ℝ E ℝ))
    h.fst_eq

theorem IsHorizontalLift.mono (h : IsHorizontalLift α Γ γ a b) {t : ℝ} (ht : t ∈ Icc a b) :
    IsHorizontalLift α Γ γ a t where
  isPiecewiseC1 := isPathClass_isPiecewiseC1.mono h.isPiecewiseC1 le_rfl ht.1 ht.2
  fst_eq s hs := h.fst_eq s ⟨hs.1, hs.2.trans ht.2⟩
  horizontal := h.horizontal.mono fun _ hs hsI => hs ⟨hsI.1, hsI.2.trans ht.2⟩

/-- **The height of a horizontal curve** changes by the integral of the form along its
projection. -/
theorem IsHorizontalLift.snd_eq (h : IsHorizontalLift α Γ γ a b) :
    (Γ b).2 = (Γ a).2 + transport α γ a b := by
  have hab : a ≤ b := h.isPiecewiseC1.le
  have h1 : AbsolutelyContinuousOnInterval (fun t => (Γ t).2) a b :=
    absolutelyContinuousOnInterval_of_isPiecewiseC1
      (h.isPiecewiseC1.clm_comp (ContinuousLinearMap.snd ℝ E ℝ))
  rw [transport, h1.integral_eq_sub_of_ae_hasDerivAt, add_sub_cancel]
  filter_upwards [h.horizontal, ae_hasDerivAt_of_isPiecewiseC1 h.isPiecewiseC1,
    volume.ae_ne b] with t h2 h3 htb ht
  rw [uIoc_of_le hab] at ht
  have h4 := h3 ht
  have h5 : HasDerivAt (fun t => (Γ t).1) (deriv Γ t).1 t :=
    (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t h4
  have h6 : (fun t => (Γ t).1) =ᶠ[𝓝 t] γ :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 (ht.2.lt_of_ne htb)) h.fst_eq
  have h7 : deriv γ t = (deriv Γ t).1 := by rw [← h6.deriv_eq, h5.deriv]
  rw [h7, ← h.fst_eq t (Ioc_subset_Icc_self ht), ← h2 ht]
  exact (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t h4

/-- A horizontal lift is determined by its initial point. -/
theorem IsHorizontalLift.eq_horizontalLift (h : IsHorizontalLift α Γ γ a b) :
    EqOn Γ (horizontalLift α γ a (Γ a).2) (Icc a b) := fun t ht =>
  Prod.ext (h.fst_eq t ht) (h.mono ht).snd_eq

/-- **Uniqueness of lifts**: two horizontal lifts of a curve with the same initial point agree. -/
theorem IsHorizontalLift.eqOn {Γ' : ℝ → E × ℝ} (h : IsHorizontalLift α Γ γ a b)
    (h' : IsHorizontalLift α Γ' γ a b) (h0 : Γ a = Γ' a) : EqOn Γ Γ' (Icc a b) := fun t ht => by
  rw [h.eq_horizontalLift ht, h'.eq_horizontalLift ht, h0]

/-- The lift of a smooth curve is smooth. -/
theorem contDiff_horizontalLift (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (a z : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (horizontalLift α γ a z) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun t => α (γ t) (deriv γ t) := (hα.comp hγ).clm_apply h1
  have h3 (t : ℝ) := (h2.continuous.integral_hasStrictDerivAt a t).hasDerivAt
  refine hγ.prodMk (contDiff_const.add (contDiff_infty_iff_deriv.2
    ⟨fun t => (h3 t).differentiableAt, ?_⟩))
  rwa [show deriv (fun t => transport α γ a t) = fun t => α (γ t) (deriv γ t) from
    funext fun t => (h3 t).deriv]

/-! ### The holonomy of a path -/

/-- **The holonomy** of the path `γ` on `[a, b]`: the map of the fibre over `γ a` to the fibre over
`γ b` that is given by the horizontal lifts. It is a translation. -/
noncomputable def holonomy (α : E → E →L[ℝ] ℝ) (γ : ℝ → E) (a b : ℝ) : Equiv.Perm ℝ :=
  Equiv.addRight (transport α γ a b)

theorem holonomy_apply (α : E → E →L[ℝ] ℝ) (γ : ℝ → E) (a b z : ℝ) :
    holonomy α γ a b z = z + transport α γ a b := rfl

theorem holonomy_symm_apply (α : E → E →L[ℝ] ℝ) (γ : ℝ → E) (a b z : ℝ) :
    (holonomy α γ a b).symm z = z - transport α γ a b := (sub_eq_add_neg _ _).symm

/-- The end point of a horizontal lift is the image of its initial point under the holonomy. -/
theorem IsHorizontalLift.holonomy_eq (h : IsHorizontalLift α Γ γ a b) :
    holonomy α γ a b (Γ a).2 = (Γ b).2 := h.snd_eq.symm

/-- The holonomy maps `z` to `z'` if and only if the points `(γ a, z)` and `(γ b, z')` are joined by
a horizontal lift of `γ`. -/
theorem holonomy_eq_iff (hα : Continuous α) (hγ : IsPiecewiseC1 γ a b) {z z' : ℝ} :
    holonomy α γ a b z = z' ↔
      ∃ Γ, IsHorizontalLift α Γ γ a b ∧ Γ a = (γ a, z) ∧ Γ b = (γ b, z') := by
  constructor
  · rintro rfl
    exact ⟨_, isHorizontalLift_horizontalLift hα hγ z, by simp [horizontalLift], rfl⟩
  · rintro ⟨Γ, h, h1, h2⟩
    have h3 := h.holonomy_eq
    rwa [h1, h2] at h3

/-- **The holonomy of a path is a diffeomorphism** of the fibres. -/
theorem contDiff_holonomy (α : E → E →L[ℝ] ℝ) (γ : ℝ → E) (a b : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (holonomy α γ a b) ∧ ContDiff ℝ n (holonomy α γ a b).symm :=
  ⟨contDiff_id.add contDiff_const, contDiff_id.add contDiff_const⟩

/-- **Concatenation of paths corresponds to composition of the holonomies.** -/
theorem holonomy_trans (hα : Continuous α) (h1 : IsPiecewiseC1 γ a b) (h2 : IsPiecewiseC1 γ b c) :
    holonomy α γ b c * holonomy α γ a b = holonomy α γ a c := by
  ext z
  rw [Equiv.Perm.mul_apply, holonomy_apply, holonomy_apply, holonomy_apply,
    ← transport_add hα h1 h2, add_assoc]

/-- The concatenation of the path `γ` on `[a, b]` and the path `σ` on `[c, d]`, a path on
`[a, b + d - c]`. -/
noncomputable def concat (γ σ : ℝ → E) (b c : ℝ) (t : ℝ) : E :=
  open scoped Classical in if t ≤ b then γ t else σ (1 * t + (c - b))

private theorem concat_spec {σ : ℝ → E} {d : ℝ} (h1 : IsPiecewiseC1 γ a b)
    (h2 : IsPiecewiseC1 σ c d) (h : γ b = σ c) :
    EqOn γ (concat γ σ b c) (Icc a b) ∧
      EqOn (fun t => σ (1 * t + (c - b))) (concat γ σ b c) (Icc b (b + d - c)) ∧
      IsPiecewiseC1 (concat γ σ b c) a b ∧ IsPiecewiseC1 (concat γ σ b c) b (b + d - c) := by
  have e1 : EqOn γ (concat γ σ b c) (Icc a b) := fun t ht => by
    rw [concat, ite_eq_left ht.2]
  have e2 : EqOn (fun t => σ (1 * t + (c - b))) (concat γ σ b c) (Icc b (b + d - c)) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · rw [concat, ite_eq_left le_rfl, h]
      simp only [one_mul, add_sub_cancel]
    · rw [concat, ite_eq_right hlt.not_ge]
  refine ⟨e1, e2, isPathClass_isPiecewiseC1.congr h1 e1, isPathClass_isPiecewiseC1.congr
    (isPathClass_isPiecewiseC1.comp_affine one_pos ?_) e2⟩
  rwa [show 1 * b + (c - b) = c by ring, show 1 * (b + d - c) + (c - b) = d by ring]

theorem isPiecewiseC1_concat {σ : ℝ → E} {d : ℝ} (h1 : IsPiecewiseC1 γ a b)
    (h2 : IsPiecewiseC1 σ c d) (h : γ b = σ c) : IsPiecewiseC1 (concat γ σ b c) a (b + d - c) :=
  have h3 := concat_spec h1 h2 h
  isPathClass_isPiecewiseC1.trans h3.2.2.1 h3.2.2.2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem concat_left {σ : ℝ → E} (hab : a ≤ b) : concat γ σ b c a = γ a := by
  rw [concat, ite_eq_left hab]

theorem concat_right {σ : ℝ → E} {d : ℝ} (h1 : IsPiecewiseC1 γ a b) (h2 : IsPiecewiseC1 σ c d)
    (h : γ b = σ c) : concat γ σ b c (b + d - c) = σ d := by
  have := h2.le
  rw [← (concat_spec h1 h2 h).2.1 ⟨by linarith, le_rfl⟩]
  exact congrArg σ (by ring)

/-- The holonomy of the concatenation of two paths. -/
theorem holonomy_concat (hα : Continuous α) {σ : ℝ → E} {d : ℝ} (h1 : IsPiecewiseC1 γ a b)
    (h2 : IsPiecewiseC1 σ c d) (h : γ b = σ c) :
    holonomy α (concat γ σ b c) a (b + d - c) = holonomy α σ c d * holonomy α γ a b := by
  obtain ⟨e1, e2, h3, h4⟩ := concat_spec h1 h2 h
  rw [← holonomy_trans hα h3 h4]
  congr 1
  · rw [holonomy, holonomy, ← transport_congr h4.le e2, transport_comp_affine,
      show 1 * b + (c - b) = c by ring, show 1 * (b + d - c) + (c - b) = d by ring]
  · rw [holonomy, holonomy, ← transport_congr h1.le e1]

/-- The reversed path has the inverse holonomy. -/
theorem holonomy_comp_neg (α : E → E →L[ℝ] ℝ) (γ : ℝ → E) (a b : ℝ) :
    holonomy α (fun t => γ (-t)) (-b) (-a) = (holonomy α γ a b)⁻¹ := by
  ext z
  rw [holonomy_apply, transport_comp_neg, neg_neg, neg_neg, Equiv.Perm.inv_def,
    holonomy_symm_apply, sub_eq_add_neg]

/-! ### The holonomy group -/

/-- **The holonomy group** at the point `p`: the holonomies of the piecewise `C¹` loops at `p`. -/
noncomputable def holonomyGroup (α : E → E →L[ℝ] ℝ) (hα : Continuous α) (p : E) :
    Subgroup (Equiv.Perm ℝ) where
  carrier := {G | ∃ (γ : ℝ → E) (a b : ℝ), IsPiecewiseC1 γ a b ∧ γ a = p ∧ γ b = p ∧
    G = holonomy α γ a b}
  one_mem' := ⟨fun _ => p, 0, 0, isPathClass_isPiecewiseC1.const p le_rfl, rfl, rfl, by
    ext z
    simp [holonomy_apply]⟩
  mul_mem' := by
    rintro _ _ ⟨σ, c, d, h1, h2, h3, rfl⟩ ⟨γ, a, b, h4, h5, h6, rfl⟩
    have h7 : γ b = σ c := h6.trans h2.symm
    exact ⟨_, _, _, isPiecewiseC1_concat h4 h1 h7, (concat_left h4.le).trans h5,
      (concat_right h4 h1 h7).trans h3, (holonomy_concat hα h4 h1 h7).symm⟩
  inv_mem' := by
    rintro _ ⟨γ, a, b, h1, h2, h3, rfl⟩
    refine ⟨fun t => γ (-t), -b, -a, isPathClass_isPiecewiseC1.comp_neg (by simpa using h1),
      by simpa using h3, by simpa using h2, (holonomy_comp_neg α γ a b).symm⟩

theorem mem_holonomyGroup {hα : Continuous α} {p : E} {G : Equiv.Perm ℝ} :
    G ∈ holonomyGroup α hα p ↔ ∃ (γ : ℝ → E) (a b : ℝ), IsPiecewiseC1 γ a b ∧ γ a = p ∧ γ b = p ∧
      G = holonomy α γ a b := Iff.rfl

/-- It is enough to consider loops on `[0, 1]`. -/
theorem mem_holonomyGroup_iff_unitInterval {hα : Continuous α} {p : E} {G : Equiv.Perm ℝ} :
    G ∈ holonomyGroup α hα p ↔ ∃ γ : ℝ → E, IsPiecewiseC1 γ 0 1 ∧ γ 0 = p ∧ γ 1 = p ∧
      G = holonomy α γ 0 1 := by
  refine ⟨?_, fun ⟨γ, h1, h2, h3, h4⟩ => ⟨γ, 0, 1, h1, h2, h3, h4⟩⟩
  rintro ⟨γ, a, b, h1, h2, h3, rfl⟩
  have e0 : (b - a) * 0 + a = a := by ring
  have e1 : (b - a) * 1 + a = b := by ring
  rcases h1.le.eq_or_lt with rfl | hab
  · refine ⟨fun _ => p, isPathClass_isPiecewiseC1.const p zero_le_one, rfl, rfl, ?_⟩
    ext z
    simp [holonomy_apply, transport]
  · refine ⟨fun t => γ ((b - a) * t + a), isPathClass_isPiecewiseC1.comp_affine (sub_pos.2 hab)
      (by rwa [e0, e1]), (congrArg γ e0).trans h2, (congrArg γ e1).trans h3, ?_⟩
    rw [holonomy, holonomy, transport_comp_affine, e0, e1]

/-- **The holonomy groups at the end points of a path are conjugate**: for a path `γ` from `p` to
`q`, the map `G ↦ G_γ G G_γ⁻¹` is a bijection of the holonomy group at `p` onto the one at `q`. -/
theorem conj_mem_holonomyGroup_iff {hα : Continuous α} (hγ : IsPiecewiseC1 γ a b)
    {G : Equiv.Perm ℝ} : holonomy α γ a b * G * (holonomy α γ a b)⁻¹ ∈ holonomyGroup α hα (γ b) ↔
      G ∈ holonomyGroup α hα (γ a) := by
  have key {γ : ℝ → E} {a b : ℝ} (hγ : IsPiecewiseC1 γ a b) {G : Equiv.Perm ℝ}
      (hG : G ∈ holonomyGroup α hα (γ a)) :
      holonomy α γ a b * G * (holonomy α γ a b)⁻¹ ∈ holonomyGroup α hα (γ b) := by
    obtain ⟨σ, c, d, h1, h2, h3, rfl⟩ := hG
    have h4 : IsPiecewiseC1 (fun t => γ (-t)) (-b) (-a) :=
      isPathClass_isPiecewiseC1.comp_neg (by simpa using hγ)
    have h5 : (fun t => γ (-t)) (-a) = σ c := by simp [h2]
    have h6 := isPiecewiseC1_concat h4 h1 h5
    have h7 : concat (fun t => γ (-t)) σ (-a) c (-a + d - c) = γ a :=
      (concat_right h4 h1 h5).trans h3
    refine ⟨_, _, _, isPiecewiseC1_concat h6 hγ h7, ?_, concat_right h6 hγ h7, ?_⟩
    · have h8 := h1.le
      have h9 := hγ.le
      rw [concat_left (by linarith), concat_left (by linarith)]
      simp
    · rw [holonomy_concat hα h6 hγ h7, holonomy_concat hα h4 h1 h5, holonomy_comp_neg, mul_assoc]
  refine ⟨fun h => ?_, key hγ⟩
  have h4 : IsPiecewiseC1 (fun t => γ (-t)) (-b) (-a) :=
    isPathClass_isPiecewiseC1.comp_neg (by simpa using hγ)
  have h5 := key h4 (G := holonomy α γ a b * G * (holonomy α γ a b)⁻¹) (by simpa using h)
  rw [holonomy_comp_neg] at h5
  simpa [mul_assoc] using h5

/-- **Joining two points by a horizontal curve**: the points `(p, z)` and `(q, z')` are joined by a
horizontal curve if and only if there is a path from `p` to `q` whose holonomy maps `z` to `z'`. -/
theorem exists_horizontal_iff (hα : Continuous α) {p q : E} {z z' : ℝ} :
    (∃ (Γ : ℝ → E × ℝ) (γ : ℝ → E) (a b : ℝ), IsHorizontalLift α Γ γ a b ∧ Γ a = (p, z) ∧
      Γ b = (q, z')) ↔ ∃ (γ : ℝ → E) (a b : ℝ), IsPiecewiseC1 γ a b ∧ γ a = p ∧ γ b = q ∧
        holonomy α γ a b z = z' := by
  constructor
  · rintro ⟨Γ, γ, a, b, h, h1, h2⟩
    have hab : a ≤ b := h.isPiecewiseC1.le
    refine ⟨γ, a, b, h.isPiecewiseC1_base, ?_, ?_, ?_⟩
    · rw [← h.fst_eq a (left_mem_Icc.2 hab), h1]
    · rw [← h.fst_eq b (right_mem_Icc.2 hab), h2]
    · have h3 := h.holonomy_eq
      rwa [h1, h2] at h3
  · rintro ⟨γ, a, b, h, h1, h2, h3⟩
    obtain ⟨Γ, h4, h5, h6⟩ := (holonomy_eq_iff hα h).1 h3
    exact ⟨Γ, γ, a, b, h4, by rw [h5, h1], by rw [h6, h2]⟩

/-- **Any two points can be joined by a horizontal curve if and only if the holonomy group at a
point acts transitively on the fibre.** -/
theorem forall_joined_iff (hα : Continuous α) (p : E) :
    (∀ x y : E × ℝ, ∃ (Γ : ℝ → E × ℝ) (γ : ℝ → E) (a b : ℝ), IsHorizontalLift α Γ γ a b ∧
      Γ a = x ∧ Γ b = y) ↔ ∀ z z' : ℝ, ∃ G ∈ holonomyGroup α hα p, G z = z' := by
  constructor
  · intro h z z'
    obtain ⟨γ, a, b, h1, h2, h3, h4⟩ := (exists_horizontal_iff hα).1 (h (p, z) (p, z'))
    exact ⟨_, ⟨γ, a, b, h1, h2, h3, rfl⟩, h4⟩
  · rintro h ⟨x, z⟩ ⟨y, z'⟩
    -- The segments from `x` to `p` and from `p` to `y`.
    have hs (x y : E) : IsPiecewiseC1 (fun t : ℝ => x + t • (y - x)) 0 1 :=
      .of zero_le_one (by fun_prop)
    set G₁ := holonomy α (fun t : ℝ => x + t • (p - x)) 0 1 with hG₁
    set G₂ := holonomy α (fun t : ℝ => p + t • (y - p)) 0 1 with hG₂
    obtain ⟨G, ⟨γ, a, b, h1, h2, h3, rfl⟩, h4⟩ := h (G₁ z) (G₂⁻¹ z')
    refine (exists_horizontal_iff hα).2 ?_
    have e1 : (fun t : ℝ => x + t • (p - x)) 1 = γ a := by simp [h2]
    have h5 := isPiecewiseC1_concat (hs x p) h1 e1
    have e2 : concat (fun t : ℝ => x + t • (p - x)) γ 1 a (1 + b - a) =
        (fun t : ℝ => p + t • (y - p)) 0 := by
      rw [concat_right (hs x p) h1 e1]
      simp [h3]
    refine ⟨_, _, _, isPiecewiseC1_concat h5 (hs p y) e2, ?_, ?_, ?_⟩
    · have := h1.le
      rw [concat_left (by linarith), concat_left (by linarith)]
      simp
    · rw [concat_right h5 (hs p y) e2]
      simp
    · rw [holonomy_concat hα h5 (hs p y) e2, holonomy_concat hα (hs x p) h1 e1,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hG₁, ← hG₂, h4]
      exact G₂.apply_symm_apply z'

/-! ### The curvature form -/

/-- **The curvature** of the connection: the exterior derivative `dα` of the form `α`, an
alternating `2`-form on the base. -/
noncomputable def curvature (α : E → E →L[ℝ] ℝ) (x : E) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  extDeriv (fun x => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (α x)) x

theorem curvature_apply {x : E} (hα : DifferentiableAt ℝ α x) (v w : E) :
    curvature α x ![v, w] = fderiv ℝ α x v w - fderiv ℝ α x w v := by
  have h1 : DifferentiableAt ℝ
      (fun x => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (α x)) x :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (i := (0 : Fin 1))).differentiableAt.comp x hα
  rw [curvature, extDeriv_apply h1, Fin.sum_univ_two]
  have h2 (v u : E) : fderiv ℝ (fun x => α x u) x v = fderiv ℝ α x v u := by
    have := hα.hasFDerivAt.clm_apply (hasFDerivAt_const u x)
    rw [this.fderiv]
    simp
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  simp [Fin.removeNth, h2, sub_eq_add_neg]

/-- The vertical component of a tangent vector `(v, s)` at a point over `x`: its difference to the
horizontal vector over `v`. -/
def vertical (α : E → E →L[ℝ] ℝ) (x : E) (u : E × ℝ) : ℝ := u.2 - α x u.1

/-- The horizontal lift of a vector field on the base. -/
def horizontalField (α : E → E →L[ℝ] ℝ) (X : E → E) (p : E × ℝ) : E × ℝ := (X p.1, α p.1 (X p.1))

@[simp] theorem vertical_horizontalField (α : E → E →L[ℝ] ℝ) (X : E → E) (p : E × ℝ) :
    vertical α p.1 (horizontalField α X p) = 0 := sub_self _

/-- **The curvature and the Lie bracket**: the vertical component of the Lie bracket of the lifts of
two vector fields `X` and `Y` at a point over `x` is the value of the `2`-form `curvature α x` at
`X x` and `Y x`. So it depends only on the values of the vector fields at `x`. -/
theorem vertical_lieBracket_horizontalField {X Y : E → E} {p : E × ℝ}
    (hα : DifferentiableAt ℝ α p.1) (hX : DifferentiableAt ℝ X p.1)
    (hY : DifferentiableAt ℝ Y p.1) :
    vertical α p.1 (VectorField.lieBracket ℝ (horizontalField α X) (horizontalField α Y) p) =
      curvature α p.1 ![X p.1, Y p.1] := by
  have key {X : E → E} (hX : DifferentiableAt ℝ X p.1) (u : E × ℝ) :
      fderiv ℝ (horizontalField α X) p u =
        (fderiv ℝ X p.1 u.1, fderiv ℝ α p.1 u.1 (X p.1) + α p.1 (fderiv ℝ X p.1 u.1)) := by
    have h1 : HasFDerivAt (fun p : E × ℝ => p.1) (ContinuousLinearMap.fst ℝ E ℝ) p :=
      hasFDerivAt_fst
    have h2 := hX.hasFDerivAt.comp p h1
    have h3 := hα.hasFDerivAt.comp p h1
    have h4 := h2.prodMk (h3.clm_apply h2)
    have h5 : fderiv ℝ (horizontalField α X) p = _ := h4.fderiv
    rw [h5]
    simp [add_comm]
  rw [VectorField.lieBracket, key hX, key hY, curvature_apply hα]
  simp [vertical, horizontalField]
  ring

/-! ### Loops in the plane -/

/-- **The holonomy of a loop and the curvature**: for a simple closed curve `γ` in the plane, the
integral of the connection form along `γ` is the integral of the curvature over the region that `γ`
bounds, up to the sign of the orientation of `γ`. -/
theorem transport_eq_integral_curvature {α : ℂ → ℂ →L[ℝ] ℝ} (hα : ContDiff ℝ 1 α) {γ : ℝ → ℂ}
    (hγ : IsPiecewiseC1 γ a b) (hab : a < b) (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b)) :
    transport α γ a b = (Contour.jordanSign γ a b : ℝ) *
      ∫ z in filledHull (γ '' Icc a b) \ γ '' Icc a b, curvature α z ![1, I] := by
  have hac := absolutelyContinuousOnInterval_of_isPiecewiseC1 hγ
  have hP : ContDiff ℝ 1 fun z => α z 1 := hα.clm_apply contDiff_const
  have hQ : ContDiff ℝ 1 fun z => α z I := hα.clm_apply contDiff_const
  have h1 := (Green.green_ac_jordan hab hac hclosed hinj isOpen_univ (subset_univ _) hP.contDiffOn
    hQ.contDiffOn).2.2
  rw [uIcc_of_le hab.le] at h1
  have h2 (t : ℝ) : Green.circulationFun (fun z => α z 1) (fun z => α z I) γ t =
      α (γ t) (deriv γ t) := by
    have h3 : deriv γ t = (deriv γ t).re • (1 : ℂ) + (deriv γ t).im • I := by
      simp [real_smul, re_add_im]
    conv_rhs => rw [h3, map_add, map_smul, map_smul]
    simp only [Green.circulationFun, smul_eq_mul]
    ring
  have h3 (z : ℂ) : Green.curl (fun z => α z 1) (fun z => α z I) z = curvature α z ![1, I] := by
    have h4 := hα.differentiable one_ne_zero z
    have h5 (v u : ℂ) : fderiv ℝ (fun x => α x u) z v = fderiv ℝ α z v u := by
      rw [(h4.hasFDerivAt.clm_apply (hasFDerivAt_const u z)).fderiv]
      simp
    rw [curvature_apply h4, Green.curl, h5, h5]
  simp only [h2, h3] at h1
  exact h1

/-- The connection form `x dy`, whose distribution is spanned by `(1, 0, 0)` and `(0, 1, x)`. -/
noncomputable def areaConnection (w : ℂ) : ℂ →L[ℝ] ℝ := w.re • imCLM

@[simp] theorem areaConnection_apply (w v : ℂ) : areaConnection w v = w.re * v.im := rfl

theorem contDiff_areaConnection {n : WithTop ℕ∞} : ContDiff ℝ n areaConnection :=
  reCLM.contDiff.smul contDiff_const

/-- **The curvature of the example is the standard area form.** -/
theorem curvature_areaConnection (z v w : ℂ) :
    curvature areaConnection z ![v, w] = v.re * w.im - v.im * w.re := by
  have h : HasFDerivAt areaConnection (reCLM.smulRight imCLM) z :=
    reCLM.hasFDerivAt.smul_const imCLM
  rw [curvature_apply h.differentiableAt, h.fderiv]
  simp
  ring

/-- The integral of `x dy` along a curve and the signed area. -/
theorem transport_areaConnection {γ : ℝ → ℂ} (hγ : AbsolutelyContinuousOnInterval γ a b) :
    transport areaConnection γ a b =
      signedArea γ a b + ((γ b).re * (γ b).im - (γ a).re * (γ a).im) / 2 := by
  have h1 : AbsolutelyContinuousOnInterval (fun t => (γ t).re * (γ t).im / 2) a b :=
    AbsolutelyContinuousOnInterval.comp_of_contDiffAt hγ (φ := fun w : ℂ => w.re * w.im / 2)
      fun w _ => (reCLM.contDiff.mul imCLM.contDiff).contDiffAt.div_const 2
  have h2 : ∀ᵐ t, t ∈ uIoc a b → areaConnection (γ t) (deriv γ t) =
      ((γ t).re * (deriv γ t).im - (γ t).im * (deriv γ t).re) / 2 +
        deriv (fun t => (γ t).re * (γ t).im / 2) t := by
    filter_upwards [ae_differentiableAt_of_absolutelyContinuous hγ] with t ht htI
    have h3 := (ht (uIoc_subset_uIcc htI)).hasDerivAt
    have h4 : HasDerivAt (fun t => (γ t).re) (deriv γ t).re t :=
      reCLM.hasFDerivAt.comp_hasDerivAt t h3
    have h5 : HasDerivAt (fun t => (γ t).im) (deriv γ t).im t :=
      imCLM.hasFDerivAt.comp_hasDerivAt t h3
    have h6 : HasDerivAt (fun t => (γ t).re * (γ t).im / 2)
        (((deriv γ t).re * (γ t).im + (γ t).re * (deriv γ t).im) / 2) t := (h4.mul h5).div_const 2
    rw [h6.deriv, areaConnection_apply]
    ring
  rw [transport, intervalIntegral.integral_congr_ae h2, intervalIntegral.integral_add
    ((intervalIntegrable_signedArea hγ).div_const 2)
    h1.intervalIntegrable_deriv_of_finiteDimensional,
    h1.integral_deriv_eq_sub_of_finiteDimensional, intervalIntegral.integral_div, signedArea_def]
  ring

/-- **The holonomy group of the example** contains all translations of the fibre: it acts
transitively on the fibre. -/
theorem exists_mem_holonomyGroup_areaConnection (p : ℂ) (h : ℝ) :
    Equiv.addRight h ∈
      holonomyGroup areaConnection (contDiff_areaConnection (n := 0)).continuous p := by
  obtain ⟨k, hk, hkh⟩ : ∃ k : ℝ, (k = 1 ∨ k = -1) ∧ k * |h| = h := by
    rcases le_total 0 h with h0 | h0
    · exact ⟨1, .inl rfl, by rw [abs_of_nonneg h0, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [abs_of_nonpos h0]; ring⟩
  set r := √(|h| / Real.pi) with hr
  have hr2 : r ^ 2 = |h| / Real.pi := Real.sq_sqrt (div_nonneg (abs_nonneg h) Real.pi_pos.le)
  set σ : ℝ → ℂ := fun t => arc r (k * t + 0) with hσ
  set γ : ℝ → ℂ := fun t => σ t - -p with hγ
  have h0 : σ 0 = 0 := by simp [hσ]
  have h1 : σ (2 * Real.pi) = 0 := by
    rcases hk with rfl | rfl
    · simp [hσ]
    · have : exp (((-1 * (2 * Real.pi) : ℝ) : ℂ) * I) = 1 := by
        rw [show (((-1 * (2 * Real.pi) : ℝ) : ℂ) * I) = -(2 * Real.pi * I) by push_cast; ring,
          exp_neg, exp_two_pi_mul_I, inv_one]
      simp only [hσ, arc, add_zero, this, sub_self, mul_zero]
  have hσ1 : IsPiecewiseC1 σ 0 (2 * Real.pi) :=
    .of (by positivity) (contDiff_arc (r : ℂ) k 0).contDiffOn
  have hγ1 : IsPiecewiseC1 γ 0 (2 * Real.pi) :=
    .of (by positivity) ((contDiff_arc (r : ℂ) k 0).sub contDiff_const).contDiffOn
  have hγ0 : γ 0 = p := by simp [hγ, h0]
  have hγ2 : γ (2 * Real.pi) = p := by simp [hγ, h1]
  refine ⟨γ, 0, 2 * Real.pi, hγ1, hγ0, hγ2, ?_⟩
  rw [holonomy, transport_areaConnection (absolutelyContinuousOnInterval_of_isPiecewiseC1 hγ1),
    hγ0, hγ2, sub_self, zero_div, add_zero, hγ,
    signedArea_sub_const (absolutelyContinuousOnInterval_of_isPiecewiseC1 hσ1), h0, h1, hσ,
    signedArea_arc, norm_real, Real.norm_eq_abs, sq_abs, hr2]
  congr 1
  have h2 : Real.sin (k * (2 * Real.pi) + 0) = 0 := by
    rcases hk with rfl | rfl <;> simp
  rw [h2]
  simp only [mul_zero, zero_add, Real.sin_zero, sub_zero, zero_im, zero_div]
  field_simp
  linarith

/-- For the example any two points can be joined by a horizontal curve. -/
theorem exists_isHorizontalLift_areaConnection (x y : ℂ × ℝ) :
    ∃ (Γ : ℝ → ℂ × ℝ) (γ : ℝ → ℂ) (a b : ℝ), IsHorizontalLift areaConnection Γ γ a b ∧
      Γ a = x ∧ Γ b = y :=
  (forall_joined_iff (contDiff_areaConnection (n := 0)).continuous 0).2 (fun z z' =>
    ⟨_, exists_mem_holonomyGroup_areaConnection 0 (z' - z), add_sub_cancel z z'⟩) x y

/-- **The lifts to the Heisenberg group** (`Heis.lift`) are the horizontal lifts of the connection
`x dy`, in the coordinates `(x, y, z)` with `h = z - x y / 2`. -/
theorem coords_lift {γ : ℝ → ℂ} {t : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a t) (h : ℝ) :
    Heis.coords (Heis.lift γ h a t) = ((γ t).re, (γ t).im,
      (horizontalLift areaConnection γ a (h + (γ a).re * (γ a).im / 2) t).2) := by
  rw [Heis.lift, Heis.coords_mk, horizontalLift, transport_areaConnection hγ]
  ext <;> simp
  ring

end TopComb.HeisenbergGroup

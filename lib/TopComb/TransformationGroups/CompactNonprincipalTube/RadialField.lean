module

public import TopComb.TransformationGroups.NonprincipalTube.EulerField
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Radial functions and their normalized gradient fields

Let `R : W → N` be a smooth equivariant retraction in an orthogonal representation of a group
(`InvariantRetraction`). A continuous invariant function `f ≥ 0` is a *radial function*
(`IsRadialFunction`) with the weight `a` if on the part of `N` with `0 < f ≤ c₁`

* `a ≤ A f^α` for some `α > 0`;
* the derivatives of order `k` of the logarithmic derivative of `f` are `O(a^(-1-k))`;
* the logarithmic derivative on the tangent vectors `DR(z) v` has a norm at least `c / a`.

The field `radialField` is the gradient of `log f`, projected by `DR` and divided by the square of
its length; the derivative of `log f` along it is `1` on `N`. All iterated derivatives of the
identity along the field are `O(a)` (`IsRadialFunction.weightedBound_iterField`).
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric TopComb.NonprincipalTube
open scoped ContDiff RealInnerProductSpace

namespace TopComb.CompactNonprincipalTube

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* (V ≃L[ℝ] V)) (f a : V → ℝ) (R : V → V) (N W : Set V)

/-- The logarithmic derivative of `f` on the vectors `DR(z) v`. -/
def logForm (z : V) : V →L[ℝ] ℝ := ((f z)⁻¹ • fderiv ℝ f z).comp (fderiv ℝ R z)

/-- The part of `N` with `0 < f ≤ c`. -/
def levelPart (c : ℝ) : Set V := {z ∈ N | 0 < f z ∧ f z ≤ c}

/-- A radial function with the weight `a` on the part of `N` with `0 < f ≤ c₁`. -/
structure IsRadialFunction (c₁ : ℝ) : Prop where
  pos : 0 < c₁
  continuous : Continuous f
  nonneg : ∀ z, 0 ≤ f z
  smooth : ContDiffOn ℝ ∞ f {z | 0 < f z}
  map : ∀ g z, f (ρ g z) = f z
  weight_pos : ∀ z ∈ levelPart f N c₁, 0 < a z
  weight_le_one : ∀ z ∈ levelPart f N c₁, a z ≤ 1
  weight_le : ∃ A, 0 ≤ A ∧ ∃ α : ℝ, 0 < α ∧ ∀ z ∈ levelPart f N c₁, a z ≤ A * f z ^ α
  bound : ∀ n, WeightedBound (levelPart f N c₁) a n (-1) fun z => (f z)⁻¹ • fderiv ℝ f z
  lower : ∃ c, 0 < c ∧ ∀ z ∈ levelPart f N c₁, c * (a z)⁻¹ ≤ ‖logForm f R z‖

/-- The points of `W` where `f` is positive and its logarithmic derivative is not zero. -/
def regularSet : Set V := {z ∈ {z ∈ W | 0 < f z} | logForm f R z ≠ 0}

variable [FiniteDimensional ℝ V]

/-- The gradient that belongs to the logarithmic derivative. -/
def logGrad (z : V) : V := (InnerProductSpace.toDual ℝ V).symm (logForm f R z)

/-- The projected gradient of `log f`, divided by the square of the length of the gradient. -/
def radialField (z : V) : V := (‖logGrad f R z‖ ^ 2)⁻¹ • fderiv ℝ R z (logGrad f R z)

/-- The iterated derivatives of the identity along the field. -/
def iterField : ℕ → V → V
  | 0 => id
  | j + 1 => fun z => fderiv ℝ (iterField j) z (radialField f R z)

variable {ρ f a R N W} {c₁ : ℝ}

theorem inner_logGrad (z v : V) : ⟪logGrad f R z, v⟫ = logForm f R z v := by
  rw [logGrad, InnerProductSpace.toDual_symm_apply]

theorem norm_logGrad (z : V) : ‖logGrad f R z‖ = ‖logForm f R z‖ := by
  rw [logGrad, LinearIsometryEquiv.norm_map]

theorem iterField_one : iterField f R 1 = radialField f R := by
  funext z
  change fderiv ℝ id z _ = _
  rw [fderiv_id]
  rfl

/-! ### Values on the base -/

section Base

variable (h : InvariantRetraction ρ N W R)

include h

omit [FiniteDimensional ℝ V] in
theorem logForm_fderiv {z : V} (hz : z ∈ N) (v : V) :
    logForm f R z (fderiv ℝ R z v) = logForm f R z v := by
  rw [logForm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h.fderiv_fderiv hz]

/-- On `N` the derivative of `log f` along the field is `1`. -/
theorem logForm_radialField {z : V} (hz : z ∈ N) (h0 : logForm f R z ≠ 0) :
    logForm f R z (radialField f R z) = 1 := by
  rw [radialField, map_smul, logForm_fderiv h hz, ← inner_logGrad, real_inner_self_eq_norm_sq,
    smul_eq_mul, norm_logGrad]
  exact inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr h0))

theorem fderiv_radialField {z : V} (hz : z ∈ N) :
    fderiv ℝ R z (radialField f R z) = radialField f R z := by
  rw [radialField, map_smul, h.fderiv_fderiv hz]

/-- On `N` the derivative of `f` along the field is `f`. -/
theorem fderiv_apply_radialField {z : V} (hz : z ∈ N) (h1 : 0 < f z) (h0 : logForm f R z ≠ 0) :
    fderiv ℝ f z (radialField f R z) = f z := by
  have h2 := logForm_radialField h hz h0
  rw [logForm, ContinuousLinearMap.comp_apply, fderiv_radialField h hz, _root_.smul_apply,
    smul_eq_mul, inv_mul_eq_div, div_eq_one_iff_eq h1.ne'] at h2
  exact h2

end Base

/-! ### Smoothness -/

namespace IsRadialFunction

variable (hf : IsRadialFunction ρ f a R N c₁) (h : InvariantRetraction ρ N W R)

include hf

omit [FiniteDimensional ℝ V] in
theorem isOpen_pos : IsOpen {z | 0 < f z} := isOpen_lt continuous_const hf.continuous

omit [FiniteDimensional ℝ V] in
theorem hasFDerivAt {z : V} (hz : 0 < f z) : HasFDerivAt f (fderiv ℝ f z) z :=
  ((hf.smooth.contDiffAt (hf.isOpen_pos.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt

omit [FiniteDimensional ℝ V] in
theorem contDiffOn_logDeriv : ContDiffOn ℝ ∞ (fun z => (f z)⁻¹ • fderiv ℝ f z) {z | 0 < f z} :=
  (hf.smooth.inv fun _ hz => ne_of_gt hz).smul (hf.smooth.fderiv_of_isOpen hf.isOpen_pos (by simp))

include h

omit [FiniteDimensional ℝ V] in
theorem isOpen_pos_inter : IsOpen {z ∈ W | 0 < f z} := h.isOpen.inter hf.isOpen_pos

omit [FiniteDimensional ℝ V] in
theorem contDiffOn_logForm : ContDiffOn ℝ ∞ (logForm f R) {z ∈ W | 0 < f z} :=
  (hf.contDiffOn_logDeriv.mono (inter_subset_right (s := W))).clm_comp
    ((h.smooth.fderiv_of_isOpen h.isOpen (by simp)).mono (inter_subset_left (t := {z | 0 < f z})))

theorem contDiffOn_logGrad : ContDiffOn ℝ ∞ (logGrad f R) {z ∈ W | 0 < f z} :=
  (rieszMap V).contDiff.comp_contDiffOn (hf.contDiffOn_logForm h)

omit [FiniteDimensional ℝ V] in
theorem isOpen_regularSet : IsOpen (regularSet f R W) :=
  (hf.contDiffOn_logForm h).continuousOn.isOpen_inter_preimage (hf.isOpen_pos_inter h)
    isOpen_compl_singleton

theorem contDiffOn_radialField : ContDiffOn ℝ ∞ (radialField f R) (regularSet f R W) := by
  have h1 := (hf.contDiffOn_logGrad h).mono fun z (hz : z ∈ regularSet f R W) => hz.1
  refine ContDiffOn.smul ((h1.norm_sq ℝ).inv fun z hz => ?_) (ContDiffOn.clm_apply ?_ h1)
  · rw [norm_logGrad]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hz.2)
  · exact (h.smooth.fderiv_of_isOpen h.isOpen (by simp)).mono fun z hz => hz.1.1

theorem contDiffOn_iterField (j : ℕ) :
    ContDiffOn ℝ ∞ (iterField f R j) (regularSet f R W) := by
  induction j with
  | zero => exact contDiffOn_id
  | succ j ih =>
    exact (ih.fderiv_of_isOpen (hf.isOpen_regularSet h) (by simp)).clm_apply
      (hf.contDiffOn_radialField h)

omit [FiniteDimensional ℝ V] in
theorem mem_regularSet {y : V} (hy : y ∈ levelPart f N c₁) : y ∈ regularSet f R W := by
  obtain ⟨c, hc, hb⟩ := hf.lower
  refine ⟨⟨h.subset hy.1, hy.2.1⟩, norm_pos_iff.mp (lt_of_lt_of_le ?_ (hb y hy))⟩
  exact mul_pos hc (inv_pos.mpr (hf.weight_pos y hy))

/-! ### Equivariance -/

omit [FiniteDimensional ℝ V] in
theorem logForm_map (n : G) {z : V} (hz : z ∈ W) (h1 : 0 < f z) (v : V) :
    logForm f R (ρ n z) (ρ n v) = logForm f R z v := by
  have h2 : 0 < f (ρ n z) := by rwa [hf.map]
  have h3 := ((hf.hasFDerivAt h2).comp z (ρ n).hasFDerivAt).fderiv
  rw [show f ∘ ρ n = f from funext (hf.map n)] at h3
  rw [logForm, logForm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    h.fderiv_equivariant n hz, hf.map, _root_.smul_apply, _root_.smul_apply, h3]
  rfl

theorem radialField_map (n : G) {z : V} (hz : z ∈ W) (h1 : 0 < f z) :
    radialField f R (ρ n z) = ρ n (radialField f R z) := by
  have h2 : logGrad f R (ρ n z) = ρ n (logGrad f R z) := by
    refine ext_inner_right ℝ fun v => ?_
    obtain ⟨w, rfl⟩ := (ρ n).surjective v
    rw [inner_logGrad, hf.logForm_map h n hz h1, h.inner_map_map, inner_logGrad]
  rw [radialField, h2, h.norm_map, h.fderiv_equivariant n hz, ← map_smul]
  rfl

/-! ### The order of the field -/

omit [FiniteDimensional ℝ V] in
theorem weightedBound_logForm (n : ℕ) :
    WeightedBound (levelPart f N c₁) a n (-1) (logForm f R) := by
  have hO := hf.isOpen_pos_inter h
  have hS : levelPart f N c₁ ⊆ {z ∈ W | 0 < f z} := fun z hz => ⟨h.subset hz.1, hz.2.1⟩
  have hR := h.smooth.fderiv_of_isOpen (m := ∞) h.isOpen (by simp)
  have h1 := (hf.bound n).bilinear (ContinuousLinearMap.compL ℝ V V ℝ)
    (weightedBound_of_contDiffOn (n := n) h.isOpen hR h.isCompact h.subset (fun z hz => hz.1)
      hf.weight_pos hf.weight_le_one) hO hS
    (hf.contDiffOn_logDeriv.mono fun _ hz => hz.2) (hR.mono fun _ hz => hz.1) hf.weight_pos
  rwa [add_zero] at h1

/-- **The order of the field.** The derivatives of order `k` of the field are bounded by multiples
of `a^(1-k)`, and the same holds for the iterated derivatives of the identity along the field. -/
theorem weightedBound_iterField (j : ℕ) :
    ∀ n, WeightedBound (levelPart f N c₁) a n 1 (iterField f R (j + 1)) := by
  obtain ⟨c, hc, hle⟩ := hf.lower
  have hΩ := hf.isOpen_regularSet h
  have hS : levelPart f N c₁ ⊆ regularSet f R W := fun z hz => hf.mem_regularSet h hz
  have ha := hf.weight_pos
  have hgr := (hf.contDiffOn_logGrad h).mono fun z (hz : z ∈ regularSet f R W) => hz.1
  have hR := (h.smooth.fderiv_of_isOpen (m := ∞) h.isOpen (by simp)).mono
    fun z (hz : z ∈ regularSet f R W) => hz.1.1
  have hne : ∀ z ∈ regularSet f R W, ‖logGrad f R z‖ ^ 2 ≠ 0 := fun z hz => by
    rw [norm_logGrad]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hz.2)
  have h1 : ∀ n, WeightedBound (levelPart f N c₁) a n (-1) (logGrad f R) := fun n =>
    (hf.weightedBound_logForm h n).clm_comp (rieszMap V) hΩ hS
      ((hf.contDiffOn_logForm h).mono fun z hz => hz.1)
  have h2 : ∀ n, WeightedBound (levelPart f N c₁) a n (-2) (fun z => ‖logGrad f R z‖ ^ 2) :=
    fun n => ((h1 n).bilinear (innerSL ℝ) (h1 n) hΩ hS hgr hgr ha).congr hΩ hS fun z _ =>
      (real_inner_self_eq_norm_sq _).symm
  have h3 : ∀ n, WeightedBound (levelPart f N c₁) a n 2 (fun z => (‖logGrad f R z‖ ^ 2)⁻¹) :=
    fun n => WeightedBound.inv (d := -2) hΩ hS (hgr.norm_sq ℝ) hne ha (pow_pos hc 2)
      (fun z hz => by
        rw [norm_logGrad, abs_of_nonneg (sq_nonneg _), zpow_neg]
        have h4 := pow_le_pow_left₀ (mul_nonneg hc.le (inv_nonneg.mpr (ha z hz).le)) (hle z hz) 2
        rw [mul_pow, inv_pow] at h4
        exact_mod_cast h4) (h2 n)
  have h4 : ∀ n, WeightedBound (levelPart f N c₁) a n 0 (fderiv ℝ R) := fun n =>
    weightedBound_of_contDiffOn h.isOpen (h.smooth.fderiv_of_isOpen (m := ∞) h.isOpen (by simp))
      h.isCompact h.subset (fun z hz => hz.1) ha hf.weight_le_one
  have h5 : ∀ n, WeightedBound (levelPart f N c₁) a n 1 (radialField f R) := fun n =>
    (h3 n).bilinear (ContinuousLinearMap.lsmul ℝ ℝ)
      ((h4 n).bilinear (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) (h1 n) hΩ hS hR hgr ha) hΩ hS
      ((hgr.norm_sq ℝ).inv hne) (hR.clm_apply hgr) ha
  induction j with
  | zero => rwa [zero_add, iterField_one]
  | succ j ih =>
    intro n
    have h6 := hf.contDiffOn_iterField h (j + 1)
    exact (ih (n + 1)).fderiv.bilinear (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) (h5 n) hΩ hS
      (h6.fderiv_of_isOpen hΩ (by simp)) (hf.contDiffOn_radialField h) ha

end IsRadialFunction

end TopComb.CompactNonprincipalTube

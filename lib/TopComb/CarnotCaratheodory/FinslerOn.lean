module

public import TopComb.LengthStructures.Finsler
public import TopComb.CarnotCaratheodory.LocalTheorem
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith

/-!
# Finsler length structures on open sets, and the theorem of Chow and Rashevsky

Let `Ω` be a subset of a normed space `E` and let `F : E → E → [0, ∞]` satisfy
`F(x, k v) = |k| F(x, v)`. The length structure `finslerOn F hF Ω` consists of the piecewise
continuously differentiable paths in `Ω`, and the length of `γ` is the integral of
`F(γ(t), γ'(t))`. The value `∞` is allowed for `F`. So this includes the length structures of
sub-Riemannian geometry, where `F(x, v)` is infinite if `v` is not an admissible direction at `x`.

The general form of the theorem of Chow and Rashevsky is `continuous_toSpace_finslerOn`: if there is
a family of fields `V i` of class `C²` whose iterated brackets span `E` at each point of the open
set `Ω`, and if `F(x, V i x)` is locally bounded for each `i`, then the distance is continuous for
the topology of `Ω`. Consequently

* the distance of any two points is finite if `Ω` is connected
  (`pathEDist_finslerOn_ne_top`);
* the distance induces the topology of `Ω` if `F` is locally bounded from below by a positive
  multiple of the norm (`homeomorphFinslerOn`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 5.4.
-/

@[expose] public section

open Set Filter MeasureTheory TopComb.LengthStructures
open scoped Topology ENNReal

namespace TopComb.LengthStructures.LengthStructure

/-! ### Length structures with a continuous distance -/

variable {X : Type*} [TopologicalSpace X] {L : LengthStructure X}

/-- The identity from the given topology to the distance of a length structure is continuous if and
only if the distance from `x` to `y` tends to `0` as `y` tends to `x`, for each `x`. -/
theorem continuous_toSpace_iff :
    Continuous L.toSpace ↔ ∀ x, ∀ ε > 0, ∀ᶠ y in 𝓝 x, L.pathEDist x y < ε := by
  rw [continuous_iff_continuousAt]
  refine forall_congr' fun x => ?_
  rw [ContinuousAt, EMetric.tendsto_nhds]
  refine forall₂_congr fun ε _ => ?_
  simp only [edist_toSpace, L.pathEDist_comm x]

/-- If the distance of a length structure is continuous, then the points of a preconnected space
have finite distances. -/
theorem pathEDist_ne_top_of_continuous_toSpace [PreconnectedSpace X] (h : Continuous L.toSpace)
    (x y : X) : L.pathEDist x y ≠ ∞ := by
  have h1 : IsPreconnected (range L.toSpace) := isPreconnected_range h
  exact edist_ne_top_of_isPreconnected h1 (mem_range_self x) (mem_range_self y)

/-- If the length structure is compatible with the topology and its distance is continuous, then the
distance induces the given topology. -/
def homeomorph (hL : L.IsCompatible) (h : Continuous L.toSpace) : X ≃ₜ L.Space where
  toEquiv := L.toSpace
  continuous_toFun := h
  continuous_invFun := hL.continuous

@[simp]
theorem homeomorph_apply (hL : L.IsCompatible) (h : Continuous L.toSpace) (x : X) :
    L.homeomorph hL h x = L.toSpace x := rfl

end TopComb.LengthStructures.LengthStructure

namespace TopComb.CarnotCaratheodory

open LengthStructure

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The length structure -/

/-- **The Finsler length structure on a subset** `Ω` of a normed space: the admissible paths are the
piecewise continuously differentiable paths in `Ω`, the length of `γ` is the integral of
`F(γ(t), γ'(t))`. -/
noncomputable def finslerOn (F : E → E → ℝ≥0∞) (hF : ∀ x (k : ℝ) v, F x (k • v) = ‖k‖ₑ * F x v)
    (Ω : Set E) : LengthStructure Ω :=
  (finsler F hF).comap ((↑) : Ω → E)

variable {F G : E → E → ℝ≥0∞} {hF : ∀ x (k : ℝ) v, F x (k • v) = ‖k‖ₑ * F x v}
  {hG : ∀ x (k : ℝ) v, G x (k • v) = ‖k‖ₑ * G x v} {Ω : Set E} {a b : ℝ}

theorem finslerOn_adm_iff {γ : ℝ → Ω} :
    (finslerOn F hF Ω).Adm γ a b ↔ IsPiecewiseC1 (fun t => (γ t : E)) a b :=
  ⟨fun h => h.2, fun h => ⟨Topology.IsInducing.subtypeVal.continuousOn_iff.2 h.continuousOn, h⟩⟩

theorem finslerOn_len {γ : ℝ → Ω} : (finslerOn F hF Ω).len γ a b =
    ∫⁻ t in Ioc a b, F (γ t) (deriv (fun t => (γ t : E)) t) := rfl

/-- A path in the subset `Ω`, given as a path in the normed space, bounds the distance. -/
theorem pathEDist_finslerOn_le {γ : ℝ → E} (h : IsPiecewiseC1 γ a b) (hΩ : MapsTo γ (Icc a b) Ω)
    {x y : Ω} (hx : γ a = x) (hy : γ b = y) :
    (finslerOn F hF Ω).pathEDist x y ≤ ∫⁻ t in Ioc a b, F (γ t) (deriv γ t) := by
  classical
  let σ : ℝ → Ω := fun t => if ht : γ t ∈ Ω then ⟨γ t, ht⟩ else x
  have hσ : EqOn γ (fun t => (σ t : E)) (Icc a b) := fun t ht => by
    simp [σ, hΩ ht]
  have h1 : (finslerOn F hF Ω).Adm σ a b :=
    finslerOn_adm_iff.2 (isPathClass_isPiecewiseC1.congr h hσ)
  have h2 := pathEDist_le_len h1
  have ha : σ a = x := Subtype.ext ((hσ (left_mem_Icc.2 h.le)).symm.trans hx)
  have hb : σ b = y := Subtype.ext ((hσ (right_mem_Icc.2 h.le)).symm.trans hy)
  rw [ha, hb] at h2
  exact h2.trans_eq ((finsler F hF).len_congr (finsler_adm_iff.2 h) hσ).symm

/-- The distance of `finslerOn F hF Ω` in terms of paths in the normed space. -/
theorem pathEDist_finslerOn_lt_iff {x y : Ω} {r : ℝ≥0∞} :
    (finslerOn F hF Ω).pathEDist x y < r ↔ ∃ (γ : ℝ → E) (a b : ℝ), IsPiecewiseC1 γ a b ∧
      MapsTo γ (Icc a b) Ω ∧ γ a = x ∧ γ b = y ∧ ∫⁻ t in Ioc a b, F (γ t) (deriv γ t) < r := by
  refine ⟨fun h => ?_, fun ⟨γ, a, b, h, hΩ, hx, hy, hr⟩ =>
    (pathEDist_finslerOn_le h hΩ hx hy).trans_lt hr⟩
  obtain ⟨γ, a, b, h', rfl, rfl, hr⟩ := pathEDist_lt_iff.1 h
  exact ⟨fun t => γ t, a, b, finslerOn_adm_iff.1 h', fun t _ => (γ t).2, rfl, rfl, hr⟩

/-- The distance is monotone with respect to the function `F` on `Ω`. -/
theorem pathEDist_finslerOn_mono (h : ∀ x ∈ Ω, ∀ v, F x v ≤ G x v) (x y : Ω) :
    (finslerOn F hF Ω).pathEDist x y ≤ (finslerOn G hG Ω).pathEDist x y :=
  pathEDist_mono (fun γ _ _ hγ => ⟨finslerOn_adm_iff.2 (finslerOn_adm_iff.1 hγ),
    lintegral_mono fun t => h _ (γ t).2 _⟩) x y

/-- **Comparison with the norm.** If `‖v‖ ≤ C F(x, v)` for the points `x` of `Ω`, then the norm
distance is at most `C` times the distance of the length structure. -/
theorem edist_le_mul_pathEDist_finslerOn {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ x ∈ Ω, ∀ v, ‖v‖ₑ ≤ C * F x v) (x y : Ω) :
    edist x y ≤ C * (finslerOn F hF Ω).pathEDist x y := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  rcases eq_or_ne C 0 with rfl | hC0
  · -- All vectors vanish.
    have : (x : E) = y := by
      have := h x x.2 ((x : E) - y)
      simpa [sub_eq_zero] using this
    simp [Subtype.ext this]
  have hfin' : (finslerOn F hF Ω).pathEDist x y ≠ ∞ := fun h0 => by
    rw [h0, ENNReal.mul_top hC0] at hfin
    exact hfin.ne rfl
  have h1 : (finslerOn F hF Ω).pathEDist x y < (finslerOn F hF Ω).pathEDist x y + ε / C :=
    ENNReal.lt_add_right hfin' (ENNReal.div_pos (by simpa using hε.ne') hC).ne'
  obtain ⟨γ, a, b, hγ, hΩ, hx, hy, hlen⟩ := pathEDist_finslerOn_lt_iff.1 h1
  calc edist x y = edist (γ a) (γ b) := by rw [hx, hy]; rfl
    _ ≤ eVariationOn γ (Icc a b) :=
        eVariationOn.edist_le γ (left_mem_Icc.2 hγ.le) (right_mem_Icc.2 hγ.le)
    _ = ∫⁻ t in Ioc a b, ‖deriv γ t‖ₑ := hγ.eVariationOn_eq
    _ ≤ ∫⁻ t in Ioc a b, C * F (γ t) (deriv γ t) :=
        setLIntegral_mono' measurableSet_Ioc fun t ht => h _ (hΩ (Ioc_subset_Icc_self ht)) _
    _ = C * ∫⁻ t in Ioc a b, F (γ t) (deriv γ t) := lintegral_const_mul' _ _ hC
    _ ≤ C * ((finslerOn F hF Ω).pathEDist x y + ε / C) := by gcongr
    _ = C * (finslerOn F hF Ω).pathEDist x y + ε := by
        rw [mul_add, ENNReal.mul_div_cancel hC0 hC]

/-- **Compatibility with the topology.** The length structure is compatible with the topology of
`Ω` if `F` is bounded from below by a positive multiple of the norm near each point of `Ω`. -/
theorem isCompatible_finslerOn
    (h : ∀ x ∈ Ω, ∃ c > 0, ∀ᶠ y in 𝓝 x, ∀ v, c * ‖v‖ₑ ≤ F y v) :
    (finslerOn F hF Ω).IsCompatible := by
  intro x U hU
  obtain ⟨c, hc, h⟩ := h x x.2
  obtain ⟨U', hU', hUU'⟩ := mem_nhds_subtype Ω x U |>.1 hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hU' h)
  refine ⟨c * ENNReal.ofReal r, ENNReal.mul_pos hc.ne' (ENNReal.ofReal_pos.2 hr).ne',
    fun σ a b hσ hx hb => ?_⟩
  have hγ := finslerOn_adm_iff.1 hσ
  rw [finslerOn_len]
  set γ : ℝ → E := fun t => (σ t : E)
  have hab := hγ.le
  have hcont : ContinuousOn (fun t => dist (γ t) x) (Icc a b) :=
    (continuous_id.dist continuous_const).comp_continuousOn hγ.continuousOn
  have hrb : r ≤ dist (γ b) x := by
    by_contra hlt
    exact hb (hUU' (hball (Metric.mem_ball.2 (not_le.1 hlt))).1)
  -- The first parameter `T` for which the path is at distance `r` from `x`.
  have hS : IsCompact (Icc a b ∩ (fun t => dist (γ t) x) ⁻¹' Ici r) :=
    isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨T, ⟨hT, hTr⟩, hmin⟩ := hS.exists_isLeast ⟨b, right_mem_Icc.2 hab, hrb⟩
  have hin (t : ℝ) (ht : t ∈ Ioc a T) (htT : t ≠ T) : ∀ v, c * ‖v‖ₑ ≤ F (γ t) v := by
    refine (hball (Metric.mem_ball.2 ?_)).2
    by_contra hle
    exact htT (le_antisymm ht.2 (hmin ⟨⟨ht.1.le, ht.2.trans hT.2⟩, not_lt.1 hle⟩))
  have h1 : ENNReal.ofReal r ≤ ∫⁻ t in Ioc a T, ‖deriv γ t‖ₑ := by
    rw [← (isPathClass_isPiecewiseC1.mono hγ le_rfl hT.1 hT.2).eVariationOn_eq]
    refine le_trans ?_
      (eVariationOn.edist_le γ (right_mem_Icc.2 hT.1) (left_mem_Icc.2 hT.1))
    rw [show γ a = x from congrArg Subtype.val hx, edist_dist]
    exact ENNReal.ofReal_le_ofReal hTr
  calc c * ENNReal.ofReal r ≤ c * ∫⁻ t in Ioc a T, ‖deriv γ t‖ₑ := by gcongr
    _ ≤ ∫⁻ t in Ioc a T, c * ‖deriv γ t‖ₑ := lintegral_const_mul_le _ _
    _ ≤ ∫⁻ t in Ioc a T, F (γ t) (deriv γ t) := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2 ?_)
        filter_upwards [volume.ae_ne T] with t htT ht using hin t ht htT _
    _ ≤ ∫⁻ t in Ioc a b, F (γ t) (deriv γ t) := lintegral_mono_set (Ioc_subset_Ioc_right hT.2)

/-! ### The theorem of Chow and Rashevsky -/

section Extend

variable {X : Type*} {U : Set X} {d : U → U → ℝ≥0∞}

open scoped Classical in
/-- The extension of a function `d` on pairs of points of the subset `U` by `0` for equal points and
by `∞` for the other pairs. -/
noncomputable def extendDistance (d : U → U → ℝ≥0∞) (x y : X) : ℝ≥0∞ :=
  if h : x ∈ U ∧ y ∈ U then d ⟨x, h.1⟩ ⟨y, h.2⟩ else if x = y then 0 else ∞

theorem extendDistance_of_mem {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    extendDistance d x y = d ⟨x, hx⟩ ⟨y, hy⟩ := by simp [extendDistance, hx, hy]

theorem extendDistance_of_not {x y : X} (h : ¬(x ∈ U ∧ y ∈ U)) (hxy : x ≠ y) :
    extendDistance d x y = ∞ := by
  simp only [extendDistance, dite_eq_right h, ite_eq_right hxy]

theorem extendDistance_self (hself : ∀ x, d x x = 0) (x : X) : extendDistance d x x = 0 := by
  by_cases hx : x ∈ U <;> simp [extendDistance, hx, hself]

theorem extendDistance_comm (hcomm : ∀ x y, d x y = d y x) (x y : X) :
    extendDistance d x y = extendDistance d y x := by
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  by_cases h1 : x ∈ U ∧ y ∈ U
  · rw [extendDistance_of_mem h1.1 h1.2, extendDistance_of_mem h1.2 h1.1, hcomm]
  · rw [extendDistance_of_not h1 hxy, extendDistance_of_not (fun h => h1 h.symm) hxy.symm]

theorem extendDistance_triangle (htri : ∀ x y z, d x z ≤ d x y + d y z) (hself : ∀ x, d x x = 0)
    (x y z : X) : extendDistance d x z ≤ extendDistance d x y + extendDistance d y z := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [extendDistance_self hself, zero_add]
  rcases eq_or_ne y z with rfl | hyz
  · rw [extendDistance_self hself, add_zero]
  by_cases h1 : x ∈ U ∧ y ∈ U
  · by_cases h2 : y ∈ U ∧ z ∈ U
    · rw [extendDistance_of_mem h1.1 h2.2, extendDistance_of_mem h1.1 h1.2,
        extendDistance_of_mem h2.1 h2.2]
      exact htri _ _ _
    · rw [extendDistance_of_not h2 hyz, add_top]
      exact le_top
  · rw [extendDistance_of_not h1 hxy, top_add]
    exact le_top

end Extend

/-- The extension of `d` is small along short integral curves if `d` is. -/
theorem isSmallAlong_extendDistance {U : Set E} {d : U → U → ℝ≥0∞} (hU : IsOpen U) {v : E → E}
    {a : E} (ha : a ∈ U) (hd : ∀ ε > 0, ∃ N ∈ 𝓝 a, ∃ τ > 0, ∀ (γ : ℝ → E) (t : ℝ), |t| < τ →
      (∀ s ∈ uIcc 0 t, HasDerivAt γ (v (γ s)) s ∧ γ s ∈ N) →
      ∀ (h0 : γ 0 ∈ U) (ht : γ t ∈ U), d ⟨γ 0, h0⟩ ⟨γ t, ht⟩ < ε) :
    IsSmallAlong (extendDistance d) v a := by
  intro ε hε
  obtain ⟨N, hN, τ, hτ, h⟩ := hd ε hε
  refine ⟨N ∩ U, inter_mem hN (hU.mem_nhds ha), τ, hτ, fun γ t ht hγ => ?_⟩
  have h0 := (hγ 0 left_mem_uIcc).2.2
  have h1 := (hγ t right_mem_uIcc).2.2
  rw [extendDistance_of_mem h0 h1]
  exact h γ t ht (fun s hs => ⟨(hγ s hs).1, (hγ s hs).2.1⟩) h0 h1

/-- The local theorem of Chow and Rashevsky for a function `d` on the open set `U`. Here `d` is
small along short integral curves with end points in `U`. -/
theorem eventually_lt_of_isBracketGenerating_subtype [FiniteDimensional ℝ E] {U : Set E}
    {V : ι → E → E} {d : U → U → ℝ≥0∞} (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hcomm : ∀ x y, d x y = d y x) (hself : ∀ x, d x x = 0) (hU : IsOpen U)
    (hV : ∀ i, ContDiffOn ℝ 2 (V i) U) (hspan : IsBracketGenerating V U)
    (hd : ∀ i, ∀ a ∈ U, ∀ ε > 0, ∃ N ∈ 𝓝 a, ∃ τ > 0, ∀ (γ : ℝ → E) (t : ℝ), |t| < τ →
      (∀ s ∈ uIcc 0 t, HasDerivAt γ (V i (γ s)) s ∧ γ s ∈ N) →
      ∀ (h0 : γ 0 ∈ U) (ht : γ t ∈ U), d ⟨γ 0, h0⟩ ⟨γ t, ht⟩ < ε)
    (p : U) {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ y in 𝓝 p, d p y < ε := by
  have key := eventually_lt_of_isBracketGenerating (D := extendDistance d)
    (extendDistance_triangle htri hself) (extendDistance_comm hcomm) (extendDistance_self hself)
    hU hV hspan (fun i a ha => isSmallAlong_extendDistance hU ha (hd i a ha)) p.2 hε
  have h1 := (continuous_subtype_val.tendsto p).eventually key
  simpa only [extendDistance_of_mem p.2 (Subtype.coe_prop _), Subtype.coe_eta] using h1

/-- A curve with a continuous derivative `g` on a closed interval is continuously differentiable. -/
theorem contDiffOn_one_of_hasDerivAt_continuousOn {γ g : ℝ → E}
    (h : ∀ s ∈ Icc a b, HasDerivAt γ (g s) s) (hg : ContinuousOn g (Icc a b)) :
    ContDiffOn ℝ 1 γ (Icc a b) := by
  rcases lt_or_ge a b with hab | hab
  · have hd : DifferentiableOn ℝ γ (Icc a b) := fun s hs =>
      (h s hs).differentiableAt.differentiableWithinAt
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
    exact ⟨hd, by simp, contDiffOn_zero.2 (hg.congr fun s hs =>
      (h s hs).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab s hs))⟩
  · exact (contDiffOn_const (c := γ a)).congr fun s hs => by
      rw [le_antisymm (hs.2.trans hab) hs.1]

/-- An integral curve of a continuous field is continuously differentiable. -/
theorem contDiffOn_one_of_hasDerivAt {v : E → E} {γ : ℝ → E} (hv : ContinuousOn v Ω)
    (h : ∀ s ∈ Icc a b, HasDerivAt γ (v (γ s)) s ∧ γ s ∈ Ω) : ContDiffOn ℝ 1 γ (Icc a b) :=
  contDiffOn_one_of_hasDerivAt_continuousOn (fun s hs => (h s hs).1)
    (hv.comp (fun s hs => (h s hs).1.continuousAt.continuousWithinAt) fun s hs => (h s hs).2)

/-- The length of an integral curve of a field `v` with `F(x, v x) ≤ C`. -/
theorem pathEDist_finslerOn_le_of_integralCurve {v : E → E} {C : ℝ≥0∞} (hv : ContinuousOn v Ω)
    {γ : ℝ → E} {t : ℝ} (h : ∀ s ∈ uIcc 0 t, HasDerivAt γ (v (γ s)) s ∧ γ s ∈ Ω)
    (hC : ∀ s ∈ uIcc 0 t, F (γ s) (v (γ s)) ≤ C) (h0 : γ 0 ∈ Ω) (ht : γ t ∈ Ω) :
    (finslerOn F hF Ω).pathEDist ⟨γ 0, h0⟩ ⟨γ t, ht⟩ ≤ C * ENNReal.ofReal |t| := by
  have key (a b : ℝ) (hab : a ≤ b) (h : ∀ s ∈ Icc a b, HasDerivAt γ (v (γ s)) s ∧ γ s ∈ Ω)
      (hC : ∀ s ∈ Icc a b, F (γ s) (v (γ s)) ≤ C) (ha : γ a ∈ Ω) (hb : γ b ∈ Ω) :
      (finslerOn F hF Ω).pathEDist ⟨γ a, ha⟩ ⟨γ b, hb⟩ ≤ C * ENNReal.ofReal (b - a) := by
    refine (pathEDist_finslerOn_le (.of hab (contDiffOn_one_of_hasDerivAt hv h))
      (fun s hs => (h s hs).2) rfl rfl).trans ?_
    calc ∫⁻ s in Ioc a b, F (γ s) (deriv γ s) ≤ ∫⁻ _ in Ioc a b, C := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          rw [(h s (Ioc_subset_Icc_self hs)).1.deriv]
          exact hC s (Ioc_subset_Icc_self hs)
      _ = C * ENNReal.ofReal (b - a) := by simp
  rcases le_total 0 t with h1 | h1
  · rw [uIcc_of_le h1] at h hC
    simpa [abs_of_nonneg h1] using key 0 t h1 h hC h0 ht
  · rw [uIcc_of_ge h1] at h hC
    rw [pathEDist_comm]
    simpa [abs_of_nonpos h1] using key t 0 h1 h hC ht h0

/-- The distance of `finslerOn F hF Ω` is small along short integral curves of a field `v` for which
`F(x, v x)` is bounded near `a`. -/
theorem exists_pathEDist_finslerOn_lt {v : E → E} (hΩ : IsOpen Ω) (hv : ContinuousOn v Ω) {a : E}
    (ha : a ∈ Ω) (hb : ∃ C ≠ ∞, ∀ᶠ x in 𝓝 a, F x (v x) ≤ C) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N ∈ 𝓝 a, ∃ τ > 0, ∀ (γ : ℝ → E) (t : ℝ), |t| < τ →
      (∀ s ∈ uIcc 0 t, HasDerivAt γ (v (γ s)) s ∧ γ s ∈ N) →
      ∀ (h0 : γ 0 ∈ Ω) (ht : γ t ∈ Ω),
        (finslerOn F hF Ω).pathEDist ⟨γ 0, h0⟩ ⟨γ t, ht⟩ < ε := by
  obtain ⟨C, hC, h⟩ := hb
  obtain ⟨τ, hτ, hτC⟩ : ∃ τ > 0, C * ENNReal.ofReal τ < ε := by
    have h1 : Tendsto (fun τ : ℝ => C * ENNReal.ofReal τ) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun τ : ℝ => C * ENNReal.ofReal τ) (𝓝 0) (𝓝 (C * ENNReal.ofReal 0)) :=
        ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.tendsto 0) (.inr hC)
      simpa using h2.mono_left nhdsWithin_le_nhds
    obtain ⟨τ, h2, h3⟩ := ((h1.eventually_lt_const hε).and self_mem_nhdsWithin).exists
    exact ⟨τ, h3, h2⟩
  refine ⟨_, inter_mem h (hΩ.mem_nhds ha), τ, hτ, fun γ t ht hγ h0 h1 => ?_⟩
  refine (pathEDist_finslerOn_le_of_integralCurve hv
    (fun s hs => ⟨(hγ s hs).1, (hγ s hs).2.2⟩) (fun s hs => (hγ s hs).2.1) h0 h1).trans_lt
      (lt_of_le_of_lt ?_ hτC)
  gcongr

/-- **The theorem of Chow and Rashevsky**, general form. Let the iterated brackets of the fields
`V i` of class `C²` span the finite-dimensional space `E` at each point of the open set `Ω`, and
let `F(x, V i x)` be locally bounded on `Ω` for each `i`. Then the distance of the length structure
`finslerOn F hF Ω` is continuous for the topology of `Ω`. -/
theorem continuous_toSpace_finslerOn [FiniteDimensional ℝ E] {V : ι → E → E} (hΩ : IsOpen Ω)
    (hV : ∀ i, ContDiffOn ℝ 2 (V i) Ω) (hspan : IsBracketGenerating V Ω)
    (hb : ∀ i, ∀ a ∈ Ω, ∃ C ≠ ∞, ∀ᶠ x in 𝓝 a, F x (V i x) ≤ C) :
    Continuous (finslerOn F hF Ω).toSpace :=
  continuous_toSpace_iff.2 fun p _ hε =>
    eventually_lt_of_isBracketGenerating_subtype (pathEDist_triangle _) (pathEDist_comm _)
      (pathEDist_self _) hΩ hV hspan (fun i a ha _ hε =>
        exists_pathEDist_finslerOn_lt hΩ (hV i).continuousOn ha (hb i a ha) hε) p hε

/-- The distance is finite on a connected open set. -/
theorem pathEDist_finslerOn_ne_top [FiniteDimensional ℝ E] {V : ι → E → E} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) (hV : ∀ i, ContDiffOn ℝ 2 (V i) Ω) (hspan : IsBracketGenerating V Ω)
    (hb : ∀ i, ∀ a ∈ Ω, ∃ C ≠ ∞, ∀ᶠ x in 𝓝 a, F x (V i x) ≤ C) (x y : Ω) :
    (finslerOn F hF Ω).pathEDist x y ≠ ∞ :=
  have := isPreconnected_iff_preconnectedSpace.1 hconn
  pathEDist_ne_top_of_continuous_toSpace (continuous_toSpace_finslerOn hΩ hV hspan hb) x y

/-- **The distance induces the given topology**, if moreover `F` is bounded from below by a positive
multiple of the norm near each point of `Ω`. -/
noncomputable def homeomorphFinslerOn [FiniteDimensional ℝ E] {V : ι → E → E} (hΩ : IsOpen Ω)
    (hV : ∀ i, ContDiffOn ℝ 2 (V i) Ω) (hspan : IsBracketGenerating V Ω)
    (hb : ∀ i, ∀ a ∈ Ω, ∃ C ≠ ∞, ∀ᶠ x in 𝓝 a, F x (V i x) ≤ C)
    (hlow : ∀ x ∈ Ω, ∃ c > 0, ∀ᶠ y in 𝓝 x, ∀ v, c * ‖v‖ₑ ≤ F y v) :
    Ω ≃ₜ (finslerOn F hF Ω).Space :=
  LengthStructure.homeomorph (isCompatible_finslerOn hlow)
    (continuous_toSpace_finslerOn hΩ hV hspan hb)

end TopComb.CarnotCaratheodory

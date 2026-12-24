module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Bundles over the circle that are twisted by an involution

Let `ι : F → F` be a continuous involution. The space `TwistedCircleBundle ι` is the quotient of
`[0, 1] × F` by the identification `(0, x) ∼ (1, ι x)`. The projection `[t, x] ↦ exp(2πit)` is a
fibre bundle over the circle with fibre `F`.

## Main definitions and results

* `CircleTwist.expI`: the map `t ↦ exp(2πit)` from the unit interval to the circle.
* `TwistedCircleBundle ι`, `TwistedCircleBundle.proj ι`: the total space and the projection.
* `TwistedCircleBundle.chart`: for `0 < c < 1`, the trivialization over the complement of the point
  `exp(2πic)`. On the fibre over `exp(2πit)` it is the identity for `c < t` and `ι` for `t < c`.
* `TwistedCircleBundle.bijOn_mk`: the map `x ↦ [t, x]` is a bijection from `F` to the fibre over
  `exp(2πit)`.
* `TwistedCircleBundle.fixedSection`: the section which is given by a fixed point of `ι`.
* `TwistedCircleBundle.not_homeomorph_neg`: for the involution `x ↦ -x` of the real line, the total
  space has no homeomorphism to the product of the circle and the real line that maps fibres to
  fibres.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology unitInterval

namespace TopComb

namespace CircleTwist

/-- The map `t ↦ exp(2πit)` from the unit interval to the circle. -/
def expI : C(I, Circle) :=
  ⟨fun t => Circle.exp (2 * Real.pi * t), by fun_prop⟩

/-- The map `t ↦ exp(2πit)` from the unit interval to the circle is surjective. -/
theorem expI_surjective : Function.Surjective expI := by
  intro z
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  obtain ⟨a, rfl⟩ := (AddCircle.homeomorphCircle' : AddCircle (2 * Real.pi) ≃ₜ Circle).surjective z
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ico (0 : ℝ) (0 + 2 * Real.pi), (x : AddCircle (2 * Real.pi)) = a :=
    (Set.ext_iff.1 (AddCircle.coe_image_Ico_eq (2 * Real.pi) 0) a).2 (mem_univ a)
  have hπ := Real.two_pi_pos
  refine ⟨⟨x / (2 * Real.pi), by have := hx.1; positivity, ?_⟩, ?_⟩
  · rw [div_le_one hπ]
    linarith [hx.2]
  · exact congrArg Circle.exp (mul_div_cancel₀ x hπ.ne')

/-- The map `t ↦ exp(2πit)` has the same value at the two ends of the interval. -/
theorem expI_zero_eq_one : expI 0 = expI 1 := by
  change Circle.exp (2 * Real.pi * ((0 : I) : ℝ)) = Circle.exp (2 * Real.pi * ((1 : I) : ℝ))
  simp

/-- The map `t ↦ exp(2πit)` identifies only the two ends of the interval. -/
theorem expI_eq_cases {s t : I} (h : expI s = expI t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hst : (s : ℝ) = t + m := by
    have hπ := Real.two_pi_pos.ne'
    apply mul_left_cancel₀ hπ
    linear_combination hm
  have h1 := s.2.1; have h2 := s.2.2; have h3 := t.2.1; have h4 := t.2.2
  have hm1 : m ≤ 1 := by
    have : (m : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have hm2 : -1 ≤ m := by
    have : (-1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · push_cast at hst
    exact Or.inr (Or.inl ⟨Subtype.ext (show (s : ℝ) = 0 by linarith),
      Subtype.ext (show (t : ℝ) = 1 by linarith)⟩)
  · exact Or.inl (Subtype.ext (by simpa using hst))
  · push_cast at hst
    exact Or.inr (Or.inr ⟨Subtype.ext (show (s : ℝ) = 1 by linarith),
      Subtype.ext (show (t : ℝ) = 0 by linarith)⟩)

/-- The circle has the quotient topology with respect to the map `t ↦ exp(2πit)`. -/
theorem isQuotientMap_expI : IsQuotientMap expI :=
  expI.continuous.isClosedMap.isQuotientMap expI.continuous expI_surjective

/-- For every space `F` the map `(t, x) ↦ (exp(2πit), x)` is a quotient map. -/
theorem isQuotientMap_expI_prod (F : Type*) [TopologicalSpace F] :
    IsQuotientMap (Prod.map expI (id : F → F)) :=
  (expI.continuous.isProperMap.prodMap isProperMap_id).isClosedMap.isQuotientMap
    (expI.continuous.prodMap continuous_id) (expI_surjective.prodMap Function.surjective_id)

end CircleTwist

open CircleTwist

variable {F : Type*} (ι : F → F)

/-- The identification `(0, x) ∼ (1, ι x)` on `[0, 1] × F`. -/
def TwistRel (p q : I × F) : Prop :=
  p.1 = 0 ∧ q.1 = 1 ∧ q.2 = ι p.2

/-- The quotient of `[0, 1] × F` by the identification `(0, x) ∼ (1, ι x)`. -/
abbrev TwistedCircleBundle : Type _ := Quot (TwistRel ι)

namespace TwistedCircleBundle

/-- The class of `(t, x)`. -/
abbrev mk (t : I) (x : F) : TwistedCircleBundle ι := Quot.mk _ (t, x)

/-- The classes of `(0, x)` and of `(1, ι x)` are equal. -/
theorem mk_zero (x : F) : mk ι 0 x = mk ι 1 (ι x) := Quot.sound ⟨rfl, rfl, rfl⟩

variable [TopologicalSpace F]

/-- The projection `[t, x] ↦ exp(2πit)`. -/
def proj : C(TwistedCircleBundle ι, Circle) :=
  ⟨Quot.lift (fun p => expI p.1) fun p q h => by rw [h.1, h.2.1, expI_zero_eq_one],
    continuous_quot_lift _ (by fun_prop)⟩

/-- The projection sends the class of `(t, x)` to `exp(2πit)`. -/
theorem proj_mk (t : I) (x : F) : proj ι (mk ι t x) = expI t := rfl

private def fixedPath (x₀ : F) : C(I, TwistedCircleBundle ι) :=
  ⟨fun t => mk ι t x₀, continuous_quot_mk.comp (by fun_prop)⟩

private theorem fixedPath_eq {x₀ : F} (h : ι x₀ = x₀) {s t : I} (hst : expI s = expI t) :
    fixedPath ι x₀ s = fixedPath ι x₀ t := by
  have key : mk ι 0 x₀ = mk ι 1 x₀ := (mk_zero ι x₀).trans (congrArg (mk ι 1) h)
  obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := expI_eq_cases hst
  exacts [rfl, key, key.symm]

/-- For a fixed point `x₀` of `ι`, the map `exp(2πit) ↦ [t, x₀]` is well defined and continuous. -/
theorem exists_fixedSection {x₀ : F} (h : ι x₀ = x₀) :
    ∃ f : C(Circle, TwistedCircleBundle ι), ∀ t, f (expI t) = mk ι t x₀ :=
  ⟨isQuotientMap_expI.lift (fixedPath ι x₀) fun _ _ hst => fixedPath_eq ι h hst, fun t =>
    congrArg (fun f : C(I, TwistedCircleBundle ι) => f t)
      (isQuotientMap_expI.lift_comp (fixedPath ι x₀) fun _ _ hst => fixedPath_eq ι h hst)⟩

/-- The section `exp(2πit) ↦ [t, x₀]` of the projection, for a fixed point `x₀` of `ι`. -/
def fixedSection {x₀ : F} (h : ι x₀ = x₀) : C(Circle, TwistedCircleBundle ι) :=
  (exists_fixedSection ι h).choose

/-- The section of a fixed point `x₀` sends `exp(2πit)` to the class of `(t, x₀)`. -/
theorem fixedSection_expI {x₀ : F} (h : ι x₀ = x₀) (t : I) :
    fixedSection ι h (expI t) = mk ι t x₀ :=
  (exists_fixedSection ι h).choose_spec t

/-- The composite of the section of a fixed point and the projection is the identity. -/
theorem proj_fixedSection {x₀ : F} (h : ι x₀ = x₀) (z : Circle) :
    proj ι (fixedSection ι h z) = z := by
  obtain ⟨t, rfl⟩ := expI_surjective z
  rw [fixedSection_expI, proj_mk]

/-- The section of a fixed point is an embedding of the circle into the total space. -/
theorem isEmbedding_fixedSection {x₀ : F} (h : ι x₀ = x₀) : IsEmbedding (fixedSection ι h) :=
  Function.LeftInverse.isEmbedding (proj_fixedSection ι h) (proj ι).continuous
    (fixedSection ι h).continuous

/-! ### The charts -/

section Chart

open Classical in
/-- The map `(t, x) ↦ x` for `c < t` and `(t, x) ↦ ι x` for `t ≤ c`. -/
def side (c : I) (p : I × F) : F := if c < p.1 then p.2 else ι p.2

variable {ι}

omit [TopologicalSpace F] in
/-- The map `side ι c` is `(t, x) ↦ x` for `c < t`. -/
theorem side_of_lt {c : I} {p : I × F} (h : c < p.1) : side ι c p = p.2 := ite_eq_left h

omit [TopologicalSpace F] in
/-- The map `side ι c` is `(t, x) ↦ ι x` for `t ≤ c`. -/
theorem side_of_le {c : I} {p : I × F} (h : p.1 ≤ c) : side ι c p = ι p.2 :=
  ite_eq_right h.not_gt

omit [TopologicalSpace F] in
/-- For an involution `ι`, applying the map `side ι c` twice over the same `t` gives the identity.
-/
theorem side_side (hι : Function.Involutive ι) (c t : I) (x : F) :
    side ι c (t, side ι c (t, x)) = x := by
  rcases lt_or_ge c t with h | h
  · rw [side_of_lt h, side_of_lt h]
  · rw [side_of_le h, side_of_le h, hι]

/-- For a continuous map `ι`, the map `side ι c` is continuous on the set of the `(t, x)` with `t ≠
c`. -/
theorem continuousOn_side (hc : Continuous ι) (c : I) :
    ContinuousOn (side ι c) {p | p.1 ≠ c} := by
  have h1 : IsOpen {p : I × F | c < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : I × F | p.1 < c} := isOpen_lt continuous_fst continuous_const
  have h3 : {p : I × F | p.1 ≠ c} = {p | c < p.1} ∪ {p | p.1 < c} := by
    ext p
    exact (lt_or_lt_iff_ne (a := p.1) (b := c)).symm.trans or_comm
  rw [h3]
  refine ContinuousOn.union_of_isOpen ?_ ?_ h1 h2
  · exact continuous_snd.continuousOn.congr fun p hp => side_of_lt hp
  · exact (hc.comp continuous_snd).continuousOn.congr fun p hp => side_of_le (le_of_lt hp)

/-- The fibre coordinate over the complement of the point `exp(2πic)`. -/
def coord (_hι : Function.Involutive ι) {c : I} (h0 : 0 < c) (h1 : c < 1) :
    TwistedCircleBundle ι → F :=
  Quot.lift (side ι c) (by
    rintro ⟨s, x⟩ ⟨t, y⟩ ⟨rfl, rfl, rfl⟩
    rw [side_of_le h0.le, side_of_lt h1])

/-- For `0 < c < 1`, the points `exp(2πit)` and `exp(2πic)` are different if and only if `t ≠ c`. -/
theorem expI_ne_iff {c : I} (h0 : 0 < c) (h1 : c < 1) {t : I} : expI t ≠ expI c ↔ t ≠ c := by
  refine not_congr ⟨fun h => ?_, congrArg _⟩
  obtain h | ⟨-, h⟩ | ⟨-, h⟩ := expI_eq_cases h
  exacts [h, (h1.ne h).elim, (h0.ne' h).elim]

/-- The inverse of the chart: `(exp(2πit), y) ↦ [t, y]` for `c < t` and `[t, ι y]` for `t < c`. -/
def chartInv (ι : F → F) (c : I) (p : Circle × F) : TwistedCircleBundle ι :=
  mk ι (Function.surjInv expI_surjective p.1)
    (side ι c (Function.surjInv expI_surjective p.1, p.2))

omit [TopologicalSpace F] in
/-- The values of the inverse of the chart at the points `(exp(2πit), y)`. -/
theorem chartInv_expI (hι : Function.Involutive ι) {c : I} (h0 : 0 < c) (h1 : c < 1) (t : I)
    (y : F) : chartInv ι c (expI t, y) = mk ι t (side ι c (t, y)) := by
  have h01 : mk ι 0 (side ι c (0, y)) = mk ι 1 (side ι c (1, y)) := by
    rw [side_of_le h0.le, side_of_lt h1, mk_zero, hι]
  obtain h | ⟨h, rfl⟩ | ⟨h, rfl⟩ := expI_eq_cases (Function.surjInv_eq expI_surjective (expI t))
  · simp only [chartInv, h]
  · simp only [chartInv, h, h01]
  · simp only [chartInv, h, h01]

/-- **The chart over the complement of a point.** For a continuous involution `ι` and `0 < c < 1`,
the bundle is trivial over the complement of the point `exp(2πic)`. -/
def chart (hι : Function.Involutive ι) (hc : Continuous ι) {c : I} (h0 : 0 < c) (h1 : c < 1) :
    Trivialization F (proj ι) where
  toFun e := (proj ι e, coord hι h0 h1 e)
  invFun := chartInv ι c
  source := proj ι ⁻¹' {expI c}ᶜ
  target := {expI c}ᶜ ×ˢ univ
  map_source' e he := ⟨he, mem_univ _⟩
  map_target' := by
    rintro ⟨z, y⟩ ⟨hz, -⟩
    obtain ⟨t, rfl⟩ := expI_surjective z
    rw [chartInv_expI hι h0 h1]
    exact hz
  left_inv' := by
    rintro ⟨t, x⟩ -
    exact (chartInv_expI hι h0 h1 t _).trans (congrArg (mk ι t) (side_side hι c t x))
  right_inv' := by
    rintro ⟨z, y⟩ -
    obtain ⟨t, rfl⟩ := expI_surjective z
    rw [chartInv_expI hι h0 h1]
    exact Prod.ext rfl (side_side hι c t y)
  open_source := isOpen_compl_singleton.preimage (proj ι).continuous
  open_target := isOpen_compl_singleton.prod isOpen_univ
  continuousOn_toFun := by
    refine (proj ι).continuous.continuousOn.prodMk ?_
    rw [isQuotientMap_quot_mk.continuousOn_isOpen_iff
      (isOpen_compl_singleton.preimage (proj ι).continuous)]
    exact (continuousOn_side hc c).mono fun p hp => (expI_ne_iff h0 h1).1 hp
  continuousOn_invFun := by
    rw [(isQuotientMap_expI_prod F).continuousOn_isOpen_iff
      (isOpen_compl_singleton.prod isOpen_univ)]
    have h : ContinuousOn (fun p : I × F => mk ι p.1 (side ι c p)) {p | p.1 ≠ c} :=
      continuous_quot_mk.comp_continuousOn
        (continuous_fst.continuousOn.prodMk (continuousOn_side hc c))
    refine ContinuousOn.congr (h.mono fun p hp => ?_) fun p _ => chartInv_expI hι h0 h1 p.1 p.2
    exact (expI_ne_iff h0 h1).1 (show expI p.1 ≠ expI c from hp.1)
  baseSet := {expI c}ᶜ
  open_baseSet := isOpen_compl_singleton
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The values of the chart at the classes of the points `(t, x)`. -/
theorem chart_mk (hι : Function.Involutive ι) (hc : Continuous ι) {c : I} (h0 : 0 < c) (h1 : c < 1)
    (t : I) (x : F) : chart hι hc h0 h1 (mk ι t x) = (expI t, side ι c (t, x)) := rfl

omit [TopologicalSpace F] in
/-- The map `x ↦ [t, x]` is injective for each `t`. -/
theorem mk_injective (hι : Function.Involutive ι) (t : I) : Function.Injective (mk ι t) := by
  let c : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h0 : 0 < c := Subtype.mk_lt_mk.2 (by norm_num)
  have h1 : c < 1 := Subtype.mk_lt_mk.2 (by norm_num)
  intro x y h
  have h2 := congrArg (fun e => side ι c (t, coord hι h0 h1 e)) h
  exact (side_side hι c t x).symm.trans (h2.trans (side_side hι c t y))

/-- The map `x ↦ [t, x]` is a bijection from `F` to the fibre over `exp(2πit)`. -/
theorem bijOn_mk (hι : Function.Involutive ι) (t : I) :
    BijOn (mk ι t) univ (proj ι ⁻¹' {expI t}) := by
  refine ⟨fun x _ => rfl, (mk_injective hι t).injOn, ?_⟩
  rintro ⟨s, x⟩ hs
  obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := expI_eq_cases (show expI s = expI t from hs)
  · exact ⟨x, mem_univ x, rfl⟩
  · exact ⟨ι x, mem_univ _, (mk_zero ι x).symm⟩
  · exact ⟨ι x, mem_univ _, (mk_zero ι _).trans (congrArg (mk ι 1) (hι x))⟩

/-- Each point of the circle is in the domain of one of the charts. -/
theorem exists_chart (hι : Function.Involutive ι) (hc : Continuous ι) (z : Circle) :
    ∃ (c : I) (h0 : 0 < c) (h1 : c < 1), z ∈ (chart hι hc h0 h1).baseSet := by
  let a : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let b : I := ⟨1 / 3, by norm_num, by norm_num⟩
  have a0 : 0 < a := Subtype.mk_lt_mk.2 (by norm_num)
  have a1 : a < 1 := Subtype.mk_lt_mk.2 (by norm_num)
  have b0 : 0 < b := Subtype.mk_lt_mk.2 (by norm_num)
  have b1 : b < 1 := Subtype.mk_lt_mk.2 (by norm_num)
  by_cases hz : z = expI a
  · refine ⟨b, b0, b1, ?_⟩
    change z ≠ expI b
    rw [hz, expI_ne_iff b0 b1]
    exact fun h => by simpa [a, b] using congrArg Subtype.val h
  · exact ⟨a, a0, a1, hz⟩

end Chart

/-! ### The twisted line -/

/-- **The twisted line is not a product.** There is no homeomorphism from the quotient of
`[0, 1] × ℝ` by `(0, x) ∼ (1, -x)` to `S¹ × ℝ` that maps the fibre over each point `z` of the circle
to the line over a point `g z`. -/
theorem not_homeomorph_neg (g : Circle → Circle)
    (h : TwistedCircleBundle (fun x : ℝ => -x) ≃ₜ Circle × ℝ) :
    ¬ ∀ e, (h e).1 = g (proj _ e) := by
  intro hh
  let ν : ℝ → ℝ := fun x => -x
  let s₀ := fixedSection ν (x₀ := 0) neg_zero
  let φ : TwistedCircleBundle ν → ℝ := fun e => (h e).2 - (h (s₀ (proj ν e))).2
  have hφ : Continuous φ := by fun_prop
  have hφ0 (t : I) (x : ℝ) (hx : φ (mk ν t x) = 0) : x = 0 := by
    have h1 : h (mk ν t x) = h (mk ν t 0) := by
      refine Prod.ext ((hh (mk ν t x)).trans (hh (mk ν t 0)).symm) ?_
      have := sub_eq_zero.1 hx
      rwa [proj_mk, fixedSection_expI] at this
    exact mk_injective neg_neg t (h.injective h1)
  -- the restriction to the fibre over `1` is injective, hence strictly monotone
  have hinj : Function.Injective fun x : ℝ => φ (mk ν 0 x) := by
    intro x y hxy
    have h1 : h (mk ν 0 x) = h (mk ν 0 y) :=
      Prod.ext ((hh (mk ν 0 x)).trans (hh (mk ν 0 y)).symm) (sub_left_injective hxy)
    exact mk_injective neg_neg 0 (h.injective h1)
  have hcont : Continuous fun x : ℝ => φ (mk ν 0 x) :=
    hφ.comp (continuous_quot_mk.comp (by fun_prop))
  have h00 : φ (mk ν 0 0) = 0 := by
    change (h _).2 - (h (s₀ (proj ν (mk ν 0 0)))).2 = 0
    rw [proj_mk, fixedSection_expI, sub_self]
  have hpath : Continuous fun t : I => φ (mk ν t 1) :=
    hφ.comp (continuous_quot_mk.comp (by fun_prop))
  have h11 : φ (mk ν 1 1) = φ (mk ν 0 (-1)) :=
    congrArg φ (by rw [mk_zero]; exact congrArg (mk ν 1) (neg_neg 1).symm)
  have hne : ∀ t : I, φ (mk ν t 1) ≠ 0 := fun t ht => one_ne_zero (hφ0 t 1 ht)
  rcases hcont.strictMono_of_inj hinj with hm | hm
  · have a1 : 0 < φ (mk ν 0 1) := h00 ▸ hm zero_lt_one
    have a2 : φ (mk ν 1 1) < 0 := h11 ▸ h00 ▸ hm (neg_lt_zero.2 zero_lt_one)
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hpath ⟨1, a2.le⟩ ⟨0, a1.le⟩
    exact hne t ht
  · have a1 : φ (mk ν 0 1) < 0 := h00 ▸ hm zero_lt_one
    have a2 : 0 < φ (mk ν 1 1) := h11 ▸ h00 ▸ hm (neg_lt_zero.2 zero_lt_one)
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hpath ⟨0, a1.le⟩ ⟨1, a2.le⟩
    exact hne t ht

end TwistedCircleBundle

end TopComb

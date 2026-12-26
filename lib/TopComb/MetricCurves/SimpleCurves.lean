module

public import TopComb.MetricCurves.Reparametrization
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
import TauCeti.Topology.Separation.InvFunOn
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Simple curves

A path on an interval is **simple** if the preimage of every point is an interval
(`IsSimpleOn`): it may stop, but it does not return to a point that it has left. This does not
depend on the parametrization (`IsReparam.isSimpleOn_iff`, `Curve.IsSimple`).

The main result is `Curve.eq_or_eq_reverse_of_image_eq`: two simple curves on compact intervals with
the same image are equal or differ by the direction. The curves need not have finite length.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 2.5.1.
-/

@[expose] public section

open Set Filter
open scoped Topology ENNReal Pointwise

namespace TopComb.MetricCurves

section Simple

variable {X : Type*} {γ δ : ℝ → X} {I J : Set ℝ}

/-- The path `γ` on `I` is **simple**: the preimage of every point is an interval. -/
def IsSimpleOn (γ : ℝ → X) (I : Set ℝ) : Prop :=
  ∀ p, (I ∩ γ ⁻¹' {p}).OrdConnected

/-- An injective path is simple. -/
theorem _root_.Set.InjOn.isSimpleOn (h : InjOn γ I) : IsSimpleOn γ I := fun p =>
  ⟨fun s hs t ht u hu => by
    have hst : s = t := h hs.1 ht.1 (hs.2.trans ht.2.symm)
    subst hst
    rwa [le_antisymm hu.2 hu.1]⟩

/-- **Simplicity does not depend on the parametrization.** -/
theorem IsReparam.isSimpleOn_iff (h : IsReparam γ I δ J) (hI : I.OrdConnected) :
    IsSimpleOn γ I ↔ IsSimpleOn δ J := by
  obtain ⟨φ, hφ, hm, rfl, he⟩ := h
  constructor
  · refine fun hs p => ⟨?_⟩
    rintro _ ⟨⟨s, hsI, rfl⟩, hsp⟩ _ ⟨⟨t, htI, rfl⟩, htp⟩ z hz
    rcases le_total s t with hst | hts
    · obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hst (hφ.mono (hI.out hsI htI)) hz
      have h1 := (hs p).out ⟨hsI, (he hsI).trans hsp⟩ ⟨htI, (he htI).trans htp⟩ hu
      exact ⟨mem_image_of_mem φ h1.1, (he h1.1).symm.trans h1.2⟩
    · have h1 : z = φ s := le_antisymm (hz.2.trans (hm htI hsI hts)) hz.1
      subst h1
      exact ⟨mem_image_of_mem φ hsI, hsp⟩
  · refine fun hs p => ⟨fun s hsp t htp u hu => ?_⟩
    have huI := hI.out hsp.1 htp.1 hu
    have h1 := (hs p).out (x := φ s) (y := φ t)
      ⟨mem_image_of_mem φ hsp.1, (he hsp.1).symm.trans hsp.2⟩
      ⟨mem_image_of_mem φ htp.1, (he htp.1).symm.trans htp.2⟩
      ⟨hm hsp.1 huI hu.1, hm huI htp.1 hu.2⟩
    exact ⟨huI, (he huI).trans h1.2⟩

/-- A simple and never locally constant path is injective. -/
theorem IsSimpleOn.injOn (h : IsSimpleOn γ I) (hn : NeverLocallyConstantOn γ I) : InjOn γ I := by
  intro s hs t ht hst
  wlog hlt : s ≤ t generalizing s t
  · exact (this ht hs hst.symm (le_of_not_ge hlt)).symm
  by_contra hne
  have hsub := (h (γ s)).out ⟨hs, rfl⟩ ⟨ht, hst.symm⟩
  obtain ⟨u, hu, hu'⟩ := hn s t (hlt.lt_of_ne hne) (hsub.trans inter_subset_left)
  exact hu' (hsub hu).2

end Simple

namespace ParamCurve

variable {X : Type*} [TopologicalSpace X]

/-- **The path in the opposite direction**: `t ↦ γ(-t)` on `-I`. -/
def reverse (c : ParamCurve X) : ParamCurve X where
  toFun t := c.toFun (-t)
  dom := -c.dom
  nonempty := c.nonempty.neg
  ordConnected := ⟨fun _ hx _ hy _ hz =>
    c.ordConnected.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
  continuousOn := c.continuousOn.comp continuous_neg.continuousOn fun _ ht => ht

theorem IsReparam.reverse {c d : ParamCurve X} (h : c.IsReparam d) :
    c.reverse.IsReparam d.reverse := by
  obtain ⟨φ, hφ, hm, hi, he⟩ := h
  refine ⟨fun t => -φ (-t), (hφ.comp continuous_neg.continuousOn fun _ ht => ht).neg,
    fun x hx y hy hxy => neg_le_neg (hm hy hx (neg_le_neg hxy)), ?_, fun t ht => ?_⟩
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      change - -φ (-t) ∈ d.dom
      rw [neg_neg, ← hi]
      exact mem_image_of_mem φ ht
    · intro hz
      obtain ⟨t, ht, h'⟩ : -z ∈ φ '' c.dom := hi ▸ hz
      exact ⟨-t, by change - -t ∈ c.dom; rwa [neg_neg], by simp [h']⟩
  · have := he (show -t ∈ c.dom from ht)
    simpa [ParamCurve.reverse] using this

end ParamCurve

namespace Curve

variable {X : Type*} [TopologicalSpace X]

/-- The curve in the opposite direction. -/
def reverse : Curve X → Curve X :=
  Quot.map ParamCurve.reverse fun _ _ h => h.reverse

@[simp]
theorem reverse_mk (c : ParamCurve X) : (mk c).reverse = mk c.reverse := rfl

/-- **A curve is simple** if one parametrization, and hence each, is simple. -/
def IsSimple : Curve X → Prop :=
  Quot.lift (fun c => IsSimpleOn c.toFun c.dom) fun c _ h =>
    propext (h.isSimpleOn_iff c.ordConnected)

@[simp]
theorem isSimple_mk (c : ParamCurve X) : (mk c).IsSimple ↔ IsSimpleOn c.toFun c.dom := Iff.rfl

/-- The set of points of a curve. -/
def image : Curve X → Set X :=
  Quot.lift (fun c => c.toFun '' c.dom) fun _ _ h => MetricCurves.IsReparam.image_eq h

@[simp]
theorem image_mk (c : ParamCurve X) : (mk c).image = c.toFun '' c.dom := rfl

end Curve

/-- **Simple curves are determined by their image, up to the direction.** Two simple paths on
compact intervals with the same image are equivalent, or one is equivalent to the other in the
opposite direction (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise
2.5.6). The paths need not have finite length. -/
theorem Curve.eq_or_eq_reverse_of_image_eq {X : Type*} [EMetricSpace X] {c d : ParamCurve X}
    (hc : IsSimpleOn c.toFun c.dom) (hd : IsSimpleOn d.toFun d.dom) (hcI : IsCompact c.dom)
    (hdI : IsCompact d.dom) (h : c.toFun '' c.dom = d.toFun '' d.dom) :
    Curve.mk c = Curve.mk d ∨ Curve.mk c = Curve.mk d.reverse := by
  -- Injective representatives.
  obtain ⟨c', hcc', hcn⟩ := exists_neverLocallyConstantOn c
  obtain ⟨d', hdd', hdn⟩ := exists_neverLocallyConstantOn d
  have hc' := ((MetricCurves.IsReparam.isSimpleOn_iff hcc' c.ordConnected).1 hc).injOn hcn
  have hd' := ((MetricCurves.IsReparam.isSimpleOn_iff hdd' d.ordConnected).1 hd).injOn hdn
  have hcompact {c c' : ParamCurve X} (hr : c.IsReparam c') (hI : IsCompact c.dom) :
      IsCompact c'.dom := by
    obtain ⟨φ, hφ, -, hi, -⟩ := hr
    exact hi ▸ hI.image_of_continuousOn hφ
  have hcI' := hcompact hcc' hcI
  have hdI' := hcompact hdd' hdI
  have h' : c'.toFun '' c'.dom = d'.toFun '' d'.dom := by
    rw [← MetricCurves.IsReparam.image_eq hcc', h, MetricCurves.IsReparam.image_eq hdd']
  -- The change of variable is the inverse of `d'` after `c'`.
  let ι : X → ℝ := Function.invFunOn d'.toFun d'.dom
  have hι : ContinuousOn ι (d'.toFun '' d'.dom) :=
    d'.continuousOn.continuousOn_invFunOn_image_of_isCompact hdI' Subset.rfl hd' (by simp)
  let θ : ℝ → ℝ := ι ∘ c'.toFun
  have hθ : ContinuousOn θ c'.dom := hι.comp c'.continuousOn (h' ▸ mapsTo_image _ _)
  have hθv (t : ℝ) (ht : t ∈ c'.dom) : θ t ∈ d'.dom ∧ d'.toFun (θ t) = c'.toFun t := by
    have h1 : c'.toFun t ∈ d'.toFun '' d'.dom := h' ▸ mem_image_of_mem _ ht
    exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩
  have hinj : InjOn θ c'.dom := fun s hs t ht hst => hc' hs ht (by
    rw [← (hθv s hs).2, ← (hθv t ht).2, hst])
  have hθi : θ '' c'.dom = d'.dom := by
    refine Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact (hθv t ht).1) fun z hz => ?_
    obtain ⟨t, ht, h1⟩ : d'.toFun z ∈ c'.toFun '' c'.dom := h' ▸ mem_image_of_mem _ hz
    exact ⟨t, ht, hd' (hθv t ht).1 hz ((hθv t ht).2.trans h1)⟩
  have hIcc : c'.dom = Icc (sInf c'.dom) (sSup c'.dom) :=
    eq_Icc_of_connected_compact ⟨c'.nonempty, c'.ordConnected.isPreconnected⟩ hcI'
  have hle : sInf c'.dom ≤ sSup c'.dom := csInf_le_csSup c'.nonempty hcI'.bddBelow hcI'.bddAbove
  have hmono : StrictMonoOn θ c'.dom ∨ StrictAntiOn θ c'.dom := by
    rw [hIcc] at hθ hinj ⊢
    exact hθ.strictMonoOn_of_injOn_Icc' hle hinj
  rcases hmono with hm | hm
  · left
    refine (mk_eq_mk_of_isReparam hcc').trans (.trans (mk_eq_mk_of_isReparam ?_)
      (mk_eq_mk_of_isReparam hdd').symm)
    exact ⟨θ, hθ, hm.monotoneOn, hθi, fun t ht => (hθv t ht).2.symm⟩
  · right
    refine (mk_eq_mk_of_isReparam hcc').trans (.trans (mk_eq_mk_of_isReparam ?_)
      (mk_eq_mk_of_isReparam hdd'.reverse).symm)
    refine ⟨fun t => -θ t, hθ.neg, fun s hs t ht hst => neg_le_neg (hm.antitoneOn hs ht hst), ?_,
      fun t ht => ?_⟩
    · ext z
      change _ ↔ -z ∈ d'.dom
      rw [← hθi]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht, (neg_neg _).symm⟩
      · rintro ⟨t, ht, h1⟩
        exact ⟨t, ht, by simp [h1]⟩
    · change _ = d'.toFun (- -θ t)
      rw [neg_neg, (hθv t ht).2]

end TopComb.MetricCurves

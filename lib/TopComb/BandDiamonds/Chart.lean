module

public import TopComb.BandDiamonds.Interface

/-!
# Moving a point through a regular level

A product neighborhood permits a continuous change of height supported
inside the neighborhood. The motion fixes every point whose height does
not change.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory AlgebraicTopology
open scoped Classical ContinuousMap

universe u

namespace TopComb.BandDiamonds

open Filter Topology

variable {X : Type u} [TopologicalSpace X] {f : X → ℝ} {l r t : ℝ}

/-- A product chart over an open interval of heights. -/
structure Chart (f : X → ℝ) (l r : ℝ) where
  /-- Fiber over the interval. -/
  Y : Type u
  [top : TopologicalSpace Y]
  /-- Height-preserving parametrization. -/
  e : Y × Ioo l r ≃ₜ {x | f x ∈ Ioo l r}
  height (y : Y) (s : Ioo l r) : f (e (y,s)).val = s.val

attribute [instance] Chart.top

/-- Local product condition at a single cut. -/
def Regular (f : X → ℝ) (t : ℝ) : Prop :=
  ∃ l r : ℝ, l < t ∧ t < r ∧ Nonempty (Chart f l r)

namespace Chart

variable (C : Chart f l r)

theorem inverse_height (x : {x | f x ∈ Ioo l r}) : (C.e.symm x).2.val = f x.val := by
  rw [← C.height (C.e.symm x).1 (C.e.symm x).2,Prod.mk.eta,C.e.apply_symm_apply]

variable {D : Type u} [TopologicalSpace D] (x : D → X) (g : D → ℝ)
  (h : ∀ d, f (x d) ∈ Ioo l r → g d ∈ Ioo l r)

/-- Motion along the fibers of the chart, preserving the first coordinate. -/
def move (d : D) : X :=
  if hd : f (x d) ∈ Ioo l r then
    (C.e ((C.e.symm ⟨x d,hd⟩).1,⟨g d,h d hd⟩)).val
  else x d

omit [TopologicalSpace D] in
theorem fixed (d : D) (hg : g d = f (x d)) : C.move x g h d = x d := by
  unfold move
  split
  · rename_i hd
    let a : {x | f x ∈ Ioo l r} := ⟨x d,hd⟩
    have hs : (⟨g d,h d hd⟩ : Ioo l r) = (C.e.symm a).2 :=
      Subtype.ext (hg.trans (C.inverse_height a).symm)
    rw [hs]
    change (C.e (C.e.symm a)).val = _
    rw [C.e.apply_symm_apply]
  rfl

theorem motion (hf : Continuous f) (hx : Continuous x) (hg : Continuous g)
    (hl : ∀ d, f (x d) ∉ Ioo l r → g =ᶠ[𝓝 d] f ∘ x) :
    Continuous (C.move x g h) ∧ ∀ d, f (C.move x g h d) = g d := by
  constructor
  · let A := {d | f (x d) ∈ Ioo l r}
    have ho : IsOpen A := isOpen_Ioo.preimage (hf.comp hx)
    have hc : ContinuousOn (C.move x g h) A := by
      rw [continuousOn_iff_continuous_domRestrict]
      let u (d : A) : {x | f x ∈ Ioo l r} := ⟨x d,d.property⟩
      let v (d : A) : Ioo l r := ⟨g d,h d d.property⟩
      have hu : Continuous u := (hx.comp continuous_subtype_val).subtype_mk _
      have hv : Continuous v := (hg.comp continuous_subtype_val).subtype_mk _
      have hw := continuous_subtype_val.comp
        (C.e.continuous.comp ((C.e.symm.continuous.comp hu).fst.prodMk hv))
      apply hw.congr
      intro d
      change _ = C.move x g h d.val
      rw [move,dite_eq_left (show f (x d.val) ∈ Ioo l r from d.property)]
      rfl
    rw [continuous_iff_continuousAt]
    intro d
    by_cases hd : d ∈ A
    · exact ho.continuousOn_iff.mp hc hd
    exact hx.continuousAt.congr_of_eventuallyEq
      ((hl d hd).mono fun y hy => C.fixed x g h y hy)
  intro d
  unfold move
  split
  · exact C.height _ _
  · rename_i hd
    exact (hl d hd).self_of_nhds.symm

end Chart

end TopComb.BandDiamonds

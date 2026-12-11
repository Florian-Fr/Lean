module

public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic

@[expose] public section

/-!
# Lifted motion planning algorithms

The uncurried form of Definition 3.2 of Frick--Superdock, arXiv:1906.04417.
The main continuity lemma isolates the shrinking-window argument at the equator:
the lifts themselves need not converge, provided their images do.
-/

noncomputable section

open Set Filter Topology
open scoped Classical

namespace TopComb.MotionPlanning

variable {Y Z X : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The parameter space on which a lifted motion planner must be continuous. -/
def plannerDomain (r : Y → Y → Prop) : Set (ℝ × Y × Y × ℝ) :=
  {p | p.1 ∈ Ioc 0 1 ∧ r p.2.1 p.2.2.1 ∧ p.2.2.2 ∈ Icc 0 1}

/-- A lifted motion planning algorithm, in uncurried form. -/
structure LiftedMPA (φ : Y → Z) (r : Y → Y → Prop) where
  s : ℝ → Y → Y → ℝ → Y
  cont : ContinuousOn (fun p : ℝ × Y × Y × ℝ => s p.1 p.2.1 p.2.2.1 p.2.2.2)
    (plannerDomain r)
  start : ∀ w y₀ y₁, w ∈ Ioc (0 : ℝ) 1 → r y₀ y₁ → s w y₀ y₁ 0 = y₀
  finish : ∀ w y₀ y₁, w ∈ Ioc (0 : ℝ) 1 → r y₀ y₁ → s w y₀ y₁ 1 = y₁
  lifted : ∀ y, ∀ V ∈ 𝓝 (φ y), ∃ U ∈ 𝓝 (φ y), ∃ δ > 0, ∀ w y₀ y₁ t,
    w ∈ Ioc (0 : ℝ) 1 → w < δ → r y₀ y₁ → t ∈ Icc (0 : ℝ) 1 →
    φ y₀ ∈ U → φ y₁ ∈ U → φ (s w y₀ y₁ t) ∈ V

namespace LiftedMPA

variable {φ : Y → Z} {r : Y → Y → Prop} (S : LiftedMPA φ r)

/-- The defining lifted condition expressed as convergence of nets. In particular,
no continuity of the two lifts at the limiting parameter is required. -/
theorem tendsto_projected {ι : Type*} {l : Filter ι} {a b : ι → Y}
    {w t : ι → ℝ} {y : Y}
    (ha : Tendsto (φ ∘ a) l (𝓝 (φ y)))
    (hb : Tendsto (φ ∘ b) l (𝓝 (φ y)))
    (hw : Tendsto w l (𝓝 0))
    (hvalid : ∀ᶠ i in l, w i ∈ Ioc (0 : ℝ) 1 ∧ r (a i) (b i) ∧ t i ∈ Icc 0 1) :
    Tendsto (fun i => φ (S.s (w i) (a i) (b i) (t i))) l (𝓝 (φ y)) := by
  refine tendsto_def.mpr ?_
  intro V hV
  obtain ⟨U, hU, δ, hδ, hS⟩ := S.lifted y V hV
  have hwa : ∀ᶠ i in l, w i < δ := hw (Iio_mem_nhds hδ)
  filter_upwards [ha hU, hb hU, hwa, hvalid] with i hai hbi hwi hi
  exact hS (w i) (a i) (b i) (t i) hi.1 hwi hi.2.1 hi.2.2 hai hbi

/-- Fill between two endpoint lifts away from a closed exceptional set. On the
exceptional set the first endpoint is retained exactly. -/
def splice [TopologicalSpace X] (E : Set X) (a b : X → Y) (w t : X → ℝ) : X → Y :=
  fun x => if x ∈ E then a x else S.s (w x) (a x) (b x) (t x)

@[simp] theorem splice_of_mem [TopologicalSpace X] (E : Set X) (a b : X → Y)
    (w t : X → ℝ) {x : X} (hx : x ∈ E) : S.splice E a b w t x = a x := by
  simp [splice, hx]

@[simp] theorem splice_of_not_mem [TopologicalSpace X] (E : Set X) (a b : X → Y)
    (w t : X → ℝ) {x : X} (hx : x ∉ E) :
    S.splice E a b w t x = S.s (w x) (a x) (b x) (t x) := by
  simp [splice, hx]

/-- Continuity of the splice before projection, away from the exceptional set. -/
theorem continuousOn_splice [TopologicalSpace X] (E : Set X) (a b : X → Y)
    (w t : X → ℝ) (ha : ContinuousOn a Eᶜ) (hb : ContinuousOn b Eᶜ)
    (hw : ContinuousOn w Eᶜ) (ht : ContinuousOn t Eᶜ)
    (hvalid : ∀ x ∉ E, w x ∈ Ioc (0 : ℝ) 1 ∧ r (a x) (b x) ∧ t x ∈ Icc 0 1) :
    ContinuousOn (S.splice E a b w t) Eᶜ := by
  have hp : ContinuousOn (fun x => (w x, a x, b x, t x)) Eᶜ :=
    hw.prodMk (ha.prodMk (hb.prodMk ht))
  have hc := S.cont.comp hp (fun x hx => hvalid x hx)
  exact hc.congr (fun x hx => by simp [splice, show x ∉ E from hx])

/-- The shrinking-window argument at a point of the exceptional set. The two
projected endpoint maps must agree there; the lifts need not agree. -/
theorem continuousAt_projected_splice [TopologicalSpace X] (E : Set X)
    (a b : X → Y) (w t : X → ℝ) {x : X} (hx : x ∈ E)
    (ha : ContinuousAt (φ ∘ a) x) (hb : ContinuousAt (φ ∘ b) x)
    (hab : φ (b x) = φ (a x)) (hw : ContinuousAt w x) (hzero : w x = 0)
    (hvalid : ∀ x ∉ E, w x ∈ Ioc (0 : ℝ) 1 ∧ r (a x) (b x) ∧ t x ∈ Icc 0 1) :
    ContinuousAt (φ ∘ S.splice E a b w t) x := by
  rw [ContinuousAt, show (φ ∘ S.splice E a b w t) x = φ (a x) by simp [hx]]
  refine tendsto_def.mpr ?_
  intro V hV
  obtain ⟨U, hU, δ, hδ, hS⟩ := S.lifted (a x) V hV
  have hwa : ∀ᶠ z in 𝓝 x, w z < δ := hw (Iio_mem_nhds (by simpa [hzero] using hδ))
  have hba : Tendsto (φ ∘ b) (𝓝 x) (𝓝 (φ (a x))) := by
    rw [ContinuousAt] at hb
    simpa only [Function.comp_apply, hab] using hb
  filter_upwards [ha hU, ha hV, hba hU, hwa] with z hza hzV hzb hzw
  by_cases hz : z ∈ E
  · simpa [Function.comp_def, splice, hz] using hzV
  · simpa [Function.comp_def, splice, hz] using
      hS (w z) (a z) (b z) (t z) (hvalid z hz).1 hzw
        (hvalid z hz).2.1 (hvalid z hz).2.2 hza hzb

/-- Global continuity after projection. This is the topological content of the
first claim in the proof of Theorem 3.5. -/
theorem continuous_projected_splice [TopologicalSpace X] (E : Set X) (hE : IsClosed E)
    (a b : X → Y) (w t : X → ℝ) (hφ : Continuous φ)
    (ha : ContinuousOn a Eᶜ) (hb : ContinuousOn b Eᶜ)
    (hpa : Continuous (φ ∘ a)) (hpb : Continuous (φ ∘ b))
    (hab : ∀ x ∈ E, φ (b x) = φ (a x)) (hw : Continuous w)
    (hzero : ∀ x ∈ E, w x = 0) (ht : ContinuousOn t Eᶜ)
    (hvalid : ∀ x ∉ E, w x ∈ Ioc (0 : ℝ) 1 ∧ r (a x) (b x) ∧ t x ∈ Icc 0 1) :
    Continuous (φ ∘ S.splice E a b w t) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ E
  · exact S.continuousAt_projected_splice E a b w t hx hpa.continuousAt
      hpb.continuousAt (hab x hx) hw.continuousAt (hzero x hx) hvalid
  · exact hφ.continuousAt.comp
      ((S.continuousOn_splice E a b w t ha hb hw.continuousOn ht hvalid).continuousAt
        (hE.isOpen_compl.mem_nhds hx))

end LiftedMPA

end TopComb.MotionPlanning

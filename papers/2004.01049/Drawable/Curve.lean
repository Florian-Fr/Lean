module

public import Drawable.GeometryDefs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.Clopen

/-! # Plane curves

Unit normals, signed curvature, Jordan loops and their interior regions, and the rolling-disk
property of Lemma 4.1 of arXiv:2004.01049. The interior region is the union of the bounded
components of the complement of the trace; by the Jordan curve theorem it is the bounded
component.
-/

@[expose] public section

noncomputable section

open Set Metric Topology

namespace Drawable

/-- The unit normal of a curve parametrized by arc length: the tangent rotated by `π / 2`. -/
def nrm (γ : ℝ → P) (s : ℝ) : P := perp (deriv γ s)

/-- The signed curvature `k`, with `γ'' = k n` for a curve parametrized by arc length. -/
def curv (γ : ℝ → P) (s : ℝ) : ℝ := inner ℝ (deriv (deriv γ) s) (nrm γ s)

/-- A Jordan loop: a continuous periodic curve that is injective on one period. -/
def IsJordanLoop (γ : ℝ → P) : Prop :=
  Continuous γ ∧ ∃ L > 0, Function.Periodic γ L ∧ InjOn γ (Ico 0 L)

/-- The interior region of a closed curve: the points off its trace whose component in the
complement of the trace is bounded. -/
def interiorRegion (γ : ℝ → P) : Set P :=
  {x | x ∉ range γ ∧ Bornology.IsBounded (connectedComponentIn (range γ)ᶜ x)}

/-- The conclusion of Lemma 4.1 of arXiv:2004.01049 for all parameters: the unit circles centered
at `γ s ± n s` do not contain `γ t` for `0 < |t - s| < ε`. -/
def HasRollingDisks (γ : ℝ → P) : Prop :=
  ∃ ε > 0, ∀ s t, 0 < |t - s| → |t - s| < ε →
    1 < dist (γ t) (γ s + nrm γ s) ∧ 1 < dist (γ t) (γ s - nrm γ s)

/-- Off a set of junction parameters with finitely many points in each bounded interval, the
curve is `C²` with locally constant signed curvature of absolute value at most `1 / r`: for a
curve parametrized by arc length, a concatenation of line segments and circular arcs of radius at
least `r`. -/
def IsPiecewiseArcsAndSegments (γ : ℝ → P) (r : ℝ) : Prop :=
  ∃ J : Set ℝ, (∀ a b, (J ∩ Icc a b).Finite) ∧
    ∀ s ∉ J, ContDiffAt ℝ 2 γ s ∧ (∀ᶠ t in 𝓝 s, curv γ t = curv γ s) ∧ |curv γ s| ≤ 1 / r

/-- A preconnected set off the trace that meets the interior region lies in it. -/
theorem subset_interiorRegion_of_isPreconnected {γ : ℝ → P} {K : Set P} (hK : IsPreconnected K)
    (hKF : K ⊆ (range γ)ᶜ) (hne : (K ∩ interiorRegion γ).Nonempty) : K ⊆ interiorRegion γ := by
  obtain ⟨y, hyK, hyF, hyb⟩ := hne
  have hsub := hK.subset_connectedComponentIn hyK hKF
  intro z hz
  refine ⟨hKF hz, ?_⟩
  rwa [← connectedComponentIn_eq (hsub hz)]

/-- A preconnected set off the trace that contains a point outside the interior region misses
the interior region. -/
theorem disjoint_interiorRegion_of_isPreconnected {γ : ℝ → P} {K : Set P} (hK : IsPreconnected K)
    (hKF : K ⊆ (range γ)ᶜ) {z : P} (hzK : z ∈ K) (hz : z ∉ interiorRegion γ) :
    Disjoint K (interiorRegion γ) := by
  rw [Set.disjoint_iff]
  intro y ⟨hyK, hyR⟩
  exact hz (subset_interiorRegion_of_isPreconnected hK hKF ⟨y, hyK, hyR⟩ hzK)

/-- The interior region misses the trace. -/
theorem interiorRegion_subset_compl (γ : ℝ → P) : interiorRegion γ ⊆ (range γ)ᶜ :=
  fun _ hx => hx.1

/-- If the trace is closed, every point of the closure of the interior region lies in the
interior region or on the trace. -/
theorem closure_interiorRegion_subset {γ : ℝ → P} (hF : IsClosed (range γ)) :
    closure (interiorRegion γ) ⊆ interiorRegion γ ∪ range γ := by
  intro x hx
  by_contra hxn
  simp only [mem_union, not_or] at hxn
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl x hxn.2
  have hdisj := disjoint_interiorRegion_of_isPreconnected (convex_ball x ρ).isPreconnected
    hball (mem_ball_self hρ) hxn.1
  obtain ⟨y, hyR, hyb⟩ := Metric.mem_closure_iff.1 hx ρ hρ
  exact Set.disjoint_left.1 hdisj (by rwa [mem_ball, dist_comm]) hyR

end Drawable

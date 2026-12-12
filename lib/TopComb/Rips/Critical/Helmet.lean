module

public import Mathlib.SetTheory.Cardinal.Order
public import PaperLib.Topology.MetricSpace.Correspondence

@[expose] public section

/-! # Odd extensions and distortion under the helmet construction -/

noncomputable section

namespace TopComb.Rips

open Set Metric
open scoped ENNReal

variable {X Y : Type*}

/-- Choose one point in each orbit of a fixed-point-free involution. -/
def fundamentalDomain (τ : X → X) : Set X := {x | WellOrderingRel x (τ x)}

theorem flip_mem_fundamentalDomain {τ : X → X} (ht : Function.Involutive τ)
    (hf : ∀ x, τ x ≠ x) (x : X) : τ x ∈ fundamentalDomain τ ↔ x ∉ fundamentalDomain τ := by
  change WellOrderingRel (τ x) (τ (τ x)) ↔ ¬ WellOrderingRel x (τ x)
  rw [ht x]
  refine ⟨fun h₁ h₂ => asymm h₁ h₂, ?_⟩
  intro hn
  rcases trichotomous_of WellOrderingRel x (τ x) with h | h | h
  · exact (hn h).elim
  · exact (hf x h.symm).elim
  · exact h

/-- If a real height function changes sign under an involution, one can choose its
orbit representatives in the closed upper half-space. -/
def upperFundamentalDomain (τ : X → X) (height : X → ℝ) : Set X :=
  {x | 0 < height x ∨ height x = 0 ∧ x ∈ fundamentalDomain τ}

theorem mem_upperFundamentalDomain_nonneg {τ : X → X} {height : X → ℝ} {x : X}
    (hx : x ∈ upperFundamentalDomain τ height) : 0 ≤ height x :=
  hx.elim le_of_lt (fun h => h.1.ge)

theorem flip_mem_upperFundamentalDomain {τ : X → X} (ht : Function.Involutive τ)
    (hf : ∀ x, τ x ≠ x) {height : X → ℝ} (hh : ∀ x, height (τ x) = -height x) (x : X) :
    τ x ∈ upperFundamentalDomain τ height ↔ x ∉ upperFundamentalDomain τ height := by
  change (0 < height (τ x) ∨ height (τ x) = 0 ∧ τ x ∈ fundamentalDomain τ) ↔
    ¬ (0 < height x ∨ height x = 0 ∧ x ∈ fundamentalDomain τ)
  rw [hh, flip_mem_fundamentalDomain ht hf]
  rcases lt_trichotomy (height x) 0 with h | h | h
  · simp [h, ne_of_lt h, not_lt_of_ge h.le]
  · simp [h]
  · simp [h, ne_of_gt h, not_lt_of_ge h.le]

/-- Keep the original function on the chosen half and reflect its values on the
opposite half. The construction uses no continuity hypothesis. -/
noncomputable def helmetOn (τ : X → X) (σ : Y → Y) (C : Set X) (f : X → Y) (x : X) : Y := by
  classical
  exact if x ∈ C then f x else σ (f (τ x))

theorem helmetOn_of_mem {τ : X → X} {σ : Y → Y} {C : Set X} {f : X → Y} {x : X} (hx : x ∈ C) :
    helmetOn τ σ C f x = f x := by simp [helmetOn,hx]

theorem helmetOn_of_notMem {τ : X → X} {σ : Y → Y} {C : Set X} {f : X → Y} {x : X} (hx : x ∉ C) :
    helmetOn τ σ C f x = σ (f (τ x)) := by simp [helmetOn,hx]

theorem helmetOn_equivariant {τ : X → X} {σ : Y → Y} {C : Set X}
    (ht : Function.Involutive τ) (hs : Function.Involutive σ) (hC : ∀ x, τ x ∈ C ↔ x ∉ C)
    (f : X → Y) (x : X) : helmetOn τ σ C f (τ x) = σ (helmetOn τ σ C f x) := by
  classical
  by_cases hx : x ∈ C
  · have hnx : τ x ∉ C := fun h => (hC x).mp h hx
    rw [helmetOn_of_notMem hnx, helmetOn_of_mem hx, ht x]
  · rw [helmetOn_of_mem ((hC x).mpr hx), helmetOn_of_notMem hx, hs]

/-- A global odd function obtained by reflecting from an orbit section. -/
def oddify (τ : X → X) (σ : Y → Y) (f : X → Y) : X → Y :=
  helmetOn τ σ (fundamentalDomain τ) f

theorem oddify_equivariant {τ : X → X} {σ : Y → Y}
    (ht : Function.Involutive τ) (hs : Function.Involutive σ) (hf : ∀ x, τ x ≠ x)
    (f : X → Y) (x : X) : oddify τ σ f (τ x) = σ (oddify τ σ f x) :=
  helmetOn_equivariant ht hs (flip_mem_fundamentalDomain ht hf) f x

private theorem distance_preserved_of_complement {W : Type*} [PseudoMetricSpace W]
    {L : ℝ} (s : W → W) (h : ∀ x y, dist x (s y) = L - dist x y) (x y : W) :
    dist (s x) (s y) = dist x y := by
  rw [h, dist_comm (s x) y, h, dist_comm y x]
  ring

/-- Reflection preserves any distortion bound on the selected half when the
two metrics have the same distance-complement identity. -/
theorem helmetOn_distortion_le {τ : X → X} {σ : Y → Y} {C : Set X}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {L : ℝ} {D : ℝ≥0∞}
    (hC : ∀ x, τ x ∈ C ↔ x ∉ C)
    (hX : ∀ x y, dist x (τ y) = L - dist x y) (hY : ∀ x y, dist x (σ y) = L - dist x y)
    (f : X → Y) (hf : ∀ x ∈ C, ∀ y ∈ C, edist (dist x y) (dist (f x) (f y)) ≤ D) :
    mapEDistortion (helmetOn τ σ C f) ≤ D := by
  classical
  have comp (a b : ℝ) : edist (L-a) (L-b) = edist a b := by
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, show (L-a)-(L-b) = b-a by ring,
      abs_sub_comm b a]
  apply mapEDistortion_le_iff.mpr
  intro x y
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
  · simpa only [helmetOn_of_mem hx, helmetOn_of_mem hy] using hf x hx y hy
  · rw [helmetOn_of_mem hx,helmetOn_of_notMem hy, hY]
    have h : dist x y = L - dist x (τ y) := by rw [hX]; ring
    rw [h,comp]
    exact hf x hx (τ y) ((hC y).mpr hy)
  · rw [helmetOn_of_notMem hx,helmetOn_of_mem hy,dist_comm (σ (f (τ x))) (f y),
        dist_comm x y,hY]
    have h : dist y x = L - dist y (τ x) := by rw [hX]; ring
    rw [h,comp]
    exact hf y hy (τ x) ((hC x).mpr hx)
  · rw [helmetOn_of_notMem hx,helmetOn_of_notMem hy,distance_preserved_of_complement σ hY]
    have h : dist x y = dist (τ x) (τ y) := (distance_preserved_of_complement τ hX x y).symm
    rw [h]
    exact hf (τ x) ((hC x).mpr hx) (τ y) ((hC y).mpr hy)

end TopComb.Rips

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.Diam
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Tactic

@[expose] public section

/-!
# Definitions for discontinuous Brouwer maps

The unit ball has its Euclidean subtype metric. Epsilon-continuity is the
paper's local image-diameter condition; it makes no continuity assumption.
The scalar parameter is nonnegative in every approximation theorem, avoiding
the truncation of negative reals by `ENNReal.ofReal`.
-/

noncomputable section

open Set Metric Filter
open scoped Topology

namespace OptimalBrouwer

abbrev Ball (n : ℕ) := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

instance (n : ℕ) : CompactSpace (Ball n) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

def origin (n : ℕ) : Ball n := ⟨0, by simp⟩

instance (n : ℕ) : Inhabited (Ball n) := ⟨origin n⟩

theorem norm_coe_le_one {n : ℕ} (x : Ball n) :
    ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := by
  simpa only [mem_closedBall, dist_zero_right] using x.property

def R (n : ℕ) : ℝ := Real.sqrt (2 * ((n : ℝ) + 1) / n)

def IsEpsContinuous {X Y : Type*} [TopologicalSpace X] [PseudoEMetricSpace Y]
    (ε : ℝ) (f : X → Y) : Prop :=
  ∀ x, ∃ U ∈ 𝓝 x, Metric.ediam (f '' U) ≤ ENNReal.ofReal ε

theorem R_nonneg (n : ℕ) : 0 ≤ R n := Real.sqrt_nonneg _

theorem R_pos {n : ℕ} (hn : 1 ≤ n) : 0 < R n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact Real.sqrt_pos.2 (div_pos (by positivity) hn')

theorem R_sq {n : ℕ} (hn : 1 ≤ n) : R n ^ 2 = 2 * ((n : ℝ) + 1) / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact Real.sq_sqrt (le_of_lt (div_pos (by positivity) hn'))

@[simp] theorem R_one : R 1 = 2 := by
  norm_num [R]

theorem R_le_two {n : ℕ} (hn : 1 ≤ n) : R n ≤ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hns : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn'
  have hs := R_sq hn
  have hq : 2 * ((n : ℝ) + 1) / n ≤ 4 := (div_le_iff₀ hns).2 (by linarith)
  nlinarith [R_nonneg n]

theorem R_lt_two {n : ℕ} (hn : 2 ≤ n) : R n < 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hns : 0 < (n : ℝ) := by linarith
  have hs := R_sq (by omega : 1 ≤ n)
  have hq : 2 * ((n : ℝ) + 1) / n < 4 := (div_lt_iff₀ hns).2 (by linarith)
  nlinarith [R_nonneg n]

theorem IsEpsContinuous.mono {X Y : Type*} [TopologicalSpace X]
    [PseudoEMetricSpace Y] {ε η : ℝ} {f : X → Y}
    (hf : IsEpsContinuous ε f) (h : ε ≤ η) : IsEpsContinuous η f := by
  intro x
  obtain ⟨U, hU, hd⟩ := hf x
  exact ⟨U, hU, hd.trans (ENNReal.ofReal_le_ofReal h)⟩

/-- A global image-diameter bound implies the local condition. -/
theorem isEpsContinuous_of_dist_le {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {ε : ℝ} {f : X → Y}
    (hf : ∀ x y, dist (f x) (f y) ≤ ε) : IsEpsContinuous ε f := by
  intro x
  refine ⟨univ, univ_mem, Metric.ediam_le_iff.2 ?_⟩
  rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (hf a b)

end OptimalBrouwer

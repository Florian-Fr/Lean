module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.MetricConvergence.GromovHausdorffDistance
public import TopComb.BorsukUlam
public import TopComb.BallDistance.Alpha

/-! # Unit balls and chord distances

The Euclidean balls in arXiv:2609.09652 carry the ambient norm
metric. For a noncompact ball the correspondence distance takes
values in the extended nonnegative reals.
-/

@[expose] public section
noncomputable section
namespace TopComb.BallDistance

open Metric Set GromovHausdorff MetricConvergence Examples

/-- The closed unit ball with its induced metric. -/
abbrev Disk (E : Type*) [NormedAddCommGroup E] := ↥(closedBall (0 : E) 1)

/-- The Euclidean ball `Bⁿ`. -/
abbrev Ball (n : ℕ) := Disk (Space n)

variable {E : Type*} [NormedAddCommGroup E]

theorem norm_le (x : Disk E) : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property

theorem dist_le_two (x y : Disk E) : dist x y ≤ 2 := by
  rw [Subtype.dist_eq,dist_eq_norm]
  linarith [norm_sub_le x.val y.val,norm_le x,norm_le y]

theorem diam_le_two (E : Type*) [NormedAddCommGroup E] :
    diam (univ : Set (Disk E)) ≤ 2 :=
  diam_le_of_forall_dist_le zero_le_two fun x _ y _ => dist_le_two x y

theorem distance_le_one (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F] :
    correspondenceEGHDist (Disk E) (Disk F) ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  refine Metric.IsCorrespondence.correspondenceEGHDist_le (R := univ)
    ⟨fun _ => ⟨Classical.arbitrary _,trivial⟩,fun _ => ⟨Classical.arbitrary _,trivial⟩⟩
    zero_le_one (fun p _ q _ => ?_)
  have := dist_nonneg (x := p.1) (y := q.1)
  have := dist_nonneg (x := p.2) (y := q.2)
  rw [abs_le]
  constructor <;> linarith [dist_le_two p.1 q.1,dist_le_two p.2 q.2]

/-- Inclusion of the unit sphere into the closed ball. -/
def boundary {m : ℕ} (x : Sphere m) : Ball (m+1) :=
  ⟨x,mem_closedBall.mpr (mem_sphere.mp x.property).le⟩

theorem boundary_isometry {m : ℕ} : Isometry (boundary (m := m)) := fun _ _ => rfl

theorem opposite {m : ℕ} (x : Sphere m) : dist x (-x) = 2 := by
  rw [Subtype.dist_eq,dist_eq_norm]
  change ‖x.val - -x.val‖ = 2
  rw [sub_neg_eq_add,← two_smul ℝ,norm_smul]
  simp

end TopComb.BallDistance

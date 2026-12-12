module

public import TransversalEquipartitions.Defs
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Homogeneous coordinates for finite transversals

The lift of the point configuration in Proposition 2.2 of arXiv:2210.15423 is completed
by a basis and its negative sum. Its span is the whole homogeneous coordinate space.
-/

@[expose] public section

noncomputable section

open Finset Set Submodule
open scoped RealInnerProductSpace

namespace TransversalEquipartitions

/-- Append the homogeneous coordinate `1`. -/
def liftPoint {d : ℕ} (x : Pt d) : Pt (d + 1) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp 1)

/-- The first `d` coordinates of a homogeneous normal. -/
def spatialPart {d : ℕ} (u : Pt (d + 1)) : Pt d :=
  WithLp.toLp 2 (fun i => u i.castSucc)

theorem inner_liftPoint {d : ℕ} (x : Pt d) (u : Pt (d + 1)) :
    ⟪liftPoint x, u⟫ = ⟪spatialPart u, x⟫ + u (Fin.last d) := by
  simp [PiLp.inner_apply, Fin.sum_univ_castSucc, liftPoint, spatialPart, mul_comm]

theorem eq_zero_of_spatialPart_eq_zero {d : ℕ} {u : Pt (d + 1)}
    (hu : spatialPart u = 0) (hlast : u (Fin.last d) = 0) : u = 0 := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact hlast
  · exact congrArg (fun z : Pt d => z i) hu

/-- The original point indices inside the completed configuration. -/
def originalIndex (m d : ℕ) : Fin m ↪ Fin (m + d + 2) where
  toFun j := (j.castAdd (d + 1)).castSucc
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin (m + d + 2) => j.val) h)

@[simp] theorem originalIndex_apply (m d : ℕ) (j : Fin m) :
    originalIndex m d j = (j.castAdd (d + 1)).castSucc := rfl

/-- A centered spanning completion of the homogeneous lift. -/
def completedLift {m d : ℕ} (Y : Fin m → Pt d) : Fin (m + d + 2) → Pt (d + 1) :=
  let first := Fin.append (fun j => liftPoint (Y j))
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ)
  Fin.snoc first (-∑ j, first j)

@[simp] theorem completedLift_original {m d : ℕ} (Y : Fin m → Pt d) (j : Fin m) :
    completedLift Y (originalIndex m d j) = liftPoint (Y j) := by
  rw [originalIndex_apply]
  dsimp only [completedLift]
  rw [Fin.snoc_castSucc, Fin.append_left]

theorem sum_completedLift {m d : ℕ} (Y : Fin m → Pt d) :
    ∑ j, completedLift Y j = 0 := by
  unfold completedLift
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  exact add_neg_cancel _

theorem span_completedLift {m d : ℕ} (Y : Fin m → Pt d) :
    span ℝ (range (completedLift Y)) = ⊤ := by
  apply top_unique
  rw [← (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.span_eq]
  apply span_mono
  rintro _ ⟨i, rfl⟩
  refine ⟨(i.natAdd m).castSucc, ?_⟩
  simp only [completedLift, Fin.snoc_castSucc, Fin.append_right,
    OrthonormalBasis.coe_toBasis]

/-- A scalar linear functional takes every intermediate value on a convex hull. -/
theorem exists_inner_eq_of_bounds {d : ℕ} {S : Set (Pt d)} (u : Pt d) (c : ℝ)
    {a b : Pt d} (ha : a ∈ S) (hb : b ∈ S) (hlo : ⟪u, a⟫ ≤ c)
    (hhi : c ≤ ⟪u, b⟫) : ∃ z ∈ convexHull ℝ S, ⟪u, z⟫ = c := by
  exact (convex_convexHull ℝ S).isPreconnected.intermediate_value
    (subset_convexHull ℝ S ha) (subset_convexHull ℝ S hb)
    (by fun_prop) ⟨hlo, hhi⟩

end TransversalEquipartitions

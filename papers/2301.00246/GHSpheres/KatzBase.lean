module

public import GHSpheres.KatzTetra

@[expose] public section

/-!
# Four classes in a spherical configuration

The cutoff for separating the four vertices of a tetrahedron is also the
cutoff for identifying different representatives of one vertex.
-/

noncomputable section
namespace GHSpheres.Katz

open scoped RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- Dot product at the projective packing threshold. -/
def cutoff : ℝ := 1 / Real.sqrt 5

theorem cutoff_lt_half : cutoff < 1 / 2 := by
  have h : 2 < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
  exact one_div_lt_one_div_of_lt (by norm_num) h

/-- A simplex below the upper endpoint in Remark 5.7. -/
structure Small (A : Finset E) : Prop where
  unit : ∀ x ∈ A, ‖x‖ = 1
  dot : ∀ x ∈ A, ∀ y ∈ A, -cutoff < ⟪x, y⟫

/-- A tetrahedron in a given face whose convex hull contains zero. -/
structure Base (A T : Finset E) : Prop where
  sub : T ⊆ A
  card : T.card = 4
  zero : (0:E) ∈ convexHull ℝ (T : Set E)

/-- Same class at the packing scale. -/
def Close (x y : E) : Prop := cutoff ≤ ⟪x, y⟫

theorem Small.half {A : Finset E} (h : Small A) :
    ∀ x ∈ A, ∀ y ∈ A, -1 / 2 < ⟪x, y⟫ := by
  intro x hx y hy
  linarith [cutoff_lt_half, h.dot x hx y hy]

end GHSpheres.Katz

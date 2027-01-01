module

public import TopComb.RipsOperations.Gluing

/-!
# Theorem D on explicit metric representatives

Use the first coordinate vector on each round sphere as the basepoint
and take successive metric wedge sums. The resulting statement has
only the dimension and its numerical bound as parameters.
-/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex Metric Real
open TopComb.OperationStability TopComb.Persistence
open scoped Classical

namespace TopComb.RipsOperations

/-- A metric space and a chosen attaching point. -/
structure Based where
  /-- Carrier of the metric. -/
  space : Type
  /-- Distance structure. -/
  metric : MetricSpace space
  /-- Attaching point. -/
  base : space

attribute [instance] Based.metric

/-- The sphere with first coordinate vector as basepoint. -/
def basedSphere (n : ℕ) : Based where
  space := ArcSphere n
  metric := inferInstance
  base := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩

/-- Wedge, retaining the common attaching point. -/
def Based.glue (U V : Based) : Based where
  space := Glue U.base V.base
  metric := inferInstance
  base := Glue.left U.base

/-- The wedge from `S¹` through `S^(j+1)`. -/
def sphereSequence : ℕ → Based
  | 0 => basedSphere 1
  | j+1 => (sphereSequence j).glue (basedSphere (j+2))

theorem sphereSequence_bouquet (j : ℕ) : Bouquet (j+1) (sphereSequence j).space := by
  induction j with
  | zero => exact .circle (ArcSphere.model 1)
  | succ j ih =>
    exact .attach ih (ArcSphere.model (j+2))
      (Glue.wedge (sphereSequence j).base (basedSphere (j+2)).base)

/-- The metric representative `SRPⁿ` of the paper for positive `n`. -/
abbrev sphereWedge (n : ℕ) := (sphereSequence (n-1)).space

theorem sphereWedge_bouquet (n : ℕ) (hn : 1 ≤ n) : Bouquet n (sphereWedge n) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact sphereSequence_bouquet j

/-- Theorem D of arXiv:2503.17130 on the quotient metric of diameter π and the
iterated metric wedge, with `Sq¹` on degree one as the witness. -/
theorem projective_separation (n : ℕ) (hn : 2 ≤ n) :
    (∀ m, dI (homology (ArcProjective n) m) (homology (sphereWedge n) m) <
      ENNReal.ofReal (π / 4)) ∧
    ENNReal.ofReal (π / 3) ≤ dI (squareImage (ArcProjective n)) (squareImage (sphereWedge n)) :=
  separation hn (ArcProjective.model n) (sphereWedge_bouquet n (by omega))

end TopComb.RipsOperations

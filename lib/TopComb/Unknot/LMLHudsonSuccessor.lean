module

public import TopComb.Unknot.LMLHudsonRecursion
public import TopComb.Unknot.LMLHudsonMeridian

@[expose] public section

/-!
# Compatible cuts for the successor step of product unknotting

A cut reduces the sphere factor by one dimension. The north meridian is the
disk over the center of the top cube face. Its whole parametrization may be
assumed shared when constructing the two cuts.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.LML

/-- The center of the top face of the unit cube sphere. -/
def northMeridian (m : ℕ) : sphere (0 : Fin (m+1) → ℝ) 1 :=
  ⟨Fin.snoc 0 (1:ℝ), mem_sphere_iff_exists.2
    ⟨fun j => Fin.lastCases (by simp) (fun t => by simp) j, Fin.last m, by simp⟩⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two same-ball cuts and their identically parametrized lower product. -/
structure ProductCutPair (k m a : ℕ) (B : Set E) {X Y : Set E}
    (i : PLEquiv (complementaryProduct k (m+2)) X) (j : PLEquiv (complementaryProduct k (m+2)) Y) where
  source : BallPairCut a (k+(m+2)) B X
  target : BallPairCut a (k+(m+2)) B Y
  pieces : ∀ s, (i.symm.trans j).MapsPair (source.half s).ambient (target.half s).ambient
  outside : ∀ s, (source.half s).outside = (target.half s).outside
  lowerSource : PLEquiv (complementaryProduct k (m+1)) (X ∩ source.seam)
  lowerTarget : PLEquiv (complementaryProduct k (m+1)) (Y ∩ target.seam)
  sourceProper : ∀ z, (lowerSource.toHomeomorph z : E) ∈ plBoundary (a+1) source.seam ↔ z.val.1 ∈ sphere 0 1
  targetProper : ∀ z, (lowerTarget.toHomeomorph z : E) ∈ plBoundary (a+1) target.seam ↔ z.val.1 ∈ sphere 0 1
  agree : ∀ z, ((i.symm.trans j).toHomeomorph ⟨lowerSource.toHomeomorph z,(lowerSource.toHomeomorph z).2.1⟩ : E)
    = lowerTarget.toHomeomorph z

/-- Geometric cut construction after aligning the north meridian and old boundary. -/
def ProductCutConstruction (k m a : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B X Y : Set E), IsPLBallE (a+2) B → X ⊆ B → Y ⊆ B →
    ∀ (i : PLEquiv (complementaryProduct k (m+2)) X) (j : PLEquiv (complementaryProduct k (m+2)) Y),
      (∀ z, (i.toHomeomorph z : E) ∈ plBoundary (a+2) B ↔ z.val.1 ∈ sphere 0 1) →
      (∀ z, (j.toHomeomorph z : E) ∈ plBoundary (a+2) B ↔ z.val.1 ∈ sphere 0 1) →
      (∀ z, z.val.1 ∈ sphere 0 1 → (i.toHomeomorph z : E) = j.toHomeomorph z) →
      (∀ x, (i.toHomeomorph (meridianPoint (northMeridian (m+1)) x) : E)
        = j.toHomeomorph (meridianPoint (northMeridian (m+1)) x)) →
      Nonempty (ProductCutPair k m a B i j)

end TopComb.MW.LML

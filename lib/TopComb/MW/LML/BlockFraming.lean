module

public import TopComb.MW.LML.AssemblyFramingAction

@[expose] public section

/-!
# Block changes and the rank correction for the moving disk

An allowable product-block change fixes the zero section pointwise and sends the entire block
over each simplex of a finite triangulation to itself. Its action on the base away from zero
may vary. The relative stabilization statement here asks for a correction in rank `q−1`.
It is an independent geometric input to LML.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Geometry

variable {k p : ℕ}

abbrev zeroOfRim (x : CubeBd (k + 1)) (p : ℕ) : diskRim k p :=
  ⟨(x, 0), x.property, mem_closedBall_self zero_le_one⟩

/-- A normalized, compact product-block automorphism. The simplex condition is imposed on a
single finite triangulation of the actual base sphere. -/
structure IsBlockRim (δ : PLEquiv (diskRim k p) (diskRim k p)) : Prop where
  zero : ∀ x : CubeBd (k + 1), δ.toHomeomorph (zeroOfRim x p) = zeroOfRim x p
  side : δ.MapsPair (CubeBd (k + 1) ×ˢ CubeBd p) (CubeBd (k + 1) ×ˢ CubeBd p)
  blocks : ∃ K : SimplicialComplex ℝ (Fin (k + 1) → ℝ), Triangulates K (CubeBd (k + 1)) ∧
    ∀ σ ∈ K.faces, δ.MapsPair (convexHull ℝ (σ : Set (Fin (k + 1) → ℝ)) ×ˢ Cube p)
      (convexHull ℝ (σ : Set (Fin (k + 1) → ℝ)) ×ˢ Cube p)

/-- A genuine change of a normalized product-block bundle. -/
abbrev BlockRim (k p : ℕ) := {δ : PLEquiv (diskRim k p) (diskRim k p) // IsBlockRim δ}

/-- Comparing two charts that agree on the marked zero section and induce the same blocks
gives a block change of the trivial bundle. -/
theorem isBlockRim_of_charts {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {R : Set F}
    (r s : PLEquiv (diskRim k p) R)
    (zero : ∀ x : CubeBd (k + 1), r.toHomeomorph (zeroOfRim x p) = s.toHomeomorph (zeroOfRim x p))
    (K : SimplicialComplex ℝ (Fin (k + 1) → ℝ)) (hK : Triangulates K (CubeBd (k + 1)))
    (B : Finset (Fin (k + 1) → ℝ) → Set F) (S : Set F)
    (rBlocks : ∀ σ ∈ K.faces, r.MapsPair (convexHull ℝ (σ : Set (Fin (k + 1) → ℝ)) ×ˢ Cube p) (B σ))
    (sBlocks : ∀ σ ∈ K.faces, s.MapsPair (convexHull ℝ (σ : Set (Fin (k + 1) → ℝ)) ×ˢ Cube p) (B σ))
    (rSide : r.MapsPair (CubeBd (k + 1) ×ˢ CubeBd p) S) (sSide : s.MapsPair (CubeBd (k + 1) ×ˢ CubeBd p) S) :
    IsBlockRim (r.trans s.symm) := by
  refine ⟨fun x => ?_, rSide.trans sSide.symm, K, hK, fun σ hσ => (rBlocks σ hσ).trans (sBlocks σ hσ).symm⟩
  change s.toHomeomorph.symm (r.toHomeomorph _) = _
  rw [zero, Homeomorph.symm_apply_apply]

theorem rimDilation_maps_corner (k p : ℕ) :
    (rimDilation k p).MapsPair (CubeBd (k + 1) ×ˢ CubeBd p) (CubeBd (k + 1) ×ˢ sphere 0 2) := by
  intro z
  change (z.val.1 ∈ CubeBd (k + 1) ∧ (2 : ℝ) • z.val.2 ∈ sphere 0 2) ↔
    z.val.1 ∈ CubeBd (k + 1) ∧ z.val.2 ∈ sphere 0 1
  simp only [z.property.1, true_and, mem_sphere_zero_iff_norm, norm_smul, Real.norm_ofNat]
  grind

namespace BlockRim

theorem exists_radiusChange (a : BlockRim k p) :
    ∃ b : RibbonChange k p, (∀ x ∈ CubeBd (k + 1), b.map (x, 0) = (x, 0)) ∧
      ∀ z : tubeDomain k p, b.map z = ((rimDilation k p).toHomeomorph
        (a.val.toHomeomorph ((rimDilation k p).toHomeomorph.symm z)) : (Fin (k + 1) → ℝ) × (Fin p → ℝ)) := by
  let d := rimDilation k p
  have side := ((rimDilation_maps_corner k p).symm.trans a.property.side).trans (rimDilation_maps_corner k p)
  obtain ⟨b, he⟩ := RibbonChange.exists_of_equiv ((d.symm.trans a.val).trans d) side
  refine ⟨b, ?_, he⟩
  intro x hx
  let w := zeroOfRim ⟨x, hx⟩ p
  have hd : (d.toHomeomorph w : (Fin (k + 1) → ℝ) × (Fin p → ℝ)) = (x, 0) := by
    change (x, (2 : ℝ) • (0 : Fin p → ℝ)) = _
    rw [smul_zero]
  rw [← hd, he (d.toHomeomorph w)]
  change (d.toHomeomorph (a.val.toHomeomorph (d.toHomeomorph.symm (d.toHomeomorph w))) : (Fin (k + 1) → ℝ) × (Fin p → ℝ)) = _
  rw [Homeomorph.symm_apply_apply, a.property.zero]

/-- The same block change in the radius-two coordinates of the annular tube. -/
def radiusChange (a : BlockRim k p) : RibbonChange k p := a.exists_radiusChange.choose

theorem radiusChange_zero (a : BlockRim k p) :
    ∀ x ∈ CubeBd (k + 1), a.radiusChange.map (x, 0) = (x, 0) :=
  a.exists_radiusChange.choose_spec.1

theorem radiusChange_apply (a : BlockRim k p) (z : tubeDomain k p) :
    a.radiusChange.map z = ((rimDilation k p).toHomeomorph
      (a.val.toHomeomorph ((rimDilation k p).toHomeomorph.symm z)) : (Fin (k + 1) → ℝ) × (Fin p → ℝ)) :=
  a.exists_radiusChange.choose_spec.2 z

end BlockRim

/-- The compact-ribbon consequence needed from relative stability of PL block bundles.
The adjustment is in the annulus-normal rank and is stabilized through both the longitudinal
and vertical directions. The required extension has exact boundary values. -/
def BlockRimStabilityStmt : Prop :=
  ∀ (k q ca : ℕ), k + 2 ≤ q - 1 → ∀ c : RayCoordinates q, ∀ δ : BlockRim k (q + ca),
    ∃ a : BlockRim k (q - 1), RimExtends (((c.change a.radiusChange).onDiskRim ca).trans δ.val)

end TopComb.MW.LinearFrame.LML

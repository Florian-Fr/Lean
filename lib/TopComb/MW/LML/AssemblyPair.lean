module

public import TopComb.MW.LML.AssemblyData
public import TopComb.Unknot.Pair

@[expose] public section

/-!
# From an upper ball-pair equivalence to a chart of the surgery model

The upper parametrization comes from a relative extension of a map of ball pairs.
Only its forward map on the box is needed for gluing. Its values on the seam must be
the pointwise values of the final fixed-sheet chart.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Model

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
  {A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}

/-- The upper half of the model box, including the seam, is compact. -/
theorem isCompact_upperBox (D : SurgeryData d ni nr k) : IsCompact (upperBox D) := by
  have he : upperBox D = Icc (1 / 2 : ℝ) 4 ×ˢ
      (closedBall (0 : Fin (k + 1) → ℝ) 2 ×ˢ (closedBall (0 : Fin D.q' → ℝ) 2 ×ˢ
        (closedBall (0 : Fin D.ca → ℝ) 2 ×ˢ closedBall (0 : Fin D.β → ℝ) 1))) := by
    ext z
    simp only [upperBox, modelBox, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Icc,
      mem_closedBall_zero_iff, Pt.s, Pt.x, Pt.y, Pt.a, Pt.b]
    constructor
    · rintro ⟨⟨-, ht, hx, hy, ha, hb⟩, hs⟩
      exact ⟨⟨hs, ht⟩, hx, hy, ha, hb⟩
    · rintro ⟨⟨hs, ht⟩, hx, hy, ha, hb⟩
      exact ⟨⟨by linarith, ht, hx, hy, ha, hb⟩, hs⟩
  rw [he]
  exact isCompact_Icc.prod ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))))

/-- The location and avoidance properties of the upper ball needed by the glued model. -/
structure UpperRegion (C : VerticalCut D) where
  carrier : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))
  in_ball : carrier ⊆ ball 0 1
  outside : ∀ p ∈ carrier, p.2 ∉ C.cut
  off : Disjoint carrier D.others

variable {C : VerticalCut D}

/-- A parametrization of the upper ball pair restricts on the entire common face
to the given lower product, and takes the model's upper moving sheet to the target
moving-sheet trace. -/
structure UpperRegion.Extension (N : UpperRegion C) (Q : FixedChart T) where
  equiv : PLEquiv (upperBox D) N.carrier
  pair : equiv.MapsPair (upperBox D ∩ P0 k D.q' D.ca D.β) (N.carrier ∩ D.fi '' Cube ni)
  seam : ∀ z (hz : z ∈ modelBox k D.q' D.ca D.β) (hs : z.s = 1 / 2),
    (equiv.toHomeomorph ⟨z, hz, hs.ge⟩ : (Fin nr → ℝ) × (Fin (d - nr) → ℝ)) = lowerMap Q C z

/-- Extract an ambient piecewise-affine map from a ball-pair extension and recover
the untruncated moving-sheet membership condition used in the upper chart. -/
theorem UpperRegion.Extension.nonempty_upperChart {N : UpperRegion C} {Q : FixedChart T}
    (B : N.Extension Q) : Nonempty (UpperChart Q C) := by
  obtain ⟨f, hf, he⟩ := B.equiv.exists_isPLOn_toFun
  have hmem : MapsTo f (upperBox D) N.carrier := by
    intro z hz
    rw [he ⟨z, hz⟩]
    exact Subtype.coe_prop _
  refine ⟨⟨f, hf.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional (isCompact_upperBox D),
    ?_, (fun _ hz => N.in_ball (hmem hz)), fun z hz => N.outside _ (hmem hz),
    fun z hz => Set.disjoint_left.1 N.off (hmem hz), ?_, ?_⟩⟩
  · intro x hx y hy h
    rw [he ⟨x, hx⟩, he ⟨y, hy⟩] at h
    exact congrArg Subtype.val (B.equiv.toHomeomorph.injective (Subtype.ext h))
  · intro z hz
    have h := B.pair ⟨z, hz⟩
    change ((B.equiv.toHomeomorph ⟨z, hz⟩ : (Fin nr → ℝ) × (Fin (d - nr) → ℝ)) ∈
      N.carrier ∩ D.fi '' Cube ni) ↔ z ∈ upperBox D ∩ P0 k D.q' D.ca D.β at h
    have hz' : f z = (B.equiv.toHomeomorph ⟨z, hz⟩ : (Fin nr → ℝ) × (Fin (d - nr) → ℝ)) :=
      he ⟨z, hz⟩
    rw [← hz'] at h
    simpa only [mem_inter_iff, hmem hz, hz, true_and] using h
  · intro z hz hs
    exact (he ⟨z, hz, hs.ge⟩).trans (B.seam z hz hs)

end TopComb.MW.LinearFrame.LML

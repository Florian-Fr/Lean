module

public import TopComb.Unknot.LMLHudson
public import TopComb.Unknot.LMLHudsonCut

@[expose] public section

/-!
# The recursive step for fixed-boundary unknotting of a complementary product

The old ambient boundary determines the boundary of the common cut face.
Extend its identity over the face, use the lower-rank product theorem to meet
the prescribed parametrization of the sheet, then unknot the two ball pairs.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.LML.BallPairCut

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a l : ℕ} {N X Y : Set E} (C : BallPairCut a l N X) (C' : BallPairCut a l N Y)

omit [FiniteDimensional ℝ E] in
/-- The common face of the cut is a ball. -/
theorem seam_ball : IsPLBallE (a+1) C.seam := by
  rw [seam, ← C.cut false]
  exact (C.half false).face_ball

/-- The boundary of the cut face is its trace on the old ambient boundary. -/
theorem seam_boundary : plBoundary (a+1) C.seam = C.seam ∩ plBoundary (a+2) N := by
  have h := (C.half false).outside_facts.2.2
  rw [C.cut false,C.outside false] at h
  rw [← h]
  ext x
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1⟩⟩

/-- Equal subdivisions of the old boundary give literally equal seam boundaries. -/
theorem seam_boundary_eq (outside : ∀ s, (C.half s).outside = (C'.half s).outside) :
    plBoundary (a+1) C.seam = plBoundary (a+1) C'.seam := by
  have boundary {Z : Set E} (D : BallPairCut a l N Z) :
      plBoundary (a+1) D.seam = (D.half false).outside ∩ (D.half true).outside := by
    rw [D.seam_boundary,D.outside,D.outside]
    ext x
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2,h.2⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩⟩
  rw [boundary C,boundary C',outside false,outside true]

/-- An unknotting theorem for the lower-dimensional seam supplies the only missing
map on a cut into two proper ball pairs. The map on the original ambient boundary
is fixed exactly. -/
theorem extend_of_recursive_cut {k p : ℕ} (hl : 0 < l) (hc : l+3 ≤ a+2) (unknot : UnknotBallStmt l)
    (ih : FixedBoundaryProductAt k p (a+1)) (hX : X ⊆ N) (g : PLEquiv X Y)
    (pieces : ∀ s, g.MapsPair (C.half s).ambient (C'.half s).ambient)
    (gfix : ∀ x : X, (x : E) ∈ plBoundary (a+2) N → (g.toHomeomorph x : E) = x)
    (outside : ∀ s, (C.half s).outside = (C'.half s).outside)
    (i : PLEquiv (complementaryProduct k p) (X ∩ C.seam))
    (j : PLEquiv (complementaryProduct k p) (Y ∩ C'.seam))
    (hi : ∀ z, (i.toHomeomorph z : E) ∈ plBoundary (a+1) C.seam ↔ z.val.1 ∈ sphere 0 1)
    (hj : ∀ z, (j.toHomeomorph z : E) ∈ plBoundary (a+1) C'.seam ↔ z.val.1 ∈ sphere 0 1)
    (agree : ∀ z, (g.toHomeomorph ⟨i.toHomeomorph z,(i.toHomeomorph z).2.1⟩ : E) = j.toHomeomorph z) :
    ∃ U : PLEquiv N N, (∀ x : N, (x : E) ∈ plBoundary (a+2) N → U.toHomeomorph x = x) ∧
      ∀ x : X, (U.toHomeomorph ⟨x,hX x.2⟩ : E) = g.toHomeomorph x := by
  let b := (PLEquiv.refl (plBoundary (a+1) C.seam)).cast rfl (C.seam_boundary_eq C' outside)
  obtain ⟨v,hv⟩ := PLEquiv.exists_extend_plBoundary C.seam_ball C'.seam_ball b
  have vb (x : E) (hx : x ∈ plBoundary (a+1) C.seam) :
      (v.toHomeomorph ⟨x,plBoundary_subset _ _ hx⟩ : E) = x :=
    (hv x hx).trans (PLEquiv.cast_apply _ _ _ _)
  obtain ⟨f,fb,fs⟩ := ih E E C.seam (X ∩ C.seam) C'.seam (Y ∩ C'.seam)
    C.seam_ball C'.seam_ball inter_subset_right inter_subset_right i j v hi hj (by
      intro z hz
      have hzb := (hi z).2 hz
      exact (vb _ hzb).trans ((gfix _ ((C.seam_boundary.le hzb).2)).symm.trans (agree z)))
  apply C.extend_of_face C' hl hc unknot hX g pieces gfix outside f
  · intro x hx hs
    obtain ⟨z,ez⟩ := i.toHomeomorph.surjective ⟨x,hs,hx⟩
    have he : (i.toHomeomorph z : E) = x := congrArg Subtype.val ez
    have hef : (⟨i.toHomeomorph z,(i.toHomeomorph z).2.2⟩ : C.seam) = ⟨x,hx⟩ := Subtype.ext he
    have heg : (⟨i.toHomeomorph z,(i.toHomeomorph z).2.1⟩ : X) = ⟨x,hs⟩ := Subtype.ext he
    rw [← hef,← heg]
    exact (fs z).trans (agree z).symm
  · intro x hx hb
    have hs := C.seam_boundary.ge ⟨hx,hb⟩
    exact (congrArg Subtype.val (fb ⟨x,hx⟩ hs)).trans (vb x hs)

end TopComb.MW.LML.BallPairCut

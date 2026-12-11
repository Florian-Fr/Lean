module

public import TopComb.Unknot.LMLHudsonProductCut
public import TopComb.Unknot.LMLHudsonCut

@[expose] public section

/-!
# A proper cut of a parametrized product

The ambient and source level-set computations provide both actual marked ball pairs, the exact
outside faces, and the parametrization of the lower-dimensional product on their overlap.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.LML

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a k m : ℕ} {B X : Set E} {ψ : E → ℝ} {ε : ℝ}

/-- Make the two marked ambient half-balls from their proper sheet pairs. The
remaining boundary of each half is its exact intersection with the old boundary. -/
theorem LevelCutGeometry.exists_ballPairCut {l : ℕ} (geom : LevelCutGeometry (a+1) B ψ ε)
    (hB : TopComb.IsPLBallE (a+2) B)
    (pairs : ∀ s, IsProperBallPair (a+2) l (cutSide B ψ ε s) (X ∩ cutSide B ψ ε s)) :
    ∃ C : BallPairCut a l B X, (∀ s, (C.half s).ambient = cutSide B ψ ε s) ∧ C.seam = cutLevel B ψ ε := by
  have both : cutLevel B ψ ε = cutSide B ψ ε false ∩ cutSide B ψ ε true := by
    ext x
    constructor
    · rintro ⟨hx, heq⟩
      exact ⟨⟨hx,heq.ge⟩, hx,heq.le⟩
    · exact fun h => ⟨h.1.1, le_antisymm h.2.2 h.1.2⟩
  have incl (s) : cutLevel B ψ ε ⊆ cutSide B ψ ε s := by
    cases s
    · exact both.le.trans inter_subset_left
    · exact both.le.trans inter_subset_right
  let half (s : Bool) : BallWithFace a l E := ⟨cutSide B ψ ε s, X ∩ cutSide B ψ ε s,
    cutLevel B ψ ε, pairs s, geom.face_ball, fun x hx => (geom.boundary s x (incl s hx)).2 (Or.inr hx.2)⟩
  have outside (s) : (half s).outside = cutSide B ψ ε s ∩ plBoundary (a+2) B := by
    apply Subset.antisymm
    · apply closure_minimal _ ((geom.side_ball s).isCompactPolyhedron'.isCompact.isClosed.inter
        hB.isPLSphere_plBoundary.isCompact.isClosed)
      rintro x ⟨hb, hnf⟩
      have hx := plBoundary_subset _ _ hb
      refine ⟨hx, ((geom.boundary s x hx).1 hb).resolve_right ?_⟩
      exact fun hh => hnf ⟨hx.1, hh⟩
    · rintro x ⟨hx, hb⟩
      by_cases hf : x ∈ cutLevel B ψ ε
      · exact ((half s).outside_facts.2.2.ge ((geom.face_boundary x hf).2 hb)).1
      · exact subset_closure ⟨(geom.boundary s x hx).2 (Or.inl hb), hf⟩
  let C : BallPairCut a l B X := {
    half := half
    cover := by
      ext x
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hx
        rcases le_total ε (ψ x) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    cut := fun _ => both
    piece := fun _ => rfl
    outside := outside }
  have seam : C.seam = cutLevel B ψ ε := both.symm
  exact ⟨C, fun _ => rfl, seam⟩

abbrev productHeight (k m : ℕ) (z : (Fin (k+1) → ℝ) × (Fin (m+1) → ℝ)) := sphereCutHeight m z.2

/-- A cut of a parametrized sheet with its side footprints and lower-product parametrization.
Each value of the seam parametrization is expressed in the original source coordinates. -/
theorem exists_parametrized_ballPairCut (hB : TopComb.IsPLBallE (a+2) B) (hX : X ⊆ B)
    (geom : LevelCutGeometry (a+1) B ψ ε) (he : 0 < ε) (he1 : ε < 1)
    (i : PLEquiv (complementaryProduct k (m+1)) X)
    (proper : ∀ z, (i.toHomeomorph z : E) ∈ plBoundary (a+2) B ↔ z.val.1 ∈ sphere 0 1)
    (height : ∀ z, ψ (i.toHomeomorph z) = productHeight k m z)
    (v : PLEquiv (complementaryProduct k m) (cutLevel (complementaryProduct k (m+1)) (productHeight k m) ε))
    (vfst : ∀ z, (v.toHomeomorph z).val.1 = z.val.1) :
    ∃ C : BallPairCut a (k+(m+1)) B X, (∀ s, (C.half s).ambient = cutSide B ψ ε s) ∧
      C.seam = cutLevel B ψ ε ∧
      plBoundary (a+1) C.seam = C.seam ∩ plBoundary (a+2) B ∧
      ∃ u : PLEquiv (complementaryProduct k m) (X ∩ C.seam),
        (∀ z, (u.toHomeomorph z : E) = i.toHomeomorph ⟨(v.toHomeomorph z).val, (v.toHomeomorph z).2.1⟩) ∧
        ∀ z, (u.toHomeomorph z : E) ∈ plBoundary (a+1) C.seam ↔ z.val.1 ∈ sphere 0 1 := by
  let S := complementaryProduct k (m+1)
  let ρ := productHeight k m
  have source := (sourceProductCut k m he he1).1
  rw [show k+1+m = k+(m+1) by omega] at source
  have ms (s) : i.MapsPair (cutSide S ρ ε s) (X ∩ cutSide B ψ ε s) := by
    intro z
    change (_ ∧ _ ∧ _) ↔ _ ∧ _
    rw [and_iff_right (i.toHomeomorph z).2, and_iff_right (hX (i.toHomeomorph z).2), and_iff_right z.2, height]
  let r (s) := i.restrictPair (show cutSide S ρ ε s ⊆ S from fun _ h => h.1)
    (show X ∩ cutSide B ψ ε s ⊆ X from inter_subset_left) (ms s)
  have ri (s) (z : cutSide S ρ ε s) : ((r s).toHomeomorph z : E) = i.toHomeomorph ⟨z, z.2.1⟩ :=
    PLEquiv.restrictPair_apply i (show cutSide S ρ ε s ⊆ S from fun _ h => h.1) inter_subset_left (ms s) z
  have pairs (s) : IsProperBallPair (a+2) (k+(m+1)) (cutSide B ψ ε s) (X ∩ cutSide B ψ ε s) := by
    have hp := (source s).1.of_plEquiv (r s)
    refine ⟨⟨geom.side_ball s, hp, inter_subset_right⟩, ?_⟩
    ext x
    by_cases hm : x ∈ X ∩ cutSide B ψ ε s
    · obtain ⟨z, ez⟩ := (r s).toHomeomorph.surjective ⟨x, hm⟩
      have ex : ((r s).toHomeomorph z : E) = x := congrArg Subtype.val ez
      rw [Set.mem_inter_iff, and_iff_right hm, geom.boundary s x hm.2, ← ex,
        (r s).image_plBoundary (source s).1, (source s).2 z z.2, ri, proper, height]
    · exact iff_of_false (fun h => hm h.1) (fun h => hm (plBoundary_subset _ _ h))
  obtain ⟨C, sides, seam⟩ := geom.exists_ballPairCut hB pairs
  have bseam : plBoundary (a+1) C.seam = C.seam ∩ plBoundary (a+2) B := by
    rw [seam]
    ext x
    constructor
    · intro hb
      have h := plBoundary_subset _ _ hb
      exact ⟨h, (geom.face_boundary x h).1 hb⟩
    · exact fun h => (geom.face_boundary x h.1).2 h.2
  have ml : i.MapsPair (cutLevel S ρ ε) (X ∩ C.seam) := by
    intro x
    rw [seam]
    change (_ ∧ _ ∧ _) ↔ _ ∧ _
    rw [and_iff_right (i.toHomeomorph x).2, and_iff_right (hX (i.toHomeomorph x).2), and_iff_right x.2, height]
  let r' := i.restrictPair (show cutLevel S ρ ε ⊆ S from fun _ h => h.1) inter_subset_left ml
  let u := v.trans r'
  have eq (z) : (u.toHomeomorph z : E) = i.toHomeomorph ⟨(v.toHomeomorph z).val, (v.toHomeomorph z).2.1⟩ :=
    PLEquiv.restrictPair_apply i (show cutLevel S ρ ε ⊆ S from fun _ h => h.1) inter_subset_left ml _
  refine ⟨C, sides, seam, bseam, u, eq, fun z => ?_⟩
  rw [bseam, Set.mem_inter_iff, and_iff_right (u.toHomeomorph z).2.2, eq, proper, vfst]

end TopComb.MW.LML

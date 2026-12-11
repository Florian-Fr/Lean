module

public import TopComb.MW.Main.LMLHudsonCuts

@[expose] public section

/-!
# Extending an equatorial ribbon map across both angular halves

The two ambient balls may have different boundaries and live in different spaces.
The prescribed map on their dividing wall determines the map on the equatorial
ribbon. Ball-pair recognition extends it on each side. The extensions agree on
the entire wall and realize the original ribbon map on both halves.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.LML

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {a k q : ℕ} {B X : Set E} {B' Y : Set F}

/-- Restrict a half-ribbon chart to its complementary face. Its rim is the first
factor's sphere because the two faces of the ambient half meet in their boundary. -/
theorem BallWithFace.complementaryChart (D : BallWithFace a (k+1+q) E)
    (e : PLEquiv (closedBall (0 : Fin (k+1) → ℝ) 1 ×ˢ closedBall (0 : Fin q → ℝ) 1) D.sheet)
    (face : ∀ z, (e.toHomeomorph z : E) ∈ D.face ↔ z.val.1 ∈ sphere 0 1)
    (outside : ∀ z, (e.toHomeomorph z : E) ∈ D.outside ↔ z.val.2 ∈ sphere 0 1) :
    ∃ i : PLEquiv (complementaryProduct k q) (D.sheet ∩ D.outside),
      (∀ z, (i.toHomeomorph z : E) = e.toHomeomorph ⟨z, z.2.1, sphere_subset_closedBall z.2.2⟩) ∧
        ∀ z, (i.toHomeomorph z : E) ∈ plBoundary (a+1) D.outside ↔ z.val.1 ∈ sphere 0 1 := by
  have sub : complementaryProduct k q ⊆ closedBall (0 : Fin (k+1) → ℝ) 1 ×ˢ closedBall (0 : Fin q → ℝ) 1 :=
    fun _ hz => ⟨hz.1, sphere_subset_closedBall hz.2⟩
  have maps : e.MapsPair (complementaryProduct k q) (D.sheet ∩ D.outside) := fun z =>
    (and_iff_right (e.toHomeomorph z).2).trans ((outside z).trans (and_iff_right z.2.1).symm)
  let i := e.restrictPair sub inter_subset_left maps
  have val (z) : (i.toHomeomorph z : E) = e.toHomeomorph ⟨z, sub z.2⟩ :=
    PLEquiv.restrictPair_apply _ _ _ _ _
  refine ⟨i, val, fun z => ?_⟩
  rw [D.outside_facts.2.1, ← D.outside_facts.2.2, Set.mem_inter_iff,
    and_iff_right (i.toHomeomorph z).2.2, val, face]

/-- Reassemble ambient equivalences across a moving-boundary angular cut.
The resulting map realizes both the supplied whole-ribbon correspondence and
the entire wall correspondence, pointwise. -/
theorem BallPairCut.extend_angular (C : BallPairCut a (k+1+q) B X) (C' : BallPairCut a (k+1+q) B' Y)
    (hq : 2 ≤ q) (hc : (k+1+q)+k+3 ≤ a+2) (hX : X ⊆ B)
    (g : PLEquiv X Y) (pieces : ∀ s, g.MapsPair (C.half s).ambient (C'.half s).ambient)
    (f : PLEquiv C.seam C'.seam)
    (compatible : ∀ x (ht : x ∈ C.seam) (hx : x ∈ X),
      (f.toHomeomorph ⟨x, ht⟩ : F) = g.toHomeomorph ⟨x, hx⟩)
    (e : ∀ s, PLEquiv (complementaryProduct k q) ((C.half s).sheet ∩ (C.half s).outside))
    (proper : ∀ s z, ((e s).toHomeomorph z : E) ∈ plBoundary (a+1) (C.half s).outside ↔
      z.val.1 ∈ sphere 0 1) :
    ∃ H : PLEquiv B B', H.MapsPair X Y ∧ H.MapsPair C.seam C'.seam ∧
      (∀ x (hx : x ∈ C.seam), (H.toHomeomorph ⟨x, C.cover.le (Or.inl hx.1)⟩ : F) = f.toHomeomorph ⟨x, hx⟩) ∧
      ∀ x (hx : x ∈ X), (H.toHomeomorph ⟨x, hX hx⟩ : F) = g.toHomeomorph ⟨x, hx⟩ := by
  have halfMap (s : Bool) : ∃ u : PLEquiv (C.half s).ambient (C'.half s).ambient,
      (∀ x (hx : x ∈ (C.half s).ambient) (ht : x ∈ C.seam),
        (u.toHomeomorph ⟨x, hx⟩ : F) = f.toHomeomorph ⟨x, ht⟩) ∧
      ∀ x (hx : x ∈ (C.half s).ambient) (hs : x ∈ X),
        (u.toHomeomorph ⟨x, hx⟩ : F) = g.toHomeomorph ⟨x, hs⟩ := by
    let D := C.half s
    let D' := C'.half s
    have sX : D.sheet ⊆ X := (C.piece s).le.trans inter_subset_left
    have sY : D'.sheet ⊆ Y := (C'.piece s).le.trans inter_subset_left
    have hg : g.MapsPair D.sheet D'.sheet := by
      intro z
      rw [C.piece, C'.piece]
      exact and_congr (iff_of_true (g.toHomeomorph z).2 z.2) (pieces s z)
    let gs := g.restrictPair sX sY hg
    let fs := f.cast (C.cut s).symm (C'.cut s).symm
    have vg (z : D.sheet) : (gs.toHomeomorph z : F) = g.toHomeomorph ⟨z, sX z.2⟩ :=
      PLEquiv.restrictPair_apply _ _ _ _ _
    have vf (z : D.face) : (fs.toHomeomorph z : F) = f.toHomeomorph ⟨z, (C.cut s).le z.2⟩ :=
      PLEquiv.cast_apply _ _ _ _
    have trace : gs.MapsPair D.face D'.face := by
      intro z
      rw [C.cut, C'.cut, vg]
      exact and_congr (pieces false _) (pieces true _)
    obtain ⟨u, -, uf, ug⟩ := D.extend_complementaryProduct D' hq rfl hc fs gs trace
      (fun x ht hx => (vf ⟨x,ht⟩).trans ((compatible _ _ _).trans (vg ⟨x,hx⟩).symm)) (e s) (proper s)
    exact ⟨u, fun x _ ht => (uf x ((C.cut s).ge ht)).trans (vf _),
      fun x hx hs => (ug x ((C.piece s).ge ⟨hs,hx⟩)).trans (vg _)⟩
  obtain ⟨u, uf, ug⟩ := halfMap false
  obtain ⟨v, vf, vg⟩ := halfMap true
  obtain ⟨w, wu, wv⟩ := PLEquiv.exists_union (C.half false).proper.1.1.isCompactPolyhedron'
    (C.half true).proper.1.1.isCompactPolyhedron' u v
    (fun x hu hv => (uf x hu ⟨hu,hv⟩).trans (vf x hv ⟨hu,hv⟩).symm) (by
      intro y hy
      let x := f.toHomeomorph.symm ⟨y,hy⟩
      have eq : (f.toHomeomorph x : F) = y := congrArg Subtype.val (f.toHomeomorph.apply_symm_apply _)
      exact ⟨x, x.2.1, x.2.2, eq.symm.trans (uf _ x.2.1 x.2).symm⟩)
  let H := w.cast C.cover C'.cover
  have ht : C.seam ⊆ B := fun _ hx => C.cover.le (Or.inl hx.1)
  have wall (x) (hx : x ∈ C.seam) : (H.toHomeomorph ⟨x, ht hx⟩ : F) = f.toHomeomorph ⟨x,hx⟩ := by
    rw [PLEquiv.cast_apply, wu _ hx.1, uf _ hx.1 hx]
  have sheet (x) (hx : x ∈ X) : (H.toHomeomorph ⟨x, hX hx⟩ : F) = g.toHomeomorph ⟨x,hx⟩ := by
    rcases C.cover.ge (hX hx) with hu | hv
    · rw [PLEquiv.cast_apply, wu _ hu, ug _ hu hx]
    · rw [PLEquiv.cast_apply, wv _ hv, vg _ hv hx]
  exact ⟨H, mapsPair_of_extends H g hX sheet, mapsPair_of_extends H f ht wall, wall, sheet⟩

end TopComb.MW.LML

module

public import TopComb.Unknot.LMLBallPair

@[expose] public section

/-!
# Extending a map from a cut of two embedded products

Cut an ambient ball into two balls so that both pieces of the embedded product are proper balls.
If the map on the cut face already realizes the prescribed sheet correspondence there, apply
relative ball unknotting on each side. The maps agree on the entire cut face, and glue to a
boundary-fixing ambient homeomorphism realizing the prescribed sheet map everywhere.
-/

noncomputable section

open Set

namespace TopComb.MW.LML

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a l : ℕ} {N X Y : Set E}

/-- A cut into two proper ball pairs. The marked face is their entire overlap, and the other
face of each ambient piece is exactly its intersection with the original ambient boundary. -/
structure BallPairCut (a l : ℕ) (N X : Set E) where
  half : Bool → BallWithFace a l E
  cover : (half false).ambient ∪ (half true).ambient = N
  cut : ∀ s, (half s).face = (half false).ambient ∩ (half true).ambient
  piece : ∀ s, (half s).sheet = X ∩ (half s).ambient
  outside : ∀ s, (half s).outside = (half s).ambient ∩ plBoundary (a + 2) N

namespace BallPairCut

variable (C : BallPairCut a l N X) (C' : BallPairCut a l N Y)

/-- The actual common face of the two ambient pieces. -/
abbrev seam : Set E := (C.half false).ambient ∩ (C.half true).ambient

/-- A relative ambient extension across the whole cut, once it is known on its common face.
`pieces` requires the cuts to induce the same caps in the parametrized source. `outside`
requires the subdivisions of the fixed ambient boundary to coincide. -/
theorem extend_of_face (hl : 0 < l) (hc : l + 3 ≤ a + 2) (unknot : UnknotBallStmt l)
    (hX : X ⊆ N) (g : PLEquiv X Y)
    (pieces : ∀ s, g.MapsPair (C.half s).ambient (C'.half s).ambient)
    (gfix : ∀ x : X, (x : E) ∈ plBoundary (a + 2) N → (g.toHomeomorph x : E) = x)
    (outside : ∀ s, (C.half s).outside = (C'.half s).outside)
    (f : PLEquiv C.seam C'.seam)
    (fsheet : ∀ x (hf : x ∈ C.seam) (hs : x ∈ X),
      (f.toHomeomorph ⟨x, hf⟩ : E) = g.toHomeomorph ⟨x, hs⟩)
    (ffix : ∀ x (hf : x ∈ C.seam), x ∈ plBoundary (a + 2) N →
      (f.toHomeomorph ⟨x, hf⟩ : E) = x) :
    ∃ U : PLEquiv N N,
      (∀ x : N, (x : E) ∈ plBoundary (a + 2) N → U.toHomeomorph x = x) ∧
        ∀ x : X, (U.toHomeomorph ⟨x, hX x.2⟩ : E) = g.toHomeomorph x := by
  have halfMap (s : Bool) : ∃ u : PLEquiv (C.half s).ambient (C'.half s).ambient,
      (∀ x (hx : x ∈ (C.half s).ambient) (hs : x ∈ C.seam),
        (u.toHomeomorph ⟨x, hx⟩ : E) = f.toHomeomorph ⟨x, hs⟩) ∧
      (∀ x (hx : x ∈ (C.half s).ambient), x ∈ plBoundary (a + 2) N →
        (u.toHomeomorph ⟨x, hx⟩ : E) = x) ∧
      ∀ x (hx : x ∈ (C.half s).ambient) (hs : x ∈ X),
        (u.toHomeomorph ⟨x, hx⟩ : E) = g.toHomeomorph ⟨x, hs⟩ := by
    let D := C.half s
    let D' := C'.half s
    have hsX : D.sheet ⊆ X := (C.piece s).le.trans inter_subset_left
    have hsY : D'.sheet ⊆ Y := (C'.piece s).le.trans inter_subset_left
    have hg : g.MapsPair D.sheet D'.sheet := by
      intro x
      rw [C.piece, C'.piece]
      exact and_congr (iff_of_true (g.toHomeomorph x).2 x.2) (pieces s x)
    let gs := g.restrictPair hsX hsY hg
    let fs := f.cast (C.cut s).symm (C'.cut s).symm
    let v := (PLEquiv.refl D.outside).cast rfl (outside s)
    have hgs (x) (hx : x ∈ D.sheet) :
        (gs.toHomeomorph ⟨x, hx⟩ : E) = g.toHomeomorph ⟨x, hsX hx⟩ :=
      PLEquiv.restrictPair_apply g hsX hsY hg ⟨x, hx⟩
    have hfs (x) (hx : x ∈ D.face) :
        (fs.toHomeomorph ⟨x, hx⟩ : E) = f.toHomeomorph ⟨x, (C.cut s).le hx⟩ :=
      PLEquiv.cast_apply _ _ _ _
    have hv (x) (hx : x ∈ D.outside) : (v.toHomeomorph ⟨x, hx⟩ : E) = x :=
      PLEquiv.cast_apply _ _ _ _
    have hb (x) (hx : x ∈ D.outside) : x ∈ plBoundary (a + 2) N := ((C.outside s).le hx).2
    have hcompat (x) (hf : x ∈ D.face) (hs : x ∈ D.sheet) :
        (fs.toHomeomorph ⟨x, hf⟩ : E) = gs.toHomeomorph ⟨x, hs⟩ :=
      (hfs x hf).trans ((fsheet x ((C.cut s).le hf) (hsX hs)).trans (hgs x hs).symm)
    obtain ⟨w, wf, ws, wo⟩ := D.extend_of_outsideMap D' hl hc unknot fs gs hcompat v
      (fun x ho hf => (hv x ho).trans ((hfs x hf).trans (ffix x _ (hb x ho))).symm)
      (fun x ho hs => (hv x ho).trans ((hgs x hs).trans (gfix _ (hb x ho))).symm)
    refine ⟨w, fun x _ hf => ?_, fun x hx hxb => ?_, fun x hx hs => ?_⟩
    · have hf' := (C.cut s).ge hf
      exact (wf x hf').trans (hfs x hf')
    · have ho := (C.outside s).ge ⟨hx, hxb⟩
      exact (wo x ho).trans (hv x ho)
    · have hxs := (C.piece s).ge ⟨hs, hx⟩
      exact (ws x hxs).trans (hgs x hxs)
  obtain ⟨u, uf, ub, us⟩ := halfMap false
  obtain ⟨v, vf, vb, vs⟩ := halfMap true
  obtain ⟨w, wu, wv⟩ := PLEquiv.exists_union (C.half false).proper.1.1.isCompactPolyhedron'
    (C.half true).proper.1.1.isCompactPolyhedron' u v
    (fun x h₀ h₁ => (uf x h₀ ⟨h₀, h₁⟩).trans (vf x h₁ ⟨h₀, h₁⟩).symm) (by
      intro y hy
      let x := f.toHomeomorph.symm ⟨y, hy⟩
      have eq : (f.toHomeomorph x : E) = y := congrArg Subtype.val (f.toHomeomorph.apply_symm_apply _)
      exact ⟨x, x.2.1, x.2.2, (eq.symm.trans (uf _ x.2.1 x.2).symm)⟩)
  refine ⟨w.cast C.cover C'.cover, fun x hx => Subtype.ext ?_, fun x => ?_⟩
  · rcases C.cover.ge x.2 with h | h
    · rw [PLEquiv.cast_apply, wu _ h, ub _ h hx]
    · rw [PLEquiv.cast_apply, wv _ h, vb _ h hx]
  · rcases C.cover.ge (hX x.2) with h | h
    · rw [PLEquiv.cast_apply, wu _ h, us _ h x.2]
    · rw [PLEquiv.cast_apply, wv _ h, vs _ h x.2]

end BallPairCut

end TopComb.MW.LML

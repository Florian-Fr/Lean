module

public import TopComb.Unknot.LMLHudsonSphereCut

@[expose] public section

/-!
# The induced parametrized cut on the embedded product

For the height on `D^(k+1) × S^m` both sides are disks of dimension `k+1+m`. Their boundaries
are the old product rim together with the lower-dimensional product on the cut face.
-/

noncomputable section

open Set Metric Module TauCeti

namespace TopComb.MW.LML

/-- The Cartesian product of two PL equivalences, with its parametrization on every point. -/
theorem exists_cartesianEquiv {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {X : Set E} {Y : Set F} {U : Set G} {V : Set H} (e : PLEquiv X Y) (a : PLEquiv U V) :
    ∃ m : PLEquiv (X ×ˢ U) (Y ×ˢ V), ∀ z, (m.toHomeomorph z).val =
      ((e.toHomeomorph ⟨z.val.1,z.2.1⟩).val,(a.toHomeomorph ⟨z.val.2,z.2.2⟩).val) := by
  obtain ⟨f,g,hf,hg,hm,hm',hl,hr,hfx,_⟩ := UKCollar.exists_maps' e
  obtain ⟨u,v,hu,hv,hu',hv',hul,hvr,hux,_⟩ := UKCollar.exists_maps' a
  let m := PLEquiv.ofInverse (Prod.map f u) (Prod.map g v) (hf.prodMap hu) (hg.prodMap hv)
    (hm.prodMap hu') (hm'.prodMap hv') (fun z hz => Prod.ext (hl _ hz.1) (hul _ hz.2))
    (fun z hz => Prod.ext (hr _ hz.1) (hvr _ hz.2))
  exact ⟨m, fun z => Prod.ext (hfx z.val.1 z.2.1) (hux z.val.2 z.2.2)⟩

/-- Dimension and intrinsic boundary of the product of a cube with an arbitrary PL ball. -/
theorem diskProduct_geometry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : ℕ) {m : ℕ} {A : Set F} (hA : TopComb.IsPLBallE m A) :
    TopComb.IsPLBallE (b+m) (closedBall (0 : Fin b → ℝ) 1 ×ˢ A) ∧ ∀ z ∈ closedBall (0 : Fin b → ℝ) 1 ×ˢ A,
      z ∈ plBoundary (b+m) (closedBall (0 : Fin b → ℝ) 1 ×ˢ A) ↔
        z.1 ∈ sphere 0 1 ∨ z.2 ∈ plBoundary m A := by
  let D := closedBall (0 : Fin b → ℝ) 1
  let M := closedBall (0 : Fin m → ℝ) 1
  let C := D ×ˢ M
  have ceq : C = closedBall (0 : (Fin b → ℝ) × (Fin m → ℝ)) 1 := closedBall_prod_same 0 0 1
  have hc : TopComb.IsPLBallE (b+m) C := ceq ▸ isPLBall_closedBall_prod b m
  have bd (z : C) : z.val ∈ plBoundary (b+m) C ↔ z.val.1 ∈ sphere 0 1 ∨ z.val.2 ∈ sphere 0 1 := by
    rw [plBoundary_eq_frontier_of_finrank (by simp [finrank_prod]) hc hc.isCompactPolyhedron'.isCompact.isClosed,
      congrArg frontier ceq, frontier_closedBall _ one_ne_zero, sphere_prod]
    exact or_congr (and_iff_left z.2.2) (and_iff_right z.2.1)
  let a := (isPLBall_closedBall m).some.symm.trans hA.some
  obtain ⟨u, hu⟩ := exists_cartesianEquiv (PLEquiv.refl D) a
  refine ⟨hc.of_plEquiv u, fun z hz => ?_⟩
  obtain ⟨w, ew⟩ := u.toHomeomorph.surjective ⟨z,hz⟩
  have eq : (u.toHomeomorph w).val = z := congrArg Subtype.val ew
  rw [← eq, u.image_plBoundary hc, bd w, hu]
  change (_ ∨ _) ↔ _ ∨ (a.toHomeomorph _).val ∈ plBoundary m A
  rw [a.image_plBoundary (isPLBall_closedBall m), plBoundary_closedBall]
  rfl

/-- The two product pieces and their intrinsic boundaries, with the entire common face
parametrized by the lower-rank complementary product. -/
theorem sourceProductCut (k m : ℕ) {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    let ρ := fun z : (Fin (k+1) → ℝ) × (Fin (m+1) → ℝ) => sphereCutHeight m z.2
    let S := complementaryProduct k (m+1)
    (∀ s, TopComb.IsPLBallE (k+1+m) (cutSide S ρ ε s) ∧ ∀ z ∈ cutSide S ρ ε s,
      z ∈ plBoundary (k+1+m) (cutSide S ρ ε s) ↔ z.1 ∈ sphere 0 1 ∨ ρ z = ε) ∧
    ∃ a : PLEquiv (complementaryProduct k m) (cutLevel S ρ ε), ∀ x, (a.toHomeomorph x).val.1 = x.val.1 := by
  dsimp only
  let D := closedBall (0 : Fin (k+1) → ℝ) 1
  let T := sphere (0 : Fin (m+1) → ℝ) 1
  let S := complementaryProduct k (m+1)
  let ρ (z : (Fin (k+1) → ℝ) × (Fin (m+1) → ℝ)) := sphereCutHeight m z.2
  obtain ⟨caps, ⟨v⟩⟩ := sphereCut_balls m he he1
  have sides (s) : cutSide S ρ ε s = D ×ˢ cutSide T (sphereCutHeight m) ε s := by
    ext z
    exact and_assoc
  have lvl : D ×ˢ cutLevel T (sphereCutHeight m) ε = cutLevel S ρ ε := by
    ext z
    exact and_assoc.symm
  refine ⟨fun s => ?_, ?_⟩
  · have geom := diskProduct_geometry (k+1) (caps s).1
    refine ⟨(sides s) ▸ geom.1, fun z hz => ?_⟩
    rw [sides s, geom.2 _ ((sides s).le hz), (caps s).2]
    exact or_congr_right (and_iff_right hz.1.2)
  · obtain ⟨u, hu⟩ := exists_cartesianEquiv (PLEquiv.refl D) v
    exact ⟨u.cast rfl lvl, fun x => congrArg Prod.fst ((PLEquiv.cast_apply u rfl lvl x).trans (hu x))⟩

end TopComb.MW.LML

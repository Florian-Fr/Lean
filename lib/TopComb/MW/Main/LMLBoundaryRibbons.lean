module

public import TopComb.MW.Main.LMLDiskProduct
public import TopComb.MW.LML.RibbonNeighborhood
public import TopComb.MW.LML.UpperBalls

@[expose] public section

/-!
# Ambient regular-neighborhood comparison for the actual moving-disk ribbons

Apply sublevel comparison in the boundary of the moving-sheet ball. The two
ribbons have identical boundary zero sections. For all sufficiently small
radii they are carried to one another by an ambient PL homeomorphism of the
moving-sheet ball that fixes the entire spanning disk pointwise.
-/

noncomputable section

open Set Metric Filter Topology TauCeti

namespace TopComb.MW.LinearFrame.LML

variable {k p : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P M R : Set E}

abbrev diskRibbonImage (G : PLEquiv (Cube (k+1) ×ˢ Cube p) P) : Set E :=
  {y | ∃ z : Cube (k+1) ×ˢ Cube p, z.val ∈ diskRim k p ∧ y = (G.toHomeomorph z : E)}

/-- Restrict a product disk chart to its actual boundary ribbon. -/
def diskRibbonChart (G : PLEquiv (Cube (k+1) ×ˢ Cube p) P) :
    PLEquiv (diskRim k p) (diskRibbonImage G) :=
  G.restrictPair diskRim_subset (G.image_subset _) (G.mapsPair_image _)

omit [FiniteDimensional ℝ E] in
theorem diskRibbonChart_apply (G : PLEquiv (Cube (k+1) ×ˢ Cube p) P) (u : diskRim k p) :
    ((diskRibbonChart G).toHomeomorph u : E) = G.toHomeomorph ⟨u,diskRim_subset u.property⟩ :=
  PLEquiv.restrictPair_apply _ _ _ _ _

omit [FiniteDimensional ℝ E] in
theorem diskRibbonImage_subset_boundary (G : PLEquiv (Cube (k+1) ×ˢ Cube p) P) :
    diskRibbonImage G ⊆ plBoundary (k+1+p) P := by
  rintro _ ⟨z,hz,rfl⟩
  apply (G.image_plBoundary (cupProduct_ball (q := p) (ca := 0)) z).2
  exact (cupProduct_boundary_iff (q := p) (ca := 0) z.property).2 (Or.inl hz.1)

omit [FiniteDimensional ℝ E] in
theorem boundaryCore_subset_ribbonZero (G : PLEquiv (Cube (k+1) ×ˢ Cube p) P)
    (hG : G.MapsPair (diskZeroSection k p) M) (hM : M ⊆ P) :
    M ∩ plBoundary (k+1+p) P ⊆ ribbonRadius (diskRibbonChart G) 0 := by
  rintro y ⟨hy,hb⟩
  let z := G.toHomeomorph.symm ⟨y,hM hy⟩
  have he : (G.toHomeomorph z : E) = y := congrArg Subtype.val (G.toHomeomorph.apply_symm_apply _)
  have hz := (hG z).1 (he.symm ▸ hy)
  have hz0 : z.val.2 = 0 := hz.2
  have hzb := (G.image_plBoundary (cupProduct_ball (q := p) (ca := 0)) z).1 (he.symm ▸ hb)
  have hbd := (cupProduct_boundary_iff (q := p) (ca := 0) z.property).1 hzb
  have hx := hbd.resolve_right (by rw [hz0]; simp [CubeBd])
  let u : diskRim k p := ⟨z, hx, z.property.2⟩
  exact ⟨u,(diskRibbonChart_apply G u).trans he, by change ‖z.val.2‖ ≤ 0; simp [hz0]⟩

/-- The small ribbons are PL equivalent by a homeomorphism of the whole disk, relative
to its whole spanning disk. The finite-dimensional proper-ball theorem supplies the
relative extension of the boundary comparison. -/
theorem eventually_diskRibbonComparison (hp : 3 ≤ p) (h : IsProperBallPair (k+1+p) (k+1) P M)
    (G : PLEquiv (Cube (k+1) ×ˢ Cube p) P) (hG : G.MapsPair (diskZeroSection k p) M)
    (r : PLEquiv (diskRim k p) R) (hR : R ⊆ plBoundary (k+1+p) P)
    (zero : ∀ x : CubeBd (k+1), (G.toHomeomorph ⟨(x.val,0), sphere_subset_closedBall x.property,
      mem_closedBall_self zero_le_one⟩ : E) = r.toHomeomorph (zeroOfRim x p)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ F : PLEquiv P P,
      F.MapsPair (ribbonRadius (diskRibbonChart G) t) (ribbonRadius r t) ∧
      ∀ x : M, (F.toHomeomorph ⟨x,h.1.2.2 x.property⟩ : E) = x := by
  have hdim : k+1+p = k+p+1 := by omega
  have hS : IsPLManifold (k+p) (plBoundary (k+1+p) P) := by
    rw [hdim]
    exact ((hdim ▸ h.1.1 : IsPLBallE (k+p+1) P).isPLSphere_plBoundary).isPLManifold
  have hzero := ribbonRadius_zero_eq (diskRibbonChart G) r fun x => (diskRibbonChart_apply _ _).trans (zero x)
  have hc := eventually_ribbonRadius_equiv (by omega) hS (diskRibbonChart G) r (diskRibbonImage_subset_boundary G)
    hR hzero (Empty.elim : Empty → Set E) (fun i => i.elim) (fun i => i.elim)
  have hstd := TopComb.MW.unknotBallStmt_all' (k+1) _ (show k+1+3 ≤ k+1+p by omega) _ _ _ h
  have hbcore := boundaryCore_subset_ribbonZero G hG h.1.2.2
  filter_upwards [hc] with t ⟨e,he,hfix,_⟩
  have hstd' : IsStdBallPair (k+p+1) (k+1) P M := hdim ▸ hstd
  let b := e.cast (congrArg (fun n => plBoundary n P) hdim) (congrArg (fun n => plBoundary n P) hdim)
  obtain ⟨F,hF,hFM⟩ := TopComb.MW.LML.extendBoundaryAndBall (Nat.succ_pos k) (by omega) hstd' hstd' b (PLEquiv.refl M)
    (fun x hx hxb => by
      rw [PLEquiv.cast_apply]
      apply Eq.symm
      exact hfix _ (hbcore ⟨hx, Eq.mpr (congrArg (fun n => x ∈ plBoundary n P) hdim) hxb⟩))
  refine ⟨F,fun x => ?_,fun x => hFM x x.property⟩
  have hpre : ribbonRadius (diskRibbonChart G) t ⊆ plBoundary (k+1+p) P :=
    (ribbonRadius_subset _ _).trans (diskRibbonImage_subset_boundary G)
  have hpost : ribbonRadius r t ⊆ plBoundary (k+1+p) P := (ribbonRadius_subset _ _).trans hR
  by_cases hx : x.val ∈ plBoundary (k+1+p) P
  · rw [hF _ (hdim ▸ hx),PLEquiv.cast_apply]
    exact he ⟨x,hx⟩
  · exact iff_of_false (fun hy => hx ((F.image_plBoundary h.1.1 x).1 (hpost hy))) (fun hy => hx (hpre hy))

end TopComb.MW.LinearFrame.LML

namespace TopComb.MW.LML

open LinearFrame LinearFrame.LML

variable {k d ni nr : ℕ} {D : SurgeryData d ni nr k} {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ}
    {T : ParametrizedTube D A}

/-- The fixed-sheet chart gives an actual upper region with a properly parametrized disk.
All sufficiently small transverse radii of its two boundary ribbons are related by ambient
PL homeomorphisms fixing the spanning disk pointwise. -/
theorem exists_upper_ribbon_comparisons (Q : FixedChart T) (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x)
    (hdim : 2*k+3 ≤ ni+nr-d) :
    ∃ (C : CutCoordinates D) (S : UpperSpine Q C)
      (B : C.CommonNeighborhood (C.seamFace Q ∪ S.filling) D.othersᶜ)
      (G : PLEquiv (Cube (k+1) ×ˢ Cube (D.q'+D.ca)) B.trace),
      IsProperBallPair d ni B.toUpperRegion.carrier B.trace ∧ G.MapsPair (diskZeroSection k (D.q'+D.ca)) S.moving ∧
      (∀ x : CubeBd (k+1), (G.toHomeomorph ⟨(x.val,0),sphere_subset_closedBall x.property,
        mem_closedBall_self zero_le_one⟩ : (Fin nr → ℝ) × (Fin (d-nr) → ℝ)) =
          (seamRibbonEquiv Q C.toVerticalCut).toHomeomorph (zeroOfRim x (D.q'+D.ca))) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ F : PLEquiv B.trace B.trace,
        F.MapsPair (ribbonRadius (diskRibbonChart G) t) (ribbonRadius (seamRibbonEquiv Q C.toVerticalCut) t) ∧
        ∀ x : B.trace, (x : (Fin nr → ℝ) × (Fin (d-nr) → ℝ)) ∈ S.moving →
          (F.toHomeomorph x : (Fin nr → ℝ) × (Fin (d-nr) → ℝ)) = x := by
  obtain ⟨C,S,B,hP,hS,hface,_⟩ := exists_proper_upper_neighborhood Q hend hdim
  obtain ⟨G,hG,hzero⟩ := S.exists_initialDiskProduct hend hdim B hP.1.1 hP.1.2.1
  have hdim' := (upperPair_dimensions D).2
  have h : IsProperBallPair (k+1+(D.q'+D.ca)) (k+1) B.trace S.moving :=
    Eq.mpr (congrArg (fun n => IsProperBallPair n (k+1) B.trace S.moving) hdim') hS
  have hp : 3 ≤ D.q'+D.ca := by dsimp [SurgeryData.q']; omega
  have hR : seamTrace Q C.toVerticalCut ⊆ plBoundary (k+1+(D.q'+D.ca)) B.trace := by
    intro y hy
    apply Eq.mpr (congrArg (fun n => y ∈ plBoundary n B.trace) hdim')
    exact hP.2.le ⟨⟨plBoundary_subset _ _ (hface hy.1),hy.2⟩,hface hy.1⟩
  refine ⟨C,S,B,G,hP,hG,hzero,?_⟩
  filter_upwards [eventually_diskRibbonComparison hp h G hG (seamRibbonEquiv Q C.toVerticalCut) hR hzero]
    with t ⟨F,hF,hfix⟩
  exact ⟨F,hF,fun x hx => hfix ⟨x,hx⟩⟩

end TopComb.MW.LML
